import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772450916) (lf 57349) (lf 57349)) (lf 1925307) (lf 14966989007) (lf 2039929)) (node (lf 84122371432581) (lf 29140413874196) (lf 6376104027) (lf 141304291852512)) (node (lf 10268893331) (lf 1564735) (lf 53332622835744) (lf 3277149)) (node (lf 270353) (lf 1646665) (lf 876643) (lf 17046986878))) (node (node (node (lf 1089541) (lf 16913358972) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 62128917192781) (lf 17114816699)) (node (lf 13892968591) (lf 12819308711) (lf 6510321755) (lf 3162391)) (node (lf 13745439023113) (lf 4161142816) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 1351843) (lf 1044949476249731208) (lf 110016824881924623630434348) (lf 14362001475))) (node (node (lf 7231862348606289805445) (lf 11745419407) (lf 941365585509941392) (lf 141304224653501)) (node (lf 1812127763) (lf 8254906427) (lf 53332690034775) (lf 3162411)) (node (lf 1270064576834265106) (lf 13758963909) (lf 1044961022799544484) (lf 139647641436176)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 69826438291503) (lf 16913031292))) (node (node (lf 7305658333200028598407) (lf 11879694508) (lf 14094467220) (lf 141304358985919)) (node (lf 3556941829) (lf 8389107771) (lf 15101321423) (lf 3162439)) (node (lf 414364153214566412) (lf 56630687883271) (lf 1071984270166999206) (lf 12080930868)) (node (lf 3288637449) (lf 13758931085) (lf 62129789599792) (lf 14362173526)))) (node (node (node (node (lf 548883) (lf 139653278580836) (lf 548883) (lf 548883)) (lf 4094042157) (lf 16040714439) (lf 17181909176)) (node (lf 900799099506311300) (lf 99517816152213) (lf 6376087579) (lf 3195139)) (node (lf 14429659287) (lf 1564859) (lf 141302345490593) (lf 3309923)) (node (lf 53328528744465) (lf 43985364631560) (lf 1925347) (lf 117659824472116))) (node (node (node (lf 4630683653) (lf 16912449648) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 62127843385361) (lf 68727731888189)) (node (lf 2951695242168969035784) (lf 104465954128022) (lf 8389402717) (lf 3326231)) (node (lf 17593863929864) (lf 581699) (lf 59930162274341) (lf 98965710602256)) (node (lf 1351717) (lf 647235) (lf 130307497500845) (lf 15301640259))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 5839151123) (lf 1153060609606910140)) (node (lf 14161191059) (lf 16845873339) (lf 69825498701903) (lf 3309867)) (node (lf 2214813717) (lf 125907571875973) (lf 61029808136231) (lf 13087473688)) (node (lf 1368103) (lf 7315529805) (lf 110621361574202983892762670) (lf 123158724870216))) (node (node (lf 4899020807) (lf 3959857203) (lf 52232641470487) (lf 140204578824383)) (node (lf 12147925139) (lf 499757) (lf 17114587355) (lf 3342663)) (node (lf 14966841505) (lf 127007486189767) (lf 136904835916005) (lf 14362632278)) (node (lf 3221520392) (lf 8707854109071898083468) (lf 1007667) (lf 138552827412566)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 8781650092566125265038) (lf 8389615707)) (node (lf 112159850864772) (lf 103915996881045) (lf 14832853147) (lf 3293443)) (node (lf 1237139) (lf 17114325167) (lf 1153045214564942032) (lf 3342701)) (node (lf 15100813465) (lf 128107132035271) (lf 62129722662989) (lf 12080472116))) (node (node (node (lf 11074084997) (lf 139654889193596) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 101553901350691461298487312) (lf 563017030879117372)) (node (lf 7674566190327676371080) (lf 12416622745) (lf 139103322218715) (lf 3227941)) (node (lf 101715631349909) (lf 1630403) (lf 59380406452260) (lf 117657408552976)) (node (lf 6778429477) (lf 1695949) (lf 1135037413930401964) (lf 876611))) (node (node (lf 10134560903) (lf 7583703087) (lf 14698602707) (lf 2089087)) (node (lf 7748434236364146507923) (lf 12550824091) (lf 12913288357932669026382) (lf 3277119)) (node (lf 4093911053) (lf 8412634141899923931268) (lf 60480052314150) (lf 125354526933016)) (node (lf 11745419399) (lf 7315628109) (lf 140203773255855) (lf 15772221512))) (node (node (lf 1677860873) (lf 12550840499) (lf 47834259308566) (lf 1153061708313116862)) (node (lf 12147925125) (lf 8389107765) (lf 17114587343) (lf 3260747)) (node (lf 999903581619568790) (lf 127007083520135) (lf 136355080093924) (lf 15436374118)) (node (lf 1433773) (lf 7449747535) (lf 67076786634802) (lf 15033262176)))) (node (node (node (node (lf 1597575) (lf 1925232) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 62128917192783) (lf 17114833147)) (node (lf 11745239183) (lf 846776247694688404) (lf 16846119067) (lf 3178761)) (node (lf 14429642887) (lf 4228259873) (lf 1153045214564843680) (lf 3285391)) (node (lf 303139) (lf 936859236700815496) (lf 62129722466349) (lf 138550545711156))) (node (node (lf 13221601413) (lf 12819243183) (lf 123709085556937) (lf 141304224768189)) (node (lf 7674638256168252833928) (lf 136351858458776) (lf 139103322218701) (lf 3227943)) (node (lf 828750302635278484) (lf 55530505183301) (lf 128108474179749) (lf 15771762704)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 62129856897071) (lf 1597552))) (node (node (lf 13355835527) (lf 401425) (lf 14161584277) (lf 69827176546366)) (node (lf 3556941843) (lf 4094124085) (lf 123710025162959) (lf 3195205)) (node (lf 270233571573268492) (lf 56630687899719) (lf 128108608413863) (lf 10201464856)) (node (lf 1035923583015338118) (lf 15906513101) (lf 62129856946225) (lf 139651399532616))) (node (node (lf 79791760533807327459983364) (lf 1482805) (lf 122060220809366) (lf 141304358969569)) (node (lf 47830433718279) (lf 103916332548268) (lf 53332690051105) (lf 3211601)) (node (lf 1318945) (lf 127008023044231) (lf 136355080077512) (lf 1335408)) (node (lf 1433763) (lf 7449862223) (lf 1859795) (lf 138553498501216))))) (node (node (node (node (node (lf 286725) (lf 15301738596) (lf 286725) (lf 286725)) (lf 1053944579064430754) (lf 16040730831) (lf 141303956185273)) (node (lf 110510650499205) (lf 32988905898004) (lf 6241869907) (lf 141304157634784)) (node (lf 118207768879251) (lf 8523341883) (lf 53332488618016) (lf 3211615)) (node (lf 6509830161) (lf 44535120453641) (lf 1007723) (lf 12080144436))) (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 53331750395921) (lf 9372081034554964132026)) (node (lf 927837190414786694) (lf 12819308695) (lf 8389369947) (lf 3211543)) (node (lf 17593863946260) (lf 4026925088) (lf 15504023779) (lf 3219847)) (node (lf 1368227) (lf 647245) (lf 110016824868412175078228012) (lf 14362894422))) (node (node (lf 1105927) (lf 16040452263) (lf 1008921229322190992) (lf 141304224522429)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 69825498701915) (lf 3195179)) (node (lf 12550627475) (lf 125907840344261) (lf 1062975421309026468) (lf 10939990040)) (node (lf 810742502000967812) (lf 1679437) (lf 110621361578709332567834702) (lf 17046683715))) (node (node (lf 1122313) (lf 11879694480) (lf 120960373522580) (lf 141304358887647)) (node (lf 10182836929063844724740) (lf 4094074925) (lf 17114603743) (lf 3211591)) (node (lf 12819112091) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 1335363)) (node (lf 3221536804) (lf 15906611405) (lf 62129655382064) (lf 15772336214)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 13893165199) (lf 16712007864)) (node (lf 900803497552822404) (lf 103916265447589) (lf 4501428942933745877018) (lf 3227907)) (node (lf 10268893319) (lf 17114325179) (lf 141302345474257) (lf 3342691)) (node (lf 6509830169) (lf 43985364615176) (lf 2056427) (lf 123157382692916))) (node (node (node (lf 4630814725) (lf 17046683760) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 62128917192721) (lf 68727664902236)) (node (lf 88520417992845) (lf 101167016493206) (lf 8389369933) (lf 3277083)) (node (lf 101715094462613) (lf 680003) (lf 59380406698052) (lf 9664225296)) (node (lf 3557138469) (lf 745551) (lf 139104127393965) (lf 15302418532))) (node (node (lf 2617434119) (lf 1450033) (lf 1761491) (lf 1153060609606779068)) (node (lf 12013723795) (lf 12819325107) (lf 69825364451415) (lf 3326251)) (node (lf 4093911067) (lf 15369609413) (lf 60480052543558) (lf 109961363914776)) (node (lf 6912598055) (lf 5436448781) (lf 140203773452495) (lf 125357748158536))) (node (node (lf 1677795333) (lf 3557187603) (lf 52232641372183) (lf 1153061709118554334)) (node (lf 99516071190661) (lf 8389107757) (lf 140202699579599) (lf 3162443)) (node (lf 14966546575) (lf 113812943986823) (lf 128108608659657) (lf 15033720928)) (node (lf 385069) (lf 1695823) (lf 811091) (lf 139652339056726)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 7315234829) (lf 1712209) (lf 8389615675)) (node (lf 112161729912964) (lf 846777897163571364) (lf 16846151899) (lf 3318163)) (node (lf 14429642899) (lf 2089151) (lf 1013431976714698912) (lf 3162479)) (node (lf 15100813457) (lf 128106595147913) (lf 62129722662957) (lf 15772057652))) (node (node (lf 13221568645) (lf 4228243495) (lf 123709085573321) (lf 68726725247036)) (node (lf 7674638247921714299016) (lf 16711622837) (lf 16980353243) (lf 3309861)) (node (lf 101715094446217) (lf 1728707) (lf 128108474425509) (lf 123154966773776)) (node (lf 6778298373) (lf 1679555) (lf 1957999) (lf 1925187))) (node (node (lf 11208302727) (lf 401453) (lf 14430134419) (lf 69827243663423)) (node (lf 1220629) (lf 16845856923) (lf 123710025195735) (lf 3309887)) (node (lf 6241624097) (lf 1630279) (lf 128108608643271) (lf 126454038577176)) (node (lf 15503581351) (lf 3984911095072614285324) (lf 1076488969238724782) (lf 13422690376))) (node (node (lf 40133852274697) (lf 12148170899) (lf 51682885550102) (lf 1148555359906676926)) (node (lf 810731505810817156) (lf 8389107757) (lf 9371954918371161194702) (lf 3293515)) (node (lf 999903581619568782) (lf 127008023109831) (lf 128108541542600) (lf 1335403)) (node (lf 1417379) (lf 6375989319) (lf 2056419) (lf 15772418144)))) (node (node (node (node (lf 1335443) (lf 16643981419) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 53331750412305) (lf 16980599003)) (node (lf 13892722831) (lf 846777897163456660) (lf 9224371956933029675162) (lf 3326217)) (node (lf 1761431) (lf 4161241136) (lf 1153045214430625952) (lf 3309935)) (node (lf 319523) (lf 8560226109437932765320) (lf 68726792429645) (lf 139650057355316))) (node (node (lf 11074183301) (lf 11879702671) (lf 114912724066449) (lf 139105067180253)) (node (lf 1204243) (lf 1531963) (lf 16980353229) (lf 3260711)) (node (lf 828746454143238280) (lf 55530236715013) (lf 130307497435301) (lf 9664593936)) (node (lf 99517413499013) (lf 1925327) (lf 69826572574799) (lf 16643981379))) (node (node (lf 11208417415) (lf 925745) (lf 14832672917) (lf 69827176415294)) (node (lf 1677893637) (lf 499771) (lf 140202833862871) (lf 3227973)) (node (lf 414348759649124364) (lf 47833655336967) (lf 127008828350631) (lf 136349643374616)) (node (lf 3288653861) (lf 14027432077) (lf 62129722499121) (lf 123159664394326))) (node (node (lf 84122371432583) (lf 33538661720085) (lf 118211594469526) (lf 141304224751841)) (node (lf 1252013892092182534) (lf 138551150198964) (lf 53332555735073) (lf 3260753)) (node (lf 2214797329) (lf 7896134315035445444742) (lf 1925227) (lf 16644333688)) (node (lf 1532079) (lf 7449731087) (lf 1859763) (lf 139653010145376))))) (node (node (node (node (node (lf 155655) (lf 136354743648356) (lf 155655) (lf 155655)) (lf 1417261) (lf 14027448463) (lf 17181909224)) (node (lf 110511187370117) (lf 101716973740181) (lf 8255152219) (lf 3162371)) (node (lf 10268893319) (lf 8523341871) (lf 141302345490653) (lf 3318163)) (node (lf 794657) (lf 43985364631620) (lf 1941739) (lf 13087703092))) (node (node (node (lf 2483101701) (lf 17047576702) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 62128917192777) (lf 2072701)) (node (lf 44532435656713) (lf 12416508055) (lf 68725987057741) (lf 3277079)) (node (lf 13745371906056) (lf 1597507) (lf 8634112179769926238370) (lf 83572547584016)) (node (lf 1466531) (lf 630851) (lf 139104127590605) (lf 15033172035))) (node (node (lf 1543577607) (lf 16040583343) (lf 1728595) (lf 139104127525053)) (node (lf 10403094675) (lf 12819341499) (lf 53332690001999) (lf 3244331)) (node (lf 14698373275) (lf 15369576645) (lf 1062977070777794724) (lf 98966247473176)) (node (lf 1026915284114751620) (lf 5436448837) (lf 110620845065368920025317422) (lf 17047249022))) (node (node (lf 1677795335) (lf 11879678096) (lf 14765555860) (lf 141304358887615)) (node (lf 99516071190675) (lf 499765) (lf 140202699612375) (lf 3227975)) (node (lf 14966595735) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 1597603)) (node (lf 2550431752) (lf 14832738445) (lf 1007715) (lf 14362214486)))) (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 16040845519) (lf 2056315)) (node (lf 9887797121270329483268) (lf 103916265447573) (lf 14967087323) (lf 3252619)) (node (lf 118207768879239) (lf 17114325179) (lf 141302345474209) (lf 3178861)) (node (lf 6509830161) (lf 128106595147973) (lf 1941613) (lf 125356405981236))) (node (node (node (lf 9463472261) (lf 138555109113976) (lf 9463472261) (lf 9463472261)) (lf 3288719399) (lf 101553310987325458780586000) (lf 68727664902204)) (node (lf 97317584773263) (lf 104465954029718) (lf 12839492374438441861196) (lf 3326235)) (node (lf 101715631349911) (lf 811075) (lf 59380406698020) (lf 13087408144)) (node (lf 6778363941) (lf 745539) (lf 1135037413930598604) (lf 15435874371))) (node (node (lf 4764917767) (lf 401455) (lf 1794259) (lf 1139548160517701820)) (node (lf 14161207443) (lf 12819325083) (lf 69825364418639) (lf 3227955)) (node (lf 4093911061) (lf 125907840311429) (lf 60480052543526) (lf 117657945423896)) (node (lf 6912532487) (lf 6241755205) (lf 140203773452463) (lf 126457259802696))) (node (node (lf 40133852209157) (lf 11289668610479358230546) (lf 51682885648454) (lf 1153061709118554302)) (node (lf 10268876933) (lf 1024061) (lf 14967038159) (lf 3195211)) (node (lf 855771900466610318) (lf 127008023060679) (lf 136904835915977) (lf 15301640227)) (node (lf 483373) (lf 5436465223) (lf 811059) (lf 125359358771296)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 53331750412361) (lf 8523833435)) (node (lf 9731956871) (lf 846777897163571348) (lf 14967070875) (lf 3326211)) (node (lf 14429642899) (lf 17114325167) (lf 1153045214564941984) (lf 3211631)) (node (lf 123705863905425) (lf 128106595131529) (lf 68727060930637) (lf 12080513076))) (node (node (lf 10000375941) (lf 7449468967) (lf 114912858284177) (lf 141304224768237)) (node (lf 7674638256168252850316) (lf 16711622809) (lf 15101305037) (lf 3326245)) (node (lf 6789122479188201341064) (lf 1859779) (lf 130307766132933) (lf 125353990062096)) (node (lf 55528894341157) (lf 1794253) (lf 69826572574823) (lf 1925315))) (node (node (lf 13355786375) (lf 7583703085) (lf 14832787653) (lf 69826438225983)) (node (lf 1677893651) (lf 9224227824150620029082) (lf 140202833862875) (lf 3350935)) (node (lf 6241624085) (lf 47834058006599) (lf 131407277777095) (lf 10201423896)) (node (lf 127005338427527) (lf 14027432133) (lf 1144045712696787118) (lf 136352864600136))) (node (node (lf 4899086345) (lf 1532083) (lf 122609976631495) (lf 141304359002361)) (node (lf 1237015) (lf 139100906021045) (lf 1843297) (lf 3342667)) (node (lf 999903581619536014) (lf 118211393151111) (lf 1117020816129425608) (lf 1925283)) (node (lf 1532077) (lf 7449731143) (lf 2056403) (lf 15033303136)))) (node (node (node (node (lf 1597587) (lf 16644923512) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 53331750395977) (lf 16980598971)) (node (lf 11745222791) (lf 12819308723) (lf 1810525) (lf 3326221)) (node (lf 14429642887) (lf 4161241120) (lf 1859683) (lf 3342703)) (node (lf 417827) (lf 1044945627757707400) (lf 68726792429613) (lf 13422362691))) (node (node (lf 13221666949) (lf 16040468655) (lf 123709085556881) (lf 139105067180221)) (node (lf 1543675923) (lf 4228358203) (lf 1135030266232520908) (lf 3309863)) (node (lf 828750302635278472) (lf 11953832472922519257092) (lf 1062977070778040516) (lf 136349106503696)) (node (lf 125906229502117) (lf 1794243) (lf 69826572574767) (lf 16644595832))) (node (node (lf 13355901063) (lf 7583703057) (lf 14765670596) (lf 69826371108926)) (node (lf 3556974613) (lf 8389107771) (lf 15101321431) (lf 3293509)) (node (lf 414364153214615572) (lf 56629748359175) (lf 131407143297191) (lf 138548666662936)) (node (lf 2617548809) (lf 14832738501) (lf 62129789829200) (lf 125358687682646))) (node (node (lf 110510650499207) (lf 32988906012708) (lf 122060220711062) (lf 141304291885304)) (node (lf 1252047976952643590) (lf 138551150198956) (lf 53332622934096) (lf 3293521)) (node (lf 270361) (lf 8486430125394151096454) (lf 893035) (lf 16912769148)) (node (lf 1925295) (lf 4058707078566841466894) (lf 1728691) (lf 126459138850916))))) (node (node (node (node (node (lf 548871) (lf 138553766936676) (lf 548871) (lf 548871)) (lf 3288703013) (lf 14966972615) (lf 140754200363192)) (node (lf 110511187435657) (lf 103915996995749) (lf 6376087635) (lf 3187075)) (node (lf 1253527) (lf 1432213954964701230) (lf 141302345490641) (lf 3342687)) (node (lf 2214797329) (lf 40136872591368) (lf 1958123) (lf 109963242962996))) (node (node (node (lf 2483200005) (lf 16643981424) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 53331750363153) (lf 68727732019261)) (node (lf 44533509398537) (lf 104465954128038) (lf 6510321741) (lf 3293463)) (node (lf 17593863946248) (lf 565315) (lf 1876069) (lf 10939924496)) (node (lf 1859747) (lf 745549) (lf 139104127590573) (lf 15033983072))) (node (node (lf 2617319431) (lf 16040452239) (lf 6107619411) (lf 1153060609606910172)) (node (lf 12013707411) (lf 12685107355) (lf 69825498701911) (lf 3260715)) (node (lf 119859250946194) (lf 13490495621) (lf 1892455) (lf 10201096216)) (node (lf 1026919682161262724) (lf 6241787981) (lf 110621361578709332567638062) (lf 117661166649416))) (node (node (lf 40133852209159) (lf 1466419) (lf 1761367) (lf 140204578824415)) (node (lf 10268876947) (lf 8389107765) (lf 14967070935) (lf 3293511)) (node (lf 12819112079) (lf 118211393167559) (lf 1071983720075411622) (lf 13423108168)) (node (lf 3221536776) (lf 15906480269) (lf 1007699) (lf 136353804124246)))) (node (node (node (node (lf 1204357) (lf 15435956326) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 16040714383) (lf 8523849851)) (node (lf 112711552868493) (lf 101716973625493) (lf 16846135515) (lf 3260675)) (node (lf 14429659287) (lf 1564847) (lf 141302345375905) (lf 3309933)) (node (lf 10805780625) (lf 110514274869385) (lf 68727060930661) (lf 126455917625396))) (node (node (node (lf 10000343173) (lf 139654620758136) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 101553901283135817486237712) (lf 68727664771132)) (node (lf 6493974569610265067656) (lf 104465551376534) (lf 15101305051) (lf 3178789)) (node (lf 101715094462601) (lf 1614019) (lf 55531914428452) (lf 109960827043856)) (node (lf 3557072901) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 15436636262))) (node (node (lf 4765048839) (lf 7583703087) (lf 1728659) (lf 1153060608667254972)) (node (lf 14161240211) (lf 16845889723) (lf 12913153249393756520526) (lf 3211583)) (node (lf 6241394709) (lf 15369543813) (lf 56631426072614) (lf 123155503644696)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 131407143362735) (lf 13422649416))) (node (node (lf 4899020805) (lf 1482931) (lf 51682885648406) (lf 1153061709118423230)) (node (lf 12147957909) (lf 68723570810925) (lf 17114587351) (lf 3244363)) (node (lf 999887088542466190) (lf 118210990497927) (lf 136904835899593) (lf 15302156388)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 679987) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 917611) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 62127843434569) (lf 8523833403)) (node (lf 113809185431687) (lf 828761849185206420) (lf 14698569883) (lf 3350935)) (node (lf 1237127) (lf 4228358177) (lf 9445746397716005126304) (lf 3244399)) (node (lf 123156108083344) (lf 1044949476249747652) (lf 68727060930605) (lf 136351522422836))) (node (node (lf 11074117765) (lf 7449600047) (lf 123709085573265) (lf 141304224768221)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 16980386013) (lf 3211559)) (node (lf 720660063086346376) (lf 1613893) (lf 130307766132901) (lf 126453501706256)) (node (lf 55528894275589) (lf 1695939) (lf 62129856897103) (lf 917571))) (node (node (lf 11208351879) (lf 7583703085) (lf 14832787605) (lf 69827176546398)) (node (lf 29138736029715) (lf 1548349) (lf 15101321435) (lf 3178821)) (node (lf 6241624077) (lf 56630151028807) (lf 131407277777063) (lf 15771828248)) (node (lf 15503515783) (lf 14832771277) (lf 62129856946257) (lf 138551887888456))) (node (node (lf 4899151881) (lf 1466515) (lf 122060220809414) (lf 141304359002337)) (node (lf 47830433718291) (lf 139100905971885) (lf 53332690051153) (lf 3178833)) (node (lf 999903581216882830) (lf 127007486173319) (lf 136355080093896) (lf 917539)) (node (lf 1925293) (lf 5302181903) (lf 2056371) (lf 136354475212896)))) (node (node (node (node (lf 873787397950718084) (lf 16912449643) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 62127843418185) (lf 17114816731)) (node (lf 13892706439) (lf 12416606375) (lf 68725987057755) (lf 3326229)) (node (lf 1253401) (lf 34088887386144) (lf 6913040483) (lf 3252619)) (node (lf 811043) (lf 1044949476249747592) (lf 110016382146554406048989228) (lf 13423370312))) (node (node (lf 13221798021) (lf 12819226791) (lf 123709085524113) (lf 141304224653533)) (node (lf 3422724115) (lf 4228341811) (lf 1826911) (lf 3326247)) (node (lf 828750302635262088) (lf 11953940561512599404548) (lf 1062977070778040484) (lf 138548129792016)) (node (lf 125905692565637) (lf 1925339) (lf 69826438291535) (lf 16912449603))) (node (node (lf 13356032135) (lf 7583703057) (lf 14765670548) (lf 141304358985967)) (node (lf 29138736029701) (lf 68723570860085) (lf 140202833862863) (lf 3342661)) (node (lf 414364152811913228) (lf 56630687948871) (lf 1071984270166999238) (lf 139648178307096)) (node (lf 3288653833) (lf 15906480325) (lf 62129789829168) (lf 126458199326806))) (node (node (lf 110511187370119) (lf 32988906012692) (lf 999917328870719638) (lf 141304291885280)) (node (lf 10268893331) (lf 138551150149804) (lf 53332622934048) (lf 3342673)) (node (lf 6509830169) (lf 8486466157489704943750) (lf 909419) (lf 17046683683)) (node (lf 1532067) (lf 14027448519) (lf 137454121795762) (lf 15301697636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11b2419c35908d9 0xaa241ac35f098a 0x183c32d483784de 0x5d402e84109073) (w 0x8e611c823d09c2 0x11ca11ec4eb08ed 0x129427f483b86b2 0x194035800a907b)) (q (w 0x21062fd8560907f 0x19aa421c5b50cb1 0x135c1e048458bea 0x17bc237484789c2) (w 0x212e2fa845e9093 0x1864323484d8c8e 0x21460848478909f 0x214e07f8105003d))) (q (q (w 0x215626c836708f9 0x215e078834708c1 0xb9442cc0dd04fd 0x9d40a3485b8bde) (w 0x1c6435d485d84ee 0x1e6c33a884e8d77 0x4f242fc7970f32 0x147c2a548618322)) (q (w 0x2196077845e90c7 0x192a433c7230dd9 0x64409b48698c32 0x186417b864a90d7) (w 0x19d4302486d8cee 0x112c277847890df 0x21ce3c4879b10e3 0x1d6a43ac3130551)))) (q (q (q (w 0x21de3a587510ade 0x11e243cc36d08f5 0x179c32b487b89ba 0x117243fc46d10fb) (w 0x186432448818682 0x22161b7847c9107 0x3ea434c67710d1 0xd0423246a38d46)) (q (w 0x12742c6864c910f 0x9a432b83069113 0x13bc23e488b8bd2 0x1a4e34986a6911b) (w 0x1e32353c0ef0f35 0x3bc3ca488f868a 0x1b2438286f29123 0xa52449c1ef075e))) (q (q (w 0x7a44ac0e904e6 0xfec43f489781d2 0x1a5c36543f787ee 0x112c22f43fb83de) (w 0x21fe2f6852e8d97 0x214244cc3010641 0x1a5c354489b89de 0x1dec3de801e8d53)) (q (w 0x22761b7847a8f7b 0x80a44fc4c70a01 0x17f4231430b8616 0x19d430348a18532) (w 0x22962c6864e9147 0xaaa453c6150cb5 0x99c15548a98bfa 0x1b2636481ee9157))))) (q (q (q (q (w 0x1462456c4b710d1 0x1972457c19109c6 0xf741e048b18b6a 0x1e8c42948b3891a) (w 0xaaa45ac1090ed2 0x214a45bc1a3034a 0xda43e348538f8a 0xb9413f48b986e6)) (q (w 0x22f615284789177 0x18ba45fc60b0896 0x230e25488c185e2 0x230c30784ef0fb1) (w 0x231e0d88282918b 0x1e1c44bc0f1112d 0xf743eb8461118a 0x112c24683c10976))) (q (q (w 0x231a462c1a30fa2 0xd2c3e588c985ca 0x1e1c2ff84930782 0xf400f80e9018e) (w 0x231422f845d01a6 0x1f441bd844b117e 0x156402f81a30662 0x163c31948bf8ab6)) (q (w 0x232e254862e918b 0x119422683e30781 0x8840e1803b08c2 0x1f741a2853d0a82) (w 0x1e2406e82e5118e 0xacc466c7e30346 0x21c09b48cf8c16 0x234e12d832091a3)))) (q (q (q (w 0x118246ac1790645 0x112c23c48d7869e 0x1184459845e91b3 0x236e307862e9167) (w 0x237615a82b30e89 0x237e254860d0c5d 0x1d74173829f0bfe 0x238646e844b056a)) (q (w 0x1d42471c6370bfd 0x239622e88c70696 0x13ca473c1b104f9 0x5d40b68407092a) (w 0x17fc31b845e892b 0x23ae1a2854091d3 0x23b60d481b10ea2 0x1d42477c44d0781))) (q (q (w 0x34c01d88eb118e 0x23c61a084bb08ca 0x23ce23080d30505 0x23b447ac2f104f9) (w 0x23de17288f10eba 0x23dc47cc5e90c5d 0xb94478875d0952 0xacc30548f18e8a)) (q (w 0x7c22788f291ef 0xd0417288ed11e2 0x1d1402f81a30662 0x186c461875c91db) (w 0xa7c2ff48f18c1a 0xf0422688f111e7 0x182c47b874511da 0x156c2ac833106d2)))))) (q (q (q (q (q (w 0x131c23648ed8eae 0xa84339875f11e3 0x182c1a988f3088a 0x23f6212850091f7) (w 0x24060c288ff898e 0x1d2c33a875f0eb2 0x232c3ae49038c0a 0x101c47d860d1206)) (q (w 0x17c198846706f6 0x30c00f48cb85ca 0x117422f8479007a 0x23ee225848f0926) (w 0xdcc22583c111e6 0x68c19888cb0e9a 0x1d5c2ad855d00be 0x1d142ac860b11da))) (q (q (w 0x238425d88e49197 0x182c3ab88b301a6 0x22f422583b105ca 0x232c1d8837b0896) (w 0x23b42ad805f0662 0x22f63a285590c16 0x232e1d788670e29 0x6a40f148e18b8a)) (q (w 0x23b619b838491cb 0xc8a479c49d08b9 0x9e446e490385da 0x22f62ac860b117a) (w 0x1402482c2e50645 0x18643354907831a 0x242e38f868a9213 0x16c2486c00b0d8a)))) (q (q (q (w 0x243e29e85410442 0x78a488c2f70405 0x16342f149138362 0x245e24e8462922b) (w 0xa54488c2f51221 0x242e48586ee9233 0x246e154885d02ed 0x140a48ec5f70ce5)) (q (w 0xb9c316491f8952 0x248e0a381769243 0x178a492c34f121d 0x242c1d749278b1e) (w 0x24a62f2852c9217 0x178a495c26f052d 0x169429e492d84b6 0x24c616b8294925f))) (q (q (w 0x1a52499c1b10a5d 0x9cc06846958d2e 0xc2410e82028d2f 0x9bc41b8297052a) (w 0x24de13a85fe926b 0x17fa49cc2750405 0x6a4140493b8c36 0x24fe2128502927b)) (q (w 0x80a4a0c5590c09 0xb9c19149438c42 0x251e12d81e6928b 0x10941c4494980ee) (w 0xe224a6c0771297 0xd4c4a6494f80ee 0x254e2cb862c92a3 0x25124aac0dd0251))))) (q (q (q (q (w 0x10ac280495784b6 0x1a34345800a92b3 0x1a3603881268d17 0x1c724adc077070d) (w 0x3d4091495d87f6 0x74c49c82a892bf 0x9bc14949398346 0x243648681ee92c3)) (q (w 0x140a4b1c2b31255 0x251c3ca4965884e 0x10941c2496780ee 0x1b1636281ee92d3) (w 0xeba4b5c5e50a55 0x19d440446ef8dde 0x19d4414496d900e 0x244a4b8c82b12df))) (q (q (w 0xec14a497384b6 0x25de10e829492eb 0x17fc16882cb02ed 0x62c28042cb8c3a) (w 0x1094215872e92f3 0x25f6159896092f7 0x14fa4bfc2b3106d 0x17a432d49818b4e)) (q (w 0x1a1c342800a9307 0x1a1e0bf84fe8d0b 0x48a4a1c58b1285 0x19b24c2c0f501a6) (w 0x25243ec49878c32 0x262e11282f89313 0x8dc2e2830312b9 0x4a24aec6570cb6)))) (q (q (q (w 0x233c3e3498d80da 0xcc43f289491172 0x22e62ad85590392 0x156430582a511b2) (w 0x1f944a487c6919f 0x23a40628146931f 0x23c422281770596 0x101c20583b906a6)) (q (w 0xb2e198846706f6 0x18dc22e833712b5 0x101c23a88bf0bfe 0xd4c16588cf131e) (w 0x25042ad805f0392 0xa7c15082a5117a 0xf02150c5590c16 0x17fc30d86371102))) (q (q (w 0xb2a23ac8ef0597 0x23c422285ff0b16 0xa841b683691172 0xd4c198860b053e) (w 0x22f44a0855b0ab2 0x25b401d88ea8543 0xd04463801f08ca 0xb9406e844f0976)) (q (w 0x182c14f82cb08ea 0x20944a487d906d2 0xcc415089710f36 0x156402f81c90346) (w 0x19d431288bd0ab6 0x156447b42a19282 0x68c13789188597 0xa8616582a088eb))))))) (q (q (q (q (q (q (w 0x49a45cc34f0a81 0xb2417e48cf80ee 0xc4c33948e9844a 0x2466180831c91df) (w 0x9fa4a4c25f0645 0x99c13f498f91f2 0x113430f85ff1323 0x374173827e9327)) (q (w 0x12a44cbc8f9132b 0x131c27e499985ce 0x267646787d29337 0x48a4cfc49d0a05) (w 0x183c46149a181ba 0x269626384fe9347 0x25524d3c2670551 0x241a4d4c0770316))) (q (q (w 0xd3c2324907884e 0x26b612d83229357 0x22f40c582e51052 0x1dc4aa49af8542) (w 0x26ce03b81289363 0x17fc2c588b301a6 0x182c152829f08f2 0xdb41b9844b117e)) (q (w 0x62c2ad85590662 0x23bc33f48b3917a 0xa842ae88df09ea 0x22fe4d782e7080e) (w 0x237e22782770bfd 0x72445f89670f0d 0x22fe1b482cb117a 0x25024b3c30d0ce5)))) (q (q (q (w 0x24fc3ca48bf917e 0xcc4459837a936b 0x18ca459c05f117e 0x26b43ca49b785da) (w 0x22f40c582ed1373 0x17a413f49bb8596 0x1f0c485883e937b 0xf044c988230efe)) (q (w 0x104c26283a10682 0x18c07b84890796 0x5740b0850309fe 0x23344d181290246) (w 0x156c19880dd0952 0x22f40c5836d0596 0x156445988bf05ce 0x96c40c415d9376))) (q (q (w 0x62c173815d0646 0x1e620aec8bd1376 0xa84165815d135e 0x58615a860a82bb) (w 0x5760ae82a18ab2 0x18aa3bfc0c502dd 0x23643f1483f8b1e 0xb4c16885fe9167)) (q (w 0x165c177862c85a3 0x22f612c832285a7 0x1c0a45fc0f508e1 0x259a433c3af10ce) (w 0xadc30548cd8c42 0x259e10e82fc9217 0xbee17d81f505fd 0x144a17fc2b30c0d))))) (q (q (q (q (w 0x1dc0f3499389ba 0x7244c4882a935f 0xc42d481c29313 0xd0c1d0853d0a82) (w 0xd1448749bb8872 0x25cc40489891376 0x156c2ac81a30392 0x19ec13c882b104a)) (q (w 0x156e4a0815d0ff6 0x15642ad81610ebd 0x262619b84648ab7 0x1e6a4ddc3ff0a25) (w 0x177a2adc55b0596 0xc41d049bf8b1a 0x270e0be83229383 0x96c33a87f905ce))) (q (q (w 0x19e4150874f0fea 0xa860ae89410ab6 0x19e415082cb0f15 0xa860ae89410ab6) (w 0x270a165c44b08c1 0x41c154455b85da 0x17b42964941856a 0x152a4e3c281138b)) (q (w 0x272e23889c98bd6 0x2ca4e6c5b50cad 0x148c2b149cf887e 0x173410149d18ad2) (w 0x275626c847693a7 0x25d6137897512f9 0x11ea4ebc45308f5 0x11340a349d98896)))) (q (q (q (w 0x2776271866e93b7 0x1ca24efc3370a85 0x147c2a649e18852 0x1be439186d893c7) (w 0x27962b7860a8db3 0x7d413881c50525 0x17402f82aa93cf 0x30c01d87bc93d3)) (q (w 0x27ae137829512c2 0x224a4f6c4090ba9 0x153a4f7c5bf0b82 0xcc444b49f18bd6) (w 0x27ce2918560912f 0x7624fac56d0c15 0x22a415489f7847e 0x14c09e49f98bfa))) (q (q (w 0xaa44f489f693f7 0x27de087847b0556 0xa5a4fec5b513c5 0x27fe075813f0062) (w 0xa5a500c5e50a95 0x10e428d4a0381de 0x195a503c4b9140b 0x1e4c4234a098c1e)) (q (w 0xa442a148478f0a 0x27dc08788b68523 0x282e2c7862c93ef 0x283623d85590555) (w 0x283e0e480f50555 0x284609e802f0271 0x1192509c03308c1 0x15a43054a15893a)))))) (q (q (q (q (q (w 0xa541628966942f 0x3bc14a4967852e 0x1d4214838a9433 0x28761a985629437) (w 0x11c250fc1d3054d 0x12dc3274a21888a 0x289619b852e9447 0x289e01780310535)) (q (w 0x1182514c0550ac5 0x16d45044a2b81de 0x28be2fd8296945b 0x2a518c44b1455) (w 0x183c31546958d2a 0x28d603a838a9467 0x154251bc1d70555 0xc441854a3986b2))) (q (q (w 0x28ee0fd82fc8617 0xa9a51ec1c1052d 0xc443368a3f8486 0x8fc1554a418c32) (w 0x1782521c26f106e 0x291e2148a458b6a 0x11e24bbc977052d 0x96c18f4a4989b6)) (q (w 0x72418082ac9497 0x293e2da85de949b 0x1cea528c5b30ce5 0x4fa529c25b04b2) (w 0xc2c41b4a558a1a 0x296628f854e94af 0x18343264a5b86b2 0x297e10a826094bb)))) (q (q (q (w 0x244249aca431269 0x712530c26f1482 0x298e14b8461068a 0x1542532c05b054d) (w 0x12dc22f4a678b6a 0x29ae083813894d3 0x1962536c5350c8d 0xbb44094a6f8c1e)) (q (w 0x29ce17687d694e3 0x29d6137810710e9 0x250c101830d0cdd 0xdc10f81c4861b) (w 0x162c3114a778342 0xdfe198837e8c47 0xdf22e9c5870ba5 0xcd4292437d8662))) (q (q (w 0xdee198837a8a4b 0x7621a8c32f06a1 0x161c2ea41d98346 0x16b62c285ac8bab) (w 0x16c22d7c5850b5d 0x6840e245b18b0a 0x70e0d081c2838b 0x23a20e3c1a1038d)) (q (w 0xac453a463d8c7a 0x27b62c389ec91d3 0x16822d1c57d0b45 0x15f42cf45a18afa) (w 0x73e0cd81ce8b3f 0xcfa0cec19d04d9 0xca41b1426d864e 0xd8e1948364867f))))) (q (q (q (q (w 0xcf21b2c57f0b8d 0x15fc2e4433d864e 0x170e2bf85c28b8f 0x14822e2c57f0b89) (w 0x6640dc45218b02 0x17263c088528373 0x279a429c2b312e9 0x13341fb497583fe)) (q (w 0x23ee1de88fa87ef 0x8e24f3c57f13dd 0x1a4400542398476 0x1a26344800a8d23) (w 0x7ba005c68f0015 0x1b0c0f7468f8d82 0x7be36381ee8d83 0xeba0cec6cd0339))) (q (q (w 0x1bb41d746c38dd6 0x1b3637883ae8d8f 0xeba375c6f3075d 0x1c2c29043af8dea) (w 0x148638485208ddb 0x1b82350c7210d41 0x1c8438946e18e42 0x1a3e390868e8de3)) (q (w 0x1a22361c7210d85 0x1c8c36046898e46 0x1b1e39186c68d83 0x1ae2358c71f0d61) (w 0x1c7c36d46b98e3e 0x1b9638f86e48db7 0x1bea0cec71f0339 0x1c6400546f38e32)))) (q (q (q (w 0x7be38c81ee8017 0x1b72366c7190d99 0x1c1437346dd8e0a 0x1bd638286fc8dcf) (w 0x1baa348c7050d21 0x1b5435a46eb8e0a 0x1ab636a86ac8d6b 0x1a6a35fc6d50d7d)) (q (w 0x1b5434f469b8daa 0x1a7636a869c8d3f 0x7a36ac7b5003d 0xccc00f43b7876e) (w 0xcbe197801e8667 0x7a192c325003d 0xcd400f43318662 0xece1d9801e866b))) (q (q (w 0x7a1dec3bd003d 0x1e7c00f46fb8f56 0x1c163e0801e8dfb 0x7a384c7c5003d) (w 0x1e8c00f470b8f72 0x1c663d7801e8e27 0x7a38fc749003d 0x1e1400f47218f4e)) (q (w 0x7e396801e8e47 0xf0200ec01d0781 0x4c1e0472d8eca 0x6600c83c08027) (w 0x1b521e0c7750e59 0x69c29246d58eea 0xc963b183248a4b 0x1bb219ac1a70669)))))))) (q (q (q (q (q (q (q (w 0x67c29046ed833e 0x1bee3b786fa8a43 0x1c1237ec7670df9 0x1e0438447058efa) (w 0x1c2e3bc870a8e13 0x1c62389c7690e25 0x1d0c38f47198ee2 0x1c863b587208e3f)) (q (w 0x7a391c7610e45 0x24e4156401f8e4e 0x1cb60d889c68e4f 0x18cc3a4c58d0a85) (w 0x1194230849d0bf2 0x6c443f827c8ecb 0x113c1a383328f0b 0x1e7e25b845f08ca))) (q (q (w 0x1e8e13582691219 0x1e9e141827f035e 0xa5c4bb80310389 0x6400e87bc8f57) (w 0xcba3d7c81d0026 0x1ef23dac10b0202 0x9f23dcc10b0202 0x89432547c1938a)) (q (w 0x17d440ec5af0f8b 0x213422f846507be 0xc2c154487f896e 0x82c1e788929273) (w 0x2716296852f0afa 0x271e3c383590f1d 0x11cc224835b0d15 0x16d43c749ef88de)))) (q (q (q (w 0x97c1904a758f2a 0x1ed4198839c94f3 0x191a53dc1010216 0x113c197481d903a) (w 0x207253ec46510ca 0x186453fc45d07be 0x1c8a540c4b7109e 0x7a2541c10b0202)) (q (w 0x118a542c25d00e2 0x62c4ab4a87866e 0x282c2f488e69513 0x159c2d986589517) (w 0x24fa546c5f30c1a 0xb5c1914a8f8316 0x2a4e01d82929523 0xcf24bac97504e2))) (q (q (w 0x14ac36181b30dae 0x17943154a958a5a 0x10941c54a978a5a 0x2a6e0d4852e9533) (w 0x26b254ec2210b5d 0x7344864a9f8316 0x1864337490d8396 0x2a8e2d985de9543)) (q (w 0xa5401d82210389 0x193c32585f70526 0x9c44ba8294954b 0x2a9e03180b892eb) (w 0xeba453c4c3114d 0x122a554c4190842 0x16442ee448b8c2a 0x2ab62fa847a9557))))) (q (q (q (q (w 0x178a557c0db0251 0xc1a444c5031112 0x2ac615e86c10d9e 0x2ace2be857f0bbd) (w 0x2ad60cd819903c5 0x3f4352c00b0d49 0x168a55cc04b156f 0x13fa55dc6eb0e1e)) (q (w 0x12744524abd8986 0x220a55fc5030bc6 0x1ea43e1852b0b1a 0x1782560c327065a) (w 0x18c0f44ac38b66 0x2b1e30e864a958b 0x2af2564c09b0169 0xf840494abd8942))) (q (q (w 0x35406d8ab89597 0x2ae6094812703ce 0x14ac29681b30679 0xfea567c5e5159b) (w 0x2340ac82bd060a 0xba419141598d3a 0x35409180c102b2 0x2ae403580650d2a)) (q (w 0x2aa4210842b156a 0x2b465598159957a 0x196a569c03f06a1 0x2b5623c860d097e) (w 0x762568cad10641 0x2ac41b6836f0456 0xc04174847b055e 0xc84191826f0236)))) (q (q (q (w 0x2afc2128ad10fb2 0x2ad40c584f50d02 0x11e2568c44b1566 0x112c2778ad78236) (w 0x2272568cad115b3 0x48c1928adb81ea 0xa6406980e901e2 0x1e7429781a904de)) (q (w 0xc9c19687a9129a 0x62c2258ad10652 0x1a040ac8abe95a3 0x1e8455984f50fd6) (w 0x5660c58ad10642 0x6455fc36b0731 0x12ec259845b0e26 0xa6432680e901e2))) (q (q (w 0x177c0d480630b1a 0x8cc11b81e303ce 0xba45584add8fc6 0x104c21287c715ba) (w 0x56432886191112 0x2b4413783210646 0x5660c58ab51566 0x2202558c3e30c95)) (q (w 0x3c422f4ad18976 0x2b7e06a869095bb 0x147c570c5b50a95 0x7a429485e295c7) (w 0x1dc212838b15cb 0x5640c58a9095cf 0x4c00c870882b3 0x14b43b64ae9904a)))))) (q (q (q (q (q (w 0x245a575c199033e 0x4a4281833701a6 0x2bb603b84250716 0x12fc22f898508f1) (w 0x112c2818501093a 0x2bbe2da85dc930b 0x22120acc25b02b1 0x163c29548858232)) (q (w 0xcb43d487bf15e3 0x18b440f4af3864e 0x282a57ac57d0b06 0xfe42804af78c1e) (w 0x2acc55483af0bc2 0x17943088a9495f3 0xdb44318812952b 0x34c22f4afb86a6))) (q (q (w 0x2bfe2c1862a95fb 0x2272580c5db0a05 0x774296489d8232 0x175c093851f0a9e) (w 0xdb457d80f51026 0x2bee23b847906a6 0x3c40918adb0e09 0x127422f80d301d2)) (q (w 0x261457d84bf09fe 0x201c57387d702fe 0x1ac19e49858896 0x20e256dc1e90a62) (w 0x2bee2e383fb057a 0x6b457d82370641 0x1c54566851f15b6 0x2be436186c70dae)))) (q (q (q (w 0x18ac24f84fb09ee 0x10642108a951416 0x163c57385e30bbe 0x18ba27dcab3156a) (w 0x2b9e1708a958c26 0x15c403183470741 0x4741b681270df6 0x11e423b80f5022a)) (q (w 0x140c25f84130896 0x5fc57687cb09fe 0x96c4c284fb0896 0x2614254815915e6) (w 0x13ea4c2c15904b6 0x26143ee87e904b6 0x15320acc15915e6 0x196227dc5b90396))) (q (q (w 0x4a24c2c22f0462 0x9bc14c4aed81a6 0x49c02581e495f3 0x1c342d04afb80ca) (w 0xe22581c57d0d86 0x82c5814b0586a6 0x2c260148530960f 0x10bc585c6c30ded)) (q (w 0x2c3e40b87b7161b 0x1682588c36d08ed 0x1a5436f4b138416 0x2c561938029067a) (w 0x49c58bc0f511b1 0x2a8258dc1e11633 0x46c46c4b1d8626 0x62c27f84bf163f))))) (q (q (q (q (w 0xca4193895a9643 0x2c962c0852c9647 0x14c407e833b0d49 0x4a405e8b2315f6) (w 0x1b12352c077024e 0x196215fc2bf033a 0x15f457f4b278b8a 0x66c0cc81e495ff)) (q (w 0x2ca610486328337 0x166c1e2896b0c55 0x1b6636c842e9657 0x153a596c1a915f1) (w 0x8b44f14b2f809a 0x147c2964b318462 0x2cd61fc854a9667 0x12c5974b3787e6))) (q (q (w 0x2ce61e2833c965f 0x2c2259dc51f0a55 0x10543774b098366 0xf341e88530967b) (w 0x1bbc06a868a967f 0x2d0e08d82ae9683 0x2d1614c85f70c95 0x1a8638686a101f9)) (q (w 0x2c6a5a3c3d1160d 0x2c9a58dc4bf0316 0x224c36383030e2a 0x14b459985e50b02) (w 0x2d1c5758b1b167e 0x2c840ac84810992 0x1c4258dc253049a 0x15f45898b2787f6)))) (q (q (q (w 0x160c2bf86569693 0x2b342f286569697 0x1284449841507e2 0xc0c5a483fb0dbe) (w 0x34c57c82d7063a 0x6a40cc81e10252 0x14041e38253049a 0x229a0cccb4b0316)) (q (w 0x2b365a48b470606 0x14b459985e512b9 0x14b2566cb4b159a 0x195c18185e51692) (w 0xf1c56683f10cba 0x1c3c36e833c959b 0x2bac29780771626 0x2b34001819f0336))) (q (q (w 0x2c6c28083c70332 0x9340c58b2102b2 0x185c32d400384a6 0x1a8409341998606) (w 0x14bc29581e11626 0x24193832d074a 0x5640c58003000e 0x1e1b6855e8007)) (q (w 0x19ca0cdc51f165d 0x112c231419f89de 0x2b3659981ce8d43 0x2bae58f84ef1055) (w 0x191a001c00302b2 0xfc432b4b138b1a 0x2c9258dc4c90a02 0xc0c18e4b258afa))))))) (q (q (q (q (q (q (w 0x25ae4b5862c968f 0x1b2a5a4c03f065d 0xa5a6c12301a6 0x1bea001cb210952) (w 0x215c22f836f01d2 0x2ada590c44b08f6 0x1dc09480bd01b6 0x1db407a8b210f96)) (q (w 0x1054361476d8f52 0x1f2c0dc83890d5e 0x4032804d15f6 0x2d3407a876d1642) (w 0x9e412984a1094e 0x5fc24e87a90ffe 0x215c3e5476d8006 0x45409386fb00ee))) (q (q (w 0x236422580f5023a 0x2d3601381e49643 0x13fc25f818b1641 0x6437d4b218316) (w 0x2c825a7c013003a 0x2ca2001c0030eda 0x2bec566476d8416 0x1aec0d6821103c6)) (q (w 0x2ad436786d10d82 0x1dc5678b1a8d77 0x129c55c86eb0b42 0x1b2436b870d0942) (w 0x1aec1838ab50d1e 0x1aee1908323057a 0x2b6c0e786bf0dbd 0x2cfc57d86a51666)))) (q (q (q (w 0x1aec0d6821103c6 0x7a2352cab50646 0x117235dc1b300d6 0x14ac22586bf866e) (w 0x21e2566c57d0b02 0xc145754acf8896 0x2c9c2d04adb8642 0xcb41d2852b05d2)) (q (w 0x2b3456d86a5064e 0xaf455a849d0952 0xc0ac83230642 0x2b3607887048d4b) (w 0xabc56dc1c903cd 0x2c860d481e895f7 0x75c1574b2795f2 0x7a40698b2c9653))) (q (q (w 0x1a925a9c12916a3 0xc0432d46a58316 0x2d260d08b4896ab 0x2d5e07a84bf08f9) (w 0x1dc55a8b231571 0x2ce41e286d89573 0x2d6635c81ce8db3 0x14bc11986c50a3e)) (q (w 0xc8455a81e3164a 0x10bc34e86fe96b7 0x10ba1e5c3cb011a 0x1aac379800b074a) (w 0x56c06084890282 0x2be406981230796 0x1b641748b5b0352 0xaf45a9806500e2))))) (q (q (q (q (w 0x2ad4191832105ae 0x140c27f83ef0d76 0x2ae4352800302b2 0x185c32c40038006) (w 0xe0c580028017 0xcc21e5c1c9055d 0x5644014489803a 0x1c3c2cf40038006)) (q (w 0x1c742e246a58dd6 0xc0ac87e48d57 0x56616e8b468007 0x1b6612682530d91) (w 0x7400980190e25 0x1b4418346f38fc6 0x2ae603b838a8dff 0x9cc074897714c5))) (q (q (w 0xb6c18e4a6390ae 0x2d4e0cc8892968f 0x14ba5adc5f508b9 0x12ec3d74b5d8a3e) (w 0x2d861e4862a96bf 0x25d2588c44b1621 0xd425b1c6230592 0x2d9622f846107ba)) (q (w 0x12f25b3c00f01d2 0x214c0e24b698772 0x14c25b5c2b312c2 0x127427f4b6d835a) (w 0x2d225b8c45d16df 0x12a427f4b738032 0xf74009835096eb 0x1baa5bbc45f08c2)))) (q (q (q (w 0x1bba5bcc4c90986 0x1402264c4c90986 0x745744b7b882a 0x112c5b84ae9904a) (w 0x2dde0788b7696e3 0x2dda5bec4ef0f85 0xdcc2ff86fd11f6 0x11dc2b98553023a)) (q (w 0x112c3058b6708f2 0xacc13787d10ece 0x2dde33a888291f7 0xa9a47dc07711f5) (w 0xacc44c826f15b6 0x2c6256dc7d304b6 0x118247dc00311f6 0x1bf407889631692))) (q (q (w 0x2d9c2b98a0d023a 0xacc137844b0c16 0x3c44b14b1980ee 0x4743858b4916ff) (w 0x182c2b98b71141a 0x2d9c47e826f0566 0x12fc58c8adb0896 0x140247dc00311f6)) (q (w 0x10243394adb897e 0x2dc624e8a329633 0x23ea5c0c1a91509 0xdbc24448fb8316) (w 0x64385448986ce 0xc725c1c819003a 0x112c42b4b8585da 0x2e26308862a970f)))))) (q (q (q (q (q (w 0x11da5c5c2eb0645 0x2e3e1b38b8d89da 0xe5a292c5890a49 0xa5c8c39f0066) (w 0x298c1984b938566 0x227408d847b116e 0x23ec5c3844b1726 0x2e4e074846091f7)) (q (w 0xcc2549ca930529 0x112c1b7838d1726 0x9142e94b95970e 0x2ac65588b76972f) (w 0x177a5ccc48f0c45 0x2e6e29689e303b6 0x1c225cec4530665 0x8540574b9f8232))) (q (q (w 0x2e8e12d89269743 0x2e961598a6116d5 0x18225d3c30f143d 0x2540574ba98cfe) (w 0x1924110897c815f 0x19d430c8a61174a 0x22644bf4ba58566 0x1c4c54888529757)) (q (w 0x96c5d581170222 0x23ec001818b0fca 0x23ee22d82988007 0x2e6e28f85b51735) (w 0x2e562258b9508ed 0x2cd2598cb310641 0x166c2954b3586ae 0xf7c1a8459b8672)))) (q (q (q (w 0x2eb61f983849757 0xcfa59bcb370a01 0xfb42a5433f809e 0x2cde59b8baf87e2) (w 0x2ec6193832d0a55 0xca419383850f39 0x2ed61ea87ae9767 0x18ba5dbc4e508ed)) (q (w 0xa842b04bb98bce 0xdf2150c6510abe 0x2ef62aa8bbb8812 0x198633082cf0c45) (w 0x2dd25dfc3450389 0x14ec2314bc182fe 0x2dc01680929787 0x24c05c402d816a))) (q (q (w 0x13842198518978b 0x2f2633d8608978f 0x24a5e5c6790c11 0x2dc10c803507ca) (w 0x101c1bf40358162 0x2f3e2c785de979b 0x11b25e8c50d08c9 0x12dc2324bd3897e)) (q (w 0xcc2fe8a2a97ab 0x1541be4bd793fe 0x21ee084887a97b3 0x28a25edc58d0a89) (w 0xcc5154a2980a6 0xaac029813a97bb 0x90c2ae81d897bf 0x22a423d455d80be))))) (q (q (q (q (w 0x1fc1994be1821e 0x2f96215850297c7 0x11ec23c840706f9 0x4f25f4c45317cf) (w 0x2fae03d818f020a 0xd5e2db83570a95 0x2fb601f85390389 0x2fbe09c8051027d)) (q (w 0x7125dfc347177d 0x2fce14b8bf192ee 0x20ca5fac5a70c99 0x163c51949f193e2) (w 0x157c0ae856097ef 0x15a4291853c82bb 0x28fe1228a3e97f3 0x27425fdcbbf08c9))) (q (q (w 0x29944bf4bfd83ae 0x16c0ec4a6584de 0x30060e482ac97ff 0x300e2b4852302b9) (w 0x1a52602c5bb0cad 0xebc4f780f701f2 0xfdc1fe4c078dde 0xff62dd835507ef)) (q (w 0xe22604c51f15e1 0x112c22e4c0b86b2 0x303e1a2845c981b 0xaaa608c11d13b1) (w 0xc8a609c1c9022e 0x17fa3b6c2eb0eda 0xb9c5454c158a46 0x117401e845e982f)))) (q (q (q (w 0x306e0bf85029833 0x13fa60ec17f1341 0xca44b44c1f830a 0x64c2894969864e) (w 0x308e30785f09843 0x30961958329117d 0x309e2e583690abd 0x23c2071c0e302b5)) (q (w 0x226a0adc32b0652 0x104c289489b8896 0x26ee26c89ba9853 0x30ae195832908e1) (w 0xc9c1948063070d 0x30be26f8670985b 0x30c600e80130649 0x5d2619c2ed11b5))) (q (q (w 0xca41c34c35880a 0xc9c4994c37864e 0x8840e14c39865a 0x30f61a287649877) (w 0x118261fc5cb0acd 0x138c3384c41868a 0x3116172831c9887 0x311e23c840708f5)) (q (w 0xa52624c18f11a1 0x19d45504c4b856e 0x313e2b68604989b 0x1182628c15b0f49) (w 0xc82629c45f07ba 0x16cc2a54c5584b2 0x3166225887a98af 0x1e8262dc5690c09))))))))) (q (q (q (q (q (q (q (q (w 0x12d42324c5d89ba 0x318633c860498bf 0x11da631c1930a31 0x17423c4c658896) (w 0xf7c2d74c6788ee 0xdd61ba847c98d3 0x112c63341198232 0xcac194846c98d7)) (q (w 0x104c25f851098db 0x31c6270851098df 0x21345ea85350c09 0x19ac5cb866e98e7) (w 0x31d61a2853c8cd7 0xa5263bc0d304fd 0x28ac23285fd0c86 0x2b4263dc0ef18f3))) (q (q (w 0x17d43254c7d8896 0x125c248845e98ff 0x32060c08320892f 0x319a641c3710739) (w 0x5f418e4c858bea 0x30ac3d04c8785da 0x322e1a284649913 0x646184c8d81de)) (q (w 0x323e0c083229863 0x16c2618c7b31861 0x113c6204c91844e 0x325627085129927) (w 0x317625f846d18b9 0x325e26a861f0935 0x326620084030ce1 0x3176195832918b9)))) (q (q (q (w 0x308e196832b1845 0x117464dc5f50c8d 0xc7a1eac3d507b2 0x64428d4c9d85da) (w 0x328625a851a993f 0x240a4a9c2eb12a5 0xca42a54ca384b6 0x138c6314ca5865a)) (q (w 0x97c21485e098c7 0x32a611285b0994f 0xc92655c45118cd 0x16d46524cad81ce) (w 0xf561eb83d4994b 0x5c2657c25b0bc1 0x114c43c4cb18602 0x32b60768cac9967))) (q (q (w 0xe5a65acb230f39 0x6144824cb7868a 0x32ee0c2831c9973 0x11f403f84010731) (w 0x1fc09b4cbd821a 0x33061be8476997f 0x3032661c0ef0d95 0xc041574cc5868a)) (q (w 0x33262288478998f 0x2362665c0ed0275 0x101c4ec4ccd821e 0x1172667c10f199a) (w 0x30c42288479091a 0x2df2667c10f199e 0x12ec3df82f111b6 0x11e43c1845d093a))))) (q (q (q (q (w 0x333c087844b1462 0x1504018832496fb 0xab42fd827700a6 0x9dc1554ccf8552) (w 0x150461d853c99a3 0x32e43d24c3b8bf2 0x1efc2a784b703b6 0x163429186310f5a)) (q (w 0x17a40d485450a82 0xcb4194827f0506 0x34c318c2e5093a 0xac43c1846108ba) (w 0x3356172863299a7 0x335e24e84b70f7e 0xc2c337863f0979 0x335c3d288f10f86))) (q (q (w 0x11941f1846d097e 0x14f407681bf0b1a 0x17e42268c3b0a82 0xac43c18cd30bea) (w 0xcac3d987630652 0x24f2669cb7d0f42 0x17ec09d854101a6 0xc4c43a8ccf04ce)) (q (w 0x11c447880f50f86 0x1e84669832b0652 0x23a43e1493d96fa 0x24f43c1846d098e) (w 0x2df43d0832b0652 0x333e61b879c927b 0x218249ec93d0f49 0x2df43d08cd3184a)))) (q (q (q (w 0x18c422e4c25927a 0x4e450880d31876 0x334c49e82790322 0xc8c12c872a8c63) (w 0x4e416b8179032a 0x1e0c13780ef052a 0x18c649e8cd30c62 0x4041928085199d)) (q (w 0x3094031863100a2 0x24f60738c928c63 0x42c612c07f0279 0x2f7e0858bde9927) (w 0x96c667c2e50635 0x153c0e482ad0602 0x27e2669c32d0652 0x3bc515813b00fe))) (q (q (w 0x1eb43b18cd30f06 0x1e841958329117e 0x18c43db856b16fa 0x4f40c7872a99a7) (w 0x1e7461b806300ea 0x2df43d088bf19a6 0x19ca45fc32b0652 0x17d40bc8cd39132)) (q (w 0x3b42038461026e 0xaba66bc32506fe 0x336e2fe8cd98626 0xd439581811209) (w 0x336c230845d0262 0xe4c1c88cd700b2 0x152c2d9854f0392 0x1eb419482b10f06)))))) (q (q (q (q (q (w 0x6143d24391865a 0xf5c6188905095e 0xe642028cdb08ba 0xaba202c07f00c2) (w 0x17f40bc8cd79132 0x2140768461026e 0x1f0c1c88405064a 0x153c2a581c90b6a)) (q (w 0x24f43db87ad04b6 0x18c419683290ad6 0x22fc5be82b10f06 0x1016180831a8723) (w 0x153c3d681d7055e 0xa0c13381dd03c2 0xc94172863184fe 0x4dc06980e701da))) (q (q (w 0x18c03a872b031e 0xca41c8879d186e 0x22fc1588783065a 0x3d40878c88864b) (w 0x145a192c3250723 0x8d41b248bf8826 0x322633a860896fb 0xc9466dcc390f51)) (q (w 0x337e173878499bb 0x213a670c4b708b9 0x280a671c4b70cee 0x1e0c13782b11536) (w 0xc9c19287a919ba 0x64409c4325865a 0x280c01f87b51537 0x9bc192876301de)))) (q (q (q (w 0xcc01e813a99bb 0x14c02a8be099cb 0x30b6616813c97c3 0xc9c1588cdf0f05) (w 0x339e077893499bf 0x1ecc3b18c390f06 0x26441544c3999be 0x34c07783010f06)) (q (w 0x30dc031813b063a 0x5e419283450f3a 0xc941a2879d185a 0x30b661c87a905da) (w 0x2ca266fc4bf0a25 0x18c46564b298602 0xb9c196832901a6 0x1e7461b82b10f06))) (q (q (w 0xc9461c87a9068a 0x63c0318137185a 0x1e7461b80750e56 0xc9461c87a9068a) (w 0x1cae1a28cda8c63 0x64428984131766 0x1efc62e84b7064a 0xac466e46318c62)) (q (w 0x2ecc31887829767 0x25a4395879c8c63 0x18c43d283250f6e 0x1e0c1588ce6864b) (w 0xe443d98763064a 0xe462b78160864b 0x261a318c7ab0275 0x87c0e1472b8b66))))) (q (q (q (q (w 0xc94591874692d3 0x16cc48e8cd89647 0x24762a7854b0392 0x2e725d9c0830731) (w 0x2e7623e847906f2 0x30b61e88481075d 0x87461bc03f0385 0xe1261cc53f0a7a)) (q (w 0x165420f862b079a 0x6400e871e98bb 0x1a5a656c7570026 0x1dfa66dc44f01d2) (w 0x2fd4101477f8186 0x337618783091222 0x62166c2cd028d 0x1932673c4330872))) (q (q (w 0xa462fc85f50522 0x80a674c30b130d 0x192c3238225058a 0x244406e879499d7) (w 0x2e0a676c8190ef2 0xab25c1c8190026 0x1e8c13f4cef820e 0x2ede2288bb68f47)) (q (w 0x11f2166c2cd02dd 0x16a42a14cf1821e 0x220625a888099e7 0x33d6123840f0ba5) (w 0x1dde3bb825b1569 0x11ea55ac18f0269 0x127446d4cf7821e 0x33ee0c28b7499f3)))) (q (q (q (w 0x118a67ec58f152d 0x12fc2374a25944a 0x74c4f94cff8ce6 0x21f643e846e93e7) (w 0x191a680c0710251 0x17f414b4d03896e 0x26060de89809a0b 0x23aa683c44b1881)) (q (w 0x2c041914d098bf2 0x342e16b864c9603 0x178c191849d0b1a 0x10ac0c68d0d8a06) (w 0x148c0034d0f84be 0x34461e78384800f 0x344e2d984bf0ce1 0x182268ac4bf1399))) (q (q (w 0x131c4e64d17856e 0x131c32b4d198c1e 0x113c5314d1b8c1e 0x34760bd812894c7) (w 0x347e2b0840906f5 0x14f2690c34508c5 0xb5c4524d2387b2 0x349615a8bc8914b)) (q (w 0x2622693c3591299 0xc4c626498981a6 0xb9413e4d29897e 0x12dc63f8a689a57) (w 0x34be200851a9a5b 0x23c2698c4c70d0d 0x23c658d83ed0bce 0x32ca699c18b0645))))))) (q (q (q (q (q (q (w 0x53427f4cb38206 0xc943a34d3582aa 0x14861968520864b 0x3242376c32d0dd9) (w 0xacc532474787ce 0x30b62be8c2c94cb 0x2fa2531c01b14c5 0x18645584be9802a)) (q (w 0x2a0633b8a809563 0x2aea53ec0ef14f9 0x61c62a4abb8afa 0x2da61d88b689923) (w 0x9921fec4cd07f9 0x2d9a131c26303e2 0x19d45584265889e 0x2cae1e38b2a9563))) (q (q (w 0x275a1fec41707f9 0x147c49949d78186 0x1ddc06d8ade9267 0x2d142fa8bc295bf) (w 0x2dca5a2c64b0c9e 0x1b6c19e4b67803a 0x7925b9c6ef067b 0x24225e1c1cd00ca)) (q (w 0xf7c3274d378cee 0x34ee20983889a73 0x11c269ec2b30c11 0xd6469fc44901ee) (w 0xfc29c83509a83 0x27fc02883329a87 0x35162fe813f0272 0x147c6a3c3590a95)))) (q (q (q (w 0x352e2228a869a93 0x2d3a6a6c46d070a 0x18642ff4b4f9002 0x354607b846e9a9f) (w 0x354e08681030e11 0x1c0e363870309a1 0x11c26aac7c31046 0x225c22f4d5786b2)) (q (w 0x356e10381b89ab3 0x2fc60778bf11405 0x18ca6aec1830a05 0x197c2ff4d5f8952) (w 0x358e2c78b329ac3 0x282a6b2c5cd0ce5 0x274a494c58f1252 0x1f4a4e9c5670b0e))) (q (q (w 0x16826b3c42b084e 0x17ac297852b041e 0x34be69785148b43 0x121e241848709f9) (w 0x2aea602c5e71809 0x35a62ee85e10416 0x14b41e785931125 0x2eca6b5c7770a5e)) (q (w 0x132c32b4bb3868e 0x1ba41b14d6d8c2a 0x132c26688928dd3 0x19dc58e4d6f8eee) (w 0x20742d386469ae3 0x35d62fc84629ae7 0x35de28083c709fd 0x279a4aec77712b9))))) (q (q (q (q (w 0x1ddc3d349e78eee 0x24363bb890c8f4f 0x1a124e2c7771389 0x1ddc34446858eee) (w 0x1a563bb86948d13 0x1a42345c7770d15 0x1ddc36446918eee 0xfee3bb83fa8d93)) (q (w 0x1a3a362c7770d89 0x1ddc360468f8eee 0x7be3bb81ee8d83 0x2ada4f7c77713dd) (w 0x1ddc5a94ab78eee 0x224e3bb889296a7 0x1b6215fc777057d 0x1ddc58a46d98eee))) (q (q (w 0x2d063bb8b40962b 0x1e8a603c777180d 0x16fc40747778eee 0x1b3438047a38b76) (w 0x1e2b580069af3 0x153a6bdc6910d91 0xa942b24d7d86ba 0x1f722b2cacf06da)) (q (w 0x15944fa4d7f8362 0x109c39f45658ada 0x1a1434c4d818fae 0x361634886b29b07) (w 0x1c826c3c4250bc1 0x1fcc00e80130032 0x362e34a83ae9b13 0x3636229811508f1)))) (q (q (q (w 0xa021eec3dd1a71 0xf5c1cc4d398362 0xd046298c19005e 0x36462fb86469b1f) (w 0x276a6c9c2b11485 0xdf423e40cf819e 0xfbc2ee49db973a 0x11b26cac5bb0cae)) (q (w 0x1a243514d9786aa 0x7c40fd82f88d47 0x1bfe0f786fe9b33 0x1bba6cdc1b504f9) (w 0x17126cec4c50982 0xac451e4d9f8462 0xc2c3394da181d6 0xd1c07684649b47))) (q (q (w 0x119401783989b4b 0x3c42314da7868e 0x36ae30788429b53 0x1dc6d6c1b103d1) (w 0x16142c586489b5f 0x16142b58c749b63 0x27a42b34c758b12 0x36ce2c4858703ae)) (q (w 0xa542ff80c90da9 0x36d62c4858b1526 0x36de37786e506c5 0x36e609e80c3027d) (w 0x2f3a6ddc9df0715 0x6a44ef4dbd8b6a 0x16242c281e90716 0x31ac2258cc093bf)))))) (q (q (q (q (q (w 0x36fe2cb88929983 0x340e2c585851a05 0xaa26e0c1d9054d 0xab25ffc2a717fe) (w 0x9bc6e04dc38236 0x1a543744dc594ca 0x277e03b89de8dd3 0x191a57bc2d715ed)) (q (w 0x22ca6e3c5850b16 0x30dc29e48b38212 0x16140fb8c378a7e 0xd3c2a14dc98b12) (w 0x39407586d49b97 0x16c02b89229b9b 0x16c4fd4dcf802a 0x111457e827e80b7))) (q (q (w 0x2bf625f88ee93f7 0x31601e80c50661 0x9bc6e8c2b11405 0x9bc1588bf09ba7) (w 0x37562258ce097e3 0x375e25b844b1831 0x1d5a6cdc2e31b35 0x67c4124dd982fa)) (q (w 0x376e2718672833f 0x14b26eecd330ead 0xc6a6efc20d0422 0x131c4bc4de185ce) (w 0x9a4135890c9bc7 0x379e0c583209bcb 0x144c6f4c49d1865 0x37b60d781e89bd7)))) (q (q (q (w 0x37be18080f5055d 0x1e24f8c35913e1 0x156c3ab4d839b06 0x37ce16b89c29be3) (w 0x310a4eec31313b9 0x5f41904c438602 0x370e1808dc29beb 0x7a2681c67b1a05)) (q (w 0x2f6409b4df780ee 0x37d43ab4bd988f6 0x37e648681e29beb 0x37ee25b82f90c99) (w 0xdf26fec3fb0e39 0x6a413e4dff80be 0x380e2dc88929c03 0x1822702c27b0645))) (q (q (w 0x6c45994e07856a 0x379a705c58f1c13 0x183c3164e0d84b6 0x384617289ac9c1f) (w 0x62c40c82b30f26 0x19ec3f981610eae 0x1e4a709c60b0c0a 0x384c41088f71512)) (q (w 0x181433c87f31032 0x372270ac1610eae 0x282a6e4c80111ee 0x183c47b879305ce) (w 0x384c4108e15104a 0xa0a6e4cdc91032 0xd645714e138352 0x385e254862a9c2b))))) (q (q (q (q (w 0x386641985eb1a8d 0x11724cdc4251335 0x7246e14e1b897a 0x14ba70ec9e30cba) (w 0x334a70fc1b30676 0x20840c28b75097e 0x96c2c3858b0cea 0x34aa669c6091032)) (q (w 0x99c3c98d2b8362 0xc841808bff1b8a 0x200412d81fd0316 0x37242b688190ade) (w 0xab46e781d89c43 0xb5c5258301020e 0x6144d2849d0c9a 0x19fc2798e210eae))) (q (q (w 0x1f8c3048cd3104a 0xeec10081fd0b16 0x206427a8585077e 0x1e4a1ddcdc90ada) (w 0xc0418f82e7172a 0x12a427f84bf0ce6 0x162c33a8821030a 0x372412d87750b0e)) (q (w 0xc7e40c83bb0c12 0x244c0e48dc30641 0x20040c580030f26 0x2a4432643bf88ce) (w 0x2002279c4ff093a 0xc7c41285b51c3a 0x20642b7856d101a 0x11e218fc3bb1b92)))) (q (q (q (w 0x12fc084888513f2 0xeec1df8757063e 0x15bc40c825b0eea 0x33ba18fcdc90ada) (w 0xc046f343bb8602 0x162c28084bf0ce6 0x2064212825b0b0e 0xefe18f87d10316)) (q (w 0x1e4c00184251bc5 0x1dc0f485270362 0x2002442c25b0fa2 0x7a40d488851b76) (w 0x161403b83bf104a 0x1f44212825b0b12 0x1f8a1dfc819063e 0x140425f84c71166))) (q (q (w 0x334c41283bf0eae 0x206418f87d1084a 0x164c2c88892863f 0xc7e0c2831e877f) (w 0x221618f8bcb0fe5 0x1e4c19182d716d5 0x7dc5e4882112ae 0x206418f87f304b6)) (q (w 0x1e4c4a288209167 0xc841808dc51792 0x1fcc40c825b03fa 0x37244598569063e) (w 0x2f7436a48b382fa 0x9945f7813f1a8a 0x15b40c8877501de 0x208460b87931b92)))))))) (q (q (q (q (q (q (q (w 0x200445987571792 0x1dd640c831f0fe6 0x96c3ba8dbd1019 0x2f2441088191002) (w 0x2214412831f0fe6 0x292e16b831a8eeb 0x2fac0ec8cd10da9 0x41c5088a470e72)) (q (w 0x1f4440681fd0322 0x37242b4825b0ade 0xc7c3f988b30eae 0x1dd440c8885104a) (w 0xc7e19b8a1483fb 0x180c6d882d71bb9 0x206412d8dc903fa 0x1dd468187f28eeb))) (q (q (w 0xacc4a287928eeb 0x20643ba882104b6 0x1dd63ab817d03fa 0x1dd2442c25b0635) (w 0x150a0fec1fd056a 0xec0e147758352 0x2e56134827c9167 0x247a5eec3010ce5)) (q (w 0x1b7c1364cd18316 0x132c2364cd38d2a 0x1c32677c359088e 0x94c0f4468f8d1e) (w 0x2c2c218470d835a 0x7341b08a589617 0x35161818b469a07 0x10741c583cd0a05)))) (q (q (q (w 0x2c5e58b81229b63 0x11b2005c3030015 0x1932602c3ed180a 0xb5c2c2858b096e) (w 0x96c3f98dd90646 0x37c44104dbb9032 0x36ee40c825b1b76 0x36f64f181db1665)) (q (w 0x277e63a89df0fa1 0x200263ac0710859 0x1d5c2c785d713be 0x1ac34849df9032) (w 0x1a046e34dc38252 0x13d432884ff093a 0x1d5c410817f03fa 0x131c58f87e29b8b))) (q (q (w 0x36ec6e28b1f897e 0x20342ec89de9b8b 0x183c40c89cd0cae 0x37143078e17163e) (w 0xc4c6ed49df9b76 0x1844240862a963f 0x162c0c584f29b8b 0x13ce6dd87570b0a)) (q (w 0x161c2c586830cd9 0x36ec27a89df104a 0x13ce279830103fa 0x13fc280849f1551) (w 0x3dc07c86949b8f 0x13ce2798df49b93 0x20942c3858b17b9 0x379c27984bf13be))))) (q (q (q (q (w 0x18b2279cdbb0eae 0x224a3abc61305be 0x96c27949df894a 0x16f436244f39032) (w 0x127416b864e97bb 0x373e26e88d89b77 0x8244494dd98236 0x161c2c58b1e9bb7)) (q (w 0x185c13482c2963f 0x185e19c83848587 0x24a26eec2510d91 0x1b0435b4de38352) (w 0x18ac1e385dc9be3 0xfbc5d64df58b2a 0xc1418186c8975b 0x324c6e681389c2f))) (q (q (w 0x13cc15883590fa2 0xc0408388369b9b 0x292a70ec4f30562 0xac46d98db504b6) (w 0x299a525c26f09e6 0x724525880d1b9a 0x41c13782b10556 0x210a525c4f30322)) (q (w 0x292a421c5b51402 0x1b52525c8191c3a 0x114c0c889ff00b6 0x1f8c08785ff0556) (w 0xac42c4858b1496 0x37ea2c4c26f09e6 0x1614100858b03ee 0x7de41087f30b12)))) (q (q (q (w 0xeba100c033027d 0xfec32b85bb0946 0xc6c18283031ade 0x1b5630787b30af6) (w 0x195c32c83031add 0x254c36a82510bb2 0x236c1e887b30af6 0x2bea36ac60f0c5a)) (q (w 0x299e18d8a4b8602 0x2bee14181ab0f4d 0x1e4c17386d51031 0x7de3f981f70b12) (w 0x13cc0fb8c590fc5 0x7242a841f78fe6 0x2c7c3f94589855a 0xc820fbc1f7104a))) (q (q (w 0x7dc12d81851c3a 0x1fce3d581348dab 0xc8a36ac6d51031 0x7dc2c284ff1b76) (w 0x277a2c2c1f7030a 0x236c24f82d30b76 0x208430782e71a36 0x1a0466783050b0a)) (q (w 0x13d43d9857b04b6 0x7f40cc86d50f26 0x7f60fb8825098e 0x20622c2c18503ed) (w 0x96448241fd83fa 0x27342f2854c9043 0x32e40fb48258b6a 0x13cc474879304b6)))))) (q (q (q (q (q (w 0x140a0fec81903fa 0x130444949df830a 0x36ce11b85e0963f 0x36d611982370a99) (w 0xeba2c2c5850639 0xf4437685f1090e 0x178c2da85bb0ca6 0x1f442128d8709fa)) (q (w 0x9f406981b111a2 0x13cc3d9857b04fe 0x1a43e8448783ee 0x20040d780070d16) (w 0x724406897303c6 0x9ac15789cd14ce 0x1b1424382670bd2 0x1ecc2bd858707f6))) (q (q (w 0x7f43f184f3021e 0x63439c81790602 0x7dc0cc825b0646 0x1e18286d50f26) (w 0x78c243c2670795 0x1c0cf457b84fa 0x162c12d857b0356 0x1f8c279810f0b0e)) (q (w 0x1b543c9830103fa 0x9f2003c5851032 0x127460f419f83b6 0x7f43f184f31986) (w 0x1c172879303ee 0x7de2098398800f 0x33322bdc18d18a9 0x13cc0fe87e3097e)))) (q (q (q (w 0x6b43644007800e 0x3e409241fd8dd6 0x13c0f344f380ca 0x78a2c2c3630092) (w 0xfbc2f043cb8796 0x61c53c458787f2 0x194e1748e168b17 0xc6a36ac4e31ae1)) (q (w 0x11c2376c321029a 0x1ce66e4869506c2 0x1e4e02b824103b1 0x132c0cc47b382ea) (w 0x12142f847d1875e 0x1f8e1fa8a08890b 0x2d02400c1930a35 0x1674316480d8902))) (q (q (w 0x7a411681ce9033 0x13c0f248d183ca 0x307e306865694cf 0x20c4661c26f19b1) (w 0x36ee309862c9ae3 0x205a6e6c1eb039d 0x356c0f34dfb8bba 0x97c2f14e1d83ca)) (q (w 0x1e2c36a879a9c43 0xb941414e238f32 0x206617588189c4b 0x1f62713c8690fb1) (w 0x76c4f14e298daa 0x38ae03f870483b7 0x36ea716c1b903c5 0x96c5594e2f85ba))))) (q (q (q (q (w 0xd7c0e588929c63 0x2d665ac86c49c67 0x38d618085fb055d 0x22c271bc60d1399) (w 0x158a526c825149a 0x2d541544e3983ae 0x8c5a64b558c1a 0x8c01381e8969b)) (q (w 0x38f6158875c9c77 0x38fe0d582e30505 0x150a32ec5bd0cb9 0x2540304e418b4e) (w 0x1fb436a88089c87 0x95412786c49c8b 0xb8c16c8df884ab 0x2e5616f8b949bf3))) (q (q (w 0x18aa723c6450a85 0x19dc3fa4e498bd2 0x5d420786729c97 0x393e30d8ae89c9b) (w 0x792533c04914cd 0x299c238804b008a 0x394616b840494cf 0x150c4b4c03712d1)) (q (w 0x3956171831a9ca7 0x395e0d281a3054d 0x39661ad8069070d 0x1d3a686c25b1a19) (w 0x173469b4e5b91d2 0x39762d381c29a6f 0x397e0aa814f0639 0x2492101c0070405)))) (q (q (q (w 0x1c3934925800e 0x24d600389348e4f 0x11d2487c007121d 0x1c1854475800e) (w 0x244600389108617 0x2982186c0070619 0x1c52b4a61800e 0x24e6003893894af)) (q (w 0x62009c0070025 0x1c00e4019800e 0x2e960038ba4803b 0x3372244c0070911) (w 0x1c6754cdd800e 0x33a60038ce899d7 0x2d9a673c00719cd 0x1c6d14b67800e))) (q (q (w 0x178c11885c6800f 0x2f43514da38bba 0x3fc3824e61864a 0x399660081e49cc7) (w 0x396e3c58e5b0ff5 0xab2733c0130e45 0xac414a4e69822e 0x1b543af4e6b84de)) (q (w 0x39be00e87049cdb 0x39c621c843315d1 0x4c00e80190e31 0x7400c8e669ce7) (w 0x39d602283889ccf 0xe9e1d183a709a1 0x27c166c2cd02e9 0x12423844d1820a))))))) (q (q (q (q (q (q (w 0x39e62f4827c9cef 0x39be00980191cdd 0x39ee16c82e30d91 0xa5a73ece790c5d) (w 0x5d273fc1a50342 0xc546b24e8199ea 0x3a0e16e831c9acb 0x21d2742c58f0a61)) (q (w 0x27841c54e8781ea 0x174c1dc892293c3 0x39b43ae492399ea 0xc3c184820299eb) (w 0x140403181f69d13 0x13c46c441f78252 0x10dc21e8e6e9d17 0x3a362dc85e09cdf))) (q (q (w 0xa9a747c25f1209 0x30c3914e918bf6 0x3a5601086949d27 0x3a5e08881170e41) (w 0xe1a74cc5bd0cb1 0x3a6e1ad8471008a 0xc6a74ec20f04f9 0x16226cfc6591b3e)) (q (w 0x261418d45898602 0x3a862de85de9d3f 0xe12751c2210405 0x3d466c43c7878e) (w 0x2a6e0838a9a9d4b 0x3a9e08b81110f79 0x1c1268fcd1f0ac5 0x3aa608581011a4a)))) (q (q (q (w 0x294252bc7b914ad 0x10f43d74a51897e 0x13843d74eab886e 0x3abe27487ae9d5b) (w 0x150429f83df0b61 0x191c1ec8c9e9d63 0x16cc2b04eb3903a 0x26147504eb58cb2)) (q (w 0x3ae60be81229d6f 0x177a6dfc5951b7d 0x19ca75dc5e307e2 0x13c47574ebd8ba2) (w 0x3afe1b580189d5f 0x12e625884b91ccd 0x1c2a74fc3051d3d 0x94475040ff81fe))) (q (q (w 0x2a8e55185609d43 0xdfa731c1051cc5 0x3b061ce83a107fe 0xcc25edc33717b5) (w 0x45c3824ec393d2 0x1a3c2cf4ec58222 0x2f960c48be48d1f 0xaba4a4c1871291)) (q (w 0x4041554ec7861e 0x40408586fc9d93 0x3b3618989409d97 0x3b3e1b0835f1b15) (w 0x29e2768c5fb0acd 0x16943d74ed3831a 0x5f40944ed58c9a 0x3b661bd85669daf))))) (q (q (q (q (w 0x3b6e2e68315130d 0xa0a76ec5a71105 0x2c744174025804a 0x256276fc4bf098e) (w 0x97c5234959831a 0x11bc07a8a4c9dc3 0x19b42068aa0949b 0x6243464ee38c32)) (q (w 0x6260c48d008d1b 0x27461a981c913a1 0x23440f486b904a9 0x3b9e12182ac9dcb) (w 0x229614188a50e59 0xe6a774c56f0c09 0x3b741864eeb886a 0x3b7655083151222))) (q (q (w 0x1502776c21d0385 0x217272ec53d1cba 0x3bbe0ba816d09ae 0x3472778c03b038d) (w 0x17944e64d1d80e2 0x4c00c86fc9de7 0xd0c4974ef5803a 0x24be08381368687)) (q (w 0x261a60fcc1f0c95 0x12fc58e4ef78ba6 0x31c62198c709df3 0x2e4058823b04c1) (w 0x3bee74487268477 0x3bf615a81070279 0x29aa77fc6911cf5 0x13c45c14f01856a)))) (q (q (q (w 0x30da781cb1d09d2 0x1e9a782c6470be6 0xf2455d4f07860a 0x3c2e03281269e13) (w 0x281e28a8a07108d 0x281a786c0f70d21 0x26ca25ccbc70972 0x9a44494a078316)) (q (w 0x3c461ec881c9e1f 0xbe277bcee31ded 0x3c4432342c5858a 0x3c4e7848cae9e23) (w 0xdea763c1d31d8d 0x17542b0855f03ae 0x3c5e1c18cae9e2b 0x27ca78cc2511cf5))) (q (q (w 0x172c4774f1b8b9a 0x380e2db8e029e3b 0xc4c0838e8111dd 0x3c7e0d5827c9d03) (w 0x79a6fcc27b1bf1 0x169c3ba4f2180d2 0x3b62791ce890506 0x286050809d048e)) (q (w 0x3682123c0391595 0xc946c14acb84de 0x1a8e19286a29b07 0x24d2374c3290dd1) (w 0xca46db4da19cfe 0x134600a84d09b6f 0xefa6dfc57d1b7d 0xca476743bf8afa)))))) (q (q (q (q (q (w 0x380e2bf8e029d9f 0x2d52050c2410141 0xca471942418bee 0x30161f78c0496ab) (w 0x35aa4aecb4b12b9 0x38ec6fc4d6b964a 0x13461dc84d09bf3 0x2e92719c17d1365)) (q (w 0x313a792c82b0ef2 0x34dc6754f278cf6 0x138c76e4d379542 0x2f1e0c88bc69dbb) (w 0x107c6c5c06f1b15 0x3cae78485e09e53 0x3cb63ec856f1011 0x3cbe30d84b11d65))) (q (q (w 0x3ab2798c5f7055d 0x1fc1cf4ead89ae 0x16ec2da86e89e67 0x3cde10885de9e6b) (w 0x3ca61c28f29070d 0xa4c44189751d45 0xa4e1588a4114c2 0xa4a4bacdfd0b8d)) (q (w 0x18c1cd429384de 0xc5475e4a41824e 0x25dc52b4dfd89e2 0x1dec158826f1596) (w 0x15a42e582a094af 0x41c3f94ea38a46 0x6443f9c2b104de 0x95c12883fa9d7b)))) (q (q (q (w 0x12c426b85149e73 0x32065298c809e77 0xaa264ac4331929 0x51424d45fb8bf6) (w 0x3cf602686a2828b 0x2b1e4888ac70405 0xaba79fc5f30c95 0x23244024f419d12)) (q (w 0x3d1630287971e87 0x1f527a3ca070fa9 0x62c0944f498c0a 0x22960d888a49e97) (w 0x23243a84f4d896e 0x23244044f4f8e8a 0x3d4e13582809ea3 0x379c3488e3f1c2d))) (q (q (w 0x3d5603580651ea6 0x48a7abce170641 0x1a447ab4f5981ee 0x1940358f550356) (w 0x3d560c58f5904b6 0x4a27adc2e31ead 0x1ffc4018f559eaa 0x62c7a888c90f52)) (q (w 0x3d6e78c8f5a9ea3 0x3d427aece170639 0x78a7a8cf430cea 0xc1470b81cf035a) (w 0x1ac34886bd1bce 0x1e0c3c8854700ca 0x4a43cd879504b6 0x1e3433a818b1eb2))))) (q (q (q (q (w 0x3d167a28f510f2e 0x1f4a7a8ca070f95 0x23247a84f5f940e 0x3d864d987d49ea3) (w 0x3d8e4138f270fe9 0x1fec7adc6911eb5 0x3d9646387f10f4a 0x206c3dd8f5b105d)) (q (w 0x1940358f651e4e 0x6c44638f530252 0x201479387ec9eb7 0x3d6e0be8f5a9ecb) (w 0x21bc7b3c6d50fed 0x3d6e7b18f651eb6 0x1fd47b1c67b0c09 0x19ec7a44f65904e))) (q (q (w 0x6c46fb8f498f92 0x37dc3ea4f6984b6 0x3da612d81b11ed2 0x3dae4028f630fd9) (w 0x3dac7b28f5b1ed1 0x1e5c7b1878a9eb7 0x3d427a2cf451eb6 0x1e1a7a8cf430ada)) (q (w 0x1e5c2b68f5b940e 0xf545c14f519ea2 0x3da679d851b1a5e 0x1fd47a6c67b1e99) (w 0x37dc3e44f6b9006 0x3dac7a681b104b6 0xf5479d8b4e9e9b 0x12dc0bc851b1a5e)))) (q (q (q (w 0x1f2c33d80770252 0x3d0c2b68f4d0fda 0xf544234f3b9ea2 0x12dc0bc851b0a2a) (w 0x15b433d87871366 0x3d4479d87970f16 0x11c0e74f3b9e8a 0x1adc4b981e91e87)) (q (w 0xb8c19083050d82 0x96c0d888c705b2 0x1b0435b8f429e8b 0xc8416c82e30466) (w 0x20727a6c25b118e 0x3cec7a74f518c36 0x18fc01d8bfa9e77 0x181429e8e5d0442))) (q (q (w 0x148c7a7c34511d6 0x27444d74f6b8ad2 0x3d524e8c25b129a 0x38447af4f558316) (w 0x3d227b6c18b1ed6 0x15a47b68f6b1c66 0x11343d74f499e76 0x3c6c6138203126e)) (q (w 0x209c7aa882f0c32 0xd14475853d0442 0x206c291856b0686 0x62c7b0877b0f76) (w 0x397401d8bd49ec3 0x148c2b5834511d6 0x3db612d8df69ed7 0x1f527b7c4370a25)))))))))) (q (q (q (q (q (q (w 0x3d843fb8f6b1c66 0x1e527a4cf3b1e92 0x3d8c3c3878b13a2 0x3d243cb85691e9e) (w 0x2b0a4e8cf3b0a46 0x3d8612d8f49884a 0x1d3c3ac8c039806 0x15a47a78f630e96)) (q (w 0x3cec29189d10eb6 0x3cee03e8e4293a3 0x1192772ca671dc9 0xd3c45c8f718076) (w 0x3dd677c882a9ee7 0x12746988f7789fe 0xc8c0f082829ef3 0x20ac263824083c3))) (q (q (w 0x78416b864b0c32 0x4a409180f51ef2 0x2b0458f42418f2a 0x177c69884ff046e) (w 0x10642c685a7093a 0x2224324864b0842 0x1c9c15482050bee 0x38c418082bd01ea)) (q (w 0xc8c16b8de70246 0x213a120c24104b6 0x9023e2c6190f8a 0x62c4e886010572) (w 0xaa442e81708483 0x48c27f80f5097e 0x71c2ab8e5c963f 0x2ba40098b670ce6)))) (q (q (q (w 0x2ac056809b0452 0x17ec15681971236 0x48c07a84f5163e 0x1e6a055c4ff097e) (w 0x2b61808313188a 0x131c05680ab0e4d 0x18fc27f84bb0966 0xae424e86430c6e)) (q (w 0x2ae300812301ea 0x3064391872d0df5 0x26e22fdc58d0b4e 0x17ec32682d704fe) (w 0x17dc2fe827703ae 0x17ee15482ad04ce 0x3bec2fd83130d01 0x22dc12084f50156))) (q (q (w 0x180415c812301ea 0xc044d340ab93a2 0x14022fdc27f0483 0xdc479d472791e2) (w 0xfd4374491b83ae 0x11cc79a887c87eb 0x62c05549a7898e 0x26e670887588157)) (q (w 0x2d9e3a28b1f830a 0x2d9a622c1d30405 0x10fc40040ab8156 0x1fec3ec8741096e) (w 0x4a417281e09003 0xc7478c832083c3 0x96c3ca4b679c2e 0x1ac3488e170642))))) (q (q (q (q (w 0x388c77d82050252 0x22dc0f087910f06 0x189407a80f701f2 0x274430082b90156) (w 0xc1474c41e18246 0x7860be81e09e33 0x22aa79ac8b71df5 0x6c44b982810392)) (q (w 0x3cee04d81749157 0x15ac4754f7989c2 0xd2c2a14f7b8a46 0x3cc22f4f7d8b4a) (w 0x186c22688df1832 0x3e0619b8e9a9eff 0xaa4667c301199d 0x3bec2d3864d0bee))) (q (q (w 0x90418d4efb84b6 0x1d4477d82d704fe 0x1d0c3ac825b1156 0x2ac3a784b70e8a) (w 0x274430082b903c2 0x3c1c67a424181ea 0x96c238831b06b6 0x1d447b5874b0eb2)) (q (w 0x9fc14185ef0362 0x38fc3aa83250c4a 0x7843a280ab0e9e 0x7843a282e50482) (w 0x7862598b5e8157 0xa0a120c919055d 0x37bc18e48ab836e 0x399a48cc17d1d72)))) (q (q (q (w 0x95c70b49d189d2 0xb944c8891896bf 0x17f453f8d9099eb 0x37741904a7f8bee) (w 0x246418082db05d2 0x3ae407a817d055e 0xb6c17486c89233 0xc745af83229b23)) (q (w 0xce420f83d296bf 0x111c24543d38b22 0x3a6477f448b8996 0xa0418b85e904d6) (w 0x138c69b42818506 0x39ea18bc6190cee 0x2d9e5b38b5f03d6 0x185a69bc1171d8d))) (q (q (w 0x11ac26586eb083e 0xc2c13a82ae8c2f 0x37be134827e9bbb 0xc5a73dc1170e3d) (w 0x81c1914317896e 0x3ab274cc2e30506 0x183475a4eff8682 0x17d45124eb58be6)) (q (w 0x3e0e2fe82ae944b 0x7a27c2c1b10f81 0x96c6d64f8784b2 0x6400e832e9f13) (w 0x3e2e1a7834b0782 0xc727c6c0dd0155 0x352c1c34f8f8316 0x1dc03283f49a97)))))) (q (q (q (q (q (w 0xfd6093847310fa 0x2b7c43ec0f91e15 0xc8c37682e91c2e 0x1e0c3c8817d04b6) (w 0x3c2e7c680ab0f2a 0x3e4633d8c5b10fd 0x11c2702ce0503d1 0xf041984a1d943a)) (q (w 0xd1c1a0844f089a 0xe8422f836906e2 0xcca1b4c56d073e 0x113c2b18a290346) (w 0x1194019838f0bf2 0xda62b6836908be 0x2d7c12d82e91ead 0x3d5e18186d8871f))) (q (q (w 0x21fa7c9c44d1f15 0x3e5633b84b71916 0x23ba7cbc237137d 0x3e2a7ccc5cb09e2) (w 0xd4c5104f9b8b96 0x62c12d8e049443 0x16cc4774e0580ee 0x163425f85df1f3b)) (q (w 0xb5c0aa864d09fe 0x2ac30c825b0646 0xc5c3c5817f0f2a 0x3e34785879b0ec2) (w 0x12ec7cc8e669f3f 0x1e6c30c8f9f0966 0x399a7cccf0b1f1a 0xbe27cfc4b30976)))) (q (q (q (w 0x192c6b98fa1858e 0x32b430d844d0936 0x12dc28b843d086e 0xd6c6a5846c9ae7) (w 0x1bbc34a89ef008a 0x135c65683c3075e 0x1d5419284bf09c2 0xe401980b09a97)) (q (w 0x3bec0888e7a8073 0x118c01c83510572 0x1d0c3a285f50c72 0xec43ac8381096e) (w 0xe604d874f086e 0x51c2c682c70c99 0x3de40b985df0222 0x96c18d83010caa))) (q (q (w 0x5341dc809b0072 0x5242458d4b1ae6 0xff407080d9029e 0x1d7c25b87590e8a) (w 0x60439280ab01a6 0xe67cc874f02f2 0x352e656844d14d1 0xefe32a83bf0bbd)) (q (w 0x35ce18283030632 0x95c12882c30d91 0xb0e0a4814d0dda 0x9b413e85ef1d35) (w 0x385c6b985df041e 0x1b6c16183190caa 0xebc37586ef0d2a 0xc9401c8d4b0786))))) (q (q (q (w 0x524245814d0eaa 0xff407080d9029e 0x34c3af87590e8a 0xe67cc874f0156) (w 0x27bc13e81ab0d89 0xc147bc80f51092 0xc9412d831b0602 0x352c3ac875f0eaa)) (q (w 0x17bc6cd826c9a97 0xd6c022846d070e 0xb0c70b86db13de 0xebc37586ef0d2a) (w 0xe40cc8d4b0786 0x1d5419281810e4a 0x524245814d02f2 0xff407080d9029e))) (w 0x1d7c3a787590e8a 0x26e405580d31f32 0x1ccf990e8a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(3,9408965508355497230498),(5,8523726907),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(18,270245116042616837),(22,62871669684270893737582734),(26,66800826099900788803485832),(28,5152358511949326712702265681698889),(45,828754151395762311),(80,8523413693230765957263),(85,9335092931777203462164),(86,105015441080352),(87,6493974569610130817159),(98,7342691439533838475398),(103,14161494171),(113,5598172847292305910697705135505412),(127,689133765109252208),(140,122060220784775),(162,9224371956933029675195),(172,69827377455136),(173,69825498636355),(174,9187550532977523703905),(176,16712007833),(196,53327991832593),(204,8523595835),(205,56631627014151),(206,1787960941393371154),(207,270245118056210471),(220,10773348927599370608644),(225,98967590576260),(226,125355869642884),(227,125356406513796),(231,1324114368627269638),(236,126455515504774),(237,495452590637981733),(240,1139547059999326328),(247,1806001728584532012),(251,497711744852354372390789259284),(254,2150185509078721687468452836917285),(256,7268845915344198598789),(257,102266259734690),(284,68009752131199995640807559),(285,7674620241769743351944),(286,1148536116574019782),(288,801732003203874848),(291,13221855373),(298,1783487581959700529),(305,1450128),(306,125357748822163),(310,1459221259950268420),(320,21103786607833989681147122324424671236),(328,626468994951359375908892221589),(329,77380661434349921250853017),(336,9408961004756541432034),(351,32038858743756181790359570),(354,105016045502636),(357,14430011540),(358,8191336241416805433486),(360,124258908332187),(361,563017031214342189),(381,16912982196),(383,140754200363189),(389,140200551743650),(390,9445881505701738938530),(395,1148557008704381090),(399,9932873797),(402,548888),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1787970838340345860),(415,12027664488512367419431),(417,9335097462319832735945),(424,1026932878649892996),(427,508963389319012425),(433,12027736546106405347334),(434,13503584177088541343790),(436,9187519001181518635156),(442,999917328668999815),(445,963883583378350214),(446,1035941177416278150),(447,1035945575865442438),(455,1819524076030214176),(456,136904567234713),(467,1576329145255452749),(471,15053020595190753755202),(473,923326993851793540),(475,932334193106534532),(477,101166211080255),(478,986377388634980484),(479,172882219790035807156090932597836961153070),(480,119860593524899),(483,418877101442646084),(485,855781795801989156),(489,4169419074803425943564),(490,140754468610253),(494,1153060606586691772),(506,2576118587844742999958924849987588),(507,38387453479846891496267846),(509,1842030525603495980),(510,572019280922140745),(514,12818284592),(570,9334881263145949913236),(578,441403896880578610),(579,104463671386151),(580,65894390187793823386845316),(581,572007736318550042),(586,628941247698974383220416757902),(587,14698111124),(604,77380587521257993372172340),(612,119688342092277903713206338),(616,999912927468396679),(633,47830433693703),(637,62129319985199),(656,222108194734179),(658,15436906723),(685,8389001241),(686,16040648871),(690,1121527164602867913),(701,6510067729),(706,12027736546106405347376),(707,62128782958640),(708,6789077419549272883263),(709,62126567923729),(717,563005485335814217),(719,13429734148748914294828),(720,110016824881920224040419396),(721,13429788191944442740780),(726,138554371768524),(727,130307430383788),(728,138554371571884),(737,13503584177088541540430),(738,13503521126143398363182),(739,13503584176538181550126),(740,1143998428126150782),(745,131407076245678),(746,139654017433774),(765,6789077393707863810068),(779,551278538198528155379998689000309373026327),(785,1144052860663316666),(792,68915560935102387431063700),(798,16846266557),(809,1819524075560099901),(814,572019281391763503),(816,1157563659545428159),(821,9445881521098660233422),(834,1751936540138848260),(835,53332622934041),(836,1769950938648330244),(837,1787965337157812228),(838,53327991848977),(839,277331515939669825596911108140),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,7748447747163028619411),(845,3350793),(846,3350797),(847,3350805),(848,120960709066900),(849,108099036648620036),(850,2271899778577775274351287710793772),(851,1143998427991883828),(852,3350807),(853,15053047628335000698926),(854,3350811),(856,3252517),(858,3350821),(860,3252519),(861,55528558632965),(863,14765670469),(864,1769972931565568044),(865,14352044320389790793794),(866,1783483730447679532),(867,14499618272979467206722),(868,1819512527466643500),(869,14765711508),(870,14794766178158820032578),(874,17114833121),(876,222108462825521),(877,3252549),(878,3318085),(880,3187015),(882,3252551),(883,3318087),(884,30830486416546749686530052),(885,14942340130748496445506),(886,4161142805),(887,14610298737421724516418),(888,3187055),(889,981902380337037398),(890,3318097),(893,1026900988382969956),(894,900800198816596040),(895,4649056922773817245740),(897,311992929976338370547801489474),(898,1134987379439861884),(900,1143994578694602878),(901,80273342496880),(902,6778363912),(905,963850593599782998),(908,1035908187637710950),(911,684627416702812184),(912,1008886589873487968),(913,810728206269186100),(915,4685909895568966672416),(917,1153061709319487599),(918,59380406329364),(924,1012666085185398941849200246788),(931,16913375373),(932,1031448572636463213),(939,68726724976693),(946,8449491581455825870908),(950,68725651120160),(954,1062975421309026341),(955,2150098844208105591415719610859524),(959,999887088206897294),(962,55529901097013),(969,15436406927),(975,9335065921724982919302),(977,126452360929359),(979,262463237818372264577114210310),(981,8412544059460740612233),(983,1117012568181407864),(985,8486502177488483123350),(986,887298197302730884),(988,1116976830361927800),(990,1116972980930379896),(992,486444289120182308),(994,1153061709319733421),(1000,1010197459362744668474042761275),(1009,572025878461669447),(1017,1026920231581458580),(1024,77380624540805693033742352),(1030,17614198003342906389431285462293594116),(1036,68727664844845),(1038,9445872513899271258316),(1040,3557031953),(1042,572019281996005414),(1049,463922444504809545),(1050,463924093772251215),(1051,104465954152598),(1052,69827377741886),(1053,463922444504735766),(1054,563003286044123168),(1055,563017031214735452),(1056,1071984270166614182),(1057,572019281995808830),(1058,1153061708313116883),(1059,1013432525396541492),(1060,51682885394454),(1061,16846127252),(1062,1153060608667254932),(1063,1153061709319864540),(1064,122060220809369),(1065,136901815607429),(1066,1013428127551529110),(1067,115462211281029),(1068,32988906012697),(1069,5570469913),(1070,14631198875),(1071,71334740735372763992096820),(1072,1013411081497002120),(1073,60480052568134),(1074,120960373399705),(1075,12950091770787864870978),(1076,1148557008301686972),(1077,1013394038865428616),(1078,9408979012007419617453),(1079,140204713124072),(1080,17114521750),(1081,810730404755193908),(1082,140200082030742),(1083,8596867351469420511256),(1084,1040449725517078678),(1085,123709488251033),(1086,47830903496711),(1087,1153060608130424980),(1088,123709152665801),(1089,1153061709319864508),(1090,7583809596),(1091,120960038019220),(1092,626473224678613065226743316512),(1093,96113661366432238636785710),(1094,140202162569366),(1095,905331839077220404),(1096,84122639663156),(1097,262470492037476332793191841836),(1098,103366442524819),(1099,896315842521899142),(1100,12818186272),(1101,17114521753),(1102,118211594494087),(1103,572010484829126688),(1104,8117450201325408387220),(1105,1148557009912398008),(1106,9445872497398072647700),(1107,69825498669118),(1108,116010826121366),(1109,454896551270187013),(1110,140204712927420),(1111,1153061707440586905),(1112,572019281996005438),(1113,98967590576277),(1114,84122774044758),(1115,12349366422),(1116,1044961022799282309),(1117,3557179412),(1118,4026794001),(1119,9445746397716004733009),(1120,68727664771125),(1121,68727664812085),(1122,563012082607030332),(1123,55529364168724),(1124,6778429460),(1125,13540387581146570522690),(1126,140203706269883),(1127,40134322102294),(1128,1324114367955927046),(1129,7583809568),(1130,10805018672),(1131,125908175454341),(1132,14899929238),(1133,69827377725500),(1134,136901613223960),(1135,16779067539),(1136,2271904730338006202848682145497134),(1137,9482765988852080984242),(1138,11073355814),(1139,55529364168754),(1140,17114243225),(1141,1044961022799585444),(1142,108307264643142),(1143,140204511707358),(1144,4685909891720273322016),(1145,14094467165),(1146,68723033915428),(1147,16712007861),(1148,68725651243059),(1149,8154348193072454975652),(1150,508960090515644448),(1151,4685981954812271992864),(1152,572019281593294921),(1153,8389001248),(1154,3557163040),(1155,53332622778385),(1156,1153061709319880926),(1157,136904768397465),(1158,262474420603587145679784525828),(1159,9298203974172413624516),(1160,1139514621721690274),(1161,55528894365734),(1162,130299711848496),(1163,115461875466333),(1164,122108075569627454909915156),(1165,1040442024908693639),(1166,77077212210567736413929542),(1167,68725986951200),(1168,68727664902197),(1169,591804860204249767501827850386),(1170,9298203974172413624453),(1171,563012082606932016),(1172,563012082606768164),(1173,101167217803412),(1174,7584186448),(1175,87971199090824),(1176,828761849185075261),(1177,56631627382837),(1178,828761848111349908),(1179,137454121795771),(1180,9408668237791386419350),(1181,1139534965237235890),(1182,125907571515539),(1183,508960090381426720),(1184,136901949800601),(1185,1148555905367113890),(1186,68723033899040),(1187,7583612936),(1188,62126433706001),(1189,508960089106333704),(1190,508960089106333721),(1191,43985364631577),(1192,896278454763855897),(1193,68727664943149),(1194,29139205824520),(1195,68727060471840),(1196,62128917299217),(1197,40136872591385),(1198,38387896282777701094899756),(1199,83015275585556),(1200,103366442524836),(1201,136901345706132),(1202,436899746289025041),(1203,9298019301845659697300),(1204,12080947341),(1205,563009333827764284),(1206,9482747975546707083364),(1207,1157565308677881968),(1208,1157562001888608368),(1209,62129185398822),(1210,311994441502579288907440308268),(1211,828761849185280148),(1212,53332622835737),(1213,900799097895395409),(1214,136901815607460),(1215,136901949825174),(1216,9335097462319832539309),(1217,69825297104947),(1218,69827176046639),(1219,1153061709319880894),(1220,14764515349),(1221,130304812990644),(1222,328780366661976069),(1223,563000534983155732),(1224,98410317651988),(1225,1013430876867526816),(1226,68723033915417),(1227,563000534983155737),(1228,68725986730009),(1229,4685981954812607651913),(1230,900781500272943126),(1231,121502545084448),(1232,29139205824534),(1233,69827377766453),(1234,572010485164728352),(1235,2576145823432301823178280070594564),(1236,53331213328409),(1237,125908846542981),(1238,7583793184),(1239,40135395950617),(1240,40135731445785),(1241,40134322102292),(1242,6641264766281727770656),(1243,8389492828),(1245,8302025743298712887456),(1246,67623992074260),(1247,130299712094256),(1248,8560226109437798293637),(1249,4026925081),(1250,2048766033420227578026672261546020),(1251,8486403092793753395252),(1252,60480052420678),(1253,495452589698629654),(1254,572024230469492830),(1255,68009493737153780857798792),(1256,9408843893572164288564),(1257,631419243840446821342454792354),(1258,1013428127752904902),(1259,118210788761747),(1260,14430027926),(1261,549710364806472495737670254724),(1262,140754603163873),(1263,6510313552),(1264,54406975053898435843751944),(1265,60480052568102),(1266,136904567234744),(1267,314470321470415540720478142508),(1268,109413756452999),(1269,74960337620640570996211832),(1270,139654017376430),(1271,119989355976491107170304004),(1272,463922444504735782),(1273,1071984270167023791),(1274,136904701452472),(1275,8486470663287348805785),(1276,8486452634593711538310),(1277,990837551781027890),(1278,572019281996062758),(1279,6789217068524942598277),(1280,67627347927110),(1281,828761849185206425),(1282,9445746396615486808224),(1283,53331213099028),(1284,69827377872990),(1285,563017031214735420),(1286,70428452356703584194543766),(1287,101167015452695),(1288,828750302635278469),(1289,115458654150789),(1290,13154549853),(1291,136904701681848),(1292,846777897163571353),(1293,62127306473489),(1294,70126220951315327035785238),(1295,1040435979876712623),(1296,116011832107030),(1297,1153060608667295932),(1298,9261256398290855673892),(1299,846777897163235461),(1300,1044962122310688903),(1301,115461875736729),(1302,572025879736934494),(1303,1022418282630906004),(1304,118210654806169),(1305,69827377856604),(1306,43985364615185),(1307,1040432680938946695),(1308,495452589698654246),(1309,138551150108844),(1310,8449437547608159715461),(1311,131403989008559),(1312,574467049787519346382024679446),(1313,101167217893526),(1314,572019281995890736),(1315,4685981958109867147281),(1316,1148541614467727510),(1317,801723201272283144),(1318,55615273684231053313237074),(1319,572019282331623472),(1320,1148555356684542047),(1321,1179697),(1322,77681785940469776760602760),(1323,77078171616917000564146296),(1324,56631627399206),(1325,463926292795432998),(1326,1139540462862303355),(1327,11879694501),(1328,77380661434328480975593634),(1329,110513268105363),(1330,136901949825159),(1331,47834259030023),(1332,139103322128532),(1333,101165808427156),(1334,77380587633865579531305157),(1335,69827377872958),(1336,138553900974141),(1337,138551887462461),(1338,1035926878865449012),(1339,15302172813),(1340,62126567981073),(1341,70125113858433385780805764),(1342,8117382633035467374724),(1343,1153060608130384051),(1344,1148557008503054546),(1345,810732055700734004),(1346,62124823093265),(1347,120960373129285),(1348,563012082338275353),(1349,563012082606768181),(1350,9261305965378909757502),(1351,508960090381426713),(1352,12683968544),(1353,846777897163571333),(1354,68725651243067),(1355,563009333827960868),(1356,508960089106317320),(1357,123707407409300),(1358,130307430383781),(1359,62128917020697),(1360,1153061709319749822),(1361,70126220951315328780828720),(1362,77380587534779238151815349),(1363,7674638256168252833801),(1364,123314603042287727034376258),(1365,508967237811044429),(1366,138003139313814),(1367,17593863831557),(1368,1148557009912176828),(1369,7584178224),(1370,6789090952341408063624),(1371,3173137230899041058820),(1372,43985364615193),(1373,307042076661112988414421516332),(1374,69825498669088),(1375,7674777890300112208007),(1376,9445872501801958228035),(1377,131399223476272),(1378,9194307620),(1379,77380587498728999716487330),(1380,7674777876553801015436),(1381,125906229338245),(1382,9297974246605583335548),(1383,127008023060630),(1384,139102315454665),(1385,1026932878649893029),(1386,9261233914380867854398),(1387,14899929298),(1388,2089175),(1389,122602056712224),(1390,120960373399685),(1391,1823994134646661126),(1392,572019281996038214),(1393,572019281996062790),(1394,4169419068205819101192),(1395,8389361723),(1396,1144034165945630846),(1397,14429438064),(1398,81915763957768),(1399,572019282331623504),(1400,563012082607079492),(1401,138553766846531),(1402,16912310332),(1403,851250156950921317),(1404,103366241058964),(1405,32038969460250520578064390),(1406,140204511707231),(1407,8389484636),(1408,4169455106350230503456),(1409,307042983687519092713074475052),(1410,109406776270856),(1411,307042983687519092713074475057),(1412,59380406067205),(1413,2271892347914856037619194541916176),(1414,2271892346101135253292025345753104),(1415,33853243727977340482420752),(1416,127008492937417),(1417,1153060609606778989),(1418,2804229396311583113222),(1419,999917316923924500),(1420,9408965499558397796542),(1421,572024229395554336),(1422,140754603188446),(1423,83569393704984),(1424,11073355784),(1425,598083),(1426,7181475876),(1427,846776245680472072),(1428,1040429380524892223),(1429,68726255394893),(1430,103366240927781),(1431,56631425687559),(1432,463926291117498400),(1433,59380540940324),(1434,463924644064911433),(1435,463924644199129120),(1436,1459210814321369092),(1437,59380540940356),(1438,980480551227314684194674253890),(1439,55531578957860),(1440,2150158270771006118223683948429316),(1441,118210252128422),(1442,77380587539282837779161236),(1443,4161232928),(1444,108312969494662),(1445,8523702366),(1446,2550308869),(1447,1026940575633997924),(1448,846776238969364488),(1449,2576128491365168170659189658861612),(1450,2150190460839210870385627984396327),(1451,118210788319255),(1452,32040297616812779986280454),(1453,16846127300),(1454,56631627382820),(1455,14905541230839514759200),(1456,563017029805285453),(1457,76776087835070967634657461),(1458,1026936177184374916),(1459,14905541230839514701856),(1460,138553499295951),(1461,1121521664158769324),(1462,59380406452269),(1463,121502545199136),(1464,121504558719084),(1465,262470492037476336092465086468),(1466,68725987065888),(1467,1148557009912430780),(1468,122408425186410819356295234),(1469,436900846203641888),(1470,13503584177088541343783),(1471,136901345706117),(1472,90717292797969),(1473,119860593524848),(1474,8389115936),(1475,118210990350469),(1476,68726725247067),(1477,68722698330144),(1478,118211594543302),(1479,118211594543305),(1480,1044949476249747589),(1481,115461875736723),(1482,68723436593188),(1483,131407076245695),(1484,1144052860663341242),(1485,572019282331623525),(1486,8523395679379461947524),(1487,9371914346387263750270),(1488,52292129844532700460974216),(1489,68727060865104),(1490,9408979025202096021666),(1491,127005942497455),(1492,1144052860529148088),(1493,1067478469435760772),(1494,52232104517700),(1495,56631426162767),(1496,7248584771),(1497,936859236700397701),(1498,9150566960191495512184),(1499,140202431144134),(1500,68725651431484),(1501,1076486768202145926),(1502,1076488417469587590),(1503,110514140446885),(1504,68725987065881),(1505,56627264954375),(1506,515044718053547161498277707908),(1507,1153045213558153369),(1508,139104932864184),(1509,140204444491960),(1510,1035950524204638342),(1511,563012083211083824),(1512,1157548812446998676),(1513,122601385640006),(1514,139103322013844),(1515,6789217058628868055173),(1516,4665486586532983400160371099746452),(1517,1044961018638082117),(1518,119688342123810798424244268),(1519,828760198239912071),(1520,968375085223190663),(1521,63778253305456582278062212),(1522,508960090381033489),(1523,8486470663288422318214),(1524,1035946125218201747),(1525,101165338599559),(1526,128106326491301),(1527,828750302635262087),(1528,125356473524356),(1529,8412544059460740612228),(1530,9335178527112722612397),(1531,572025879736918108),(1532,1121526065091354820),(1533,990902430484177044),(1534,1121523316177813639),(1535,1035932380249342126),(1536,104465953898535),(1537,9187519006122944766025),(1538,572019280922157135),(1539,17614177713508382658974751463701684228),(1540,563012082741321796),(1541,463918595744276488),(1542,14765711556),(1543,125908847050953),(1544,14430027911),(1545,101167016239143),(1546,1126026915805282482),(1547,68727060865077),(1548,14765670533),(1549,53332488618009),(1550,53329870921750),(1551,77380587498732844852559966),(1552,1013431976714698897),(1553,69827377520690),(1554,7416419867933875028103),(1555,9408884439714182586569),(1556,1013431976714305617),(1557,5839020054),(1558,15053034108739421585474),(1559,9445881514501254799550),(1560,119860593524803),(1561,8523849820),(1562,8191295734861366821014),(1563,8707908163813707776172),(1564,8707908163813707849908),(1565,8560320690527531335812),(1566,8449514099453962723388),(1567,9408879933364501004454),(1568,125908175888532),(1569,1153061708313141311),(1570,1040433780048060578),(1571,118211594543254),(1572,905307647808536721),(1573,9187325324955051303060),(1574,1148557009912316094),(1575,140754200355017),(1576,123153825849411),(1577,14094540948),(1578,4161011729),(1579,131398552535110),(1580,15101255833),(1581,140754200355045),(1582,4612235519709502054470),(1583,123708817047700),(1584,140204444549345),(1585,1153061707440586897),(1586,14899929286),(1587,122060220809351),(1588,130307430326444),(1589,14899929223),(1590,6308945987),(1591,1153045214429700177),(1592,1153045214430617801),(1593,77380587629359780612243604),(1594,831924723608170158330560585737),(1595,81917643235378),(1596,77682818845547915690320020),(1597,9482765972356923302041),(1598,139102650998985),(1599,1153060607593439420),(1600,9664184337),(1601,8560329692229227577479),(1602,138003609215111),(1603,8389115929),(1604,140204713124024),(1605,125908846977172),(1606,1031445274437263513),(1607,4026925073),(1608,4160954385),(1609,905324690909896839),(1610,1013430876330598560),(1611,9408852908469007302810),(1612,1153061706366836926),(1613,1153060608667254995),(1614,68723637878816),(1615,1153045214430625945),(1616,1153045213625295008),(1617,8389533728),(1618,69826572509251),(1619,62129789542417),(1620,138554371571901),(1621,122060489285767),(1622,981897982155882520),(1623,7584202832),(1624,999887088542466111),(1625,1040449724912705683),(1626,13422321689),(1627,1044961021591625926),(1628,6509994032),(1629,6510067772),(1630,64987400661665223802036359),(1631,7416311777694326096007),(1632,1035949974515990728),(1633,140199880605846),(1634,125908847091913),(1635,97867676172351),(1636,122060489285782),(1637,828746454143139973),(1638,14899929241),(1639,12818227248),(1640,68725986951193),(1641,30225949706249592599789572),(1642,68726725247029),(1643,801732003203776544),(1644,140199679279254),(1645,99516138307731),(1646,76473782494107423842148514),(1647,1013430876397371487),(1648,139103322128580),(1649,140204713017569),(1650,887310291930628229),(1651,1013429776953188487),(1652,9445881522748464136354),(1653,77380587633858430155210914),(1654,9334903777291634155541),(1655,572013783632502857),(1656,122060220711065),(1657,8449626711987856973988),(1658,91263022080020),(1659,118211594469529),(1660,121504558719036),(1661,8389402718),(1662,563012082607030308),(1663,77078245444430635421286422),(1664,17593863929873),(1665,56631627538439),(1666,950360688592978068),(1667,125908511432852),(1668,1044961021792952484),(1669,1139548160517701693),(1670,9335178463332792926240),(1671,1139548152262303761),(1672,490936345016475718),(1673,1153061705090981983),(1674,1004372544080191591),(1675,140754199945369),(1676,4686036006804967399511),(1677,572025879535558743),(1678,1677885457),(1679,70126220951341722898841734),(1680,1031445275041407124),(1681,8560320698774741164228),(1682,139104932864153),(1683,4169428084752130842649),(1684,140204713123935),(1685,6778429490),(1686,1153060607928795284),(1687,1153045214430617760),(1688,572010485164728345),(1689,53330340872217),(1690,53332622680085),(1691,127005539819655),(1692,55528894382100),(1693,114903864623112),(1694,17181909173),(1695,47833453633555),(1696,463918595274121235),(1697,1049450876786745509),(1698,8523309088),(1699,495452590436966473),(1700,495452590638293065),(1702,66496380738436621734060102),(1703,1148557008368713906),(1704,423386199231766547),(1705,9371914347487110922366),(1706,76771438557433324471173196),(1707,463918595878494230),(1708,8117513257767505510534),(1709,10773348927599706152964),(1710,53332488618001),(1711,68726725287996),(1712,9482775003198496850098),(1713,563012082741321764),(1714,1148555359436914863),(1715,109957673000977),(1716,2515298598550835422096582739853378),(1717,2292162378722577750530310229311524),(1718,69826371084375),(1719,2576128491667288936085707345477676),(1720,9297974255951700541564),(1721,2576145824641522871793671438065697),(1722,124809335308436),(1723,53332622811168),(1724,12876304794493026664514),(1725,262463237744553761983627837444),(1726,463924642588180487),(1727,1026938368556441637),(1728,9298059812248247607377),(1729,21761550277852453192908804),(1730,1319590975911280644),(1731,508967237542551600),(1732,1008926177124515936),(1733,2150158270771006149771421127090182),(1734,14899929235),(1735,945868635180155013),(1736,222108462850094),(1737,99517547618454),(1738,572024230469533775),(1739,423386199232208969),(1740,12685050031),(1742,119687567288493311217205314),(1743,906210496653181138926179958844),(1744,101167217688724),(1745,110621361583211282659147854),(1746,120959769190533),(1747,990906280721301637),(1748,990907379897245829),(1749,572025879736934462),(1750,55528894365704),(1751,454903698095996953),(1752,436891499951816712),(1753,508950742586228783),(1754,56631426015279),(1755,262474119257666047147497807878),(1756,828750302635253896),(1757,68726724984891),(1758,495455339551694897),(1759,309519165997544756919495245870),(1760,8486358059002610696326),(1761,122406174350327866913341446),(1762,68726725271643),(1763,1010196855158174857030877593632),(1764,15089828501747556081668),(1765,1062975421308764293),(1766,1324114368560160774),(1767,15101255830),(1768,99517749035161),(1769,12148048025),(1770,139103322169540),(1771,139103322169477),(1772,1843415),(1773,2150158270771006118243477641109550),(1774,9408681745291330994326),(1775,55531914371117),(1776,68723637919792),(1777,743162665576996924),(1778,262474420603564631530274086916),(1779,53330475089945),(1780,14832099453),(1781,8302034746646522224765),(1782,29140279427077),(1783,32989308690452),(1784,1328620168083259436),(1785,12683968537),(1786,563017031214809165),(1787,40135395934233),(1788,262474420603600661427072966674),(1789,60480388161616),(1790,140204511453359),(1791,1035941177416278183),(1792,90713736257586),(1793,279808000370424893023302664236),(1794,4169401049957944991765),(1795,17181909145),(1796,59380540940341),(1797,563012082741321781),(1798,62128917037081),(1799,69827377856572),(1800,7583735840),(1801,90713736257556),(1802,4685981958111746515017),(1803,1819524075560099884),(1804,495452590168531017),(1805,9298167939327006965956),(1806,10773348927598967717892),(1807,55531914469381),(1808,62129655382033),(1809,810717210481524788),(1810,3557064724),(1811,76472860116360346400178248),(1812,1139534414205665352),(1813,76169742915970285777748092),(1814,88255274414896243519307780),(1815,8389492795),(1816,925803),(1817,4899151892),(1818,124805711052863),(1819,1130473333042503774),(1820,1044962122311188615),(1821,3221397509),(1822,1135008823070654488),(1823,3557138452),(1824,9335083949869669654692),(1825,7305658333200229924999),(1826,1139536058506838112),(1827,76473007717346079250292900),(1828,68726725247027),(1829,1157565308946219104),(1830,77078245372382394145046678),(1831,9372085538152712339582),(1832,12819341360),(1833,8707894651363544957069),(1834,34088417624109),(1835,12752191651),(1836,47833655312391),(1837,1008875592206417944),(1838,76473118411324069168709764),(1839,6241632277),(1840,108099036849946628),(1841,1134991228871409788),(1842,855785094336774152),(1843,981897982156111924),(1844,104465954029703),(1845,103366240968852),(1846,1139534410984439832),(1847,9298172442926566744188),(1848,9371959419221405409406),(1849,1035947774888738918),(1850,360328107061862407),(1851,391858249034440711),(1852,67623992074276),(1854,563000534983155748),(1855,101167217795220),(1856,9408965503957450621081),(1857,68723637968928),(1858,563012082606833700),(1859,140200082030615),(1860,12819202210),(1861,9408848406518580215904),(1862,508963388110798895),(1863,62125964001297),(1864,124807321944230),(1865,6641507992001781465140),(1866,1842045369547112454),(1867,123155436830816),(1868,29140078297108),(1870,490925348289396781),(1871,69827176136751),(1872,69826572550191),(1873,1148554809681158351),(1874,140199679279127),(1875,136349576364152),(1876,9187491942746289111164),(1877,9150598490336890331256),(1878,1117016417612955768),(1879,1148554259388268664),(1880,9298203974172413362340),(1881,77380587633862830483800217),(1882,9261310487120478986302),(1883,572024230469533743),(1884,1677901844),(1885,62129655373872),(1886,1026944422246555796),(1887,981896882443313287),(1888,70126184003803232857030790),(1889,7342632901535245418628),(1890,138548599619708),(1891,127005539819670),(1892,828760199112368275),(1893,900804048248143944),(1894,140204444106905),(1895,262474421489161483201370275844),(1896,1071983718196207782),(1897,62128917037073),(1898,5132068674705365723200650558799992),(1899,1677885448),(1900,589329282504815960586917822598),(1901,1153061709319823535),(1902,77380661434350473959612578),(1903,77380587624796249010200663),(1904,572019281995833361),(1905,1153061709319626942),(1906,279806489176243379088530898952),(1907,1076464776895651990),(1908,140754200338633),(1909,70125335395027397794472072),(1910,103915929772164),(1911,8301890615515527954574),(1912,125356406513813),(1913,572019281996046430),(1914,981897982156275784),(1915,9445881522747927412910),(1916,140754603188319),(1918,136899936329864),(1919,9150598493085132955768),(1920,136899936329876),(1921,1153061709319602288),(1922,633901773380113489856956891308),(1923,2576128482901691228099365967134726),(1924,307042076661112990063823175724),(1925,76473081297118853446950937),(1926,122406949266701350246334468),(1927,2150158270771006118239079124811820),(1928,9445872513899271258321),(1929,2515298598551167508531403343544364),(1930,628943666177924521372056879278),(1931,508967235931922441),(1932,69827176570927),(1933,1148545463832322223),(1934,1148555359436914895),(1935,32988906012717),(1936,40135395950599),(1937,5132016674573406113604594185969684),(1938,9335174022960721674352),(1939,1139547610426384585),(1940,18777495598732707600222072009180463110),(1941,20605326119331164229889256190315462700),(1942,9372067513853228646472),(1943,9445872501804442017945),(1944,138001461330070),(1945,8560226109437932413063),(1946,127005942448278),(1947,508967235126427693),(1948,1842034377115516977),(1949,8191286718314249896081),(1950,319768769226489860),(1951,1153060608063275196),(1952,801735302813335702),(1953,1324114368627269641),(1954,314470926044059869415873970196),(1955,9150485846462619131924),(1956,1076422439858675760),(1957,53327991832584),(1958,2292174759332302139712474169114633),(1959,76473745614135025456455860),(1960,9445872501804106473676),(1961,29139474219027),(1962,2576145826152753919770855920050196),(1963,1819524075560099889),(1964,391830761445163027),(1965,7379508330746551148564),(1966,14905541226988136923168),(1967,900781504635019284),(1968,131399223615561),(1969,139104932921569),(1970,1139538257127538784),(1971,1148557009844371552),(1972,9445872500154838548592),(1973,9335092958720138223796),(1974,62127306211353),(1975,8302034753246746378385),(1976,120959433744517),(1977,1044961022799741061),(1978,1153060601284395103),(1979,77380587075352696424464416),(1980,8301967182756507205777),(1981,127008962584740),(1982,1139536614974398628),(1983,9335070435773796221080),(1984,887256960851320839),(1985,116011228774550),(1986,59380406386741),(1987,2416058376),(1988,62129185398792),(1989,125908712800453),(1990,76473081297118850762317849),(1991,53330475188249),(1992,1139547610426384532),(1993,125908243038405),(1994,1148557008301531284),(1995,1067415238322028591),(1996,9335092931777203462169),(1997,9408915964911775596741),(1998,140204511576175),(1999,1139532215585505332),(2000,103915929829531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x526265844708dd 0x5e40c98e8f0e49 0x11341a08019192a 0x1d2c3cf845f17aa) (w 0x2ac06987590072 0x1d3c25b87430e8a 0x16645ee40399f32 0x95420f85e30bc2)) (q (w 0x53c4cd414d8dde 0x269a12ac4c711fa 0x3dec3a842c39cc2 0x9f22ccc1a90362) (w 0x166453385ef1a6a 0x1d2c3ac84c70586 0x1d6412a80d901c2 0x2ac3a2875f0072))) (q (q (w 0x2af459e40399f32 0x32e212acd770a02 0x3e443a782c384b6 0x34c01c87450eb2) (w 0xc5a01ccf990156 0x266e01c8f990e86 0x119434a84451f01 0x127425383af08be)) (q (w 0x23f428184c50982 0x34c07080d9030a 0x2ac2128755064a 0x3e643a2899b0e9e) (w 0x11c42628362934f 0x112405e86e108de 0x11c03c8d830d32 0x96c71d81e303d2)))) (q (q (q (w 0x269c3a585991a1e 0x186405585470eb2 0xe44cd874f0e8a 0x129c44940399f32) (w 0x1a660c285008157 0x146c2c684131259 0x3c1c18d46e18c8e 0x254777499b9c7e)) (q (w 0x2bec0218708934f 0x32bc18d82370caa 0x144c2098e3104b6 0x34c08f8325097e) (w 0xb9425b80ed01ce 0x6bc35149b982f2 0x2124236835b167b 0x17bc141811f1372))) (q (q (w 0xb94069827f04d6 0x17a474f49b99c22 0x1c2c021827f15f6 0xb944dc88171056) (w 0x39c069811f064a 0x17a478c49b981da 0x2f76021827f15f6 0x1fec3fa872105ca)) (q (w 0x343e08f83250fe2 0x1bf40d88f6b0df5 0x1f4c48d873a9a6b 0xc6c18e825b0302) (w 0x42c0eb82af0602 0xa0c13f82671a6a 0x343c4dc8d3585ca 0xe406980e701da))))) (q (q (q (q (w 0x3e2c20685129373 0xe2c2bc85670826 0x4dc0318a2900aa 0xcdc1c0810b03ae) (w 0x41c6634d0f88ca 0x96c0d1831b1a97 0xb942fe870b0666 0x3d41528a1c9b07)) (q (w 0x241250ec13f026e 0x366e0bc819514a6 0xd3c01985791439 0x11946cd8d0f1b06) (w 0x17e4227844d088a 0x287625b845f0702 0x385c0d780690d21 0x72410281e303ce))) (q (q (w 0x3b1c15781430406 0x2ec227827701a2 0x125472141438602 0x12560eb807b012a) (w 0x192c32382751315 0x1a424c5cf31055e 0x1a470b8afb01b2 0xb940f181e70356)) (q (w 0x26c0b64e43860a 0x12cc25d885d1b12 0x390c0e482af1316 0x50c24a87210042) (w 0x5e40c083010e66 0xb9412d89050636 0x1fec3fa8681020e 0x119c50e87f10ed6)))) (q (q (q (w 0x26e401c811f064a 0xc0412d86ec8287 0x360c69a81d7055e 0x4da0b6c44f0bfa) (w 0x32fa24ac0331b36 0x360c0b687d30322 0x2f5401c8107092a 0x1820b6ca69089e)) (q (w 0x26e40b6440f881e 0x3124399416d8286 0x41c12d89050302 0x50c0b687f50f92) (w 0x3e2a0a1c0391372 0x3ad4546857906ee 0x148c5d5416d8c36 0xc040b685ff0c9a))) (q (q (w 0x159a24ac1d7055e 0x1c82207c377081e 0x5324c5c0e701da 0x26e6237844713de) (w 0x75c24a8e51055d 0xa744d38728892b 0x338419b84951436 0x1e5412d8381096e)) (q (w 0x16ac685831a892b 0x103c73383011d12 0x17f42fc844d055e 0x4c412d84950bea) (w 0x75c25b87610266 0xe407380ed0e46 0x1ec4f041338f2a 0x338419b886100c6)))))) (q (q (q (q (q (w 0x75c3ca81331152 0xe407380ed0e46 0x29e471a85668267 0x27439485d50302) (w 0x1840c8891b192a 0x4cc3c3837100fe 0x39c076872303ae 0xe425b87950f36)) (q (w 0x1c8c019886a813b 0xe45ea8a69089e 0x32fc68787868067 0xc0412d832102f2) (w 0x113401981d7055e 0x27453485fd0bf2 0x1e2c01c84b70f2a 0xce01c81070286))) (q (q (w 0x2a1a04ecec70405 0x4ce452878501a6 0x6c43c289890505 0x16ae1fd86aa892b) (w 0x17d41a8c35119c1 0x15a428d8eb307aa 0x19ec79380ed0262 0x3e445e48f63096e)) (q (w 0x2186562813c8d57 0x96c0d8886b820e 0x58415a85690fda 0x38443fa49898fea) (w 0x1aac3c5898902f2 0x244a4c4c0390066 0x39da243c8e7090e 0xabc0e481e7008a)))) (q (q (q (w 0x9fc57d82670bde 0x17dc30e809c93c3 0x276327864b0b4e 0x2876141826b1629) (w 0x12cc53cc44d08b9 0x2c56073870a950f 0x212642489fb08dd 0x150a4fdc5eb08d9)) (q (w 0x11342ff48fb91f6 0x6940d383c1192b 0x342e0798462997f 0x7400980190666) (w 0x343e2d28f8b0782 0x191c60c8bab08b9 0x360e30d8b829a6b 0x213c40e83df08c9))) (q (q (w 0x38243f74e358c32 0x118a704c78b0fda 0x280a721c5431166 0x17f41588bf1007e) (w 0x12dc077886517aa 0x11cc5078a5a9ca3 0x12ec6c44a0f86b2 0x35243a54e778966)) (q (w 0x30641a84e7b8ea6 0x3bc71a4351896e 0xccc6704e9b896e 0x325c4328fa09d67) (w 0x325e25b8869089a 0xb126c1cd831039 0x100c64c884510ca 0x159a777c4df0a22))))) (q (q (q (q (w 0x7562e781d506ee 0x12dc30c8f11115d 0x3bee069887e915f 0x3ca783c4330a21) (w 0x10e42884f818186 0x3e8e0be89a09f43 0x38d27d2c17d12a9 0x38d630c864b051a)) (q (w 0x33821a8c5f506a1 0x192c5d58fa78bea 0x12dc14680f11446 0x3c441ea83509757) (w 0x12dc6394fa9896e 0x186c5368a8698e7 0x192c29a8fa694db 0x33827d3c4b71446))) (q (q (w 0x12dc7c58d0f1936 0x343e1e083329937 0x3bda7d5cfa71ec5 0x21a43e282c51b32) (w 0x377c58142c5896e 0x24cc4738b330672 0x10427d6c51f0362 0x299c348409f813e)) (q (w 0x9a413580290db2 0x239c3c282830bde 0x1fba208c1b1164a 0x16fc7d64b259312) (w 0x20cc6a485ef088e 0xb9420889049f5b 0x1bac36c4faf830a 0x3ece0bf87529f63)))) (q (q (q (w 0x10747dac4a70a05 0x3ee612683209f6f 0x1b6419086530645 0x2572329cabd0dd6) (w 0x3eee22386151066 0x1fce077818f0fe5 0x35dc28088f10ca5 0x3e1e03a8f869f7b)) (q (w 0x2f8a7dfcd910645 0x3f0622f8137089e 0x213c16b858d0f81 0x1f0630c81b10c96) (w 0x11927e0cda51f81 0x3f066d28fc10f6a 0x36427e1c17f0e89 0x9642bd83231b6a))) (q (q (w 0x15ee0c286eb161a 0x15ec1e283c90a55 0x1ac386457b8a3e 0x2d2c0ad8fbc961b) (w 0x6147dec4c70332 0x2b7c7ac8dc29f8b 0x3efe36c8fbe9b87 0x340c1fac0f907e9)) (q (w 0x3efc6e180050002 0x76c4e24fc78332 0xc8c18e83030caa 0x77452c41db8a3e) (w 0x48c0948b3308d6 0x36443278adf0b1a 0x133468181db05ae 0x3ee20edcfc70996))))))) (q (q (q (q (q (q (w 0x11ac09141dd860a 0x3ee6681886315be 0x2d605a82230059 0x5d27e4c1c91e61) (w 0x3a5c1574fcb820e 0x17443384fcd8602 0x200c20887949f9f 0xc8c208c25b0f6e)) (q (w 0x96c3bc82929fa3 0x6cc5a04fd38646 0x340c599812907e2 0x2cc40780631b7a) (w 0x3f4c3ac80991db6 0x128440e858d07ce 0x20ac4888619109e 0x1edc40b87791006))) (q (q (w 0x35dc209825b14a6 0xc8c12584ff0a02 0x203a04cc2d71fa2 0x3b6c2c685b31b7a) (w 0x20ac488884f0ce2 0x12fc12d87791006 0xc741808fd10132 0x20aa04cc2d70646)) (q (w 0x36f640187950f82 0x244204cc1850131 0x1de44158b831f9e 0xc0425f825b0822) (w 0xb5c191831d09fe 0x127425984bb030a 0x3dda04ccfc50132 0x18643258411893a)))) (q (q (q (w 0x1bac6c84edb9056 0x177c3e182370942 0x193c325858d0c32 0x14046bb849d0832) (w 0xc841918e3109fe 0x1bac7df4f7784b6 0x177c3e18421046e 0x192c2c68619125a)) (q (w 0x3f1612d8e310c9e 0x3ae258ecb1d0f35 0xa643af80d31b92 0x19243a085f70fe6) (w 0x6a40d9858d1106 0x8cc11b81e30bbe 0x96c5608aa91126 0x10841618b1d0856))) (q (q (w 0x38c425f84c50982 0x2c7611b85de9583 0x1ea47e7cabb1126 0x38c431282e91582) (w 0x130426282bd04b6 0x3f1424e85030842 0xaf47bb84c50982 0x3b6c12d83230642)) (q (w 0x2af43754ac1830a 0x2b021c7cd77071e 0x26604c81851f7a 0x982560c0d31a41) (w 0x18345894edb842e 0x27342f38a4c9eef 0x27342f38832949b 0x3f160eb82a69f7b))))) (q (q (q (q (w 0x625adcb5b0c95 0x16947814fd183aa 0x23a43ca4f03909e 0x264781882a9fa7) (w 0x3c0e7ba818516de 0x1bd43758fbb085d 0x14046bb8e1711e2 0xc8c1298259063a)) (q (w 0x205c3db82d7098e 0x26b2217cf03030a 0x6142178f0385ae 0x192c0c28410885f) (w 0x194a208c82b0c32 0x35dc0cc88170f6e 0x1044263850111e2 0x13fa208c185085e))) (q (q (w 0x163424e85df1a26 0x194e30c88830c96 0x131426084211f9d 0x23c624e84ff0a06) (w 0x177c689c2370dfd 0xba4478864f0b1a 0xaf471885270c4a 0xc0432989ad0f86)) (q (w 0x2640c2825b0642 0xe3a04cc411085e 0x2d2c0ad85010832 0x104404c8185098e) (w 0x56e07784628133 0x213c2c6872b0bbd 0x39da208c7f504b6 0xc6c18084111dc6)))) (q (q (q (w 0xb5c04c87f504b6 0x293a208c0990ff6 0x390a217c9cd1eee 0x17cc2fa8577068a) (w 0x293c2c686471e0a 0x1a52329c6010a8e 0x78c06c80e1039a 0xebc55d81ab1c7e)) (q (w 0x293c6b685e10792 0x121c3c5472b8b6a 0xc6c18081070fe6 0x5f40c0874f0e66) (w 0x213e12d87ed0646 0x189421784cd0e55 0x23c40a187ee91e3 0x1fc43d286010f16))) (q (q (w 0x213c293825b0ca2 0x2643fa82d70822 0x1d3c0838d928287 0x50c488832302fa) (w 0x1fd412d82d70ed6 0x17d458941438132 0x2d2099c1331f0a 0x5d46cc84011db6)) (q (w 0xc6c18081070fe6 0x6043a787330136 0xb5c191817902fa 0x2c9205ac7f504b6) (w 0x1e94312878b0e56 0x1fd412d86510fe2 0x39dc05a852707d6 0x26420881430976)))))) (q (q (q (q (q (w 0x41c1588138816b 0x5e40be874f01de 0xb5c12d80b50646 0x1cca05ac0990fea) (w 0x50e0bc81811592 0x50c19083011dc5 0x89c12d892d0826 0x16343fa85af0436)) (q (w 0x192c73b888307c6 0x50e04c80b50c32 0x1dac2ef85b319d1 0x1fd40a185a704b6) (w 0x2d43fd88830b1a 0x243459241438132 0x164c134826b0052 0x3e1447387850506))) (q (q (w 0x244c13c87f10f4a 0x35b46b5421b8362 0x10462da851f0396 0x50c32880991311) (w 0x75452787ee8fe7 0x3c45638d890e42 0x169c2d2861b01d2 0x192c79f8b450b1a)) (q (w 0x86a427c76b0c9e 0x96c0a1865105ca 0x3f1a10dc0990fea 0x1d3c0be83210caa) (w 0x163475085df0562 0x1fc43d2864f154a 0x1fd412d8143016a 0x2643f6821b0f16)))) (q (q (q (w 0xac408389349107 0x132c1df493581de 0xc8c1908fc705b6 0x24d43a7817d03ba) (w 0x1e2c4418e7707d6 0x1fc43d287ed0436 0x1fd412d81430ed6 0x293c592421b8132)) (q (w 0x96c0a186510b1a 0xefe04c82790fea 0xfac3f9872b0fdd 0x9e41df864f1cee) (w 0x2d43f887a50c4a 0x2643fa825b0286 0x39aa1dfc21b0a4e 0x41fa47f381de))) (q (q (w 0x364432a8dc3000a 0x77419185df149e 0x1fcc3a7817d0642 0x96c3f887a50b1a) (w 0x3a2474b83ca87eb 0x23ec0d481bd0382 0xfd432485f30bee 0x1dac1df878b109e)) (q (w 0x1fd412d8143016a 0x193204cc21b0132 0xb5c6c880b59f2e 0x6141918de70287) (w 0x1bac21088888437 0x614191821b05ae 0xefe2108fb48437 0xf2e0a9814f0505))))) (q (q (q (q (w 0x6c44738a1d0f09 0x213e03d813487eb 0x2d02441c06b1b91 0x3724091812700ca) (w 0x27360358aae91f7 0x28762db835f10c5 0x47c1928faf1fa5 0x2643008681155f)) (q (w 0x3e5c4494ac789ea 0xb6c19086190c9a 0x106434082d705d2 0x2b1c4d6825b1c62) (w 0x13fc280849d0942 0x26430081851aee 0x2b1e08f832509ea 0x3122564ce31102d))) (q (q (w 0x34347e94b13820e 0x38a592c619030a 0x1e404680050282 0x8cc0f181e70366) (w 0x1a7417482db1b22 0x1bac356869b0d3e 0x108455489ad0642 0x2abc12d84250856)) (q (w 0x1a045648b2509ee 0x26430081851f5e 0x131408f832509ea 0xeba002cac70982) (w 0x2ce42d0407991f6 0x11cc6e486df0e22 0x1e41f6841508da 0x3d448d408d939a)))) (q (q (q (w 0x31b4046875881c7 0x1bac0a1408d9aee 0x96c20c89ad0642 0x140424e84a1011a) (w 0x18946368d7709fe 0x1e2046cac9030a 0x1edc3ac8079939a 0x1d4c78e8cac8283)) (q (w 0x1a5422484708287 0x50c03285a19b92 0x163432684b30976 0x278c2ef81b30b0a) (w 0x8cc11b81e303ce 0x36741d788930dca 0xc8426084c5097e 0x222421282db05d2))) (q (q (w 0x61412d89ad05ae 0x172c61841438c32 0x218c25984bb0f5a 0x23bc2c685d70c9a) (w 0x22240a183291762 0x50412d89ad05ae 0x131425f8ac9030a 0x50630c808d0982)) (q (w 0x3c475c80e30e15 0x244457c80d301d2 0x1cec2988d650352 0x108c1e483c5101e) (w 0x15ec3ac87790f2a 0xefc7d785030fa6 0x5041d284a71f6e 0x23425f84c50982)))))))) (q (q (q (q (q (q (q (w 0x6143408ac90c32 0x1427a80990c02 0x2362c98b6c800b 0xc8a071c4c70e4d) (w 0x86a0a0c2e904a6 0x3f3a0a1c49d0942 0x1d440a184ff0982 0xb6c444841911d2)) (q (w 0xc843c682d705d2 0x18940c282c3135a 0x1a0430c87a90ffe 0x96c27a80990c02) (w 0x277a0a1c0051006 0x50c210892d07a2 0x3972002c0051006 0x50e1a28c8d1b4a))) (q (q (w 0x86e32b82370b89 0x15ee1c2806f04d9 0x2aea2c2c4251296 0xd646d185c703d6) (w 0x1b1c36b87150b0a 0x10946b4857f0d86 0x1ce437445859646 0x48c09380d500ca)) (q (w 0x17164e68dc908e2 0x15ac0d48ac50735 0x48a32bc3451ef6 0x11a622284691582) (w 0x150c2a285230aed 0x7a419b858d0352 0x97403a8a350bc6 0x1a1436b469b8702)))) (q (q (q (w 0x111435f83868d3b 0x150a34fc83306b2 0x72c1b246ad8bf2 0xd644f885eb0a96) (w 0x10c19746e59066 0x118c4f78e61069e 0x9fc22280d301c2 0x1b6444582c10be2)) (q (w 0x241446f831d049a 0x170c2918fd305ca 0x1c6c372880f0a42 0x205c37586ef0da6) (w 0x149c32886190ef2 0x3edc08f8325000a 0x105427f84a111fa 0x26430086810a02))) (q (q (w 0xd3c38542c189ea 0x33c06988df08c6 0x5c413f8523012a 0xaec1348e8102ea) (w 0x41c52986d9031e 0x23a41728905015a 0x161456486eb1fa6 0x1429386250c32)) (q (w 0x12fc7db811f064a 0xb0426084c5098e 0x9a40cf85508583 0x241412686d906ca) (w 0x1a020cfc71b05ca 0x13d404c86010582 0x23a40568fca8583 0x2e0c39d809b031e))))) (q (q (q (q (w 0xc841268d90815b 0x41c0ba8301063a 0x1d04375809b031e 0x1304056882315d2) (w 0x109c20a84bf098e 0x12ec28184ff084a 0x3edc160849d0966 0x13fa160c11f064a)) (q (w 0x170e26085218942 0xfec369cabb1639 0x106419082e905b6 0x140412d89ad1552) (w 0x18943e986e59aee 0x1e1a374c7cf0b86 0x1f643e982c311d2 0x149c16086e9098e))) (q (q (w 0xb0608f8325000a 0x1fc00f842b0e15 0x11b41a98399010e 0x104c6d28c0f088a) (w 0xd1427f8501093a 0x9343d346e9927a 0xb9438ac9051d32 0x1c2c3ca80d30086)) (q (w 0xc946d28c8d08ca 0x205c49e8345023e 0x9644828fd28e4f 0x2a1c39384bb015a) (w 0x1ba426384bf068a 0x1a9a056c0050582 0x1b4c6c8488b9c4a 0x26b4375832105d2)))) (q (q (q (w 0x2b41df8ac904b6 0xb0437484c50d02 0x26430086250b86 0xc94002852709ea) (w 0x75c03040ad823e 0x10544e68c0680c3 0x31b43e988170eb2 0xb066bb85010b86)) (q (w 0xebc5878dc90d19 0x246c385468d902e 0x1e5407480f1101e 0x216c07a8d21166e) (w 0x11cc39d84450bd6 0x1a341f6841b08da 0x14042e18759139a 0x13fc24e8c6d1aee))) (q (q (w 0x2b400282c10702 0xebc6e481268583 0x1d647db8077139a 0x170c3e987b7102e) (w 0x11ac520441b898a 0x1edc03c468d86a6 0x14dc57c4079902e 0x2e0c6fe89110c9a)) (q (w 0x3746908795089a 0x11ac3468eb901a6 0x1d643bc8005068a 0x26430086810c32) (w 0x724661468d89ea 0x16cc0cf85510f2a 0x3e407b88ef0d22 0x11a4346847101ea)))))) (q (q (q (q (q (w 0x205c3db84c7097e 0x273430086810c32 0x129c28184130786 0x106c002875900f2) (w 0x131427a8099015a 0x353a0cfc5c30582 0x18c1cc446984de 0xd141a9846b024e)) (q (w 0x3362346c759000a 0x3d40e4817710ba 0x23bc2d989cb0aa2 0x2e0c04d868d0626) (w 0x186425f819f0966 0x104c1e186010d02 0x129c28184230e76 0x170c262875900f2))) (q (q (w 0x26405682c10836 0x11340a2419f89ea 0x14f45c182030c7e 0xe46b28c27037a) (w 0x203c2918f7b0ad6 0x186403c83c3033e 0xd1434087790eb2 0xb0425f84c50836)) (q (w 0x1427a80990c02 0x1b9203cc5c3015a 0x170c3128c6d1592 0x157432b87ac815b) (w 0x3d42d98cd90a96 0x1e0c23888ef04de 0xca4195832d0f3a 0xb6c44484131f9e)))) (q (q (q (w 0x161419082d705d2 0x2b2412d89ad0586 0x186405684bf098a 0x1e41df86810ca2) (w 0x26430086250b86 0x16002852709ea 0x1203cca530645 0xa246904005830a)) (q (w 0x6419940ad8bfe 0x13fc2508aa8828b 0x16d46b6419f8a02 0xb060768b148513) (w 0x6940d1810719b1 0x15fc6a4880a8653 0x15f42bf8dfa8837 0x15762bd83888847))) (q (q (w 0x9fa2bdcf9d0bb9 0xcdc45045859e1e 0x1634599852b0352 0x1d4a32bc51f0c9a) (w 0x4c199468d8072 0x1b9606e8cf48da7 0x256a012c0250251 0x112435146e986b2)) (q (w 0x9f242dc8331076 0x17ac2248b2f167a 0x2286419883b0bde 0x10c413682591bd9) (w 0x1b1c37786f90db6 0x23ee1c38389078a 0x38ca4a5c4cd0996 0x25dc5df49ef81a6))))) (q (q (q (q (w 0xac40778a0318f6 0x2b7c7ab4a3584de 0x5f4094831d0646 0x2b7c7ac86909483) (w 0xc7419183030db2 0x6a45124aaf82fa 0x195e28f8af90cae 0x23ea512c6911b21)) (q (w 0x20cc2f58447175e 0x1a543e848fb9296 0x1c3419d8baf121a 0x147c6818a5b0836) (w 0x3e434e441b878a 0x5f44e6812704da 0x1ba44a783c50836 0x2c8c1ac80771a82))) (q (q (w 0x387c6f28d2a8fa3 0x38244b9851f0b26 0x1fbc3f887a50fda 0x12fc740494b8f16) (w 0xb9419188a102f2 0x1fbc3fa825b0c32 0x1502450c0050e9e 0xcdc0d483131d22)) (q (w 0x1ba415c81e90392 0x228408f8077135e 0x96c3e4878b1296 0x1fbc3fa80990d02) (w 0x22863008577000a 0x353c2228afd1065 0x1fb46a485b304de 0x252e30c87ef0a4a)))) (q (q (q (w 0x2b0613c80051cb5 0x6a4232863f0a89 0x27bc37481e9066e 0x22844a58ac100ee) (w 0x1f2412d86810ca2 0x143f780990fea 0x3972450c6010aee 0x14740e683af1d2a)) (q (w 0xff46a385510b02 0x35044a78337078a 0x35b459183590dd2 0x1a447df45818b6a) (w 0x2cbc03782bd1b6a 0xc8c19085eb0892 0x294c419883b0d3e 0x14440bc8195097e))) (q (q (w 0x2b2425b8fa90a36 0x38543e0875e9297 0x252c3a887590e8a 0x1f624a5c325096e) (w 0x1f0450e82d90822 0x1f2c4b981b10266 0xc944a587d30f0e 0x106c6de494b896e)) (q (w 0x6c47114ac19006 0x1a5436f826d1c2a 0x79c0f481cd0056 0x253c1e28ac104b6) (w 0xd6403b8d410dd2 0x2b0600286251646 0x229409980d71bf1 0x1f4c3c387cb04b6))))))) (q (q (q (q (q (q (w 0x2b244a58ac10f3a 0x33a2099c8a1096e 0x3bc43f494b90da 0x16cc4a5875e9583) (w 0x1d0c3a58e7b1c2a 0xd924a5c7510eb2 0xb6c38d832304b6 0x2ebc0e5890d0d22)) (q (w 0x352452d870d0676 0x39140be851f1a06 0x1dc6a086e9129e 0x72e59183590fa2) (w 0x36d416b81db1c4d 0x147c0be83210646 0x1e743e987cb04b6 0x2b044a58ac90396))) (q (q (w 0x228425b80050266 0x12dc0c88f688267 0x1b8416b88d483b7 0x96c3e8c61910d2) (w 0x1b841ea8e4e9297 0xf5625b8d2f0a36 0x3c22562c79b1b36 0x32bc6b68ac7840a)) (q (w 0x16d41fe8653149e 0x96c4a58ac515fb 0x149c25b862503b6 0x96c57e8e6c83b7) (w 0x12dc31281db0eb2 0x2b1a0edc3250a4e 0x293c6578d6d099a 0x16d421786538ca6)))) (q (q (q (w 0x1f4c12d894b0fb2 0x12dc312832503b6 0x23ec41541db8a4e 0x23ee1ac87950daa) (w 0x388c0e681af19a5 0x96c2c089af03d2 0x1ba44a783c511f6 0x35045648b2300ee)) (q (w 0x15dc002862506b2 0x4cc0ed86010a4e 0x194c52645819142 0x1f4c12d8e290b6a) (w 0x47c15c85810f3a 0x12dc300862503b6 0x76e09985271142 0x2f542fe853b1ba1))) (q (q (w 0x22442c0c865109a 0x194e13c84b70eb2 0x252c16b88d507a9 0x96c25b80ef1a5a) (w 0xc6c2d98c42909b 0x21a42c682d70bbe 0x21343e8875e958b 0x23523e8c25b096e)) (q (w 0x104c55d85170422 0x32bc6b684bf0792 0x16d41fe8fbd149e 0xc94329825b0fa2) (w 0x145e29384b70c4a 0x49c1368dc90dbd 0xf14329c17d139a 0x213603b86e9129e))))) (q (q (q (q (w 0x149c1ac85171646 0x12dc07785808a2f 0x163452787d88b03 0xc8c16b8a2310d2) (w 0x96c2c0874b02fa 0x4cc0ed85170fa6 0x2c0a099c8a1096e 0x132c32a8b071caa)) (q (w 0x3eb459983390f46 0x20ac0d889331a92 0x34e20edc7951006 0x164c5ea8de501a6) (w 0x24cc70f8b33066e 0x1e6c4b9851f0362 0x30a228bc3251012 0x32bc3a884bf0322))) (q (q (w 0x145c2da8e151f7a 0x12dc312832503b6 0x1456481cb1592 0x76e45081330cee) (w 0x287420885b50015 0x1f6412d89130362 0x1e743e987870f96 0x2284099867703b6)) (q (w 0x10460778ebc83b7 0x1dc374841b129d 0x20ac20887591a82 0x10461ac8b231006) (w 0x1472881cb0ebd 0x4cc33b81db1592 0x37dc3a841cb9142 0xf2455d8e51041e)))) (q (q (q (w 0xff45278caf1ada 0x96c0e585b51c2a 0x19dc3128b230822 0x72e0ed88a10266) (w 0x35b40edc00b16a9 0x164c2c88ae30a9a 0x1f6428f85b51736 0x72c3e987cf0f96)) (q (w 0x72e45081330cee 0x104c0ca8cdf1065 0x351c65787410bd6 0x17e46704411994e) (w 0xe142c683370a7a 0x2cbc6c5441b925a 0x1a7c2f584470892 0x144c25f88331076))) (q (q (w 0x107c2148741032a 0x10442db841b0826 0x334a208c359096e 0x7a420f81cd0056) (w 0x1dc374894f135e 0x1d7a28bc3591a82 0x20ac12d85170822 0x10465918ac90a4e)) (q (w 0x33842c0c0ed1875 0xe140318337026e 0x12fc42d469f8712 0x23ec289806f00d2) (w 0x12dc002869f0826 0x2c8c56483590a4e 0x1a7e3ac8191020e 0x1a7c07782b11535)))))) (q (q (q (q (q (w 0xd64293884d0eb2 0x3040af469f9646 0x84c07d84ad017a 0x2aec35487010422) (w 0xf240e683af0d9a 0x272c2a88d6d195e 0xff42da8a4f0a2e 0x2c8c208869f04b6)) (q (w 0x1431283591592 0x7a2060c5270cee 0x83c2168323014a 0x1b1c55d86f90422) (w 0x293c65783c9180a 0x2962da825b1ada 0x1e743e987cf0fb2 0x19dc0e585270182))) (q (q (w 0x15dc00286250266 0x1f42060c8a10c02 0xb5c3c7832302fa 0x205433b88690f82) (w 0x1e1207dc25b096e 0x57e3fe813385ca 0x2f5406982811e99 0x1bc034815f066e)) (q (w 0x1eb448981b103d2 0x1ff407d825b1016 0x1e3a0afc80f0f9a 0x2284060815f1ca2) (w 0x3f1c30b8d9082bf 0x5f419181dd024e 0x1d4c03b825b07fa 0x1eb43fe80fb02be)))) (q (q (q (w 0x3043e6880f1016 0x19dc562415f9142 0x72e12d84b719c6 0x21244cd8e3b1cc1) (w 0xd6c172831b0caa 0x12dc12d8caf0836 0x1f340e588151016 0xdc0e142138f5a)) (q (w 0x16941f4808f0a8a 0x138426b8e731f16 0x104c21485130e6e 0x15dc3c781910426) (w 0x1f340af84b70c02 0x22840608753101e 0x2dc11c8260811f 0x25c03d8195086e))) (q (q (w 0x3e2c50d8a7d0e6e 0x113419b834f1302 0x3bc4328bd50bf2 0x18042bb8753011e) (w 0x1f344078771096e 0x23e0af88a10182 0x25e4968bdb1571 0x3964109cadf1b21)) (q (w 0x194c4d9832303ba 0x6a404b841f02fa 0x2054047807703d2 0x96c0af85270396) (w 0x1eb4405880f0f9a 0x18042bb88a10182 0x19dc74d82c4811f 0x1be42c5842c812f))))) (q (q (q (q (w 0x164437586c71c2e 0x3062ef85e10b26 0xb9459983cf07e9 0x1e2a0afc1b11266) (w 0x1fb4681815f146a 0x23c04c874f0702 0x3bcc5d741cb800a 0x16d439585e1099a)) (q (w 0xa062f68db48473 0xb9413f831b15f6 0x34c02182c584b6 0x323464587210f16) (w 0x143f887a51b4a 0x13c4740435b927a 0x1fcc3c5890502f2 0x190c31b825b0d02))) (q (q (w 0x1d3c0e5835b1cee 0x1fd404c808f0c02 0x3dc75c41cb800a 0x36d43648adf0d22) (w 0xc8c19082db05d2 0x340c12d86bb02fa 0x1fc43d287ed0a3e 0xd6e0e580050fea)) (q (w 0x83c37c8c7503d1 0xf246028abb0d8e 0x16d46b68a4f0bc2 0x106e0be89048823) (w 0x2f0c6e1451784b6 0x364436286b10372 0x16342ef858b8b72 0xb5c16d82e90c9a)))) (q (q (q (w 0x1e940be89cd0646 0x186412d85270fe2 0x26430086810a2e 0x1c4230bc0050fea) (w 0x2aec2d184470b8a 0xba465785df0792 0x162c12d817d0646 0x273419182db05d2)) (q (w 0xfac12d817d0836 0xd6c29386171cee 0x1e943f887f50396 0x23c1c080050c4a) (w 0x1d6445288908397 0x3cca1adc0d31006 0x2b8c391835319ce 0x2b0435380e71e5e))) (q (q (w 0x162e43f84b71b4a 0x16d42178c6f195d 0x252c2c5875f085f 0xd6c12d80d3114a) (w 0x20222c5c4b710fe 0x2b0404b878d11e2 0x96c2c587ff0ea2 0x15c425b887f06b6)) (q (w 0x23c0e583250c02 0x39440af8794812f 0xe0440187591a06 0x10cc673837e82bf) (w 0x18c54383a1073a 0x6c449981e9066e 0x164c2c881da86b7 0x293c57189e31ada))))))))) (q (q (q (q (q (q (q (q (w 0x96c3cd8a7503b7 0x1e047e0458b9592 0x278c6b68b548c2f 0x185c2da8ae30606) (w 0xb5c191831b02f2 0x16342c985910c9a 0x2f542fa83371676 0x19dc25b80ef10ca)) (q (w 0x16d40ed461784b6 0xd6c2c586170ebe 0x19dc04784671592 0x8e20edc25b0396) (w 0x2d3a11cc7ff04b6 0x339c1a08f3306d6 0x219453e8bd5089a 0x369411c878d01de))) (q (q (w 0x76c3b787511012 0xc9404b867702be 0x23c0e584b70c4a 0xe5a04bc6010ae2) (w 0xecc0afc3a100aa 0x3a407884390682 0x229463887951b06 0x34c25b87791006)) (q (w 0x5e468041db90fe 0x252c21783d51002 0x21fc06981db04b6 0x76e25b8381000a) (w 0xc846c886551f71 0x5f455781dd1f8e 0x340c3db8ac90d76 0x5f47e342399006)))) (q (q (q (w 0x10fc0c98513097e 0x20ac11c8a53049a 0x2b2425b87b71006 0x15c404b81db0cee) (w 0x8e60e5808f0c02 0xb6c1748db51af5 0x3ae4191832101ee 0x37cc32b80d302fa)) (q (w 0x3021eac51f0f86 0xf5465285b51ada 0x287435d835b0b16 0xe0400284671a06) (w 0x76c33b8ac9096e 0x23c3008571012e 0x30611c825b0396 0x3043d480a51011))) (q (q (w 0x2b240ed86770472 0x18043128571012e 0x72c0478381000a 0x3066388b82812f) (w 0x30412d88d50dc1 0x2d6c32382d70b4a 0x303c2fa8345150e 0x23c0e58097096e)) (q (w 0x266c18c898283b7 0x144c25f872704fe 0x10c67382e51b36 0x22444158da50e16) (w 0x303c22788170eb2 0x8e61928c8b01a6 0xc6c13f82810f4d 0x369438482e50086))))) (q (q (q (q (w 0xa0671f83250ebe 0x150c326821d1165 0x2b241408a4f0b1a 0x96c069834504f2) (w 0xd6e353875e8503 0x16947be8eed0c99 0x339c1cc836b0032 0x3694646872300fe)) (q (w 0x17e42fa8345150e 0xf5625b8c0f089e 0xd6c1ea87550149 0x189419282390502) (w 0x322c2938381000a 0x17e42fa8345150e 0x29625b8c0f089e 0x2aba11cc117055d))) (q (q (w 0x27340ee80f7144a 0x20ac0be82819d72 0x162e56484f30f6e 0x27a208cca50821) (w 0x27e2d9836b09c2 0x169438485df0032 0x1e6c14880f10b1a 0x96c2088e710836)) (q (w 0x19dc0528ac90b16 0x2a1c22780d303b6 0x149c1a28c0f1916 0x18940e584b7012e) (w 0x25e0478381000a 0x339c799836b1ce5 0x2f543cf844d0682 0x1e3a052c77114d2)))) (q (q (q (w 0x29406988c901de 0xc0402982ae814b 0xdac1908117073e 0xd04673801902fa) (w 0x2f543cf85fd089a 0x72e3a9877114d2 0x3ae40ee8f0d1b21 0x34c279817d155e)) (q (w 0x2943a986bb0396 0x15c43fe825b01f6 0x202c3d6808f0c02 0x1404b87ef101e) (w 0x17c79182ae814b 0x339c172839900ba 0x36941ea833300fe 0x17f41a28a870ee2))) (q (q (w 0x34c607844f0bf2 0x1d4a07dc4b71916 0x29412d80fb0836 0x143f7880f011e) (w 0x339c04f40fb812e 0x169419985df1ce6 0x1e3c14880f10b1a 0x2a1c227825b01f6)) (q (w 0x2941a28c0f1916 0x1fbc3b8880f096e 0x23e002808f012e 0x11ca04bc0f10e3d) (w 0x354204fc0f906c2 0x3e2c5ea40a58892 0x21a433b8eef192e 0x3ee67185a7096e)))))) (q (q (q (q (q (w 0x647c583c11d65 0x3bbc64b80e701da 0x12dc434867701f6 0x3ee67185a70b4a) (w 0x16d432c85e51a8d 0xb8c74e8a4e8397 0x3cac75041db84ae 0x26320f5c1eb04a2)) (q (w 0x1adc35e868915be 0x104633b88ae86c3 0xc4c08382e5090d 0x1d3c72d825b0fda) (w 0x1404c87fb1c96 0xc841198d908837 0x5f475c8adf0646 0x1940e482af01ea))) (q (q (w 0x1fc43d281e903c6 0x121e189826f04b6 0x3a5c39081d719b1 0x6a457c80e901e2) (w 0x3e646f9826f090e 0x392c12d841b023e 0x1404c808f0ff6 0x121e32886808837)) (q (w 0x106e20d80990c02 0x162e25b8efb1149 0x3b4230bc3050635 0x104401946378baa) (w 0x23c01c80050c02 0x2a7414c40338836 0x3f4448844118c9a 0x394401946478f3e)))) (q (q (q (w 0x3e409346578836 0x2e9a34fc17d1482 0x118a354c26f051a 0x8842fa85af07ba) (w 0x1b1e0d48f6c8d63 0x1b363af86770fa1 0x844dc84cb1ae5 0x3d408b81110e3e)) (q (w 0xc6c1918ec70606 0x1d543a182d71222 0x2a92370c25b04de 0x1be60be825b1522) (w 0x96c07a8ec719d9 0x1dc19189b3024e 0x1c0616b8e2902fa 0x96c03b8df3164d))) (q (q (w 0x2b7c4c686908e4f 0x2b2403b869e8e57 0x5f44d6473785ae 0x1cdc3d6c7d30f47) (w 0x1b343ac473785ae 0x1b347198e288d9b 0x163475088928f83 0x544326848b07a6)) (q (w 0x81416d81530296 0x3a2418d83211d6a 0x45c37082af0602 0x96c1fe826f03ae) (w 0x1d543a587590e3e 0x18042bc87510e86 0x5460eb89188297 0x54e20883df0c99))))) (q (q (q (q (w 0x2f542fa85fd0dc2 0x1d4425b808f14d2 0x1b343a5875907fa 0xf4e20d80330cae) (w 0x1b341e980f10295 0x106c32b84b7011e 0x1f620a5c03304ca 0x21fc33b882b0e4e)) (q (w 0xf4c06987c087a7 0xf4e20d86570066 0x17d42fe873702a5 0xcc25b8a6917aa) (w 0x54e20d814b07a6 0xf4e0eb811719ad 0x1bf4137817d04b6 0x34c0788e330fa6))) (q (q (w 0x994047814b02a6 0x32d4192414b8066 0x91a0a5c14b02a7 0x2dc05883990432) (w 0xd0432384108433 0x17d42fe85f9089a 0x91e25b8a6917aa 0x10fc04a807d0431)) (q (w 0x8660bc81810e4a 0x9bc11cc1d70471 0xdc410c83210602 0x91c07480f10e3e) (w 0x8663a1875904b6 0x1de4208825b1be5 0x91c2fa85fd0682 0x91e25b8a6917aa)))) (q (q (q (w 0x22dc208c6a91221 0x12dc40088691c6a 0x122e0698eb901ea 0x19dc41581510e11) (w 0x1c4348826f0916 0x3ae44e6812901ee 0x1456484f302fa 0x34c07880e9011e)) (q (w 0x13cc14041518836 0x544564817d01a6 0xcc0478219048e 0x106c0a583810cae) (w 0x5460ee86c48297 0x17c40be8d45033a 0x3554488864d0c1a 0xc5c763858d041e))) (q (q (w 0x3d4295852f18da 0xeb43d4826f1856 0x24193832d074a 0x1d8c1d4832b0f62) (w 0x23c002814b064a 0xcc13c841b096e 0x52e3208c388067 0x9d4016816b05a9)) (q (w 0x98420985b3119a 0x169c2f185df0406 0x52c326858d0b4a 0xb630c85231e36) (w 0x198c2368f3d19fd 0x24dc0b88445097e 0x1ec057414b858e 0x88c2a1834f065e))))))) (q (q (q (q (q (q (w 0x3b6c0a582f9043a 0x237c08f8d990c82 0x262430c80330a46 0x23c01c8107000a) (w 0x113474588ee815f 0x14d42ef84630b66 0x2bc326858d0b4a 0x6041808733005a)) (q (w 0x241437680d902f2 0x38ec30c876b0066 0x23c4c48e4b04b6 0xb6002878b0132) (w 0x41c05780b513c1 0x9ac18081af0e66 0xc6c14181790302 0x1e94172890504fe))) (q (q (w 0x186401c876b0fe2 0x23c4c48e4b04b6 0x2be002878b0132 0x13c4339402d805a) (w 0x172c172831b0602 0x2ba05ac6191cee 0x96c05a802d01a6 0x23c3c589891c96)) (q (w 0xa62016c0050132 0xcca057c64d0a76 0x17fc46f8a430216 0x9bc15886391222) (w 0x1dac29187f31596 0xb404c808f0066 0x244459640b5800a 0x3e41b08ec711a2)))) (q (q (q (w 0x26cc09380d501ea 0x9bc03b854702fa 0x23c05a874f0297 0x1f24016876b0f4a) (w 0x27bc3a740b5800a 0x1f2401680b501de 0x18d42a1402d800a 0x2d61808cdd02da)) (q (w 0x1401c80fb1311 0x244207dc033011e 0x39fa0b5c32f03aa 0x3e2c057816b0562) (w 0x17f4227844d069e 0x3bc4328bd50bea 0x5ca057c4b70a46 0x26e423184bf019e))) (q (q (w 0x45c38f8021069e 0x28476380f50222 0xc6c0bc83010606 0x96c1fe826f0646) (w 0x148c23387590d9a 0x3ec0578ac91646 0x23c019802d096e 0x9bc34f870082d7)) (q (w 0x2c8c564816b00ee 0x244417a82d7011e 0x372a0b5c02d01f6 0x34dc38f416d8382) (w 0x3d0c35b86890176 0x2a8a0b9c5470456 0x1874326858d0a6e 0x1a40e481730406))))) (q (q (q (q (w 0x9bc0f481e300de 0x23c291875904b6 0x70459181a9096e 0x5ce07d8033037a) (w 0x5ac57c8b230296 0xcc01680fb015e 0x1044047414b811e 0x2d4157416b81f6)) (q (w 0x9bc0eb8117013a 0x148c30081730e3e 0x34c3e080f101d2 0x3ec057814b02d6) (w 0xb401984b7011e 0x2760a580d31c66 0x23443598d5b0645 0xa641b0872b05ae))) (q (q (w 0x49c06980d501f2 0x1dc0be89b3139a 0x6940d087630e86 0x9e42938547013a) (w 0xcc01680fb015e 0xb5c3d6409d811e 0x44408b86fc816b 0x78c74481c9055e)) (q (w 0x1d9c0d481bd0382 0x3d4594414b84de 0x5f475c86fd0642 0x2be406980e901e2) (w 0x2d43e9825b0296 0x2bc04e874b04de 0xb4019808f01f6 0x50c31f8098805b)))) (q (q (q (w 0x14f401c8f6b013b 0x23c2b58523068a 0x272057c02d0066 0x148c1a2853d07aa) (w 0xb4019808f0ad6 0x3baa04ec0af04f2 0xccc5148d8906e2 0x1ccc056844f089a)) (q (w 0x1d3c31f8635150a 0x68400280990fea 0xd1429e83430352 0x2bc0e085230ad6) (w 0xcc047802d1ef6 0xdc41cb4005813a 0x2a1c074833319ce 0x1425b8bfb181e))) (q (q (w 0x14f42d380af0382 0x3dec1a2856b0342 0x23c0198523005a 0xb60c289ac800b) (w 0x1e5c019c2c3104d 0x30044f8408f800a 0x1404787f68133 0x3ef2047c57302c2)) (q (w 0x3747af409d898e 0x62c2808425015b 0x2be0478b1f1df2 0x1d3c05ac0771f49) (w 0x2be04780af01f7 0x50e3af809d0eb1 0xd640a1894d0159 0x203c70288c8815b)))))) (q (q (q (q (q (w 0x2b605687fd0ea6 0x52e2b98e151ec9 0x23c05780ad01f5 0x1d6c33a8142815b) (w 0x23c00289a9015f 0x38147a240fb815a 0x19d40c58815101e 0x204440587fd0ea6)) (q (w 0x2b4047800501f6 0x19d40a587fa81f7 0x3ec3f787ed0fee 0x2412056c005015a) (w 0x1d2c3e9825b0316 0x2b605687c9011e 0x36c6e48521075d 0x1404694879a81b7))) (q (q (w 0x62c3ca842511fe 0x1e5c3a2878b0f0e 0x23e002808f015a 0x2b625b8fa9193d) (w 0x3ee4178e15104d 0x38544174143900a 0x201441380050daa 0x50a0a5c605000a)) (q (w 0x15cc0a5867b0cee 0x3d8a0a1c08f000a 0x50c408814b8ae6 0x1f520a1c08f000a) (w 0x23c00281430296 0x23fc149882e811f 0x14413877b030a 0x5fc76f85008287)))) (q (q (q (w 0x209c21281430eb6 0x15cc17f80050fee 0x253c3ad4143811e 0x209c340842511d2) (w 0x50c1ac808f0fee 0x2bc3a7414b800a 0x131c4a68f24815f 0x1094401416b86b2)) (q (w 0x9bc0b58501141e 0x1fea0b5c18b0566 0x5ac3f687f51c2a 0x52c33a890b015e) (w 0x23c00281430ae6 0xacc1378930815f 0x62c50389ad01a6 0x15cc407890b0ea6))) (q (q (w 0x1405788110fde 0x34f43ea40af811e 0x50e057808f000a 0x1f4c26382b31499) (w 0x1f240a186750fb2 0x1405787d50f9a 0x64c45f40af811e 0x291c25f873d129e)) (q (w 0x96c36a882f1f7a 0xd6456088270eb6 0x12dc00287d51022 0x21fa0a1c08f015e) (w 0x50c5e4814b9756 0x2042047c0af011e 0x19dc3ea880501f6 0x14057808f0cf6))))) (q (q (q (q (w 0x2be3bd8934811f 0x2a8207dc4250d31 0x50e0c2889915b6 0x96c0a18901105d) (w 0x1fdc0028827084a 0x22220a1c0050faa 0x140425f8d651222 0x96c212877b030a)) (q (w 0x1fdc002882f0c32 0x144138487000a 0x5ac161879682d7 0x1f543fb808f104e) (w 0x37c20a1c143000a 0xc8c1818f4305c6 0x6c419081e91226 0x364418e416b83ba))) (q (q (w 0x2af43758e1703ba 0x61444f8415083a 0x96c5728a9882e7 0x381c01c41d5884a) (w 0x50c69e808f0286 0x28ac6298ad28433 0x3bc14d8c4b0bfa 0x17f45f68a028457)) (q (w 0xbdc321886508ca 0x2624115c0ef0456 0x86433a808f0c16 0x91e0a182b50286) (w 0x3a5c0e9891110a5 0xc8418082a9054e 0x1d3c159826f02fa 0x1fd412d82470072)))) (q (q (q (w 0x91e0a1808f0ed6 0x3a437e88cf0e3d 0x74c488847510a6 0x395c15380f5030a) (w 0xacc13782a914ca 0x98604783010072 0xa060c288d30fa5 0x94c3db881702e5)) (q (w 0x5ce0c2832104b6 0x6140b988d312e1 0x5ce31282610502 0x8ae15b822b1215) (w 0x25c40c28e110f35 0x4e404080fe84c3 0x63c5f582c1027e 0x241c39d82b501ff))) (q (q (w 0x189413084c71202 0x91c0b9822b0cea 0x1f4a130c1430432 0x8ac13087870586) (w 0x50c10c824702e6 0x2eac35580388287 0x23c33d8bc91f22 0x103c78a41738286)) (q (w 0x28a40eb8ea71d8e 0xa143de88691e7e 0x119c07480f1051a 0x8660028039096e) (w 0x2be2123c3dd0b5d 0x12dc511864b0d62 0x50c10c825b1be6 0xe43ad8579104e)))))))) (q (q (q (q (q (w 0x1be40b98005011e 0x12dc04780390eb6 0x5cc00288270286 0x27aa056c143015a) (w 0xa9c7e281d31222 0x5f41908301106e 0x26ca10cc26f0ef6 0x1d6c03b8a9116a2)) (q (w 0xe4002825b0faa 0x23c0b98005104e 0x140b9875b02fa 0x140b980ae84c3) (w 0x2b433b898904c2 0x23e047814309ea 0x2b640b84250845 0x210415686650c0d))) (q (q (w 0x50e0788a3c815f 0x2c442b28663189d 0xa060428cca84c3 0x207a142c11b1491) (w 0xa4e2c1857d1242 0x2ddc55885371539 0xb0617f8a6112fa 0x144a056c0ad0f9d)) (q (w 0x117216ac4d7095e 0x3dba171c4650b02 0x30d428942f989c2 0x43c15742ff89c2) (w 0x2ebc1f789fa862f 0xcb625488c48657 0xe961da83b90881 0x186c1d28c0f1e21)))) (q (q (q (w 0x64c288844d0962 0x20821d4c4b10a2a 0x69c2ff43ad8302 0x17c15743d5834a) (w 0x375c0798a68881f 0x154c29244118896 0x159c0d18c448837 0x55c05444418a46)) (q (w 0x55e26983a88153 0x275c46c848d0911 0x47408a832e88eb 0x49c0118122890f) (w 0x122e1298b8a8047 0x3a9c15744b18316 0x2b9c36244f384de 0xb943cc45218eda))) (q (q (w 0x205a29ac32305da 0x1864340453b9566 0x1e1a2a9c64f0c9a 0x11722bcc729010e) (w 0x16be7c58581896a 0x2b52320c2ef1e3d 0x17f462946478bea 0x35dc24f83ae8c9f)) (q (w 0x183c58d84c71a62 0xfec36086cf060e 0x1242a746578316 0x1260cd8127008e) (w 0x66e198833308ed 0x12740ef8d3b0a25 0x1c2234cc62f0636 0x22f400f469f9136))))) (q (q (w 0x10a6214869a8d53 0x168e1fd87110b45 0x150234dc4211555 0x18446df46ab8ad2) (w 0x12a4573862f0d63 0x184e30986b08d6f 0x36820c3c1871179 0x49c09480f501a6)) (w 0xd63 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051161),(2,16979533911),(3,9408965508355497230498),(5,8523726907),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,17593863946245),(18,2213847997219260760069),(22,7584096316),(25,136347495702581),(26,66800826099900788803485832),(28,1139537711398584407),(36,3800484196624749502471),(45,828754151395762311),(48,8523287557252934860935),(60,9664167968),(70,62129185521709),(71,139103523373143),(75,6678405983749633261592),(76,57430765509110586176888905),(78,4685981958111478079561),(79,463922444504342535),(80,8523413693230765957263),(82,51682885181459),(84,28110477059837889536466952),(85,2150175606465544500002193808932908),(86,13422649441),(87,631424684228144633746916950166),(90,4899381273),(96,77379554481081214960214128),(98,7342691439533838475398),(103,14161494171),(109,144295842370688728500380153070191718359061),(113,572010484829118496),(125,62128917299273),(127,101165338599536),(140,122060220784775),(153,6778552373),(160,368672),(161,1031425481885761669),(162,65894242622850079749456004),(164,69825095983126),(165,77380587534781987736199349),(166,8032148673972105493696688813523002),(168,14610393321808649879584),(169,1638467),(171,1153060607929049303),(172,69827377455136),(173,990907379897245849),(174,9187550532977523703905),(175,1044949476249731207),(176,16712007833),(181,38387305941930793608020000),(182,1062975421308903557),(185,1139547610224853079),(195,4026736657),(196,53327991832593),(204,8523595835),(205,8191322731717166416004),(206,1787960941393371154),(207,123314603042287727302688800),(220,10773348927599370608644),(225,98967590576260),(226,125355869642884),(227,125356406513796),(229,4685981958110806876222),(231,1324114368627269638),(234,508962289740226568),(236,126455515504774),(237,4685981958108524986413),(238,8523210784),(240,1139547059999326328),(245,2576173062949718056368412178268207),(247,1806001728584532012),(251,497711744852354372390789259284),(254,2150185509078721687468452836917285),(256,7268845915344198598789),(257,102266259734690),(265,32038969464750270505459718),(268,626472621802443050006893428761),(269,906210496653181138927253831743),(277,77682819084262886472065177),(284,127006345150599),(285,7674620241769743351944),(286,1148536116574019782),(288,801732003203874848),(291,77380587575316033448673452),(298,980486898419940586668629180448),(304,1148554809681043657),(305,1450128),(306,125357748822163),(310,1459221259950268420),(320,905324690440110213),(322,140202833797330),(324,572019281995980887),(328,626468994951359375908892221589),(329,16912310325),(336,9408961004756541432034),(351,32038858743756181790359570),(352,77380661434361466324426914),(353,7584096309),(354,34156065577763949670203398),(357,14430011540),(358,8191336241416805433486),(360,124258908332187),(361,563017031214342189),(362,123709756670112),(369,8560320695475333660825),(380,1013430876330262673),(381,16912982196),(383,8302025738899525206166),(389,140200551743650),(390,9445881505701738938530),(395,968378385436033177),(399,9932873797),(402,548888),(404,17114095769),(405,463918595811434566),(406,563012082607071292),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(414,1787970838340345860),(415,12027664488512367419431),(417,9335097462319832735945),(424,9335183030162929844424),(427,508963389319012425),(429,1143996227424518168),(432,89160972718468832499482630),(433,12027736546106405347334),(434,13503584177088541343790),(436,9187519001181518635156),(442,999917328668999815),(445,963883583378350214),(446,1035941177416278150),(447,1035945575865442438),(455,314470926044037347571124420640),(456,136904567234713),(466,120410550632592),(467,1576329145255452749),(468,1153060607929073883),(470,434193),(471,15053020595190753755202),(473,923326993851793540),(475,932334193106534532),(477,101166211080255),(478,986377388634980484),(479,62128917159968),(480,119860593524899),(483,418877101442646084),(485,51130847756321),(489,1040429379517546528),(490,16778936483),(494,1153060606586691772),(506,3726584616047455150086),(507,38387453479846891496267846),(509,1842030525603495980),(510,572019280922140745),(514,12818284592),(519,896320791397974151),(520,9335065929422772306066),(525,128108407316679),(529,876624),(532,1117018609253163025),(535,633901772974231020957544013872),(544,8781690636507039613100),(564,1148557008368713909),(570,4482944898286544998339881313919108),(578,441403896880578610),(579,968382232652865668),(580,65894390187793823386845316),(581,8388976672),(586,120953057542197),(587,14698111124),(600,68725986664473),(604,77380587521257993372172340),(612,119688342092277903713206338),(616,999912927468396679),(633,9150440844006081462392),(637,62129319985199),(651,7583735833),(656,14610384314611676856352),(658,15436906723),(666,138550545088544),(669,876592),(681,9335169523762027266236),(685,8389001241),(686,11953940563712092479558),(690,1121527164602867913),(700,6641516992599805034512),(701,9408965499552088817744),(704,123709152665796),(706,17614096554156082120646062487361650708),(707,62128782958640),(708,6789077419549272883263),(709,9445872501804441051189),(716,8523301069145355100184),(717,563005485335814217),(719,13429734148748914294828),(720,123615875104352918053109764),(721,307042076882518952194490089516),(725,277332120402588641210264829996),(726,138554371768524),(727,8449622215535994978509),(728,138554371571884),(737,53332421566496),(738,1012661249297635031498182885401),(739,13503584176538181550126),(740,1143998428126150782),(745,131407076245678),(746,139654017433774),(765,6789077393707863810068),(777,37783470270965980770877486),(779,69823015288879),(785,1144052860663316666),(792,68915560935102387431063700),(795,76775312869141393310072998),(798,16846266557),(800,68723033915437),(803,1130521714037350462),(807,13758783636),(809,30226355566146064090341384),(811,20771337609743961784381291635606388761),(814,572019281391763503),(816,1157563659545428159),(821,9445881521098660233422),(834,1751936540138848260),(835,53332622934041),(836,1769950938648330244),(837,1787965337157812228),(838,9334863232799689334808),(839,277331515939669825596911108140),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(843,7748447747163028619411),(844,37389040472561365600772690234596360231),(845,508967237811183693),(846,1463706163987136516),(847,7932789082711437377662),(848,120960709066900),(849,108099036648620036),(850,2271899778577775274351287710793772),(851,1143998427991883828),(852,5387097861545668345888),(853,9187519006130528878756),(854,1062975420302393508),(856,828761839386173448),(858,3350821),(859,309519165997576282116886855726),(860,3252519),(861,55528558632965),(863,14765670469),(865,14352044320389790793794),(866,1783483730447679532),(867,90717293191193),(868,1819512527466643500),(869,14765711508),(873,65894242622850079749456006),(874,17114833121),(876,222108462825521),(877,3252549),(878,3318085),(882,11140505625),(883,3318087),(884,463918595274473497),(885,14942340130748496445506),(887,14610298737421724516418),(888,3187055),(889,981902380337037398),(890,3318097),(893,1026900988382969956),(894,900800198816596040),(895,4649056922773817245740),(897,311992929976338370547801489474),(898,1134987379439861884),(900,1143994578694602878),(901,80273342496880),(902,6778363912),(905,963850593599782998),(906,32038969460250519638540294),(908,1035908187637710950),(911,684627416702812184),(912,1008886589873487968),(913,810728206269186100),(918,59380406329364),(924,1012666085185398941849200246788),(931,16913375373),(932,1031448572636463213),(939,68726724976693),(946,8449491581455825870908),(950,68725651120160),(954,1062975421309026341),(955,2150098844208105591415719610859524),(959,999887088206897294),(962,55529901097013),(969,15436406927),(975,9335065921724982919302),(977,7583793177),(979,262463237818372264577114210310),(981,8412544059460740612233),(983,1117012568181407864),(985,8486502177488483123350),(986,887298197302730884),(988,1116976830361927800),(990,1116972980930379896),(994,1153061709319733421),(1009,572025878461669447),(1030,17614198003342906389431285462293594116),(1036,68727664844845),(1038,9445872513899271258316),(1042,572019281996005414),(1049,463922444504809545),(1050,463924093772251215),(1051,104465954152598),(1052,69827377741886),(1053,463922444504735766),(1054,563003286044123168),(1055,563017031214735452),(1057,572019281995808830),(1058,1153061708313116883),(1059,1013432525396541492),(1061,16846127252),(1063,55616491349509745386070151),(1064,122060220809369),(1065,136901815607429),(1066,1013428127551529110),(1067,115462211281029),(1068,32988906012697),(1069,31133308234815860010696708),(1070,14631198875),(1071,71334740735372763992096820),(1072,6789122479188200521764),(1073,60480052568134),(1074,120960373399705),(1075,12950091770787864870978),(1077,828750302634442788),(1078,9408979012007419617453),(1079,140204713124072),(1080,17114521750),(1081,810730404755193908),(1082,140200082030742),(1083,8596867351469420511256),(1084,1040449725517078678),(1085,123709488251033),(1086,47830903496711),(1087,1153060608130424980),(1088,123709152665801),(1089,15089828501747556081673),(1090,7583809596),(1091,120960038019220),(1092,626473224678613065226743316512),(1093,9371635122109512187924),(1094,140202162569366),(1095,905331839077220404),(1097,262470492037476332793191841836),(1098,103366442524819),(1099,896315842521899142),(1101,17114521753),(1102,118211594494087),(1105,1148557009912398008),(1106,9445872497398072647700),(1107,69825498669118),(1108,116010826121366),(1109,454896551270187013),(1110,140204712927420),(1112,572019281996005438),(1114,84122774044758),(1115,12349366422),(1116,1044961022799282309),(1117,3557179412),(1118,4026794001),(1120,68727664771125),(1121,68727664812085),(1123,55529364168724),(1124,6778429460),(1125,13540387581146570522690),(1127,40134322102294),(1131,125908175454341),(1132,14899929238),(1133,69827377725500),(1134,136901613223960),(1135,16779067539),(1136,2271904730338006202848682145497134),(1137,9482765988852080984242),(1138,11073355814),(1139,55529364168754),(1140,17114243225),(1141,1044961022799585444),(1142,108307264643142),(1143,140204511707358),(1145,14094467165),(1146,68723033915428),(1147,16712007861),(1148,68725651243059),(1150,508960090515644448),(1153,8389001248),(1154,3557163040),(1156,1153061709319880926),(1157,136904768397465),(1158,262474420603587145679784525828),(1159,9298203974172413624516),(1160,1139514621721690274),(1161,55528894365734),(1162,130299711848496),(1163,115461875466333),(1165,1040442024908693639),(1166,77077212210567736413929542),(1167,68725986951200),(1168,68727664902197),(1169,591804860204249767501827850386),(1170,9298203974172413624453),(1171,563012082606932016),(1172,563012082606768164),(1173,101167217803412),(1174,7584186448),(1175,87971199090824),(1177,56631627382837),(1178,12148031641),(1179,137454121795771),(1180,9408668237791386419350),(1181,1139534965237235890),(1182,125907571515539),(1183,508960090381426720),(1184,136901949800601),(1185,1148555905367113890),(1186,68723033899040),(1187,7583612936),(1188,62126433706001),(1190,508960089106333721),(1191,43985364631577),(1192,896278454763855897),(1193,68727664943149),(1194,29139205824520),(1195,68727060471840),(1196,62128917299217),(1197,40136872591385),(1198,38387896282777701094899756),(1199,83015275585556),(1200,103366442524836),(1201,136901345706132),(1202,436899746289025041),(1203,9298019301845659697300),(1204,12080947341),(1205,563009333827764284),(1206,9482747975546707083364),(1207,1157565308677881968),(1208,1157562001888608368),(1210,311994441502579288907440308268),(1211,828761849185280148),(1212,53332622835737),(1213,900799097895395409),(1214,136901815607460),(1215,136901949825174),(1217,69825297104947),(1218,69827176046639),(1219,1153061709319880894),(1220,9372085527155850346583),(1221,1008890439170834528),(1223,563000534983155732),(1224,98410317651988),(1225,1013430876867526816),(1226,68723033915417),(1227,563000534983155737),(1228,68725986730009),(1230,900781500272943126),(1231,121502545084448),(1232,29139205824534),(1233,69827377766453),(1234,572010485164728352),(1235,68009087922303205003894919),(1236,53331213328409),(1237,125908846542981),(1238,7583793184),(1239,40135395950617),(1240,40135731445785),(1241,40134322102292),(1242,6641264766281727770656),(1243,8389492828),(1245,8302025743298712887456),(1246,67623992074260),(1247,130299712094256),(1248,8560226109437798293637),(1249,4026925081),(1250,2048766033420227578026672261546020),(1251,8486403092793753395252),(1252,60480052420678),(1253,495452589698629654),(1254,2147688453),(1255,68009493737153780857798792),(1256,9408843893572164288564),(1257,631419243840446821342454792354),(1258,1013428127752904902),(1260,14430027926),(1261,549710364806472495737670254724),(1262,140754603163873),(1263,6510313552),(1265,60480052568102),(1266,136904567234744),(1267,314470321470415540720478142508),(1268,109413756452999),(1270,139654017376430),(1271,9999818777),(1273,1071984270167023791),(1274,136904701452472),(1275,8486470663287348805785),(1276,8486452634593711538310),(1278,572019281996062758),(1279,6789217068524942598277),(1280,67627347927110),(1281,828761849185206425),(1282,9445746396615486808224),(1283,53331213099028),(1284,69827377872990),(1285,563017031214735420),(1286,70428452356703584194543766),(1288,828750302635278469),(1289,115458654150789),(1290,13154549853),(1291,136904701681848),(1292,846777897163571353),(1294,508963389520404559),(1295,1040435979876712623),(1296,116011832107030),(1297,1153060608667295932),(1299,846777897163235461),(1301,115461875736729),(1302,572025879736934494),(1303,1022418282630906004),(1304,118210654806169),(1305,69827377856604),(1307,1040432680938946695),(1308,495452589698654246),(1309,138551150108844),(1311,131403989008559),(1313,101167217893526),(1314,572019281995890736),(1315,4685981958109867147281),(1317,801723201272283144),(1318,6788973838407111000151),(1319,572019282331623472),(1320,1148555356684542047),(1321,1179697),(1322,77681785940469776760602760),(1323,77078171616917000564146296),(1324,56631627399206),(1325,463926292795432998),(1326,1139540462862303355),(1327,11879694501),(1328,77380661434328480975593634),(1329,110513268105363),(1330,136901949825159),(1331,47834259030023),(1332,139103322128532),(1333,101165808427156),(1334,9445872504553489531099),(1335,69827377872958),(1336,138553900974141),(1337,138551887462461),(1338,1035926878865449012),(1339,15302172813),(1340,14765744324),(1341,70125113858433385780805764),(1342,8117382633035467374724),(1343,1153060608130384051),(1344,1148557008503054546),(1345,810732055700734004),(1347,16980336836),(1348,563012082338275353),(1349,563012082606768181),(1350,9261305965378909757502),(1351,508960090381426713),(1352,12683968544),(1353,846777897163571333),(1354,68725651243067),(1355,563009333827960868),(1356,508960089106317320),(1357,123707407409300),(1359,62128917020697),(1363,7674638256168252833801),(1364,123314603042287727034376258),(1366,138003139313814),(1367,314468809722737116885402304516),(1369,7584178224),(1370,6789090952341408063624),(1371,3173137230899041058820),(1372,43985364615193),(1373,307042076661112988414421516332),(1374,69825498669088),(1375,7674777890300112208007),(1377,131399223476272),(1380,107),(1381,125906229338245),(1382,9297974246605583335548),(1383,127008023060630),(1384,139102315454665),(1387,14899929298),(1388,2089175),(1389,122602056712224),(1390,120960373399685),(1391,1823994134646661126),(1392,572019281996038214),(1393,572019281996062790),(1395,8389361723),(1396,1144034165945630846),(1397,14429438064),(1398,81915763957768),(1399,572019282331623504),(1400,563012082607079492),(1401,138553766846531),(1402,16912310332),(1403,851250156950921317),(1404,103366241058964),(1405,32038969460250520578064390),(1407,8389484636),(1408,4169455106350230503456),(1410,109406776270856),(1412,59380406067205),(1413,2271892347914856037619194541916176),(1414,55528357306373),(1416,127008492937417),(1417,110511187460241),(1419,999917316923924500),(1420,9408965499558397796542),(1421,572024229395554336),(1423,83569393704984),(1424,11073355784),(1425,598083),(1429,68726255394893),(1432,463926291117498400),(1433,59380540940324),(1434,463924644064911433),(1436,1459210814321369092),(1439,55531578957860),(1441,118210252128422),(1443,4161232928),(1444,108312969494662),(1445,8523702366),(1446,2550308869),(1447,1026940575633997924),(1449,2576128491365168170659189658861612),(1451,118210788319255),(1452,32040297616812779986280454),(1453,1153060607593316540),(1454,56631627382820),(1455,14905541230839514759200),(1456,563017029805285453),(1457,76776087835070967634657461),(1458,1026936177184374916),(1459,14905541230839514701856),(1460,138553499295951),(1461,1121521664158769324),(1463,121502545199136),(1464,121504558719084),(1465,262470492037476336092465086468),(1466,68725987065888),(1467,1148557009912430780),(1468,122408425186410819356295234),(1469,436900846203641888),(1470,13503584177088541343783),(1471,136901345706117),(1472,90717292797969),(1473,119860593524848),(1474,8389115936),(1475,118210990350469),(1476,68726725247067),(1478,118211594543302),(1479,118211594543305),(1480,1044949476249747589),(1481,115461875736723),(1482,68723436593188),(1483,131407076245695),(1484,1144052860663341242),(1486,8523395679379461947524),(1487,9371914346387263750270),(1488,52292129844532700460974216),(1489,68727060865104),(1490,9408979025202096021666),(1491,127005942497455),(1492,1144052860529148088),(1494,52232104517700),(1497,936859236700397701),(1498,9150566960191495512184),(1499,140202431144134),(1500,68725651431484),(1501,1076486768202145926),(1502,1076488417469587590),(1504,68725987065881),(1505,56627264954375),(1506,515044718053547161498277707908),(1507,1153045213558153369),(1508,139104932864184),(1509,140204444491960),(1510,1035950524204638342),(1511,563012083211083824),(1512,1157548812446998676),(1513,122601385640006),(1514,139103322013844),(1515,6789217058628868055173),(1516,4665486586532983400160371099746452),(1518,334282198171267017205831082004),(1519,828760198239912071),(1520,968375085223190663),(1521,63778253305456582278062212),(1522,508960090381033489),(1523,8486470663288422318214),(1524,1035946125218201747),(1525,101165338599559),(1526,128106326491301),(1527,828750302635262087),(1528,125356473524356),(1529,8412544059460740612228),(1530,9335178527112722612397),(1531,572025879736918108),(1532,1121526065091354820),(1534,1121523316177813639),(1535,1035932380249342126),(1536,104465953898535),(1537,9187519006122944766025),(1540,563012082741321796),(1541,463918595744276488),(1542,14765711556),(1543,125908847050953),(1544,14430027911),(1545,101167016239143),(1546,1126026915805282482),(1547,68727060865077),(1548,14765670533),(1549,53332488618009),(1550,53329870921750),(1551,77380587498732844852559966),(1552,1013431976714698897),(1553,69827377520690),(1554,7416419867933875028103),(1556,1013431976714305617),(1558,15053034108739421585474),(1559,9445881514501254799550),(1561,8523849820),(1563,8707908163813707776172),(1565,8560320690527531335812),(1566,8449514099453962723388),(1567,9408879933364501004454),(1568,125908175888532),(1571,118211594543254),(1572,905307647808536721),(1574,1148557009912316094),(1575,140754200355017),(1576,123153825849411),(1577,14094540948),(1578,4161011729),(1579,131398552535110),(1580,15101255833),(1581,140754200355045),(1582,4612235519709502054470),(1583,123708817047700),(1584,140204444549345),(1585,1153061707440586897),(1586,14899929286),(1587,122060220809351),(1588,130307430326444),(1589,14899929223),(1592,1153045214430617801),(1593,9445872513349582594196),(1595,81917643235378),(1596,77682818845547915690320020),(1598,139102650998985),(1599,1153060607593439420),(1600,9664184337),(1601,8560329692229227577479),(1602,138003609215111),(1603,8389115929),(1604,140204713124024),(1605,125908846977172),(1606,1031445274437263513),(1607,4026925073),(1608,4160954385),(1609,905324690909896839),(1610,137454121869490),(1612,1153061706366836926),(1613,633901773121827541579378098328),(1614,68723637878816),(1616,1153045213625295008),(1617,8389533728),(1619,62129789542417),(1620,138554371571901),(1621,122060489285767),(1622,981897982155882520),(1623,7584202832),(1624,999887088542466111),(1625,1040449724912705683),(1627,1044961021591625926),(1628,6509994032),(1629,6510067772),(1630,64987400661665223802036359),(1631,137452779569315),(1632,1035949974515990728),(1634,125908847091913),(1635,97867676172351),(1636,122060489285782),(1638,14899929241),(1639,12818227248),(1640,68725986951193),(1642,68726725247029),(1644,140199679279254),(1645,99516138307731),(1648,139103322128580),(1649,140204713017569),(1650,887310291930628229),(1651,1013429776953188487),(1652,9445881522748464136354),(1653,77380587633858430155210914),(1655,572013783632502857),(1656,122060220711065),(1657,8449626711987856973988),(1659,118211594469529),(1660,121504558719036),(1661,8389402718),(1662,563012082607030308),(1666,950360688592978068),(1667,125908511432852),(1668,1044961021792952484),(1669,66498668594120055833378948),(1671,65894242622850078675615876),(1672,490936345016475718),(1673,4649079464411789738028),(1674,1004372544080191591),(1675,140754199945369),(1676,4686036006804967399511),(1677,572025879535558743),(1678,1677885457),(1679,70126220951341722898841734),(1680,1031445275041407124),(1681,8560320698774741164228),(1682,139104932864153),(1683,4169428084752130842649),(1687,1153045214430617760),(1688,572010485164728345),(1689,53330340872217),(1690,77380587633862830148174024),(1692,55528894382100),(1694,17181909173),(1695,47833453633555),(1696,463918595274121235),(1697,1049450876786745509),(1699,495452590436966473),(1700,495452590638293065),(1701,97867676196927),(1702,66496380738436621734060102),(1705,9371914347487110922366),(1707,463918595878494230),(1708,8117513257767505510534),(1710,53332488618001),(1711,68726725287996),(1712,9482775003198496850098),(1713,563012082741321764),(1714,1148555359436914863),(1715,109957673000977),(1718,69826371084375),(1719,2576128491667288936085707345477676),(1720,9297974255951700541564),(1722,124809335308436),(1723,53332622811168),(1724,12876304794493026664514),(1726,463924642588180487),(1727,1026938368556441637),(1728,9298059812248247607377),(1730,1319590975911280644),(1731,508967237542551600),(1732,1008926177124515936),(1734,14899929235),(1735,945868635180155013),(1736,222108462850094),(1738,572024230469533775),(1739,423386199232208969),(1740,12685050031),(1742,119687567288493311217205314),(1743,906210496653181138926179958844),(1744,101167217688724),(1746,120959769190533),(1747,990906280721301637),(1748,990907379897245829),(1749,572025879736934462),(1750,55528894365704),(1751,454903698095996953),(1752,436891499951816712),(1753,508950742586228783),(1754,56631426015279),(1755,262474119257666047147497807878),(1756,828750302635253896),(1757,68726724984891),(1759,309519165997544756919495245870),(1760,8486358059002610696326),(1762,68726725271643),(1763,1010196855158174857030877593632),(1764,15089828501747556081668),(1765,1062975421308764293),(1766,1324114368560160774),(1767,15101255830),(1768,99517749035161),(1769,12148048025),(1770,139103322169540),(1771,139103322169477),(1772,1843415),(1773,2150158270771006118243477641109550),(1774,9408681745291330994326),(1775,55531914371117),(1776,68723637919792),(1777,743162665576996924),(1779,53330475089945),(1780,14832099453),(1781,8302034746646522224765),(1782,29140279427077),(1783,32989308690452),(1785,12683968537),(1786,563017031214809165),(1787,40135395934233),(1791,1035941177416278183),(1792,90713736257586),(1793,279808000370424893023302664236),(1795,17181909145),(1797,563012082741321781),(1798,62128917037081),(1799,69827377856572),(1800,7583735840),(1801,90713736257556),(1802,4685981958111746515017),(1803,1819524075560099884),(1804,495452590168531017),(1805,9298167939327006965956),(1806,10773348927598967717892),(1808,62129655382033),(1810,3557064724),(1813,76169742915970285777748092),(1814,88255274414896243519307780),(1815,8389492795),(1816,925803),(1817,4899151892),(1819,1130473333042503774),(1820,1044962122311188615),(1821,3221397509),(1822,1135008823070654488),(1823,3557138452),(1824,9335083949869669654692),(1825,584376917884791655969253130412),(1827,76473007717346079250292900),(1828,68726725247027),(1830,77078245372382394145046678),(1833,8707894651363544957069),(1835,12752191651),(1836,47833655312391),(1837,1008875592206417944),(1838,76473118411324069168709764),(1839,6241632277),(1840,108099036849946628),(1841,1134991228871409788),(1842,855785094336774152),(1843,981897982156111924),(1844,104465954029703),(1847,9298172442926566744188),(1850,360328107061862407),(1851,1139533865859792992),(1852,67623992074276),(1854,563000534983155748),(1856,9408965503957450621081),(1857,68723637968928),(1858,563012082606833700),(1859,140200082030615),(1860,12819202210),(1862,508963388110798895),(1863,62125964001297),(1865,6641507992001781465140),(1867,123155436830816),(1868,29140078297108),(1871,69827176136751),(1873,1148554809681158351),(1874,140199679279127),(1875,136349576364152),(1876,9187491942746289111164),(1877,9150598490336890331256),(1878,1117016417612955768),(1879,1148554259388268664),(1880,9298203974172413362340),(1883,572024230469533743),(1884,1677901844),(1885,62129655373872),(1887,981896882443313287),(1888,70126184003803232857030790),(1889,7342632901535245418628),(1890,138548599619708),(1891,127005539819670),(1892,828760199112368275),(1893,900804048248143944),(1894,140204444106905),(1895,262474421489161483201370275844),(1897,62128917037073),(1898,5132068674705365723200650558799992),(1899,1677885448),(1900,589329282504815960586917822598),(1901,12685025454),(1902,77380661434350473959612578),(1904,572019281995833361),(1905,1153061709319626942),(1906,279806489176243379088530898952),(1907,1076464776895651990),(1908,140754200338633),(1910,103915929772164),(1912,125356406513813),(1914,981897982156275784),(1915,9445881522747927412910),(1918,136899936329864),(1919,9150598493085132955768),(1920,136899936329876),(1921,12684501024),(1923,9445746397716005118153),(1925,76473081297118853446950937),(1928,9445872513899271258321),(1929,2515298598551167508531403343544364),(1931,508967235931922441),(1932,69827176570927),(1933,1148545463832322223),(1936,40135395950599),(1939,1139547610426384585),(1940,18777495598732707600222072009180463110),(1942,9372067513853228646472),(1944,138001461330070),(1945,8560226109437932413063),(1946,127005942448278),(1947,508967235126427693),(1948,1842034377115516977),(1949,8191286718314249896081),(1952,801735302813335702),(1955,9150485846462619131924),(1956,1076422439858675760),(1957,53327991832584),(1959,76473745614135025456455860),(1960,9445872501804106473676),(1961,29139474219027),(1962,2576145826152753919770855920050196),(1964,391830761445163027),(1965,7379508330746551148564),(1966,14905541226988136923168),(1968,131399223615561),(1969,139104932921569),(1971,1148557009844371552),(1974,62127306211353),(1976,120959433744517),(1977,1044961022799741061),(1980,8301967182756507205777),(1981,127008962584740),(1982,1139536614974398628),(1983,9335070435773796221080),(1984,810731505945059460),(1985,116011228774550),(1987,4899242001),(1988,62129185398792),(1989,125908712800453),(1990,76473081297118850762317849),(1991,53330475188249),(1993,125908243038405),(1994,1148557008301531284),(1997,9408915964911775596741),(1999,1139532215585505332),(2000,9445746397716005101769),(2001,3556974614),(2003,9445872504553489572028),(2005,9445872513349582594236),(2008,32039854985043497655418929),(2009,1035911484024823841),(2011,53331481927712),(2014,4685981958111276752969),(2017,810731502320386081),(2020,138001461198887),(2022,8264943077023875334207),(2025,140198001115188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c2fc87750505 0x12742c68c8b181e 0x1b061a2862f0c5a 0x1b360d181a70ac5) (w 0x1e22367c76906da 0x82c0f146e1800a 0x159a376c1ad1666 0x3ac237cc1a70346)) (q (w 0x189460b876f0ad2 0x1de40d381a103e6 0xf5622583d48e03 0x1dec15a8107116d) (w 0x1cae33a8ef68e4f 0x27b2393c7270e85 0x69c2b0856303f2 0x18641ea47378346))) (q (q (w 0x1438987370eeb 0x6c00b80110efa 0x1eb618083168e6f 0x33323d8c1a3034a) (w 0x109465747c189b6 0x1f443e0876a8fa3 0x6c00b80110dfa 0x1ec453787090ef2)) (q (w 0x69c0d185610b66 0x1cdc00d80170022 0x5c68f47378ee2 0x1cdc3e0c1a70346) (w 0xffc6f547378ee2 0x131c3b581910ace 0x69c0d18839097e 0x11b23f9c0050efa)))) (q (q (q (w 0xf1a3ffc4470902 0x1d8c7d843c7879a 0x176c2ae48018ee6 0xca438445db8b1e) (w 0x4400d80170653 0x202c6a587f29017 0x3b643b881a3034a 0x1dc40d381a30ed2)) (q (w 0x43c32347f3802e 0x6c008869f07aa 0x68c0d287ad002e 0x133e43384ce8d3f) (w 0x319234fc69f0fe5 0x1eb453747f389b6 0x1daa3d6c1a3034a 0x1c243f987790fa2))) (q (q (w 0x5c008801b0f5a 0x2a341ea47ad8b66 0x2ef43b887810346 0x1ec400b869f0e6e) (w 0x1bf43d6877d0eea 0x5c5de801b0022 0x32fa39bc7370d3e 0x150c7c5834b0c3e)) (q (w 0x68412d85df0b1a 0x184440047ad834e 0x163c50585df1b76 0x107c20b87ad0df6) (w 0x6c2e58779195e 0x1eb62d980170022 0x1eb43c08d4b14dd 0x1da4002877d05da))))) (q (q (q (q (w 0x1bf434f85b30e6e 0x4400d81a3034a 0x2f3a34fc771002e 0x1bec385873784b6) (w 0x5c008801b1ef6 0x1eb634f87710342 0x4438988b51119 0x1ec600280170036)) (q (w 0x1ec42ea840d19e1 0x1df4002871306da 0x6c0fc85b30f5a 0x1a7c3b880170022) (w 0x1be61b686f88f5b 0x1ec6232849d0c65 0x305c2c7876101de 0xe3437d877905da))) (q (q (w 0x1df42b085670ad6 0x1eb437c8769000a 0x69c0d187710d3e 0xe3600b80110036) (w 0x17a436081b10df5 0x3bc391827f0506 0x5c008801b01a6 0x6c45f887608d3f)) (q (w 0x1bec19b851f0a5e 0x18bc24e8c8b08ca 0x14be00b80110036 0x6940f982fd0531) (w 0x1be600281ff0342 0x1c8c61e88e70df5 0x1a7c29785e90df2 0x1df41c681a105da)))) (q (q (q (w 0x5c008801b000a 0x1a7e6e887608a5f 0x1be60d381a10a7d 0x3a0c3b581790d31) (w 0x279c25f84c70caa 0x16742e085bf16a6 0x1be437d8d4914b6 0x18b43ff83d10b1a)) (q (w 0x1dcc3b1860f11b6 0x143be82ed06b2 0xca4008801b002e 0xca6008801b002e) (w 0xd942ae84250e05 0x1bac361871b0dae 0x153c236823507f2 0x183c30883c71a8e))) (q (q (w 0x18b431985e50bce 0x1df41ac87730ec6 0x33643844365800a 0xc6c42d8655020e) (w 0x68c0d281df00de 0x150c19b8387008e 0x68417683650b1a 0xe341ac876f034e)) (q (w 0x14bc37e80050efa 0x5c00887430e4e 0x64428940478036 0x127427b84bf0ed6) (w 0x17942f5862f08da 0xcdc1c284130a96 0xbb41b2858d0a86 0x1df43b781a70342)))))) (q (q (q (q (q (w 0x2c2a0efc359000a 0x11b403a87ff09ee 0x153c2f285eb0c5e 0xcac0ef85d7008e) (w 0xcdc1c283870792 0x1dbc1b2858d0a86 0x1dcc3b181a70342 0x143be82ed06b2)) (q (w 0x1c9c1c6852f0dfa 0x1d0c00b80110036 0x11c2938574808f 0x6c29786fd0652) (w 0x151c30080170022 0x11e3938743071a 0x77e19b85290f61 0xc5a194c4ed0781))) (q (q (w 0x6943bc825b199e 0x4400d87130346 0x6840d2869f002e 0xd962d28542862f) (w 0xc5a1c6c5bf099d 0xca2023c743008e 0x109448f431789ce 0x13de25a8a048653)) (q (w 0x1de2297c56f11d5 0x186433945759ec2 0x1e042cec6710d06 0xc0425f85b30caa) (w 0x1c4c3ba87808d33 0x5c00d8011000a 0x1be65bc8e168d3f 0x19c238dc7730ec6)))) (q (q (q (w 0x1e0434f86830aea 0x177412b83d10e36 0x13d418086991b0e 0x62c47e84bf084a) (w 0x443de8047151e 0x11a12bc0170036 0x16d43e845759c1a 0x5746b086048bbb)) (q (w 0x1a6622581a7034a 0x15a438080030ec1 0x1a644f6469f808e 0x7e40d3815d0d9a) (w 0x1c8c0b587808d33 0x1df412d80030eea 0x1a642b4869f0df6 0x1dcc00b80110036))) (q (q (w 0x119c3b880470316 0x68c0d28b4282d7 0x5ac12b46998602 0x1dc0ea416b8aea) (w 0x1f042b486fb0d3f 0x4400d877102d6 0x95c0238381002e 0x349c023416b8aea)) (q (w 0x1a64389416b82d6 0x5c00d801102d6 0x3e2c2a1416b8aea 0xc5c23b42578b1a) (w 0x5ac3b38c7d06ce 0x4400287130896 0x207218bc0170036 0x12cc30d8cc50d02))))) (q (q (q (q (w 0x31f43ba83170782 0x1c4c0b5876709ea 0x6c00887bd000a 0xcfc2a54317802e) (w 0xcb43be433f8a9a 0xb5c14c43c1862e 0x6840d287610782 0xc7c29843c181a6)) (q (w 0x77c4b5431f952e 0x163c1e0831f04f6 0x9ee06983170efa 0xebc18fc49f1711) (w 0x348422288350e72 0x16342d883c307c6 0xd143b487190a86 0x37c06b8d071ef6))) (q (q (w 0x5c008801b03e6 0x1dcc3b181a70342 0x357a1e0c0d30efa 0x69c1a285430b1a) (w 0x69414c82d70efa 0x1dbc1e087610342 0x1d9c069804704f6 0x18aa13dc31702d6)) (q (w 0x17143b443c18e92 0x184466284191552 0x18ac1f185030bce 0x16342d884a902fe) (w 0x6840f983450a86 0x1d9c3b98763034e 0x1dbc18b877d02d6 0x8dc32b4531808e)))) (q (q (q (w 0xc845e782dd05d6 0xc0c5825b135a 0x1dcc3b1872d0ec2 0x14c42c780470a4e) (w 0x9ee18b877d04f6 0xc5e0d381a10a5d 0x1b3a297c8f704f5 0x2a7a298c56d0072)) (q (w 0x14c22a6c77d05da 0x5ac3b3856d0a5e 0x3d520b5c11f04f6 0x1c8c34c876901ba) (w 0x395c39582b30f02 0x15340b58e0d0602 0x7e400b80110036 0x11c13d87730ec6))) (q (q (w 0x7e612d855a82d7 0x3eaa13dc77d008e 0x19ec0a58c73051a 0x47c0798c728297) (w 0x19ec008801b008e 0x9ec5e483810296 0x21fa297c16b0ed6 0xe040a5852f01e6)) (q (w 0x11c08f80110036 0x1dac13d867b1792 0x162c391414b82d6 0x6c00b80110df6) (w 0x19ec0a58767062e 0x14be0b5876b04f6 0x12dc511824716b5 0x91c146852e848f))))))) (q (q (q (q (q (q (w 0x52c3b3831710fe 0x9ec33d8bc903e6 0x1e020a5c16b0ed6 0x1dac25b8775085e) (w 0x1ef4002871302d6 0x5c00d80110296 0x1a6418e427b84b6 0x14389804702fa)) (q (w 0x6c008814b0f7a 0xdcc2b14317802e 0x91c0ab8fa71f16 0x1dc418b82d71baa) (w 0x69c0d181f304f6 0x14389816b0ed6 0x6c008814b0f7a 0x26cc37e41a7802e))) (q (q (w 0x1ef40028713198a 0x5c00d80110296 0x5ac3b584b702fa 0x257c34c8646848f) (w 0x37541238c690c9a 0x7cc14c80d3096e 0x1438981a1034a 0x52c3de86770f02)) (q (w 0x1dac0d3804702fa 0x4400d801702d6 0x141ea871282d7 0x18e400b801b0022) (w 0x52c3de81a702d6 0x52e008801b002e 0xbf20b5c4af0a29 0x69e0f981ff0296)))) (q (q (q (w 0xa6407781f90e3d 0x1df40d381a1034a 0x5c00d80110296 0x11c0d186e48297) (w 0x6c008814b0e46 0x46c23d4011802e 0x5e00883330662 0x158c2af82430ba9)) (q (w 0xbc44de86c08297 0x28520d0cc4101a6 0x1cb454b81a381a6 0x68437d858f0362) (w 0x6860088333065e 0x7a0d2c56f121d 0x392469c41a7887e 0x18940d286fb0b1e))) (q (q (w 0x118406983b3066a 0xcbc199845d093a 0x15bc72e41f38022 0x7cc38288c9169e) (w 0xcbc19a846101a6 0xecc1db82790666 0x1c120f9c011077a 0x7cc3de80050342)) (q (w 0xecc1db80170de6 0xef477a8011077a 0x68600883b3076e 0x44199832f08b9) (w 0x1c40d3839883e7 0x34c25e8ed700c6 0xef451584610e3e 0xccc1d98331065e))))) (q (q (q (q (w 0x18940d087231dea 0x441de83b3076e 0xef477a8333181e 0x69e00883b3076e) (w 0x20fc306826f0bfd 0xccc19a81a70df6 0x23cc0d087230022 0x69e0088333065e)) (q (w 0x7fe13788e31a79 0x1c1400287af08ba 0xccc1978335034e 0xedc1de80170de6) (w 0x68439180110766 0x188c0fd8bfe8343 0x34f45e585ff0cc2 0xcd42a382b304de))) (q (q (w 0x2f2c5b185fe834f 0x1c64159826f142e 0xccc19a8ce1034e 0x69e00883bd065e) (w 0x52a121c17f0651 0x91e04784690ad2 0xcd412382430e09 0x28ac38f83810662)) (q (w 0x1bcc0d0832f0666 0xedc0d38d89002e 0x91e00883bd0766 0x10941238c0b0e31) (w 0x1c7c03b81a71b12 0x1bcc199832f1456 0xef41d983b7002e 0x150a0d3c1a10022)))) (q (q (q (w 0x9ee0e182478b62 0x4c444284e31961 0x11840798bcb0256 0x2d3c13d81f5028e) (w 0x1c8c38282f11516 0xecc0d38ce1076e 0xcbc19983bd066a 0x236c384412b8022)) (q (w 0x127438282f10256 0xccc197845d19c2 0x4ae0d387230022 0x1bec0478c170e09) (w 0x27438c814b0ad2 0xe0419883350e12 0x5c37981a70e46 0xecc1db812b1b12))) (q (q (w 0x51e0d08011077a 0x386a13dc94d0e3d 0x4ac199832f0c4a 0xc5e00883bd0766) (w 0x1c641ac8e0704f5 0x23c33a8e5d0ad2 0x36240a383170e0a 0xcbc19a81a70256)) (q (w 0xecc1db80170de6 0x6841c08011077a 0x127417889968257 0x3adc44941479a16) (w 0x12ac25182e105e6 0x9ee0be8126834f 0x72418982af01ea 0x68403b825b135e)))))) (q (q (q (q (q (w 0x1c8a18bc71f04de 0xccc1978317028e 0x5c37980050e0a 0x441de83b3076e) (w 0x51e38f812b0f7a 0xcbc4f78de908c5 0x1c240d0871f0666 0x1ef40028705028e)) (q (w 0xedc00b86f30256 0x51e00883bd0766 0x1c8c0f9849d1181 0x1c14199832f1456) (w 0xedc00b86f3000a 0x1ef400883bd0766 0x150a0f9c1470256 0x16342c78b4f1c02))) (q (q (w 0xcbc19a82f10c66 0x5c37980050e0a 0x441de83b3076e 0x7cc2f4812b0f7a) (w 0xc5c5158722862f 0x440a38333065e 0xcbc1998917062f 0x56c3918c770022)) (q (w 0x17a418b849d0c52 0x14382814703e6 0x5c379812b0f7a 0xcbc1db83b30666) (w 0x1342095c011077a 0x319a0a3c4e10322 0x126400e415b89a6 0x7ce29183730bfe)))) (q (q (q (w 0x7040b68ca915f1 0x18f42a143178a46 0x113476a43358516 0xa2c0f084630bea) (w 0xb421eac039051e 0xf52217ccdb089e 0x80c22085cf1f16 0x13463bd861d0c36)) (q (w 0x19242e584b70d01 0x14e429b83d50c9a 0x1ef40eb85670ac6 0x70429184d111be) (w 0x13ca1eac28b037a 0x75c268c77b1d12 0x3252279c1c10f7a 0x348c487452f8c3e))) (q (q (w 0x37340dc4531872e 0x1a1434886af0d7a 0x49c025802701ee 0x1dc4d781e90252) (w 0x16ec504402784b6 0x1974364454d8b0e 0x3b423045759c2e 0x36540d38a0a8b17)) (q (w 0x69e2c7860f1466 0x171628f8db51661 0x1182314c9ad1055 0x239a31ccc531a86) (w 0x63445e463d91f2 0x191e2f2862e831b 0x192621b843d15d1 0x21fa32bc0d51eb1))))) (q (q (q (q (w 0x172409d465d98e6 0xfc29c822b072a 0xadc68b890b18f2 0x20ac74288088457) (w 0x182c51583370a72 0xadc0d48a190bfa 0x19fa330c22b1062 0x2fcc4ff86998a1a)) (q (w 0xa1c68b822b056e 0x1a645f742878cc2 0x58234cc44f0e12 0x70434c8a2b17da) (w 0x345c11582b7050e 0x182a115c661043a 0x874115846517da 0x1e6c35382b70cc2))) (q (q (w 0x128c2558892843b 0x20c2115c2e105e6 0x5f431442878652 0x233a170c2d70ebe) (w 0x1294281466181ea 0x1a9e5ae88148d33 0x1e6a35ec25b03c5 0xc0470646c18566)) (q (w 0x214c3848a651056 0xb8436088950ebe 0xb86417879b043a 0x27d42c78b331029) (w 0x96c6fb87d91e5a 0xacc5e488311056 0xb843fd88f70352 0x20bc3cd821d0ebe)))) (q (q (q (w 0xfc29c81c6843b 0x14e61a281c685c3 0x1b0606e82f10505 0x384a366c9ad12e1) (w 0x1b3e3af80dd05ca 0x14e622e8c190a71 0xb842b78ef108c9 0x1b9601f8f7085c3)) (q (w 0xb8437ec3451875 0xb8637281c70a72 0x19fc31282e50d99 0x4fc304817909ea) (w 0x310229cc0ed0062 0x1f6479686cd8dfa 0x2f7c4fc46fd8a4e 0x17240b086390bfa))) (q (q (w 0x285c3c086fd0702 0x14e613c8539038e 0x389237ec18f0e81 0x14e60d4853901a6) (w 0x632380c4e71991 0xad429c471985ca 0xc452a86e48a73 0x644430471b81da)) (q (w 0x20ac12d871b0b92 0x1fec0d48e07056a 0x96c6f045398a72 0x20bc29c86ce8e4f) (w 0x1b3e0898b9e8a73 0xfc395c03b08c1 0x8723a1c44b0e73 0x1b3c42a421d8a72)))))))) (q (q (q (q (q (q (q (w 0x112c44084af15d2 0x3e2c2c08ae88a73 0x160622584d909a6 0x5fc0fb8b570245) (w 0x24f444e870883ef 0x341c01d844b0ebe 0x12ec17888308ec7 0x227438480c308ea)) (q (w 0x34c22587810506 0x1c241b781f688eb 0x1fec23a879b01d2 0xd140d487630a72) (w 0x341c01d80d3198a 0x7dc71987d883ef 0x34c445875f01a6 0x160423c44758352))) (q (q (w 0x11d4230803f1aa6 0x109c37e45398896 0x127409b81790a06 0x118401f8d5308be) (w 0x7dc23a87d90896 0x20aa213c5390ff6 0x112c23083371532 0x1fec0fb84750fb2)) (q (w 0x109e21380630a72 0x11ec24684071f15 0x11da29cc44b173a 0x1b3a37ec55f081a) (w 0x11d42258461007e 0x11f41a9895a8ec7 0x12740bf84ff097e 0x103423e476f866e)))) (q (q (q (w 0x1dbc3ec47718812 0x1d8c0fb84270ebe 0x11d4225846108be 0x1fec2c088d883ef) (w 0x49a0fbc76303ee 0x2752213c0670096 0x12bc009447586e6 0x1b3a2c0c6e5096a)) (q (w 0x1a9a367c44b0e72 0x28c45b2833710f2 0x9e4001835b0ebe 0x112c23381a9038e) (w 0x1d0c0fb86cf1012 0x1cae225872a86b7 0x2ba438484d906e9 0x118425a84af01d2))) (q (q (w 0x112c39581c708ba 0x1e045ce86a686eb 0xcdc40481a909ba 0xd6c3fd8375007e) (w 0x2e4a0fbc1f70d9e 0x165c319435b889e 0x96c41542f385e6 0xc7411786fe86eb)) (q (w 0xbb441846a78646 0x8740fb87eb000a 0x11b21bac3751386 0xf2421883ed07de) (w 0xe2453b8aa68d9f 0x224c2cf83550a4e 0x2f12395c3fb0e22 0xe2c0e081bd00c6))))) (q (q (q (q (w 0xf0c2cd83cf1012 0x1b6437a86cf0e56 0x18cc2f286110f36 0x18bc73e8bb915ce) (w 0x92c0d487c31046 0x9643a08253049a 0x20c417686288497 0x8740fb87eb000a)) (q (w 0x12bc324824a84a7 0x7a422f825b093a 0x1f64384844f01ce 0x18c018808700f6) (w 0x1441882ed0352 0xdc049424b8ff6 0x26c05b80b1042a 0x12d42578ae90c92))) (q (q (w 0x70c04a8ba08127 0x39c077870912d2 0x24c37285c9026e 0x6143a087fb0496) (w 0x7dc3f5821d0302 0x94c0bc83750ebe 0x2de1e2826c8127 0x191a0fbc2ed191d)) (q (w 0x375c7c0421d893a 0x3322125c44b14d2 0x148c355425389a6 0xf3e2738f8a86eb) (w 0x162a2cdc05f073d 0x17e42a0458b868e 0x17261a2856f1882 0x18a622780e908bd)))) (q (q (q (w 0x802323c4dd13b5 0x80660c84610a1a 0x1ec1808c810e7d 0x3aa402d813d055a) (w 0x2f2407680e70e0a 0x4fa324ca9b0322 0x18e450146ab8322 0x4fc19783950196)) (q (w 0x28ac286813917de 0x2fb45e8439588be 0xccc4bb8a0317de 0xe561ca85fd089e) (w 0xe5438d8d050401 0x30647c082528403 0xe5622884af08be 0x2362142c5f50509))) (q (q (w 0x2f2c142866f0546 0x1e62142c4db0cf2 0x12a44ef46cf99f6 0x1c6e2b78cb68e13) (w 0x122624483670025 0x123420083d71ccd 0x1ce61a58c5e8e57 0x399a3b1c83f0f19)) (q (w 0x72a3b7c43d086e 0x271c2a881c90776 0xeee3c385b50a8e 0xc0415485fd10f5) (w 0x2f8400b4773821e 0xc840bc8a11027a 0x1e240878be90ee6 0x23741c8825b0776)))))) (q (q (q (q (q (w 0x1e6c3ca811f0a8e 0x285a1ddce070cf2 0xeee1dd878f056a 0x18223b9c6791c0d) (w 0x399a3bac11f11ba 0x1e0626c877b896a 0x40e08681030e45 0x1e6430782ed1415)) (q (w 0x1e3433c879b0cf6 0xeee70387950776 0x3e2c73384bb08b9 0x19d46268ee309ca) (w 0x11ea3d6c44b0f32 0xa14151878b12a2 0x1e1c3d6889b0e8a 0x1814225856f0f2a))) (q (q (w 0xa163cc86750c12 0xa8c2ff841b08f5 0x18243028619053a 0xa1422587990cea) (w 0x31f425d8d34853b 0x313477184e51cce 0x18642258285053a 0x174a142c7990cea)) (q (w 0x1864325856d1b32 0x3b8c7cf886f130e 0x1e240b987990cea 0xa161898799050a) (w 0x19d47cf83131dc5 0x313477189d0853b 0x217c3e285a50616 0x1d843008285053a)))) (q (q (q (w 0xa163cc86750ca2 0x3664157800d03b1 0x2d6c0b4816501e6 0x22041a08fa1089e) (w 0x31c453f8f7f1cce 0x19ec25b84b90cba 0x59629287870f32 0xa765b78f03183d)) (q (w 0x106e0c58795097e 0x23643c484c70539 0xa143cd87990836 0x1ca214ec18b0f2a) (w 0x25641a984131766 0x684263847312f2 0x46c08b81110f12 0x3b020d0c78701ea))) (q (q (w 0x106e00683470106 0xd047cf8f7f1ccd 0x1f41cf83a106d6 0x104c394841b0e46) (w 0x1e543a2897912b2 0x122423d441b8f16 0x112c63e88d909ce 0x38dc46f841a8973)) (q (w 0x180c25c8789098e 0x5943c581a1053a 0x1e1c3cc87610a4a 0xa143cd8a750e8a) (w 0x3b020b2c78f0f2a 0x4a40798063002a 0x18fc25c85450076 0x11740c581a101a6))))) (q (q (q (q (w 0x3d8c2fc878b1882 0x15bc1a28f4f0c0a 0x1e643b0879502ca 0x1d143c382850f36) (w 0xa7608d84b882cb 0x1d840b28f0b0f12 0x1e643c387450f36 0x20920b2c2b5050a)) (q (w 0x6843a2441b898e 0x22c418082ad020e 0x27d43c7841b0392 0xa143cd84c70f0e) (w 0x1e640b28bc90f16 0x6863b0829c82cb 0x1e643ca81650f12 0x285c3c741658f0e))) (q (q (w 0xa143cd8795013a 0x5941c0817302ca 0x1a1c3a241738f32 0x2743ca441b893a) (w 0x12e60b282850f36 0x12e43c782b50071 0x2e320b9c1730f32 0x2c1423b44b986e6)) (q (w 0x1e542128adb0896 0x5cc3c4816500ee 0x174e00680f28adb 0x1d122b6c17f0ad9) (w 0x5cc3c4856d0212 0x1a1e2b981608c07 0x1c8c1bc84e71f16 0x1b2c22e8c1901ce)))) (q (q (q (w 0x236423d8c471f3e 0x5941c0844b0c06 0x1e243cc856d0e8a 0x454391417382e6) (w 0x373c6eb856d823a 0x5941c0808f0f12 0x149c3cc81730f16 0x373c7c0865c8c07)) (q (w 0x1ca23d6c67b1bae 0xea4288876f1dc2 0x12dc3ca8fbd097e 0x594142879b0f12) (w 0x5cc3c587990cf6 0x326c1258c4682cb 0x1e340b281570896 0xeec3cc867b0c06))) (q (q (w 0x1e220abc1730f16 0x55c3c780390f5a 0x1e640b9878b0776 0xeec0fc874482af) (w 0x2cca0b2c79502ae 0x5ce2c98a4f040e 0xb2a103c3791821 0x188a125c0d3066e)) (q (w 0xa1616885ff0932 0x17fa1d4c5af1ccd 0x31c23c84938926 0x32c2ff40c78186) (w 0x117c230848f0a72 0x32e291844b018e 0x56c22f8c191d25 0x11d41d484af04a6))))))) (q (q (q (q (q (q (w 0x3c065415b8896 0x2c447ad87448197 0x118424680d301da 0x81c391834f1832) (w 0x1e2c22587610196 0x40c23d40cb82b6 0x40e39180f306f2 0x40c0738a070e89)) (q (w 0x150c2b5803b0f0e 0x117406983e30a7a 0x32c7338f8b18a6 0x56c3c585230896) (w 0xdf201dc44b0972 0x1a2a065cbb71956 0x33c2081c06d00ce 0x1d14370872b07fe))) (q (q (w 0x104c25b878b1836 0x277a0adcf9f093a 0x5ba1bec49d0826 0x3a043a24475812a) (w 0x14e612f81f68973 0x1e2c257876f0e52 0x1e540ad879906fa 0x1e3c62d876282b7)) (q (w 0x1ca43c3825f148e 0x399c3b784330f2a 0x183c28583d7093a 0x12bc0ad879702ae) (w 0x16be257878a82b7 0x16bc73383131931 0x56c3cd850b07ae 0x6920adc37d0f16)))) (q (q (q (w 0x69662083450bf2 0x33021bec6db0ab9 0x380a2d7c3b909a6 0x163c71046039c5e) (w 0x303c21f878d0e52 0x18ca395c15b0826 0x61425482ed1602 0x1ec625f8cf08ec7)) (q (w 0x1f0627384ed1ccd 0xe5a3f9c15b1989 0x200663e83450912 0x1b82405c1091891) (w 0x18940ab87970342 0x207621f8c628343 0x196a410c08517c5 0x56c28a421b8436))) (q (q (w 0xde423d48258a32 0x9dc08a82aa906b 0x21060768a12907f 0x11e2424c89b0f35) (w 0x1944439484d95b6 0x12f242dc10908ce 0x314c22f84970322 0x209242fc0d1026e)) (q (w 0x1d8c3c584dd0322 0x1e5442d86010cfa 0x23b422e485b8c4a 0x1ec424e835310c3) (w 0x61421288fd0a06 0x6843c387950896 0x1e2a3d8c85b0f32 0x55a3d8c7b118b2))))) (q (q (q (q (w 0x12a442482ed11b6 0x1e5c0ab83bb0f16 0x30c19843bb8f62 0x1ec66328c6b11b2) (w 0x106e25f83bb0835 0x123420d87810f15 0x15b423c441b8d96 0x106c2258787068e)) (q (w 0x306c21287948837 0x1d143c5849d0836 0x1184225845f0776 0x30cc3cc441b8896) (w 0x106c24e844b14d2 0x2b5a20dc44b08be 0x1e2c0bf84ff097e 0x1d14225849d096a))) (q (q (w 0x12fc5e0456d8776 0xeec3a2844b08f2 0x6847ad47818f16 0x1d143c587810f32) (w 0x1e0620d80d30776 0xf407980150c8d 0x11741c083b10ec2 0x1e042b6841b0776)) (q (w 0x22043c0403d8896 0xf43c3456d8896 0x69c3ca403d8ada 0x1e643c687910f06) (w 0x112c1d883a90822 0xf406183bb076a 0xeec7e144118836 0x3d4208878b0246)))) (q (q (q (w 0x34c1dd8745007a 0x542e9403d8836 0x1174062849a8823 0x1d140bf8b16818b) (w 0x1f041dd841b01a6 0x1364733449b807a 0xd44c9456d89a6 0x18c394876f0136)) (q (w 0x48c092817902f6 0x49606983bb0e8a 0x1ca40c980351375 0x102c1ff806300e6) (w 0x5e43bf82cc80e7 0x102c3c380730252 0x49407a847d10aa 0x399c06983bb0e8a))) (q (q (w 0x126c3c5856d0836 0xeec1ca403d807a 0xf624d878b007a 0x19aa039c10304a9) (w 0xd3c35041258c3e 0xf4277879a82f7 0x33ac1228908859b 0x1b2a1cac6190cde)) (q (w 0x106e2258c190f62 0x126e3b0849d059a 0x26d22b6c4af0ef5 0x1e2c2e9c18b0936) (w 0xeec3a2879702ca 0x9142ea46478f0e 0xd1c2438ace8cd7 0x1fc1b880608ef7)))))) (q (q (q (q (q (w 0xcae1f6832a80c3 0xdc622384491e51 0x1e064a985e90c81 0x1d321f4ce5307d1) (w 0x1f063c487b181ba 0x21261bd84071631 0x1efa42ac0dd1191 0xa9434b485b800a)) (q (w 0xaba152c26f052a 0x74c4f98867848a 0x158c4f6856090d3 0x9bc22785ff1286) (w 0x7d40fd801b0a46 0x21cc07482a490e7 0x113c2ff82d10592 0xa62152c26f0a46))) (q (q (w 0x14fc11282d181d2 0x148c0e98203037a 0x21ce152801b04de 0xabc2ff86690cd5) (w 0x102413780c30192 0x148c43985610ac6 0x14fc112829890f7 0x186c00e4881837a)) (q (w 0x2e646ac488b8686 0x3341bd85ff1116 0x80c78d8869022a 0x1584204887b1102) (w 0x6c15288730ac6 0x6e1378523002a 0xcba008c0110ef1 0x704066c5411172)))) (q (q (q (w 0x15842af81d70662 0xa96008801b0a46 0x7043bcc12b0e15 0x1502066c0cd10e7) (w 0x17fc0de888108b2 0xabc4f686690616 0x75c2b1805d10d2 0x6c1378523019a)) (q (w 0x38e200dc2a50022 0xc2c31142a586f2 0xed416785a90b4a 0x1146228893a88b3) (w 0x704009834d06c9 0xd962148724869b 0x1b0c6e4844708e1 0x107c20b86d70dbe))) (q (q (w 0x37dc4a7802b016e 0x3b0a2b1c25b12b6 0x9bc56582b11d92 0x1d344ad87c68cd3) (w 0x21ee088833090d3 0x6f474482af00ba 0x194a440c26f0382 0x253c1e287b70a4e)) (q (w 0x1d6403b8353070e 0x1f4c00885590cd2 0x194e3f2801b0ad6 0xd3c18b8e4708c9) (w 0xdec1d881110662 0xabc146828b00ba 0x9bc291830f054e 0x6c00885590ad6))))) (q (q (q (q (w 0xec418b887a861f 0xabc146805d06f6 0x15642b5826f054e 0x6c008830f1222) (w 0xc3c1808884861f 0x194a187c65305ae 0x18e414c487b84b6 0x1742388897088a)) (q (w 0xc3c1a9826f01ea 0x222e00d856b0022 0x2c8c2b182ed0eb9 0xabc180831b14e6) (w 0x149c002853b1116 0x19a41a9856b04de 0x194c00d80110ab2 0x1564440453b90f6))) (q (q (w 0x3b5a2b1c01b0022 0x158c43dc29901a6 0x14ec3ad87d500ee 0x15a42b5826f061e) (w 0x6c00885590cd2 0x8340be8b5e861f 0x177c0dc82350b8e 0x1b742c686f10d6a)) (q (w 0x2dc2a186d70dbe 0x253c0d4802b082e 0x96c19b89af1bee 0x1d343f087c710d2) (w 0x148c2a38527061e 0x19a41a9856b04f2 0x194c00d80110ab2 0x14ee4408542861f)))) (q (q (q (w 0x5b424783e30025 0x116429d448f82f6 0x336c15781f30696 0x17fc2478331022a) (w 0xde41b9844b112e 0x9bc2918559061e 0x188a0f9c01b0022 0xd2c23184bb09de)) (q (w 0x72187c4990896 0x11fc24c830f09da 0x7cc08a8cdb085e 0x148c137844b0bfe) (w 0x5e00b870a861f 0xa6431d83e31951 0x5ee0bd81c102da 0xabc20686670cd5))) (q (q (w 0x4740eb847f0ace 0x5ee078817a86f3 0x5ec00b80e9061d 0x148c22585ff06f2) (w 0xa6200bc1f304de 0x219a0bdc1bd05ee 0x9bc101844103a6 0x1d2a187c1f30022)) (q (w 0xd9612d89c306ca 0x2e41b2862f1051 0x1a0c24e850b0a1a 0x172c27886710c52) (w 0x22c2a18f8b0626 0xb5c11282170446 0x5ec14c82b10c46 0x126418781bd12ee))))))))) (q (q (q (q (q (q (q (q (w 0x15ac1378cdb085e 0x54007801b0ad2 0x148c46f860d01d2 0x80c51f8440801f) (w 0x444007408b8592 0x2e631089d2801f 0x85e31183b90ba9 0x159c10b861f1f35)) (q (w 0xcd40b6832f03ae 0x7d40de8299044a 0x44137852303e2 0xcba111c00f03e6) (w 0xed42318317022e 0x4418786231732 0x148c13785ff001e 0x70408b83b6865f))) (q (q (w 0xb3c2ea8299055e 0x2e419781fb0592 0x3c0f980110ace 0xb3e291826f0bfe) (w 0x110416488730531 0x88c167855703ae 0x17fc00781f30036 0x118a167c52304de)) (q (w 0x173c7c586f30976 0x5ec00284410406 0x44167861b0c3a 0x9bc2ff801703e6) (w 0x173c3d742cf8a46 0xf5422082031efa 0x148c30d861d02f6 0xac40f9801104de)))) (q (q (q (w 0x6c2b480170fce 0xed418b84d082f7 0x80c2ab85cd0c46 0x15a40f980110882) (w 0x13cc14c432f8036 0x5ec111832f0592 0x3c00d8569059e 0x5ee291826f0bfe)) (q (w 0x5ec4bb808b0529 0x4413785230bfe 0x3df40a2408b83e6 0x4414582fd069a) (w 0x12ec3264145889a 0x70408b833282f7 0x28fc2e781450532 0x148c220830f0406))) (q (q (w 0x3c0f9801104de 0x5f401341458116 0x1192013c8290fae 0xd2c291854307c6) (w 0xa2e4a387e48447 0x8e419981c10445 0x44045800f04de 0x88e0de8cf28117)) (q (w 0xb262ea830b0471 0x88c0088e890115 0xb22045c5230696 0x7ee008826f03f6) (w 0x159c0fd8117061d 0x22c07883b303ae 0xec400781f30022 0x22e291834b0446))))) (q (q (q (q (w 0x7ee00c852f0cd5 0x1412d855b1061 0x1fa2111c7eb1056 0x88c53787bf004e) (w 0x1ae40e7828a804f 0x1f940a6807703d6 0x9c00287a10f8e 0x2c32c85830c2a)) (q (w 0x21ea013c22314de 0x9bc10c83d51222 0x5c3f3801103e6 0x96c2b587d500ee) (w 0x53600d8569104e 0x20bc0a68a6f1059 0x7ec1f585cb004e 0x151c2938301048a))) (q (q (w 0x10c045826f04f2 0x148c0eb85670b66 0x15ac2b4801703e6 0x9e13782390036) (w 0x5362e5852f0031 0x1d7453783010471 0x1d6c3a6875f000a 0x5c00d8569004e)) (q (w 0x75c2b3814d0b66 0x148c137808b03e6 0x6e0858a36802f 0x5e13780170562) (w 0xa642d382f50289 0x3c40e0816d062e 0x148c04580170ef2 0x3902007c00f04de)))) (q (q (q (w 0x10dc0594017837a 0x3bb40bd40278136 0x3e2c29e408b9efa 0x3774101409b8b52) (w 0x15a405789e88167 0x2be02e81d7056a 0x148c3bc809b0031 0x75c0088f1b0166)) (q (w 0x390a059c77900ba 0x141405883e707c2 0x1a0a058c5090a0e 0x92413180b11efa) (w 0x19b42fe82750406 0xc2c79882af0ce6 0x6400785230386 0x44057805900aa))) (q (q (w 0x15543bc81d700ba 0x148c04540b18166 0x6405885a9001e 0x1de402e81d71e62) (w 0x14141a583e88117 0x19b404586830a0e 0x3c2918f310ce6 0x15540eb805d015e)) (q (w 0x6405885a90166 0xfa2045c3130ef2 0xf941f383e107b6 0x2c6208864e815f) (w 0xc2c15c85a917f1 0x3e2c05882af1d86 0x640eb8011001e 0x22e045877900ba)))))) (q (q (q (q (q (w 0x2ce0eb8377187d 0x23820a2c6791a79 0x8c42ec83f90902 0x2bd418d865b0cb2) (w 0x183c49083d10c4a 0xeda0a6c2e711b6 0x25a0f5c0e701da 0x9640fb409781d2)) (q (w 0x324c0b382ac83e7 0x1de2030c1d700c2 0x18409c8a1101ce 0x3440b182a882cf) (w 0x58e22780e704ee 0x5e40c782e70d51 0xecc49a81671cce 0x59e14083b7077a))) (q (q (w 0x58e07381630271 0x1860b1806102cd 0x1ca20b1c91b00f1 0xabc133827f03ee) (w 0x246c529831b0602 0x5e409b80d303ae 0x58e176816300fe 0x7a0b3c19105a9)) (q (w 0x397c464401f8302 0x6c40f483190c7a 0x24f40c087350af2 0x18c0428087003e) (w 0x1de200fc2b10702 0x4dc0fdc0e701da 0x1e200fc179003e 0x86608380ed1892)))) (q (q (q (w 0x9dc42f422385da 0x88c3bc844f01ce 0x1e2111c1070c4a 0xbb46248061003e) (w 0x11c083801501ce 0x8643544079823e 0x58c176801f00f2 0x11c0838061126a)) (q (w 0x21c1114079823e 0x58c176801f00f2 0x11c083893500c2 0xf24449401f823e) (w 0xc8c18e8633045e 0x1e62030c76d15ce 0x1e63c6879515e2 0x58e4e6887d0d15))) (q (q (w 0x18b46cf83d11195 0x18bc240860f11b6 0x29bc41c83f90c1e 0x88e082884e8433) (w 0x91652c8b7d10c5 0x19ca124c6770729 0xa0630685e518ae 0xbac18d820b0c59)) (q (w 0x167c19d83848417 0x15fc37583fd07e2 0x28cc1e48d108517 0x39d434542c9878e) (w 0x1124449828b07e2 0x2824239846d088e 0xfec3628d6f0e22 0x8dc504428b8d92))))) (q (q (q (q (w 0x64477e42cf9072 0x12bc25a87ae85ab 0xc3e25b8e7685eb 0x3de204bc0ef012d) (w 0x19ec63943178326 0xcbe33d8faa8633 0x29b219ac67b0cb9 0x19d4160433b8966)) (q (w 0xd362be85a28583 0x2e21b2c3730df9 0x15fc2d540b98be6 0xde608b89a686ef) (w 0x14821cacc4717b1 0x5fc06d43b395fe 0x18657f806081b7 0x1de21c7c185071d))) (q (q (w 0x3c3c343b78026 0xf560f88a3a877b 0xf6e198833319ed 0x132c7078f191b7d) (w 0x5821f0c60f099a 0xadc3b380ef0402 0xade3c38d170f0e 0xf9625784b51de9)) (q (w 0x1f8a1f3c18118a9 0x53c46d442f87e6 0xfc41f78a088883 0x8cc11b855088b3) (w 0xe2405b8386891f 0x153c7e488ee816f 0x135c0b544998b66 0x13466d6880682d7)))) (q (q (q (w 0x258a279c2b50c91 0x13cc3ae80771642 0x3743cc45078fae 0x13cc6d7875c8a13) (w 0x45c51b450b84b6 0x3c42b987050a43 0x9bc13285070c16 0x96c28581570566)) (q (w 0x141e41488070fae 0x3b1441b83010395 0x50c4098dd90fd2 0xacc137800f1062) (w 0x141e28387d7028a 0x1d7428385170f31 0xacc6d0450789e6 0x14be33c89dc8a17))) (q (q (w 0x1d72283c5071051 0x14ee41484f30a2e 0x347402989cf0e7d 0x87c10a82ab00ae) (w 0x25845b58ec50e0a 0x298c19182d710a6 0x2794414825b04de 0x1d740be81570566)) (q (w 0x15e283853b09e6 0x258c3d5803f0731 0x2e442b782b304de 0x13cc284875c807f) (w 0x141c01f821580ae 0x258a01fc05701a6 0xfc21982150b02 0x3b1402b80d30a0e))))))) (q (q (q (q (q (q (w 0x87e19b8932807f 0x34c01f850b0429 0xacc4fa403f80ae 0x141c279875d0a12) (w 0x218c403405780ae 0xacc41889e50b6a 0xfc1a98215028a 0x141c41480571026)) (q (w 0x15e1a782ca807f 0x85622684af181d 0x1cfc279c18f027d 0x13ce07584f28a0f) (w 0x1f5c50c85fd10ad 0xc8c0f482d700ea 0x6a4279873f04b2 0x5e409f44f38f32))) (q (q (w 0x13ce3cc80eb09e6 0xa6c16b818d0a0d 0x13ce075827909e6 0x289c39f82d70319) (w 0x2502279c4f30102 0x214715450784ee 0x187c274866e8a13 0x142e0d7869489d3)) (q (w 0x14ee409809d0fad 0x25dc16383d50405 0x113c1398697112a 0x153e5eb8e62858f) (w 0x140a2aac139027e 0x360412c818d0152 0x614382807b0e7e 0x1ee031877d058e)))) (q (q (q (w 0x1a54054cd9d033d 0x12bc432419f8d16 0x153c09c42c7889a 0x1fe407781910d56) (w 0x3bc2aa454f8562 0x298c28445558562 0x398a284c0ef0276 0x15542a7812d09e6)) (q (w 0x21040188d04825b 0x4ec284807b01de 0x153c077811f1c7a 0x63c111407b825a) (w 0x88e0868c24825b 0x13ce09188830251 0x13041d78aa90d31 0x182284cdc7098a))) (q (q (w 0x12a43cc454f85da 0xb3a2aac7870342 0x29442f042cf898e 0x380c6a3456389fa) (w 0x18cc2f286110b2a 0x101433945798c5e 0x184c3c782510b96 0x18bc31985790c1a)) (q (w 0xfac3c182f315ce 0x178411b831a85e7 0x94437b81f7085a 0x18442ca86130d86) (w 0x1e0c3c8862f0c66 0x15b41f582f3080b 0x1e541dd8789093a 0x97c29a42f38f16))))) (q (q (q (q (w 0x14440bc843f0e52 0x10fc610425f904a 0x14d629c8729085b 0x75403b83bb0e89) (w 0x1e6437081a10f0e 0x1e6a29cc1570f2e 0x1e2c225803d1502 0x1e5c37085270a72)) (q (w 0x14b229cc79902ae 0x1794308823703fa 0xfc46dd8a0b0636 0x24b4595825b179e) (w 0x1e4429c82ed0b1e 0x7cc39441fd8f06 0x14b601e878887e3 0xe2e19c8b2b0715))) (q (q (w 0x15bc29cc1fd0f19 0x17e429845798f2a 0x7f43ca453188ee 0xd246c687228b07) (w 0xdbc3ca81fd0f1a 0x160c3c645a3859a 0x11f424383490b57 0x168e16687610b46)) (q (w 0x171e0fe87f30f19 0x171c1d0802f0595 0x14c41b78d8d0e46 0x18943ca81fd0f1a) (w 0x15e42d182cd02ae 0xb343008646859b 0x3dc0b18d9c859b 0x1e4409488cf01b6)))) (q (q (q (w 0x5943c5818b0f06 0x140c20e841500ee 0x1e2c16687890316 0x2bb423240db82ca) (w 0x62c03b80db093a 0x36e0b2878b066e 0xffc21d8a791ccd 0xe841ce872902b6)) (q (w 0xb362bc806300e2 0xb8622e82e11a11 0x17e461d803111d5 0x10545768460882b) (w 0x1e34170815b0742 0x5943c5818b03fa 0x1e54166c2cd0af2 0x2ae419b80db0f0e))) (q (q (w 0x1e540b2878b084a 0x7f444782cc81b7 0x36e06d87870f2a 0x55a166c2ed0659) (w 0x1e2c3ca84250e12 0x15e4305415782ca 0x36c46e81570f0e 0x55e5bd8b5281b7)) (q (w 0x2aba0b2c4c516f5 0xbb40be89cd10fa 0xe43cc87830f22 0x1e6c296811f0f36) (w 0x1e5c1dd86e0865b 0x1056196874501b6 0x10540c8867d1049 0x1076196874501b6)))))) (q (q (q (q (q (w 0x39c2fe82390e45 0x1ce41d4830101da 0x211c27084d71072 0x1e643cd841d097e) (w 0x10561968745082a 0x1e2a20ec1d70e45 0x2041f84415882a 0x16aa1f8c0ed026e)) (q (w 0x131c3674415882a 0x10541dd87890dc2 0x1d143cd80db0f2e 0xc1c643432d865a) (w 0x19ca0f7c1ef0da2 0xc1e2fa844517a6 0x10567c58cf31ccd 0x24dc15d84451dc9))) (q (q (w 0x7940e480b913a6 0x148c2a381a9037e 0x80c4a189368173 0x1d140fc87948577) (w 0x36c3cb86e10f32 0x14f41f1890e89af 0x1e5c370834505c6 0x1e34291856b01b6)) (q (w 0x1a8a270c4d70b06 0xdc41c3847100de 0x1c8c19b80bb1cb2 0xec41f58925121e) (w 0x15841a981d706f6 0x148c3c187910abe 0x1e243c386e10f2a 0x2a0a1b8c0db0f2e)))) (q (q (q (w 0x7ac4248f3111ae 0xdc42ac85230166 0xd4c18384d7023e 0x13843b085830f1a) (w 0x1a0a059c32d0f12 0x3cc4339866d09aa 0x54006810b0116 0x1b842ac80b306f6)) (q (w 0xcb406d879706e2 0x1e3426b811f09c2 0x96c47240b38b06 0x237c15d861f082a) (w 0xcb43ca8723089e 0x75c0e981c90ec2 0x1e3429180b30ace 0x6fc20a43078b06))) (q (q (w 0xdc63b0861f1286 0x1b8473387390d05 0xdc433684d701da 0x2cc2b381d3060e) (w 0x1e3429180db0f2e 0x118a20ac32d0b06 0x19cc20a844d091a 0xc1c076834f06e2)) (q (w 0x159c0e984d7065a 0x160c3c685230166 0x6fc24e83c0860f 0x17d4306894308c6) (w 0x1d841a784f10ce6 0x1a46c281b886e3 0x96c0f181e700de 0x2ec22782bb040a))))) (q (q (q (q (w 0xc1c0f583710e46 0x159c0e481d303ae 0x1e0c3b087950166 0x148c3708799065a) (w 0x1e5c270878709ae 0x1a62c1878d01b6 0x237c30f809b1ccd 0x148c0eb85570e46)) (q (w 0xde2037c32d0b96 0x361c394878b032a 0x237c12d8ca70e46 0xaec0378f31055e) (w 0x160c3c685230ec2 0x1a43ca85cd0b66 0x2a0c2708787065a 0x1074157406f89ae))) (q (q (w 0x2a0c03785fd089e 0xf8c7b9406f89ae 0x2e204dc34f0a7a 0x4bc23880411e2e) (w 0x155c15782a701ea 0x113473380af0136 0x1e443b085fd088a 0x1e1c3ca85b30a46)) (q (w 0xd3c26b80ed0f12 0x341bd85830f1a 0xcb403485cb00de 0x3b41a7846109c2) (w 0x160c3c684d700de 0x1a401d85aa80d3 0x17c201dc32d0626 0x6e45e14069817e)))) (q (q (q (w 0xf8418181ca80df 0x33e412f409b9f7a 0x1e0c176809b0f0e 0xf437087990f12) (w 0x1e3c68a80db0f2e 0x19f43ca87990c1e 0x36c3cb803d0dc2 0x29d468d409b8ca2)) (q (w 0x2bc04d878a815f 0xf437087990f12 0xf601d80db0f2e 0x1b843cc87630f29) (w 0x1d1406d87970776 0x1e0c2a78c1a8137 0x13140d087990316 0x1e1c56c87890982))) (q (q (w 0x26c2aa878b0f36 0x1e6467d878b007a 0x2be3c3878b0342 0x12a417680610a05) (w 0x2ce47e879480c3 0x1e2c04d85d30f11 0x40c6ce40b9815e 0x2a3c21284a50712)) (q (w 0xd643ca8d410f32 0x2bc05980b9000a 0x1e443c5809b0316 0x1e3c06d87970f06) (w 0x1a742ae409b8076 0xe245d1806d00ce 0x120438140af8f06 0xcac05787948167)))))))) (q (q (q (q (q (q (w 0x1e0c3c88d410166 0x1e6404d84f5007a 0x1e241ac83c70dc2 0x1e3c06d87970936) (w 0x29c39440af8076 0x144c17681950646 0xcdc1c283870826 0x26c057874511e6)) (q (w 0x1b843cc849d097e 0x1e5c24d878906b2 0x29e01d878f01b6 0x2be289841310c1) (w 0x1e241ac80a702f2 0x12fc04d849d0936 0x2ba053c03b0f1e 0x1d141dd878906b2))) (q (q (w 0x1e3c25f809b02fa 0x1d12057c1790076 0x2bc176817d05e6 0x26c27a803d0f36) (w 0x12dc12440af897e 0x17941ab86128167 0xc8c317863304a2 0xfec38383a68173)) (q (w 0x380a05dc2511126 0x2ec2f185df083e 0x1794308862706ae 0x2fe3c886fe8177) (w 0x123c4e38dd90f11 0x1db45738381017e 0x12fc0598799015e 0x1d8401e879b0136)))) (q (q (q (w 0x2fe053803b0f1e 0xd4c4e38c650f11 0x176c36d83b2825f 0x165405f832104a2) (w 0x1e4405c80bb0c56 0x1db457384f50f06 0x1d840598799015e 0xe0409780a70f1e)) (q (w 0xf43cd809b097e 0x8c42a840b98076 0x2cd412240bb845a 0xfbc38140bf8a3e) (w 0x1c442cf855d1b8a 0x1db41fd871d017e 0xe9c1d986db15ce 0x1e0c3c883fb0e0e))) (q (q (w 0x2fe3b68ae709ea 0x2ee24780bb0641 0x1e6405780b9017e 0x29c3c787610166) (w 0x26c25f8381025e 0x29e01d803d0f36 0x2be573876d0d4d 0x2bc0bc817d0971)) (q (w 0x1274176862f0c1a 0x12fc05987990f22 0x1d8401e879b0136 0x1afc57840af8076) (w 0x303c3c687950a3e 0x1e640538787015e 0x1e6c04d84bf0166 0xec3c78761007a))))) (q (q (q (q (w 0xfac1768404814f 0x13d4057c49d0ada 0x1e1c60785388167 0x13d43ca80af0f2a) (w 0xeec37087990136 0x26a057c0db0f2e 0x12646a340b99bb2 0x20ec2f580f50626)) (q (w 0x1e3c05fc3591066 0x17ac48e412f8076 0x11cc23680f50626 0x3b5a0d0c03b0f1e) (w 0x56c1cc80d300c6 0x6e660783451882 0x1274573876d03dd 0x4a42e280d308ca))) (q (q (w 0x1e441cc806302fa 0x6841a981b90f1a 0x29c3c4812f0f0e 0x1b843cc803d0f36) (w 0x1e5c01d878f0172 0x1e20e5c74501b6 0x1e5203cc78d0a3e 0x1e419b81cb0e56)) (q (w 0x1e1c0d083530372 0x26c01e879b025e 0x1e643c48745014e 0xec3c780b90dc2) (w 0x1e6c27180db0f2e 0x2ba03cc09b007a 0x1e2401d878f06b2 0x180a05cc0790776)))) (q (q (q (w 0x111c40c87950b1e 0x2e423688630bce 0x399c1d483c30f1a 0x1e3c3c184d509be) (w 0x29c01e879b0076 0x1b843cc87890136 0x36c3cb80790776 0x1e6c05f80ae8173)) (q (w 0x2e43c480a7007a 0x1e41dd803b0f1e 0xfc422a8c3a807b 0x1ca40ca876f0a26) (w 0x11341c085770852 0x1e5c22586e10f32 0x1e540fe878d01b6 0x1e1c059853480f3))) (q (q (w 0x11c425f80f500f2 0x1e643c4844508da 0x1e5401e844b0dc2 0x1e606d87970076) (w 0x36941a3815b0731 0xe641a28570814f 0x29c3918ce71e66 0x1e41a989c71042)) (q (w 0x113c01d80db0ec2 0xf42258789089a 0xe640ad853480f3 0x1e5408b8723068e) (w 0xd4c23784bf089e 0x3d46ab878708e2 0x112c3c486e10f32 0x1e5c3c7803d088a)))))) (w 0x1dc03b01b6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1026920227353051161),(2,16979533911),(3,9408965508355497230498),(5,8523726907),(7,15504023733),(8,163),(9,119860593524869),(11,9335083949869669720237),(12,119860593524871),(13,1040432680938971271),(14,119860593524883),(15,127007083143293),(17,17593863946245),(18,2213847997219260760069),(19,8301967175058919096456),(22,7584096316),(25,136347495702581),(26,66800826099900788803485832),(28,1139537711398584407),(29,1013408882339414068),(30,14094336052),(31,138555177050236),(35,1335320),(36,3800484196624749502471),(43,125908510998661),(45,828754151395762311),(48,4612122917074501124128),(52,549493036112060435),(55,722988116472100183355804409860),(57,21103644608692306631059482537487384585),(60,123707138973748),(61,138550613057660),(69,631419243951217368774187565188),(70,62129185521709),(71,139103523373143),(73,17047003262),(75,99515802632216),(76,57430765509110586176888905),(77,15033860148),(78,4685981958111478079561),(79,463922444504342535),(80,8523413693230765957263),(82,51682885181459),(84,8276203600957061104902096953032736),(85,2150175606465544500002193808932908),(86,13422649441),(88,923336891671183495),(90,4899381273),(91,11953940559863398596612),(93,56629546836000),(96,77379554481081214960214128),(98,5071152112789361013403091452731526),(99,8338914727846705537171),(101,77077507502626044510847176),(102,70126147164347283568476294),(103,14161494171),(109,16711581748),(113,572010484829118496),(125,62128917299273),(127,101165338599536),(129,14647043593583743614985),(140,122060220784775),(146,9445881510103007060174),(149,80273342496881),(150,828746454008995975),(153,6778552373),(160,368672),(161,1031425481885761669),(162,140204444491957),(163,123708950913159),(164,69825095983126),(165,9371990951566763475142),(166,4686036000755170132021),(168,14610393321808649879584),(169,1638467),(171,172881056634407381059943133860871427948576),(172,69827377455136),(174,9187550532977523703905),(175,1044949476249731207),(176,16712007833),(177,14647106643978996621330),(178,436896997912944672),(179,123709756670105),(181,140752589643936),(182,1062975421308903557),(185,572019281996062765),(189,1139548160517578940),(195,4026736657),(196,53327991832593),(198,6510051345),(204,8523595835),(205,8191322731717166416004),(206,1787960941393371154),(207,18777495616066588343973959022728495108),(209,13154099221),(210,9298280535364602503316),(211,4686036006805168758850),(225,98967590576260),(226,125355869642884),(227,125356406513796),(231,1324114368627269638),(234,508962289740226568),(236,126455515504774),(237,4685981958108524986413),(238,8523210784),(239,5460799251301416796197),(240,1139547059999326328),(245,932334193576419462),(249,1024017),(251,8389001233),(252,8389533721),(253,10268876934),(255,9335174021863895089333),(256,636371608423541608464986087572),(257,102266259734690),(259,15503908999),(261,68727664525357),(265,32038969464750270505459718),(266,125909182669001),(267,9372081034555299414190),(268,314474553042897657137050665020),(269,110621398517234025747955790),(270,121504424288316),(271,108308808376373),(273,7933005276386017091719),(277,37782842991578438863134766),(284,127006345150599),(285,7674620241769743351944),(286,1148536116574019782),(288,801732003203874848),(289,563012082338439193),(291,76170776262433076107640996),(293,14428971029),(297,123709756727446),(298,980486898419940586668629180448),(299,8449626719135353569389),(304,1148554809681043657),(305,1450128),(306,125357748822163),(310,1459221259950268420),(317,1677901832),(320,9408839381171007447110),(322,9372081020809457844379),(323,76776087272057784173666336),(324,572019281995980887),(325,1416267479403036632131254762764965254745407532),(328,626468994951359375908892221589),(329,16912310325),(334,139102650966178),(336,9408961004756541432034),(338,1044962122311327879),(347,9187491968584946090036),(351,32038858743756181790359570),(352,9408979025199143231650),(353,7584096309),(354,34156065577763949670203398),(355,123709756448921),(356,572025877320769606),(357,14430011540),(358,68727060865121),(359,572025878663061551),(360,846776247694688403),(361,563017031214342189),(362,136904298406024),(368,75264192591706141794795700),(369,8560320695475333660825),(378,1117016417478754424),(380,1013430876330262673),(381,16912982196),(383,8302025738899525206166),(389,140200551743650),(390,9445881505701738938530),(391,139103053660256),(395,1013423728363749521),(396,1139547610292166804),(399,68726725288027),(402,548888),(404,563012082338439200),(405,56630687965263),(407,1139547610292166844),(408,896305396087570564),(409,950348591616016516),(410,139104932864148),(413,1153060608466002139),(414,1787970838340345860),(415,98531513046213137300832328),(417,9335097462319832735945),(422,37480722248663321169739820),(424,9335183030162929844424),(429,13154820243),(432,89160972718468832499482630),(433,12027736546106405347334),(434,8560329705974398599375),(436,9187519001181518635156),(442,1121523316177797284),(443,33854018585804027250196524),(444,8301890615515527913607),(445,963883583378350214),(446,14647165198473687015494),(447,1035945575865442438),(453,563005483926495240),(454,21103746043025966528323443807335579714),(455,38387564214360027779678274),(456,136904567234713),(458,569517405582612531626422485140),(466,120410550632592),(470,434193),(471,15053020595190753755202),(473,1783494178089844768),(475,981897982155833478),(478,1040457421426327604),(479,62128917159968),(483,51132458672198),(485,51130847756321),(487,1031446924644434117),(489,1040429379517546528),(490,16912982191),(493,7932829618957179732100),(494,1153060606586691772),(498,1013431426019295304),(499,507921),(500,584376917884791654870345613492),(506,3726584616047455150086),(507,38387453479846891496267846),(509,1842030525603495980),(510,572019280922140745),(519,896320791397974151),(520,98966248267911),(525,122060556394658),(529,876624),(531,328784215422476295),(532,1117018609253163025),(534,1013431976714641553),(535,69827377619015),(544,572025876179591189),(552,1139534965237276850),(556,69827377635407),(564,1148557008368713909),(570,8191075029339883053191),(578,441403896880578610),(579,968382232652865668),(580,8043748802220925706402),(581,8388976672),(583,56629546967087),(585,1017936126030790834),(586,120953057542197),(587,14698111124),(600,68725986664473),(612,119688342092277903713206338),(615,262472306053458114634320543810),(616,9298185902037932572680),(628,140754602909886),(633,15089828501748025860116),(635,1153045213423935648),(637,62129319985199),(643,136901949595795),(644,1010196855158174857030407831584),(645,15089733919009360986118),(651,7583735833),(656,127005942497415),(658,15436906723),(663,140204511797473),(669,623991300413729154540505931863),(678,572025879736737840),(681,9335169523762027266236),(685,8389001241),(689,631424984909541562621983588400),(690,1121527164602867913),(698,122106193763037307189280812),(701,9408965499552088817744),(704,123708883902597),(706,17614096554156082120646062487361650708),(707,62128782958640),(708,6789077419549272883263),(709,115462211051653),(716,8523301069145355100184),(717,8560226109435851899015),(718,9408956501156377116862),(719,13429734148748914294828),(720,123615875104352918053109764),(726,138554371768524),(727,1035951624051941576),(728,138554371571884),(737,53332421566496),(738,56631627210784),(740,1121522214786859156),(746,139654017433774),(750,572019281996030025),(765,6789077393707863810068),(777,37783470270965980770877486),(779,69823015288879),(785,1144052860663316666),(788,14765432979),(792,68915560935102387431063700),(795,76775312869141393310072998),(796,1049454175321366676),(798,563005484933021749),(800,68723033915437),(807,13758783636),(811,47830903496723),(816,83018027106329),(820,8449505101601765081241),(834,1751936540138848260),(835,1121522766354907289),(836,1769950938648330244),(837,1787965337157812228),(838,9334863232799689334808),(839,277331515939669825596911108140),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(845,508967237811183693),(847,508962289740226585),(848,120960709066900),(850,2271899778577775274351287710793772),(854,1062975420302393508),(856,828761839386173448),(858,3350821),(859,309519165997576282116886855726),(861,55528558632965),(862,7583612964),(864,68723033800729),(866,1783483730447679532),(867,90717293191193),(868,1819512527466643500),(869,14765711508),(870,8560320685028899192964),(873,65894242622850079749456006),(874,17114833121),(876,222108462825521),(877,3252549),(878,3318085),(880,1139528365549494324),(882,14765301893),(883,3318087),(884,463918595274473497),(885,14942340130748496445506),(886,56631627194406),(887,14610298737421724516418),(889,981902380337037398),(890,3318097),(892,314468810091802611547632033836),(893,1026900988382969956),(895,4649056922773817245740),(896,14698602646),(897,311992929976338370547801489474),(900,8389402704),(902,6778363912),(905,963850593599782998),(906,32038969460250519638540294),(908,6509994001),(909,1121522215256924358),(911,684627416702812184),(912,1008886589873487968),(915,68727060545589),(918,59380406329364),(923,68727060938853),(924,125909182554260),(929,14429757573),(931,16913375373),(932,1031448572636463213),(939,68726724976693),(946,8449491581455825870908),(952,131406069620886),(953,140204444491929),(954,140754199715892),(955,2150098844208105591415719610859524),(956,9798992004),(957,1040449724913066146),(959,999887088206897294),(960,68727060471853),(962,55529901097013),(969,15436406927),(975,9335065921724982919302),(977,7583793177),(979,262463237818372264577114210310),(981,8412544059460740612233),(982,9335174021313736376472),(983,1117012568181407864),(984,963853888912793621),(985,8486502177488483123350),(986,887298197302730884),(988,1116976830361927800),(990,1116972980930379896),(992,963869286505037845),(994,1153061709319733421),(1000,62129789739081),(1023,51133398310982),(1024,626467786025530756280291500194),(1029,968384431072116881),(1030,17614198003342906389431285462293594116),(1036,68727664844845),(1038,1153061707440529553),(1040,7785431311701242953865),(1050,1040449725516660871),(1051,104465954152598),(1052,69827377741886),(1054,563003286044123168),(1055,118209849376915),(1056,115458989695109),(1057,572019281995808830),(1058,1153061708313116883),(1061,16846127252),(1062,7933045790086737297440),(1064,122060220809369),(1065,136901815607429),(1066,6778429465),(1068,32988906012697),(1069,68177841807427),(1070,14631198875),(1073,60480052568134),(1074,120960373399705),(1077,828750302634442788),(1078,9408979012007419617453),(1079,140204713124072),(1080,17114521750),(1082,140200082030742),(1083,8596867351469420511256),(1084,1040449725517078678),(1086,47830903496711),(1087,1153060608130424980),(1090,7583809596),(1091,120960038019220),(1092,626473224678613065226743316512),(1097,262470492037476332793191841836),(1098,103366442524819),(1099,896315842521899142),(1101,17114521753),(1102,118211594494087),(1105,1148557009912398008),(1106,9445872497398072647700),(1107,69825498669118),(1108,116010826121366),(1109,454896551270187013),(1110,140204712927420),(1112,572019281996005438),(1114,84122774044758),(1115,12349366422),(1117,3557179412),(1121,68727664812085),(1123,55529364168724),(1124,6778429460),(1127,40134322102294),(1132,14899929238),(1133,69827377725500),(1134,136901613223960),(1135,16779067539),(1139,55529364168754),(1140,17114243225),(1143,140204511707358),(1146,68723033915428),(1147,16712007861),(1150,508960090515644448),(1153,8389001248),(1154,3557163040),(1156,1153061709319880926),(1157,136904768397465),(1158,262474420603587145679784525828),(1159,9298203974172413624516),(1160,1139514621721690274),(1161,55528894365734),(1162,130299711848496),(1166,77077212210567736413929542),(1167,68725986951200),(1168,68727664902197),(1169,591804860204249767501827850386),(1170,9298203974172413624453),(1171,563012082606932016),(1172,563012082606768164),(1173,101167217803412),(1174,7584186448),(1175,87971199090824),(1177,56631627382837),(1178,12148031641),(1180,9408668237791386419350),(1182,125907571515539),(1183,508960090381426720),(1186,68723033899040),(1188,62126433706001),(1190,508960089106333721),(1192,896278454763855897),(1193,68727664943149),(1194,29139205824520),(1195,68727060471840),(1197,40136872591385),(1198,38387896282777701094899756),(1200,103366442524836),(1201,136901345706132),(1202,436899746289025041),(1203,9298019301845659697300),(1205,563009333827764284),(1206,9482747975546707083364),(1207,1157565308677881968),(1210,311994441502579288907440308268),(1211,828761849185280148),(1213,900799097895395409),(1214,136901815607460),(1215,136901949825174),(1217,69825297104947),(1218,69827176046639),(1219,1153061709319880894),(1220,9372085527155850346583),(1221,1008890439170834528),(1223,563000534983155732),(1224,98410317651988),(1226,68723033915417),(1228,68725986730009),(1230,900781500272943126),(1231,121502545084448),(1232,29139205824534),(1233,69827377766453),(1234,572010485164728352),(1236,53331213328409),(1237,125908846542981),(1238,7583793184),(1239,40135395950617),(1240,40135731445785),(1241,40134322102292),(1243,8389492828),(1246,67623992074260),(1247,130299712094256),(1248,8560226109437798293637),(1250,2048766033420227578026672261546020),(1252,60480052420678),(1253,495452589698629654),(1254,2147688453),(1260,14430027926),(1265,60480052568102),(1266,136904567234744),(1267,314470321470415540720478142508),(1270,139654017376430),(1274,136904701452472),(1275,8486470663287348805785),(1278,572019281996062758),(1279,6789217068524942598277),(1280,67627347927110),(1283,53331213099028),(1284,69827377872990),(1285,563017031214735420),(1286,70428452356703584194543766),(1288,828750302635278469),(1291,136904701681848),(1292,846777897163571353),(1294,508963389520404559),(1295,1040435979876712623),(1296,116011832107030),(1301,115461875736729),(1302,572025879736934494),(1303,1022418282630906004),(1307,1040432680938946695),(1308,495452589698654246),(1313,101167217893526),(1314,572019281995890736),(1317,801723201272283144),(1318,6788973838407111000151),(1319,572019282331623472),(1321,1179697),(1323,77078171616917000564146296),(1326,1139540462862303355),(1327,11879694501),(1328,77380661434328480975593634),(1330,136901949825159),(1331,47834259030023),(1332,139103322128532),(1333,101165808427156),(1335,69827377872958),(1336,138553900974141),(1337,138551887462461),(1339,15302172813),(1341,70125113858433385780805764),(1342,8117382633035467374724),(1347,16980336836),(1348,563012082338275353),(1349,563012082606768181),(1351,508960090381426713),(1352,12683968544),(1353,846777897163571333),(1354,68725651243067),(1357,123707407409300),(1364,123314603042287727034376258),(1366,138003139313814),(1367,314468809722737116885402304516),(1369,7584178224),(1370,6789090952341408063624),(1371,3173137230899041058820),(1373,307042076661112988414421516332),(1374,69825498669088),(1375,7674777890300112208007),(1377,131399223476272),(1380,107),(1381,125906229338245),(1382,9297974246605583335548),(1383,127008023060630),(1384,139102315454665),(1388,2089175),(1390,120960373399685),(1391,1823994134646661126),(1392,572019281996038214),(1393,572019281996062790),(1395,8389361723),(1397,14429438064),(1399,572019282331623504),(1401,138553766846531),(1402,16912310332),(1403,851250156950921317),(1404,103366241058964),(1405,32038969460250520578064390),(1412,59380406067205),(1413,2271892347914856037619194541916176),(1414,55528357306373),(1416,127008492937417),(1417,110511187460241),(1421,572024229395554336),(1423,83569393704984),(1424,11073355784),(1425,598083),(1433,59380540940324),(1436,1459210814321369092),(1439,55531578957860),(1443,4161232928),(1444,108312969494662),(1445,8523702366),(1446,2550308869),(1449,2576128491365168170659189658861612),(1452,32040297616812779986280454),(1453,1153060607593316540),(1456,563017029805285453),(1458,1026936177184374916),(1459,14905541230839514701856),(1460,138553499295951),(1463,121502545199136),(1464,121504558719084),(1465,262470492037476336092465086468),(1466,68725987065888),(1467,1148557009912430780),(1468,122408425186410819356295234),(1469,436900846203641888),(1471,136901345706117),(1472,90717292797969),(1473,119860593524848),(1474,8389115936),(1475,118210990350469),(1479,118211594543305),(1482,68723436593188),(1483,131407076245695),(1490,9408979025202096021666),(1491,127005942497455),(1492,1144052860529148088),(1494,52232104517700),(1497,936859236700397701),(1498,9150566960191495512184),(1500,68725651431484),(1501,1076486768202145926),(1507,1153045213558153369),(1508,139104932864184),(1509,140204444491960),(1510,1035950524204638342),(1511,563012083211083824),(1514,139103322013844),(1518,334282198171267017205831082004),(1519,828760198239912071),(1522,508960090381033489),(1523,8486470663288422318214),(1524,1035946125218201747),(1525,101165338599559),(1527,828750302635262087),(1529,8412544059460740612228),(1530,9335178527112722612397),(1531,572025879736918108),(1532,1121526065091354820),(1534,1121523316177813639),(1535,1035932380249342126),(1536,104465953898535),(1537,9187519006122944766025),(1540,563012082741321796),(1542,14765711556),(1543,125908847050953),(1544,14430027911),(1545,101167016239143),(1546,1126026915805282482),(1547,68727060865077),(1548,14765670533),(1549,53332488618009),(1550,53329870921750),(1552,1013431976714698897),(1553,69827377520690),(1556,1013431976714305617),(1558,15053034108739421585474),(1559,9445881514501254799550),(1561,8523849820),(1563,8707908163813707776172),(1565,8560320690527531335812),(1568,125908175888532),(1571,118211594543254),(1575,140754200355017),(1576,123153825849411),(1577,14094540948),(1580,15101255833),(1581,140754200355045),(1582,4612235519709502054470),(1584,140204444549345),(1585,1153061707440586897),(1586,14899929286),(1587,122060220809351),(1588,130307430326444),(1589,14899929223),(1592,1153045214430617801),(1598,139102650998985),(1599,1153060607593439420),(1601,8560329692229227577479),(1602,138003609215111),(1603,8389115929),(1604,140204713124024),(1605,125908846977172),(1606,1031445274437263513),(1608,4160954385),(1613,633901773121827541579378098328),(1614,68723637878816),(1616,1153045213625295008),(1617,8389533728),(1622,981897982155882520),(1623,7584202832),(1625,1040449724912705683),(1628,6509994032),(1629,6510067772),(1630,64987400661665223802036359),(1632,1035949974515990728),(1634,125908847091913),(1635,97867676172351),(1638,14899929241),(1640,68725986951193),(1642,68726725247029),(1644,140199679279254),(1648,139103322128580),(1649,140204713017569),(1650,887310291930628229),(1651,1013429776953188487),(1652,9445881522748464136354),(1655,572013783632502857),(1661,8389402718),(1662,563012082607030308),(1666,950360688592978068),(1667,125908511432852),(1671,65894242622850078675615876),(1673,4649079464411789738028),(1676,4686036006804967399511),(1677,572025879535558743),(1682,139104932864153),(1683,4169428084752130842649),(1687,1153045214430617760),(1688,572010485164728345),(1689,53330340872217),(1692,55528894382100),(1694,17181909173),(1695,47833453633555),(1702,66496380738436621734060102),(1710,53332488618001),(1711,68726725287996),(1713,563012082741321764),(1714,1148555359436914863),(1715,109957673000977),(1718,69826371084375),(1719,2576128491667288936085707345477676),(1720,9297974255951700541564),(1722,124809335308436),(1723,53332622811168),(1724,12876304794493026664514),(1726,463924642588180487),(1727,1026938368556441637),(1731,508967237542551600),(1732,1008926177124515936),(1735,945868635180155013),(1736,222108462850094),(1738,572024230469533775),(1739,423386199232208969),(1740,12685050031),(1744,101167217688724),(1746,120959769190533),(1747,990906280721301637),(1748,990907379897245829),(1749,572025879736934462),(1752,436891499951816712),(1753,508950742586228783),(1755,262474119257666047147497807878),(1756,828750302635253896),(1759,309519165997544756919495245870),(1760,8486358059002610696326),(1762,68726725271643),(1764,15089828501747556081668),(1765,1062975421308764293),(1769,12148048025),(1770,139103322169540),(1771,139103322169477),(1772,1843415),(1773,2150158270771006118243477641109550),(1775,55531914371117),(1777,743162665576996924),(1779,53330475089945),(1782,29140279427077),(1783,32989308690452),(1785,12683968537),(1786,563017031214809165),(1787,40135395934233),(1791,1035941177416278183),(1795,17181909145),(1797,563012082741321781),(1799,69827377856572),(1800,7583735840),(1801,90713736257556),(1802,4685981958111746515017),(1803,1819524075560099884),(1804,495452590168531017),(1806,10773348927598967717892),(1814,88255274414896243519307780),(1815,8389492795),(1816,925803),(1821,3221397509),(1823,3557138452),(1830,77078245372382394145046678),(1836,47833655312391),(1837,1008875592206417944),(1839,6241632277),(1840,108099036849946628),(1842,855785094336774152),(1844,104465954029703),(1847,9298172442926566744188),(1852,67623992074276),(1854,563000534983155748),(1856,9408965503957450621081),(1858,563012082606833700),(1859,140200082030615),(1860,12819202210),(1862,508963388110798895),(1863,62125964001297),(1867,123155436830816),(1868,29140078297108),(1871,69827176136751),(1873,1148554809681158351),(1874,140199679279127),(1875,136349576364152),(1877,9150598490336890331256),(1878,1117016417612955768),(1879,1148554259388268664),(1884,1677901844),(1885,62129655373872),(1887,981896882443313287),(1888,70126184003803232857030790),(1889,7342632901535245418628),(1890,138548599619708),(1891,127005539819670),(1893,900804048248143944),(1894,140204444106905),(1895,262474421489161483201370275844),(1897,62128917037073),(1901,12685025454),(1902,77380661434350473959612578),(1905,1153061709319626942),(1907,1076464776895651990),(1908,140754200338633),(1910,103915929772164),(1915,9445881522747927412910),(1918,136899936329864),(1919,9150598493085132955768),(1920,136899936329876),(1921,12684501024),(1923,9445746397716005118153),(1928,9445872513899271258321),(1929,2515298598551167508531403343544364),(1936,40135395950599),(1939,1139547610426384585),(1944,138001461330070),(1946,127005942448278),(1947,508967235126427693),(1948,1842034377115516977),(1949,8191286718314249896081),(1952,801735302813335702),(1955,9150485846462619131924),(1956,1076422439858675760),(1957,53327991832584),(1959,76473745614135025456455860),(1960,9445872501804106473676),(1961,29139474219027),(1964,391830761445163027),(1966,14905541226988136923168),(1971,1148557009844371552),(1974,62127306211353),(1977,1044961022799741061),(1981,127008962584740),(1984,810731505945059460),(1985,116011228774550),(1987,4899242001),(1988,62129185398792),(1989,125908712800453),(1990,76473081297118850762317849),(1991,53330475188249),(1993,125908243038405),(1994,1148557008301531284),(2001,3556974614),(2009,1035911484024823841),(2011,53331481927712),(2014,4685981958111276752969),(2022,8264943077023875334207),(2025,140198001115188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d401d806304f5 0xaa201dc0790e8a 0x17f464383010572 0x112c37087990e8a) (w 0x36c3cb8079007a 0x13f201dc09b0076 0x13f201ec4a516c2 0x18203cc419098a)) (q (w 0xee40924061830a 0x29e0748acc8137 0x1f1a057c2b11b41 0x20d43bc40b3800a) (w 0x2fe08688348173 0x36e5f980e50ef1 0x18f2092c2df1529 0x12d4443412f893a))) (q (q (w 0x27da0d0c0ef02b7 0x1de413b8cb308a6 0x6e608782231422 0xe620e5c0051051) (w 0x1de20e9c05f00a6 0x1de20f7c11d022a 0xbc470741fd8222 0x14c02882ac840b)) (q (w 0x8b649a803a8447 0xbbc707820f0505 0x18a43728332841f 0x1ec3ae423188be) (w 0x92600287de848b 0x1f72128c0050fb5 0xf8c5fc425f800a 0x148c7b98925069e)))) (q (q (q (w 0xaee3bc827b8ad2 0x22c0bb8411092d 0x1de45fe805900ba 0x3c0b0827b11be) (w 0x57432f86650cc6 0x19fc75185690a46 0xaea045c4f518b6 0x30da0bbc52311be)) (q (w 0x300c3e342bb8b62 0x237c7b9877885e7 0x7c461b86350c7e 0xa9422583650baa) (w 0x148c2b4800f0c0a 0xe417987e4860f 0xc1a179c00f0116 0x5847a782f310de))) (q (q (w 0x15a4291815d001e 0x114c60a408b8116 0x148c1528b4904ee 0x1d0c0e1415d8ad2) (w 0x3c5fc83750442 0xa941a781ee854b 0x1144129867e85e7 0x316c50b829f1f16)) (q (w 0xa842b082f3054a 0x148c2b4855f06e6 0x2ab432f89ec853f 0x14fc61b815d03e2) (w 0x316c00785690a46 0xc1e3808d8882bb 0xaec0a581f113d9 0xf7c183867b18c2))))) (q (q (q (q (w 0xa7c62d877102ba 0x15a429182a505e6 0x5da0a5c08b001e 0x7d44f6821717fa) (w 0x19ec15d815d83e2 0x316c00785690a46 0x1f6c01c867e842f 0x85e1ef8216853f)) (q (w 0x19ec10b815d186d 0x58462d8523053e 0x24820aec00f0ad2 0x7e43a742178bd2) (w 0x21bc33c87f90fea 0x316c2b4816102ba 0x88413d81c282bb 0x9ee1ba800f17f2))) (q (q (w 0xa7e01c867b0fb5 0xaec0fa862302ed 0x148c1bd83b10772 0x9ec1a28569001e) (w 0x15842af82a103ae 0x316c14f827b02ba 0x3c2b4852302c2 0x5de01f87f882bb)) (q (w 0x22e045814b02b9 0x2a3a0a5cdc90a11 0x39c1ed415d893a 0xb2a0fac44b16ca) (w 0x20d40fa8ce501da 0x42422589f50116 0x3bc10041098022 0x2fcc5b886e483eb)))) (q (q (q (w 0x9bc159858f12c6 0x25a100c1450ebe 0x7d413782010a42 0x441598d3d0c16) (w 0x305c01d42018116 0x28dc09542018402 0x9bc07580e5116a 0xa7e17583fa84f7)) (q (w 0x28dc02a81470c6d 0x284407386fb03ae 0x3cd40c88a9b03e2 0x22c15a8bcb05aa) (w 0x22c1008751020e 0x85e10b827e8403 0xacc1378af70529 0x9bc15985208543))) (q (q (w 0x9c4a48734854b 0x29dc04985810542 0xf544b187ab14be 0x4ac42980f105ae) (w 0x18941328145054a 0x22c15989f504de 0xbc43d141458402 0x5160a2803b0402)) (q (w 0x19ec69e8d250f59 0x80445287dc8403 0x23c69e80d30076 0x3c9c33d8335096e) (w 0x5160458145007e 0x349401c82010fc9 0x4be09784948403 0x80401f82a185ce)))))) (q (q (q (q (q (w 0x79a100c8030076 0xa9c01381c914a6 0x259c3d58a770b02 0x1dc1ea8edb12c6) (w 0x1de43ac885301e2 0x182430582a503ea 0x9bc0088bc904ca 0x80415989f50fa6)) (q (w 0x3682013c08b028a 0x6c06d80eb020e 0x51613782b30eb2 0x26720fac311143d) (w 0x3a1c3fa818b13ea 0x8060a282b304de 0x5160a280030fe9 0x23a132ccfb0fe9))) (q (q (w 0x99441442a593ea 0x20ac0a284c7054a 0x5163fa82b30402 0x77441e849f02ad) (w 0x233a0abc4c7134a 0x12c40ab882b1d0e 0x1edc0c589f50fa6 0x9c3fa8829102e)) (q (w 0x2ea20abc08b054a 0x9c0ab87591d9a 0x20a20abc08b054a 0xa9440181b111ea) (w 0x51401d815704ce 0x2e20abc08b004e 0x2d43ac40b983de 0xec4fa87d30212)))) (q (q (q (w 0x1f940458027028a 0x9dc506415782ae 0x2e0a100c1ef0172 0x15946c7848d081a) (w 0x112c60c836d1622 0xaee05a87d284cb 0x21e415d426584ca 0x7be225826503de)) (q (w 0x1f947c682a11051 0x55c15a875903de 0x22c40181450076 0x1a7c3eb4145804e) (w 0x7be544880702af 0xe43e3869f0fb9 0xad40a2803b03de 0x1d720f7c08b0566))) (q (q (w 0x1d443a68c170072 0x51404581ef04cb 0x7be159803b056a 0xaee34a806503d1) (w 0x140424e841306d1 0x2cfc28142cb89fe 0x13042628aa9075e 0x3e3440f82bb0596)) (q (w 0x37c069818b04b6 0xec60b81b101ae 0x37e15982b50f82 0x201a15dc6950a11) (w 0x37c3ee8f8d12ae 0xacc01d818b056a 0x305c7c687be81bf 0xb2e01d87a90f42))))) (q (q (q (q (w 0xec7c688c9100d 0x1422179c2b3056a 0x255c179430789e6 0xbce159818b0076) (w 0x62c0918f53156d 0x35fc7a5806500d6 0x22c16580df05e6 0xacc01d82b5028a)) (q (w 0x514045826503de 0x196159803b056a 0xec032824b0265 0xad404587510566) (w 0xdcc276847e81bf 0x1d4406f88c88267 0xacc01d82b50116 0x11ec4a887ca81bf))) (q (q (w 0xb94463811b053a 0x44045844b0076 0x37c03282b3028a 0x37c159803b01ba) (w 0x1f2c60b87d683df 0x992165ca8f04cb 0x1b2c069818b1366 0x7bc13082cb093a)) (q (w 0xacc01d806501be 0x2132130c08b028a 0x62c13284250cc2 0x514045844b189e) (w 0x37c03282b30076 0x7bc01382610cfe 0x37e08d8c4680cb 0x2e409581d71151)))) (q (q (q (w 0x2e422982008173 0x311c25d80128173 0x182c05c844b1832 0x2364277867e8173) (w 0xc01d41ef8c12 0x1c0405c81ee84c3 0x2e60328145004e 0x2e20f7c74316fd)) (q (w 0xb6447340b98236 0x305c3f4426584d2 0xbce16181448597 0x2fbc08080810255) (w 0x2ea2040c139027e 0x8c2095c9f5011e 0x28647038ba90c86 0x1d3413d801b1ba6))) (q (q (w 0x44095826f0006 0x109438440038076 0x27d416687cb0257 0x9144fa81568463) (w 0x445d28231100e 0x2e4179803b0006 0x514013808b00ca 0xb5c6f189628007)) (q (w 0x6c06d885301d6 0x258200dc26f0fda 0x1d3c7b681a91be6 0x1f2200dc25b0036) (w 0x1fe200dc01b13ea 0x6e3ed801b054a 0x112c30581ef0401 0x305c0bb401b8036))))))) (q (q (q (q (q (q (w 0xec08487db011e 0x5144fa87ed0036 0x19600180270116 0xec03288550e9d) (w 0x22c3f681450036 0x1e1200dc0270006 0x1f6c01d88c70496 0xec60b87f90072)) (q (w 0xad4159803b05ca 0x51400187ed0036 0x3bf2001c08b004e 0xa2a00dc087031e) (w 0x33ea013c95d06aa 0x9cc1684065898e 0x23e0bc89ac8117 0x30ba05cc49d136d))) (q (q (w 0x77c49440db8b96 0xea075c58f12d6 0xb0c41440ef81de 0x10cc67386d28213) (w 0x4c68741458872 0x77e114830c82af 0x2b7407886e51a09 0x80600c83b683df)) (q (w 0x802118cbf702ed 0x8ac5fb401d803a 0x1cea100c60f1416 0x640ab422b9ace) (w 0x12cc25d801c8033 0x92e21c801c82af 0x236a13dc0d71a71 0x113c0a242a585ce)))) (q (q (q (w 0x85460783a1059b 0x6d459942d1868a 0x3436641b58b26 0x1184410890b1d82) (w 0x24f41a2856f0006 0xc361a38ec085e7 0x186c25980c508bd 0xcb67c5845c818b)) (q (w 0x26a1abc3b51ea1 0xd5a04dc00309aa 0x3e2c60643578966 0x24221b4c15706cb) (w 0x8f6275823d0812 0x39321b6ca930075 0x13c479d437189e2 0xdd62fa846086e7))) (q (q (w 0x85460782cd0a25 0xd9e1b38cbc859b 0xdee1738e791241 0x2ffa171c34505c5) (w 0x12a44c7438587aa 0x25fc01d43a785ce 0xee427280ca8753 0x9ce139803a8197)) (q (w 0x16121dac2b517bd 0xc74191822f1d32 0xee624f84fe876f 0x13a21ddc8530075) (w 0x1440f43c18626 0x5f406e8e9887b7 0x6ee0dd803a87bf 0xea14bc2970075))))) (q (q (q (q (w 0xa5401d43e1906e 0xace159803a852b 0xea14cc2990075 0x9e4079429b8536) (w 0x396072803a81e7 0xea074c0e90075 0x3c401d428d851a 0xa3e147803a81e3)) (q (w 0xea158c2b10075 0x9c401d426f84de 0x6f60de803a84e3 0xae20e0c1c10075) (w 0x9e40e142b984f2 0x71e13c81c68387 0xea17dc27905f5 0x219401d42f785ee))) (q (q (w 0xfae436803a87c7 0xea1f8c9610075 0x368401d440592fa 0x10564b1803a881b) (w 0xea20ec8e90075 0x25dc01d44399456 0x11464b3803a888b 0xea229c9110075)) (q (w 0x290c01d445594c2 0x11ee4ff803a88c7 0xea23fca2f0075 0x2be401d449994fa) (w 0x127e532803a8937 0xea252cc8d0075 0x18c401d42918522 0x12ce13c8c3a8963)))) (q (q (q (w 0xea25ccb870075 0x225c01d44bb9256 0x135e6d4803a8983 0x3662270cacb0075) (w 0x35c401d44e984f2 0x13f676e803a89e7 0x2622290ca570075 0x9e4346452d84f2)) (q (w 0x14d613c8c9a8a63 0xea0b6c16d0075 0xb0401d45398d62 0x14fe69e803a8583) (w 0x3e0201cc2790071 0x286401d454f84f2 0x155613c8eec8aa3 0xea1adc35b0075))) (q (q (w 0x7fc01d4557912a 0x11a6234803a83ff 0xea2acc2790f59 0x9e4058400f801e) (w 0x336066803a8163 0xea1f4c27907d1 0x9e42084097812e 0x1576334803a8823)) (q (w 0xea0a1c1430075 0xb1c01d4017802e 0x1ee03d803a858f 0xea170c27905c1) (w 0x374c01d455f9a0a 0x159647b803a8ac3 0xea122c2450075 0x22c01d40af815e)))))) (q (q (q (q (q (w 0x29e053803a8117 0xea2b3c2790d99 0x7bc01d41a18342 0x7be13c82e28077) (w 0x9e622c842f0711 0x1c4a0d5c1ab0505 0x1f1a171c1170222 0x150a217c1a91bee)) (q (w 0x376a2b4cf8b1aea 0x177c6e282bd130a 0x28245378e0f1b2a 0x1c4a2b6c60f1bea) (w 0x163c05c405b80b6 0x32b43ae84df1e0e 0x26c3ac815b066a 0x1d6c33c8ee90ea2))) (q (q (w 0x15de19a803e8173 0x15de2bb8f951059 0x15e603e8bb30f79 0x6942c1c1f9104d) (w 0x56c2bb86250172 0x161617680ea8173 0x15dc05c8805104e 0x188413885fe8b47)) (q (w 0xe6403e87788b57 0x171e42284091766 0x174404881c703bd 0xc4c1ba8671068e) (w 0x137c00882630a5e 0x14fc0ad809b003a 0x24cc40741c78cf2 0x77e19b89571006)))) (q (q (q (w 0x77c230844f0b8d 0x5e429f82fb038e 0x7426f84330a32 0x168c00186790136) (w 0x18940ad80b90b5a 0x10cc12540b98aee 0x3342fc8c4082b7 0xe5c1d080550982)) (q (w 0x1d1c356405586b6 0x704078804108c2 0x66a066c35b0f7a 0x375c53480c318ce) (w 0x30e43884db0896 0x150a0cdc2dd053d 0x11942fc80ed0aaa 0x3b44d541c788ba))) (q (q (w 0x1a2c56f8f5881db 0xc0c70b86c510fa 0x32ec0a081dd139a 0x1eec0b141df830a) (w 0xbc198424b8cae 0x113c0a283970822 0x303c1a282d11916 0x30642a7429f842a)) (q (w 0xbee178898e85a3 0x29bc41c84a30719 0x12ac46d437591b6 0x1fa21bac2ed06ea) (w 0x3e2a1c6c7f91bb2 0x112c6ea8c4704a6 0x70e11081c28867 0x151431f898f0fd1))))) (q (q (q (q (w 0xb9424e83450ade 0xb9430280d31c26 0x8862b7834505c2 0x172400680311d81) (w 0x15bc00182210ace 0x1ec44634221868a 0xf442cf42e185ca 0xbc15a8a9a8a5f)) (q (w 0x155627a82d50fb6 0xab413b819100b5 0xad46d583010552 0x1fa43f587e5116a) (w 0x1f7c703867b0cf2 0x16e3f385550006 0x169c4d682d716ed 0x1cc22aac67519d2))) (q (q (w 0x1f9a2b3c18f03e6 0x32243f54577856a 0x10ac2da8cae8b3f 0x1cc402d87db0fca) (w 0x15dc64487eb031e 0xc3ef85670fd2 0x35fc43545678fce 0xad42b387c70722)) (q (w 0x17743f245778fce 0x1f6c00187df0aee 0x1f922bbc7e700b6 0x261a2bbc57704b6) (w 0x167a2d1c6750626 0x15de3f382b50aee 0x15dc3ee82cb0fc9 0x1f1c09587e48b3f)))) (q (q (q (w 0x15dc3f4859f0722 0x16e02d87db0fce 0x1f9c15a856708f5 0x1032095c05b04de) (w 0xad409588b501de 0x1cc202dc7e700b6 0x310409687c71f0e 0x6a40e085fd0e26)) (q (w 0x3bc14d82950aae 0x1f6c0c687308257 0x3bc09c8191031e 0x70445a812b05ae) (w 0x12744b287da88f7 0x4e422f81790322 0x22d4389812d0e62 0x191417e412d8f8e))) (q (q (w 0xd3c0b684d7044a 0x31041388273025a 0x11ec23f855f052e 0x16c2095c0ef0256) (w 0x6c4297412d8c8a 0x4e60f68b950eae 0x6fc2a182270081 0x1a045ea867c8083)) (q (w 0x204c2f68ae0837f 0x6a473e827d1052 0x7b600285b10a86 0xc141e481db0699) (w 0x32bc00585ed149e 0x152c12d888511b6 0x7b43ef87e50b6a 0x76e24e82e50a4e)))))))) (q (q (q (q (q (q (q (w 0x1fac0498005048d 0x2f1c25e41db83b6 0xb0c3fb41ed8762 0x76c41381ed0f3e) (w 0xec41a9844d037e 0x17e402080071916 0xdac20381eb0662 0xe842b7856b0812)) (q (w 0x24f441083450732 0x6fe00885f50896 0x7040b6812d0531 0xcc46458041037e) (w 0x17f41d8836b03d6 0x4441083990bf2 0x1572020c345127a 0x112c020837f03a6))) (q (q (w 0xd141cc83a10ad6 0x4b649e80111042 0x4dc0bc82e50481 0x1740e985fd08ae) (w 0xe842b5844b06fe 0x4441083450732 0x5b649e8041025a 0x16a41bf805d1e81)) (q (w 0x74c096816d07d2 0x15ac020801906fe 0x17f41a283a10732 0x2084225844d0bf2) (w 0x12f2020c93d0022 0xbc4016412d87ae 0x4e1ff8012805b 0x4402081450259)))) (q (q (q (w 0x13ea0b6c93d089a 0x38fc13f87a70bda 0x1fd43f882f1037f 0x93c74641db8fde) (w 0x7b61d381da83d7 0x204a055c4a10155 0x7b440f8829058a 0xccc069856b0086)) (q (w 0x5b46d28c8b03de 0x1040a2811f064a 0x5b649e844d0022 0xe7425983430025) (w 0x71c0bd40138bf2 0x17d400c815707b2 0x60c747417b889a 0x1412887e50e62))) (q (q (w 0x1fdc38c873c8307 0x29120c1c44b0306 0x209c408873d04ba 0x5ec21a8182838f) (w 0xd140b680130ade 0x4402081451042 0x20ba009c93d089a 0x4b400b81c7000e)) (q (w 0x1409640178826 0x4ae158812a82db 0xe742b5801702da 0x100c21a83ff0802) (w 0x3bc1eb82f30032 0x1040a28013094a 0x17e4226844b1042 0x24f41a280110bea))))) (q (q (q (q (w 0x92416287e48027 0x108c2218b69000a 0x357200bc41307ae 0xe9c414873f0856) (w 0x1040ed87f88083 0x5c1cc836b02ae 0x7200bc043093a 0x85425a8ce7157e)) (q (w 0x1de403f8c0f068a 0x106009858b127a 0xd20a2c435157d 0x11d201ac39900b2) (w 0x4b42468491020a 0x5140ab818f006a 0x34c08f8325002e 0x15ac641401780fe))) (q (q (w 0x55c246812c806b 0xdbc1b3847d0732 0x5e00b807f021a 0x10e2082c13102dd) (w 0x1fc01a8c41002e 0x162c49e87790082 0x5e1a28013181e 0x1234248810517d5)) (q (w 0x17402c8443003a 0x1de40208c4107fe 0x303c1eb858b127a 0xb441640598026) (w 0xb641387f702ae 0x71c417861911dd 0x10d42008b690806 0x1641ce856f005a)))) (q (q (q (w 0x1fc01a84390826 0x24f43bc8041002e 0xd140098c0f0b16 0x20b406983a6805b) (w 0x15bc1b587f702ae 0x5c01683a10732 0x24f43bc807f0082 0x31042c583450872)) (q (w 0x942009c013181e 0x306c3fb4017896e 0x62016c0130eb6 0x103a00cc44f089a) (w 0xb9c10b403580ba 0x4160be875a80b3 0x1d242ef412d8026 0x4b44aa41318352))) (q (q (w 0x5b6009875b00c6 0x2524094815517c9 0x96c590808a82ab 0x20c03e87bd1e06) (w 0x18c09681550e7a 0x5b441380130eb6 0xabc18083e68117 0x144029873d04de)) (q (w 0xbc079877900fa 0x163452741558026 0x9745c0854302df 0xe4c40885790e7a) (w 0x20bc2fc890f0ad6 0x1ce45ea80b91882 0x1d6c413834502aa 0x1fdc10a815b0026)))))) (q (q (q (q (q (w 0x5b41ad408b8116 0x67a045c3450116 0x3a43bc415581aa 0x3320b6cd070972) (w 0xe6425b82f506d6 0x22c1a2821502b6 0xec2fe8ec2819b 0x3341ad8399181e)) (q (w 0xd14008821502b6 0x22a422e417b8116 0x1761a2805d00be 0x4402e84c108c9) (w 0x240c416405d868a 0x96c29b855300bf 0x4b478183f1104e 0x154a0c1c17b104e))) (q (q (w 0x1c244168a91122a 0x104c3fb882704b6 0x4b41a281830736 0x17602e817b0116) (w 0x4b41378a910529 0x20b20c1c82704b6 0x1cf40a281570ab6 0x3c407481890f7a)) (q (w 0x22c1a2818301a6 0x1d6c02e817b0fee 0x176413825b0026 0x4402a84130059) (w 0xb6066849d068a 0x1ef202ac1f91059 0x1d6a0bdc44f028a 0x60e413801300aa)))) (q (q (q (w 0x11a41b8817b032d 0x20bc1858ea70c32 0x13fc0f087f7098e 0xa3c68387e70306) (w 0x440e081bd0a66 0x22c0968013068a 0x3343fb849d00ba 0x96c02f402d805a)) (q (w 0x2a4424d405f904e 0x4b4016882704b6 0x1ef40a2873c805b 0x34c07880e90312) (w 0xd1402f81e1005a 0x4c3ad808b025a 0x2a2016c0cd0fee 0x17e07b8dc902c6))) (q (q (w 0x3ae2066c3bf139a 0x21f41df80cd02aa 0x4c3ad87bb139a 0x33143f3812d1036) (w 0x152066c827005a 0xdac2a180190b4a 0xe642fc828f0982 0x8540ad8c0f1916)) (q (w 0x17401680cd0fee 0x1d6c41383450022 0x209a016c08b0026 0x156016812d1c22) (w 0x18cc31785d71401 0xd7c4e4846c80bb 0xaea045c4c50b6e 0xb02011c09f0046))))) (q (q (q (q (w 0x6422f409f8566 0x9e3078026819b 0x33ea096c4c30771 0x1844281806107de) (w 0xda2030c4a90c5e 0x6f42024145847a 0xacc23184530406 0x5ee16c8dee82ab)) (q (w 0x29ba0c1c0030b5d 0x62670b86c90b82 0xd420cbce171975 0x12dc5ad864b07ba) (w 0x11943da80ae833f 0x71e2b080ef0dca 0x3bc13782b10961 0x3bdc274864a83b7))) (q (q (w 0x255c3ae41e18c32 0xc146b741ed8eb2 0x36ac5168df50016 0x7be30789530b6a) (w 0x1d4c00781a70ea1 0x1d7c3aa832503de 0x1bbc585837c834f 0x16fc26683f6842f)) (q (w 0x69c3ac422588b2 0x65a0d3c0050eba 0x23240d341979b22 0x1a9427c8e5f06ea) (w 0xbb418e8e0f07a2 0x82c2df8c330902 0x1d54192883914de 0x82e30786510602)))) (q (q (q (w 0x1d5419282ed0431 0x1d42105c3010416 0x5343a9800f0402 0x29bc1fc85b50b7a) (w 0x1d54192820b1072 0xc4c3af42018602 0x24346be42018402 0x9a413581af037e)) (q (w 0x6fe13f82830bda 0x136c151884508f1 0x2e5a105c6791796 0x2f2c10582a30ee2) (w 0x3ef4408420b8006 0x2ada10cc7e7105e 0x9ec4864227809a 0xa9c17182670042))) (q (q (w 0x7241908301055a 0x1f8413281b51226 0x9840c5825b0f42 0x1f9400187df0fba) (w 0x8f6300805b0e9a 0x15bc3e38f490aa9 0x1f9412d87691146 0x180402d874d0316)) (q (w 0x27943e34241847a 0x9043f585b50fa2 0x1f9400187df047a 0x88417087dc847b) (w 0x178421282218f8e 0x16d4300805b04b6 0x90600187df0fca 0x886300805b0441))))))) (q (q (q (q (q (q (w 0x8842128ac30b45 0x9043f587e504b6 0x1f92110c23d0566 0xacc5e4423d9c22) (w 0x5f411e82210fb6 0x886300805b0e9a 0x7f624f81fd0751 0x8aa0c7c18f1e75)) (q (w 0xc43bc422b92f6 0x1ada09fcbef027e 0x1e6254863300f2 0x3c0477e82231315) (w 0x9061788d5e847b 0x91e27684e71b11 0x112c63e80c50911 0x8bc3bb40c586de))) (q (q (w 0xc8c022831d07be 0x37417281290246 0x9762ca8aee845f 0xdb2132c2b31795) (w 0x1d92138c26f070a 0x1d640758751069e 0xdc21b823a84e7 0x9cc2c081bb0062)) (q (w 0xbb40c0872501e2 0x5e408b81110e3e 0x6143a786d5048a 0xdc3d982ae806f) (w 0x5e413784e30626 0x5f420e81850e9e 0x6066898736806f 0x24a40d6831b1c5e)))) (q (q (q (w 0x1d642c782ed04b6 0x5f43a88755048a 0xdc36a800f0ca2 0x6140be874e806f) (w 0xde20e8037035b 0x11140d48e891cc9 0x11c031826f0976 0xac409a82b1023e)) (q (w 0x11e0778179020e 0x5f46ec81a70e99 0x11c0d68037026b 0x1d4c6d58758834f) (w 0x2f2401f817d0ebe 0xdc18081a7020a 0x45c1378a37035a 0x6ee08b83e1008e))) (q (q (w 0x9c211dc0970819 0x9bc04b8bc908a2 0x8ec088871f0006 0x69c08281bb035a) (w 0x41204bc17d008e 0x11c01b81ad026a 0x1fea01bc0970566 0x13ac00e40479bb2)) (q (w 0xd64013409789ca 0x2d4a013c1990516 0x1182096cb1b025a 0x19e404d413581e6) (w 0x46627681188137 0x2fa20d3c4dd048d 0xc66041bb8006 0x91e0c982f88477))))) (q (q (q (q (w 0x25d2138c0110599 0x15f434742738afe 0x9fe33b84fc84f7 0x31a145c19306f1) (w 0x4440040c78192 0xa8e1938b728193 0x76a15dc0030b39 0x183c74f42c18026)) (q (w 0x8961af8224858b 0x24e2024c51f0091 0x62c12542cd916e 0x14f40e185408497) (w 0x9bc15885508387 0xfd42f78a6685b3 0x62c29c427d84fa 0xb94012822e85c3))) (q (q (w 0x207c012c17d01ba 0x4144d0422f8f7e 0x173415d42e38eb6 0x16fc43142f3862a) (w 0xbf6006830c85f3 0x1faa186c6df016d 0x36fa18ac7e91c1e 0x81446d83278946)) (q (w 0x4f408587788667 0x88c3bc410b9b72 0x143ae410b8216 0xcce1788332827b) (w 0xd0e25784b51959 0xd4625c835b0e41 0x149413b84930911 0x1dec23c872113b2)))) (q (q (q (w 0x1dac1a38341090e 0x8f21a9c44b113a 0xb944d682b502f2 0xed43bc423d8fea) (w 0x8f21adc5fd089e 0x112c0a2423d8626 0x11441ea8dc0828b 0xac413782d917be)) (q (w 0x26f4077436781de 0xdae0758a0b01a6 0x1461b7805113b1 0xd421bac7a30fe9) (w 0x63c044435186a6 0x10c4c540899082 0x34c45d418f95f6 0x15841ad863886a7))) (q (q (w 0xde6270856501de 0x1de21bec64307c5 0x10521c2cec31822 0xd421c9c0f10e86) (w 0xd46225889d02da 0x7621cdc44b17cd 0x20fc11fc2a9047e 0xaaa154c277022a)) (q (w 0x1c840808277047e 0xad4001807f010a 0x34c46482c080ff 0x15bc3f681070276) (w 0x1fe15a807f0c16 0x1fc042c0030d0d 0x8f41bc413b8a4e 0x4ee03f813b0fda)))))) (q (q (q (q (q (w 0x2aea116c76b0459 0x16d452785e1083e 0x16d42c48842847b 0x1fec15a87f5020e) (w 0x1fc3e483590276 0xda03fc0030fde 0x4e60ac8ae70272 0x1b6440c81f7042d)) (q (w 0x1bac38781390312 0x183c1ac8cef0592 0x1fc43d281ef044a 0x4e623382510ff2) (w 0x4c3f682a103b5 0x1fe408381390f92 0x119c03f87f704a2 0x6a435e87f48273))) (q (q (w 0x1634291834f0a86 0xabc0e4860f1242 0x8b40a68301020e 0x119c12887f90f4a) (w 0x4e43f7807f0fee 0x113c14280d08277 0x148c09d87791316 0x53418082390ca2)) (q (w 0x1fbc3d2822d020e 0x119c12887f90272 0x9f2068c07f0fee 0x305c40c8d6f004e) (w 0x18bc49083d10362 0xcca013c60f05ce 0x190413d825b0a9a 0x9c3f680d104ce)))) (q (q (q (w 0xc0c31782c507a2 0x8b4173814d1242 0x1fe430787f10f4a 0x119c03f87f704a2) (w 0x47c72d40278272 0xf0412b40d1804e 0x148c3fa86830bbe 0x1ccc1b98a390fde)) (q (w 0x6a400987c900ea 0x79c48987ed03c6 0xc041198237020e 0x9344a2831b02f2) (w 0x9443fc80d105ce 0x1fec03f87f708ce 0x8d44894075804e 0x1de2068c24f179e))) (q (q (w 0xb7c6f741399b96 0x11c41f9846e8277 0x4c60b87ec829b 0x142c1d741898f92) (w 0x76e6df8595172a 0x472c86db04d9 0x163c2ca81db0dde 0x39640a787a68003)) (q (w 0x1e941fd86df04da 0x26b43c080750fe2 0x1fd42ca818905ce 0x1fc3fb82510ff2) (w 0xdcc2b441db88ce 0x9a41a983c1020e 0x9c3fd858d03b6 0xb9c4d681790d06))))) (q (q (q (q (w 0x10a439987270602 0x119c12887f90312 0x1fb403f87f70fea 0x7de24e81af0352) (w 0x26b40fb814f00b1 0x9443fc82e70fea 0x7de233807f0fee 0x18bc30985871b2d)) (q (w 0x85e1738bb919aa 0x2e541418e3b03b5 0x62410b81f706f6 0x1fd403a87a504b6) (w 0x119c12887f905ce 0x328a03ac07f0fee 0x1fe403a8189806e 0x119c3fb82510fea))) (q (q (w 0x1fe43fa836b00fe 0x1fc3fb846704a2 0x119c12887f905da 0x37b203ac07f0fee) (w 0x385c18d407f80d6 0x1fc3488e3f04b6 0x12bc0ad407f84b6 0x720edc5190a2a)) (q (w 0x13dc0ed84df09aa 0x404072840c83b7 0x40603a87da81cb 0x11da0fbcf39075d) (w 0x19c42fa8c851776 0x120c24242178cde 0x4ec13d8058845b 0x8fe0c285c2846b)))) (q (q (q (w 0x1a12bc1010e9d 0x1e0f883111dce 0x1d720e6c1cd1e41 0x284408541f18312) (w 0x8cc39b8e2c8217 0x1ad40cd8e3b046e 0x34cc284830705d6 0x66e12d8de70316)) (q (w 0x10845548db70b41 0x1e4c79842858832 0xb0608381751d02 0x1e0417580371359) (w 0x1c9c01b832085d7 0xc4640e8724860f 0x319213ec1b104f9 0x4463e8097018a))) (q (q (w 0x6141768060818b 0x30a18dc74f00c3 0x24345ac40c38022 0x38ec15e820d0466) (w 0x26b44d78df70642 0x1c9a106c9b304b6 0x260a1a7ccaf1a26 0xaea133c267198e)) (q (w 0x7dc191436b8b96 0x2fc3bc41f784d2 0x31a05fc44b01ce 0x3314063c01d0a4a) (w 0x3cc1cd8c4718fa 0xdee225854f0822 0x1d621d8c4a91059 0x13b41e743b5945a))))))))) (q (q (q (q (q (q (q (q (w 0xf0606e8f468773 0xf0436582d1159d 0x1172168c44b023e 0x3d1c02a8805043e) (w 0x112c06e82d11022 0xee4428421f893a 0xcdc49988050896 0x306422e80bf1022)) (q (w 0x1d6c24e844b08be 0x23f441340bf843e 0x106c1dc8084843f 0x4344ec836f181a) (w 0x306436580e70ef2 0xdec008849d0896 0xc22586cb1832 0x2fc2548109093a))) (q (q (w 0xda42038c10817f 0xc30285730676 0x4261dc87ec81cf 0x24cc084410d8cf6) (w 0x5415441098fde 0x10f400e40158006 0xd0406342a9886e 0x3cc1cd8c47198a)) (q (w 0x1b2c60c84110a9e 0x31e001844b181a 0xc08442d1893a 0x4420d8c0d066e) (w 0x2fc24e82d118b2 0x2fc6ec87f68213 0xbbc0d540bf8212 0x134c26c83648213)))) (q (q (q (w 0xb46008841a8357 0xe8401889bf0a89 0xbbc36243498692 0x4410142df85be) (w 0xbbe008830a8407 0x1152185c01108a5 0x4419843658022 0xda60088a7a8663)) (q (w 0x12221bdc0110f3d 0x4474443b98022 0x9fe008827e8793 0x121a04fc011013d) (w 0x4441043cf8022 0xa76008829c87af 0xa7a1ecc0110931 0x440aa429f8022))) (q (q (w 0x71e00881c682ab 0x1a1c2c0110709 0x55c19640078022 0x462258c470e02) (w 0xcb66ec80330fed 0x112c06380df02ad 0x44c38f40df865a 0x3e2c04b8c4718d6)) (q (w 0x34c02b846118a6 0x25e3ae844b05f6 0x32c089c6750289 0xbee08d8010828b) (w 0x15cc43785dd0ebd 0x1d64001875305f6 0x1be46d543df9352 0x9745778597076a))))) (q (q (q (q (w 0x1d4c3aa83250ebe 0x1d743ac84250006 0x25a12ec9a907be 0xf7c12e80030196) (w 0x382c3a840979352 0x1d4c1ef875d012e 0x2fc4d487590006 0x21543e54097865a)) (q (w 0x97604b874b05f6 0x32c43781130ae5 0x1f4c544874a8197 0x25c12e87d70227) (w 0x9766ec87ee812f 0x31c5b484ef0475 0x43409a423b865a 0x6ec1cd800d01ce))) (q (q (w 0x112c001811b11b2 0x2c40d340e78a4e 0x276446c839b006a 0x1fec6d5811b0602) (w 0x5dc00187ef0fea 0x12d400e40b181ce 0x2c2073c4d90356 0x2c619680971bb2)) (q (w 0x1dc3fa8f890fd9 0x2c604b80b11bb2 0x12dc086c2a502ed 0x4d63a780e705a2) (w 0x4d43a885590461 0x1d643a7875f0306 0xcb404b80bf0162 0x2c46ec87c88163)))) (q (q (q (w 0xc0654097812e 0x2c619680970476 0x136c33c820b042d 0xcb404b80b10006) (w 0x15cc008867e812f 0xc08781611c0e 0x226c196809718b2 0x10046324011812e)) (q (w 0x2a1c0ab80c90772 0x112c5688345198a 0x2e3c0ab80c6812f 0x31e3ae80b18896) (w 0x3ba42b780970cfd 0x2c4403409789ea 0x31a058c2a510aa 0x25c0588751182e))) (q (q (w 0x31e14e80108163 0x6c406386c11051 0x2c43ac80971006 0x2c61968011017e) (w 0x1d7c04b88551011 0x25e19680110162 0xcb405f80df0219 0x37643a740b1812e)) (q (w 0x31e6ec87f4817f 0x2b6404b80b1008d 0x6e40bc8904812f 0x4404b825b056a) (w 0x294c65c40b1865a 0x25c05880c70036 0xec2008c32d0022 0xf34295401b8072)))))) (q (q (q (q (q (w 0xd7c571409787a2 0x31e0b186ee8163 0x3262dd84cd1411 0x1334065cd790959) (w 0xd647de83c70902 0x206c3dd87d5013a 0xb947ae40df8fce 0x25c37580cb030a)) (q (w 0x2c428f81b50512 0x204406f8055100a 0x206c3dd882d0072 0x25e41780110fce) (w 0xb9c0be81f71329 0x183c1e889208197 0x37c25180ca81bf 0x25c3ad881b0f76))) (q (q (w 0x25c0648827105e 0x443f3882f104e 0x1bac0be8b66812f 0xb9442c875a8193) (w 0xd642da854b0bda 0x20b401c88110faa 0x443f38827105e 0x1fdc25b842c8197)) (q (w 0x1cf445884bf098e 0x1eec3758e171292 0x15440281b51036 0xb9400887e7105e) (w 0x20bc02a88050162 0x3082058c0110fce 0x252439e843f1d5a 0x1d6c34d87f7096e)))) (q (q (q (w 0xb9402a88050786 0x20bc2da875b0162 0x443f380391022 0xa24413882d0196) (w 0x209c41680391022 0x2c600887e7105e 0x25e04b882f11b6 0x25e04b82f10161)) (q (w 0x8e09180d70045 0x147c07a846b1239 0xca43ea40b1897e 0xe4416818b104e) (w 0x32e3ad80110fce 0x2044008801b0fcd 0x154402858f0c66 0xe441682e70196))) (q (q (w 0x443f388271022 0x40c6e480a88037 0x129c07b812900da 0xe60c580dd1f46) (w 0x3722036c3130161 0x3741d782e51156 0x201440d87bb0942 0x1f9c413808b00aa)) (q (w 0x2a60c584ff0022 0x16442108eaf0af5 0x307403680a90786 0x443f3882d0c32) (w 0xf0402a8805104e 0x19bc306892080db 0x8c2c784bf0626 0x443f3881b0f76))))) (q (q (q (q (w 0x1a0c0db814b0316 0x201403686251ac6 0x206c3dd83c100aa 0x443f384f5104e) (w 0x25c3ad801b0316 0x26ba00dc0971ece 0x209c12d82b91802 0x25c18987d50eb6)) (q (w 0x1b660b88048047 0x8e17180f50045 0x209c011805500d9 0x4a200dc01b105a) (w 0x3740c584c700e6 0x282011cfa301ee 0xc1a02acd650be6 0x34bc5da406d84b6))) (q (q (w 0x1eba039c16b0a36 0x5c424b80cf0112 0x64400d4089826e 0x32ba04bc0330fee) (w 0x12fc28980a18826 0x14b440882190b6a 0x25c01987f70fce 0x1f54413882f0022)) (q (w 0x75c1808f828153 0x86403681fb08ba 0x145403984bf08ca 0x1fdc054882d0cfa) (w 0x4404b801b0066 0x20b2036c7d5104e 0x1b424e84b711b6 0x20bc17280330fee)))) (q (q (q (w 0x2172036c01b020e 0x1ce04a8239074a 0x7ec05184971d55 0x5d428982ff00e6) (w 0x1ce083819102e2 0xdc40fd86210111 0x1cc17a84b5028e 0xc4c160817500aa)) (q (w 0x440c8810709c6 0xcc3fb801b00da 0x1b6145823880ab 0x1ce60b80411009) (w 0x10440282e50929 0xcc3fb8055096e 0x1cc41640418036 0x6c01987f70082))) (q (q (w 0x140200dc82700aa 0x2743a540338456 0x268c3f540418eb2 0x106020875280ab) (w 0x1ce00180fb101d 0x2743db88170045 0x1f4a011c4c700e6 0x8c3ce87cf00fe)) (q (w 0x37460e80f701f2 0x8e001804105ca 0x1f6401cc039151d 0x1d7c3e188231056) (w 0x6c00882210046 0x95c28b87f48047 0x8e00880230083 0x20a202ac0550fd1))))))) (q (q (q (q (q (q (w 0xc2638b750a76 0x1ce00880550036 0x1cc41582870fb1 0x2743af40738046) (w 0x5fc7d987590e96 0xc008805500e6 0x32ba011c0230036 0x1fc43d280c9083e)) (q (w 0x3ef426684cb0b6a 0x1fec3ed80030fde 0x8c12b87f50f92 0xca011c01b0022) (w 0x131c70882b501fe 0xce008805b0036 0x61401982c31055 0x44011805b00ea))) (q (q (w 0x78477181568047 0x19d4019c0030626 0x1fa202ac01b0046 0x1f9402d874d0486) (w 0x207c01c40738022 0xe62128cd10f7e 0x109401c891f0eb9 0x26643ac4039830a)) (q (w 0x15403980391052 0x19cc00389228073 0x41c2fb827504ee 0x1e25f8ecd0626) (w 0xad4161882919f6 0x6c01180030072 0xc003403980aa 0x2fac0fd4007856a)))) (q (q (q (w 0x1c67d40738102 0x172003c1130036 0x1c3eb405d9d9e 0x1e02a80230072) (w 0x1540bb82f106e9 0x1c00d801104ae 0x1d3454487e8800f 0x443f2805b0442)) (q (w 0x4c40340238036 0xefc02f40398eba 0x205c0ef882a80ab 0x17e1728e110f6e) (w 0x1fe40483910ebd 0x2063a980130ff9 0xad407f818d0e75 0x17c1728e110eb2))) (q (q (w 0x25bc019405f8036 0x6c02f8e111052 0x200a011c023030a 0x255c3ac83910c7a) (w 0xbc4003801b1332 0x1040c280230952 0xaa463140078022 0xce02d874c8047)) (q (w 0x16d41448f13149d 0x26cc3e9404184b6 0x17e06e817d0a2e 0x34ba011c0230e49) (w 0x15cc19d8535011e 0x19ec69284b70c0a 0xb9427a800302ee 0x264415540898036))))) (q (q (q (q (w 0x41c06981fb00a6 0xad4029ca9b05aa 0x25617280030ea6 0x4242558d6f1459) (w 0xc0c1828441131e 0x25e1728dab135a 0x19e404d81f30045 0x6c55980970ebe)) (q (w 0xc94008803304b6 0x1d040ca80728047 0x8c15a8bcb03e6 0xc9404a8ab3012e) (w 0x96c00d80110066 0x41c08540238112 0x1a039c5070322 0x14a011c05f0046))) (q (q (w 0x1d64029c2b505ca 0x1c00d805f0046 0x56c047851a8047 0x19ec77484b706ae) (w 0x13d40bb80070036 0x8c17280070036 0x113c6d380f280bf 0x14442088ce1179a)) (q (w 0x24cc0ad8d25066e 0x18142b7880306ae 0x17c40784b7066a 0xc00881770cf6) (w 0x1c00d802309ea 0xc3d180808023 0xcc202fcc1705e2 0xd2420581a50efe)))) (q (q (q (w 0x14341a184b502be 0xa7c0ad83970a0a 0x15bc10a83451dd2 0x16d412d86250722) (w 0x1d4415a80728103 0x1fc6d583010102 0x17e02f8c1703f2 0x17c33c808f03b5)) (q (w 0x1c178801b0046 0x1dfc079405f8022 0x69400e840b005e 0x143425a871b0742) (w 0x3ba414f815b0a0a 0xbe2b78215068a 0x189401788c91005 0x17c029875901ba))) (q (q (w 0x1c00d80230022 0x4611087e8800f 0xc3200dc4350039 0xe43eb40239b92) (w 0xe5c0af837e805f 0x14e1048f368073 0x17e1ae80670711 0x1d3a039c1ad1361)) (q (w 0x204a039c073163e 0x68c092407f8492 0x111c38140818276 0x183412785628113) (w 0xbc446184a900f2 0x23e002883080f3 0x92011c1210045 0x39a204ac7b7102e)))))) (q (q (q (q (q (w 0x123c537409783ae 0xb2410789e71126 0x4ec1ac822519de 0x1d346ec80728137) (w 0xf3c21940a3816a 0x7ba054cdd51bae 0x3982058c755064a 0xe244e58029008a)) (q (w 0x1c0c20b85b7175a 0x3532022c359064a 0x1160228e190bae 0xcca064c5fb1109) (w 0xc941fe83050606 0x4440d481388197 0x16406482830b1a 0x224239405985ce))) (q (q (w 0x3c841c18e6108e2 0x105c20f823303ce 0x1e04192834f0dfe 0x22612d8e3b0e4e) (w 0x164044814f0249 0x1d4429180cb012e 0x7b43938c170602 0x1d6427a86010572)) (q (w 0x14c43ae87530eaa 0x2d400380730146 0x1c09e80a280b3 0x2f40004097816a) (w 0x36ac2b689cb091e 0xff4677809b0b6a 0x1ffc022400186b2 0x18bc31680d3093a)))) (q (q (q (w 0xb4c62e82f1037e 0x1cc27a84e30502 0x43af820106b2 0x1d5402c80970146) (w 0x2d419280070eb2 0x49c11383868003 0x20c456c87e8808b 0x1c5c264821a80b3)) (q (w 0x15fc68d87f080e7 0x1f6c56c87fa812f 0xd7402480b68137 0x1b1436e86910206) (w 0xce417c84308147 0xd7402f8387016e 0x17e36e86f50d22 0x1fe2051c0a30d91))) (q (q (w 0x19c05b40b5800a 0x1abc35986850dba 0x2de45bd86ea80cf 0x2de0c28fb7157a) (w 0x1f92064cdd900fd 0x10ec00d40cb95d6 0x33e1808c908037 0x2b24012829d0f39)) (q (w 0xf6c3f040d78002 0x1e84003802501bb 0x9600380d7000a 0x11a06bc0a90f95) (w 0x94117404795b2 0x1f1c56c87d8804b 0x3ce12e87de81bf 0x52423680f906c5))))) (q (q (q (q (w 0x3e61d584cb088e 0x70a07fc1090469 0x3dec291856b1382 0x4261e6833c8207) (w 0x9601281f90129 0x1d3456c89a30ebd 0xa743ae4095804a 0x1d2c6ec874f012a)) (q (w 0x256012874d0002 0xd1429e858d0481 0x9405f410b8a46 0x56c1a28102817f) (w 0x1d6460b8751042a 0x1c05f874d027a 0x943a780010e96 0x4f405887588207))) (q (q (w 0x1d4c00380bf0e9a 0x9c2058c0250206 0x1bfc27184fb043a 0xd1404087810eaa) (w 0x40c3a98c170ea2 0xb9c39380b10ebe 0x4f43ac81ed02f2 0x43a5874f000a)) (q (w 0x1c01280bf0e9a 0x2fe01287588163 0xb7c3968b090211 0x163c74280d119fa) (w 0x4f43aa80011516 0x1c05f8095004a 0x1d442b5810a81a3 0x43a5859901a2)))) (q (q (q (w 0x9404a813d0162 0x165402e4001800e 0x38406c80790c22 0x12a446183a70482) (w 0x8043aa832505e2 0x43a98d190ebe 0x2fc0588007027a 0x1cfa000c025012a)) (q (w 0xb940c687350542 0x22740fd829d1016 0x96000844b0026 0xe5432781690069) (w 0x741cd89d9199a 0x43c2258c470e02 0x27646ff826706a6 0x12fc087844b188e))) (q (q (w 0x960128001199a 0x1c0401acc530039 0x311c012820703f6 0x96000810f0896) (w 0x112c6668c53034d 0x93430b405d8002 0x176012805c80f3 0x34c1728079031d)) (q (w 0x47c192802500ba 0xd2012cac90002 0x4087844b188e 0xd6000810f0e02) (w 0xc940fd80430e29 0x34c5648001023e 0x1fec01a818505ca 0x966ec8ad9004a)))))))) (q (q (q (q (q (q (w 0xd63ec80131011 0x12741a582470199 0x4ec092808101a6 0x17601287e48087) (w 0x408080798586 0x3e4c5344081804a 0x2f740fd409597aa 0x125412f809501a6)) (q (w 0xc941d68731048e 0x43f08007023e 0xb9402e87e9096e 0x1faa058c0250102) (w 0x1fa404080b10daa 0x1ce43794081804a 0x1bac0bd85748163 0x165c0a784a3099e))) (q (q (w 0xc8c46d854d0b2a 0x47c19287eb062a 0x189401287e10002 0x2fe12d808105e2) (w 0x104c0fd81670161 0xc5c160834f00da 0x41c18984e30086 0x1cc40ca87e105d6)) (q (w 0x189416587dd075a 0x401281010102 0x1e402e80bf0ca2 0x17b413489c480bb) (w 0x6c413e88e70746 0x184482802f049a 0xc9411f82e5030a 0x1740028001023e)))) (q (q (q (w 0x40128101000e 0x239c1368e5880f3 0x38406c82690d2a 0x1bbc1db88930db6) (w 0x5040b2824d075e 0x61414989051f6e 0x47c192823f05ca 0x40128101000a)) (q (w 0x9603c800700ba 0x34c0ca8087125d 0x1f5c1d688c90e7e 0x174002811f005e) (w 0xbe01280070002 0x53c0a0815904f5 0x236c16284ab01fe 0x1f4a03cc2f1040a))) (q (q (w 0xbc409788030026 0xc9a040c001005e 0x236c162854d0606 0x408f8325040a) (w 0x21e12d872705e2 0xc5c1a783e51851 0x7c3e5872f0086 0x21c01a84e30582)) (q (w 0x26b41808179020e 0x9409783ad0e4e 0x2bd404087810002 0x174002802f05e2) (w 0x72c003401f800e 0x125c00e402f80ba 0x1b40fd80438e72 0xdcc27182c102e2))))) (q (q (q (q (w 0x20ac0ca81070626 0x200c1d680790e76 0xbc40008025025e 0x328400e402f805e) (w 0x134203cc16b1cde 0x7ec09b80630086 0x138c160817100da 0x41c18b80790cfa)) (q (w 0x221439f81790602 0xeb4172825b135a 0x1c02e80050c02 0x10e0178001004a) (w 0x47c4c781250111 0x2bd401284f50002 0x1c02e800505e2 0xbc0218087003e))) (q (q (w 0x1bbc790868a804b 0x1bfc13584170466 0x6bc0bd88bb069e 0x128c25583cb029e) (w 0x96c4d68087004a 0x408f83250e4e 0x2bd40178781003e 0x174002804305e2)) (q (w 0x43c0574001800e 0x252003c00101de 0x7e07683d9028e 0x1c03d80050255) (w 0xc0404c40258002 0x13843dc82b11976 0x4263800f1022 0x1f5407d8826805f)))) (q (q (q (w 0xde2021c4c70026 0x10c02ec0010026 0xba416d80aa8087 0x16e40c283230a06) (w 0x47c1928d870b6e 0x1f54212825b1036 0x62036c8270026 0x80c15d85ab0b96)) (q (w 0x154c5fa85a505de 0x87c25f82f30616 0x4291861909ea 0x20440c2899f00f3) (w 0x209c417842500da 0x16c02180130faa 0x157c1be829a80db 0xad43ba8c890126))) (q (q (w 0x16c077804300da 0x12dc00f40438002 0x407780430202 0x403d8007004a) (w 0x112c44e816c803f 0x1ba012c0010fd2 0x50405b8ab70d66 0x26cc09380bd139a)) (q (w 0x149c007881300ee 0x1d740c5881f0f7e 0x943eb8059003e 0x22c1c740258002) (w 0x131c007807f1052 0x94233881f0f7e 0x50c76240438002 0x166000826f10ea)))))) (q (q (q (q (q (w 0x78c76281c909e5 0x16e00081a90382 0x48c094806b00a9 0xb5c02d829901a6) (w 0x20a413789ad04b6 0x1d740c580250086 0x400f881f0f7e 0x8a021c38d004b)) (q (w 0x26cc1ac81270052 0x102011c0770dd2 0x16d410885e10656 0xa62014c25b149e) (w 0x13cc02d81d3014e 0x41a2826f01ea 0x310451083988083 0x48c09380d300c6))) (q (q (w 0x26b416b80290082 0x854414815b04b6 0x1fc01187d7068a 0x10c233800f006e) (w 0x1d7429380250ff2 0x9600087bf003e 0x4326845b0531 0x5b408c81568053)) (q (w 0xd32020c001198a 0x26b4527842100a6 0x96c0058caf03ba 0x2e00085b5006e) (w 0xef43e487cd0fa6 0x149c02080df01ae 0x1060008025000a 0x10e05b8141032d)))) (q (q (q (w 0x1d54192803703ba 0x1040008ad90ebe 0x2a43a74053803e 0x9400f805300ab) (w 0x364470b8f8e80a7 0xe040a980b70282 0xe04056818b03ba 0x1341f9880c80b7)) (q (w 0x26cc46788fd127e 0x25340bf89cd1f6e 0x14056805b0196 0x14c1c08153004a) (w 0xb6c4d6404d8082 0x1fbc3fa80bd0146 0x26cc09381dd139a 0xdc0a0800f0152))) (q (q (w 0x41c0815300ee 0x104029804d1592 0x2a404d4041804a 0x94002804d0082) (w 0x3c005807e8083 0x1402087e50a4e 0x78a005c001004a 0x8cc2dc851d0262)) (q (w 0xd140a086ff09f6 0xaf444484250166 0x96c4d68de705ae 0x143f586190316) (w 0x1f94005800f00fe 0x7c01280050e9a 0x2e000804101ba 0x322c607816f0521))))) (q (q (q (q (w 0x43f2825b068a 0x3540e6820c809b 0x96c3d080b31366 0x13413f87ea80a7) (w 0x3c01b807f00a6 0x2c3ed80170fca 0x7c020874d01ba 0x2e0008025000a)) (q (w 0xdbc2b780510739 0x5e000834502da 0xacc1c980150709 0x2c416801584de) (w 0x3c402b40258002 0x5c00181448083 0xc2ee8752809b 0x1d64026875f00aa))) (q (q (w 0x7c3ad80170e96 0xa6200bc0250016 0x34c13786c71e06 0xb43ea818b140e) (w 0x5c00588270002 0x5c05487f6802f 0x400a80250016 0x131c1258254802b)) (q (w 0x5e0c587bb1036 0x349c408815d00f1 0x62c4138017105e 0x7c3ad802d0faa) (w 0x2c41680150fce 0x8444d640178002 0x16d426585df047a 0x3c01b88111f7a)))) (w 0xff412d87bb0a4e 0x1f5400a87e70002 0x40058827005a 0x4b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,2040039),(2,16979533911),(3,1761433),(5,15368945785),(7,15504023604),(8,136903559970902),(9,15369576601),(10,15369691260),(11,136354810789985),(12,14161658060),(13,119860794826897),(14,14631420108),(15,15369183356),(17,31133529595744747344101401),(18,136354810814588),(19,1008890437694128215),(20,76473782525619976648671396),(22,1117018615159128116),(23,5030604604489705583044397713924156),(25,117655797940248),(26,1143998426448166984),(27,426017),(28,70126184003807081819349188),(29,120958628175924),(30,563017030140936269),(31,138555177050236),(32,125908510875700),(33,38387305919397403180777504),(34,1744467985713953369774957692780548),(35,14429438048),(36,463926289104052231),(44,1148556458814013564),(46,16711983257),(47,4516073784756128289784973561302631334113509380),(48,8389402690),(50,69827377766487),(51,725463088860263129841326505988),(52,549493036112060435),(57,65799361959464222890633451597034258498),(58,123155570753623),(63,1035945570361876582),(66,136904500117657),(70,62129185521709),(71,1143983582907146327),(73,17047003262),(75,1008876143908839511),(77,123153758814294),(78,4685981958111478079561),(79,140204713123892),(80,14026678382),(82,51682885181459),(89,1139528366891671624),(90,1008874494372872279),(92,9408852898019150037112),(93,56629546836000),(96,77379554481081214960214128),(97,140204712927447),(98,140204712845513),(99,2150158273491163044391431430152210),(100,1035951617675829350),(101,8456634454),(103,12817997841),(109,9445881510652964102334),(110,117656066662507),(113,572010484829118496),(114,101165338615860),(115,1031448024693031127),(116,10000425012),(117,666601471911698492),(119,10268876852),(120,10000310324),(121,126450683084886),(124,98532140231004195574579225),(130,136349643374625),(149,1031441972680376372),(150,172884214057987323003660170750971936604192),(153,1040449725517127830),(158,684615321202122776),(159,6789145001034830217362),(160,368672),(161,1031425481684066356),(166,47834259382294),(168,14610393321808649879584),(169,1638467),(170,9335174023510813229108),(171,16980353230),(172,69827377455136),(173,123709689569481),(175,1044949476249731207),(177,14647106643978996621330),(178,436896997912944672),(183,1067422938259316784),(185,572019281996062765),(187,138555176222816),(192,311998673001220384184714346540),(195,4026736657),(196,8389533748),(204,8523595835),(205,309519165886895822622431805465),(206,1787960941393371154),(207,9445872501804441862332),(208,1013422629590343732),(214,15033630753),(222,125905692565556),(226,125355869642884),(227,14765203508),(229,68177842012247),(231,1324114368627269638),(234,508962289740226568),(236,126455515504774),(238,8523210784),(245,62129319837743),(248,1134990676564803608),(249,1024017),(250,1148544910921973935),(252,8389533721),(254,136901949423668),(255,9335174021863895089204),(256,860271100101074968),(257,12483674284),(262,279806488106237619731196690438),(265,32038969464750270505459718),(273,104465953792135),(274,572025879065714767),(278,53882311630898),(284,127006345150599),(287,6510305367),(290,138546787024920),(293,14647831753210179805209),(296,1139533865389334624),(297,123709756727446),(299,123159664394264),(302,126458266435680),(303,1139536064412590180),(304,1026874047126208537),(305,1450128),(306,140204444491828),(311,1466420),(312,8449622217735689281696),(313,38085258954455229361668140),(316,572025877454987272),(322,1260136400390179248250012341434749462830432260),(324,572019281995980887),(326,103916265185332),(327,101715899752500),(330,846777896961998900),(331,828760198978109492),(332,846774597487591476),(334,16980304073),(337,32039854985043498058162180),(344,12416393268),(345,16711622708),(347,9187491968584946090036),(351,32038858743756181790359570),(355,123709756219444),(356,572025877320769606),(358,1148519071996018838),(359,572025878663061551),(364,12617719860),(368,828715661239984136),(373,8389533741),(375,17114325164),(379,139100905906228),(382,8560325195776761331845),(387,68727060545584),(389,139100905914420),(391,139103053660256),(392,77380661308234286330216464),(396,1139547610292166804),(397,1008889887803850776),(399,68726725288027),(402,548888),(407,1139547610292166844),(410,139104932864148),(415,98531513046213137300832328),(424,1008924527520645172),(427,140754468765915),(429,1121512315960852612),(432,89160972718468832499482630),(433,12027736546106405347334),(434,9445881522745175900212),(435,138553901391924),(436,8560194557849107497092),(437,9408879932265996083390),(438,846777896961876020),(443,33854018585804027250196524),(445,1139534414272954502),(453,563005483926495240),(454,138546787385430),(468,136901949571124),(471,15053020595190753755202),(473,1783494178089844768),(477,136901815214132),(484,1564844),(489,1040429379517546528),(490,16912982191),(491,950370032562618505),(493,68177841971287),(494,1153060606586691772),(496,104465953898548),(501,9408979012007419551796),(509,1842030525603495980),(514,136901815468084),(522,136900204724276),(526,17114013748),(531,328784215422476295),(535,7896107274188643237913),(546,828760199582089268),(564,1148557008368713780),(581,8388976672),(591,136901949448244),(600,68915560921577844452261940),(624,125904350126132),(656,77078171616901607065583668),(658,15436906723),(668,828690920886181896),(671,17181909044),(683,103366442246196),(685,8389001241),(687,950360687451996212),(688,11007107124),(690,16712007732),(704,123708883902597),(705,136347831435289),(706,81372249989221),(717,8560226109435851899015),(738,56631627210784),(811,47830903496723),(836,1769950938648330244),(837,1787965337157812228),(840,1823994134176776196),(841,3318039),(842,1842008532686258180),(847,508962289740226585),(848,120960709066900),(861,55528558632965),(866,1783483730447679532),(868,1819512527466643500),(883,3318087),(886,56631627194406),(895,4649056922773817245740),(902,6778363912),(911,684627416702812184),(923,68727060938853),(953,140204444491929),(956,9798992004),(994,1153061709319733421),(1036,68727664844845),(1061,16846127252),(1069,68177841807427),(1079,140204713124072),(1083,8596867351469420511256),(1086,47830903496711),(1087,1153060608130424980),(1097,262470492037476332793191841836),(1107,69825498669118),(1110,140204712927420),(1132,14899929238),(1133,69827377725500),(1134,136901613223960),(1135,16779067539),(1150,508960090515644448),(1171,563012082606932016),(1174,7584186448),(1190,508960089106333721),(1197,40136872591385),(1198,38387896282777701094899756),(1206,9482747975546707083364),(1238,7583793184),(1241,40134322102292),(1250,2048766033420227578026672261546020),(1254,2147688453),(1265,60480052568102),(1266,136904567234744),(1278,572019281996062758),(1294,508963389520404559),(1317,801723201272283144),(1318,6788973838407111000151),(1321,1179697),(1326,1139540462862303355),(1333,101165808427156),(1336,138553900974141),(1337,138551887462461),(1352,12683968544),(1357,123707407409300),(1367,314468809722737116885402304516),(1370,6789090952341408063624),(1371,3173137230899041058820),(1380,107),(1388,2089175),(1391,1823994134646661126),(1395,8389361723),(1401,138553766846531),(1402,16912310332),(1414,55528357306373),(1417,110511187460241),(1424,11073355784),(1425,598083),(1433,59380540940324),(1436,1459210814321369092),(1443,4161232928),(1445,8523702366),(1446,2550308869),(1463,121502545199136),(1474,8389115936),(1491,127005942497455),(1492,1144052860529148088),(1507,1153045213558153369),(1508,139104932864184),(1540,563012082741321796),(1545,101167016239143),(1552,1013431976714698897),(1553,69827377520690),(1558,15053034108739421585474),(1576,123153825849411),(1588,130307430326444),(1592,1153045214430617801),(1599,1153060607593439420),(1603,8389115929),(1614,68723637878816),(1617,8389533728),(1644,140199679279254),(1649,140204713017569),(1655,572013783632502857),(1688,572010485164728345),(1695,47833453633555),(1718,69826371084375),(1719,2576128491667288936085707345477676),(1723,53332622811168),(1731,508967237542551600),(1746,120959769190533),(1752,436891499951816712),(1753,508950742586228783),(1764,15089828501747556081668),(1772,1843415),(1775,55531914371117),(1795,17181909145),(1799,69827377856572),(1802,4685981958111746515017),(1803,1819524075560099884),(1806,10773348927598967717892),(1815,8389492795),(1816,925803),(1867,123155436830816),(1874,140199679279127),(1885,62129655373872),(1887,981896882443313287),(1891,127005539819670),(1893,900804048248143944),(1897,62128917037073),(1919,9150598493085132955768),(1921,12684501024),(1928,9445872513899271258321),(1944,138001461330070),(2022,8264943077023875334207),(2025,140198001115188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739529 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x22b416b81051359 0x1fdc4138025105e 0x2c416801f002e 0x19441598ba8802f) (w 0x960008017007e 0x400b82b300b1 0x1340128830809b 0x27443b8564804b)) (q (w 0x13600080030ea6 0xc645e4828d065d 0x1343ac40518002 0x7c008800b0a4e) (w 0x9400b805104ae 0x21dc437404d802a 0x19b43e282ee80a7 0x361c28185b3093a))) (q (q (w 0x1d6412d8053084a 0x1d7c33a8619030a 0x7c2938257009a 0x5c02880150016) (w 0x29343e9400b804a 0x1360008564803f 0x1342b782b3003d 0x159200fc001098e)) (q (w 0x7c3e680538ade 0x1f2200fc0010006 0x4028801f00a6 0x1dc15982e0803f) (w 0xc240aa40558002 0xacc0a18e970752 0x2c00f805504de 0x5c02880150022)))) (q (q (q (w 0x14a00fc001004a 0x27c3ec40538002 0x20aa029c00100a6 0x14c1ac809f129a) (w 0x44012800b003e 0x2e0008017002a 0x144005809f0ff5 0x400b8025003e)) (q (w 0x2c04f88148017 0x5c0018025003e 0x37643f2400b8002 0x5600080408023) (w 0x5e46c825301cd 0x1d3200fc6b31c39 0xc6a012c0010256 0x4192800b0562))) (q (q (w 0x45408e871e8083 0x1c10083e100a3 0x2c13780410286 0x5a020c001004a) (w 0x10400a800700a2 0x236c01a4015804a 0x6f416b849d059a 0x3b2c16c82b1038e)) (q (w 0x149c009856109c2 0x4e000826f0016 0x189400981f10eb1 0xd9a009c0010016) (w 0x224a00bc0010c4a 0x89467782c902b2 0xc1a012c3590176 0x26b412d82dd0dfe))))) (q (q (q (q (w 0x122c05d80250eb2 0xd643aa8325006e 0x400787530002 0x2c0078013002e) (w 0xd42009c001002a 0x1f9400887b700c2 0x2c0fc80010fa6 0x46ec8350802b)) (q (w 0xd740338e1c804b 0x27340798ab7084e 0x26cc09380bd00c2 0xe040a98077006e) (w 0x2c29380150002 0x560008013001e 0x7e401ac7b700c1 0x127413840418016))) (q (q (w 0x1bfc271819315ce 0x294c1268aaf1056 0x321c2ad82ed139a 0x21f43e987b70fea) (w 0x2c56480410916 0x4005803703f2 0x7a020c0150026 0x273456f824d039e)) (q (w 0x3dc538832306c2 0x26cc43e81270046 0x2c8c03b8625006e 0x149c00a80410002) (w 0x4009800f0016 0xb401787d4801f 0x1f9c16c82d7105e 0x3c0778521000e)))) (q (q (q (w 0x2a6c12b40138002 0x3bc00382b10026 0x4e000800f0eb6 0x4c00785830015) (w 0x14e2007c9e50017 0xacc3ac87d300ee 0x7f2009c001006e 0x401b83210602)) (q (w 0x9bc0a1801304b6 0x2c02e82b3001e 0x20c3bc400b8002 0x414b400f80fa) (w 0x5600082948027 0x3a200fc0010531 0x414640238002 0xbe00080f0805b))) (q (q (w 0x9ba020c001051d 0x417b40518002 0x15600083ea80a7 0xea202bc0010809) (w 0x446e40598002 0x176000841480b7 0x1072031c0010775 0x422240678002)) (q (w 0x1b6000830a80d7 0x672037c00106c9 0x415f40798002 0x1f6000826080f7) (w 0xdb2040c001093d 0x425840838002 0x2260008fd2810f 0x14fa045c001013d)))))) (q (q (q (q (q (w 0x42ab40958002 0x27e00081fe8133 0xada051c00108d1 0x42af40a78002) (w 0x2ae00085608153 0x682056c0010489 0x416340af8002 0x2de00080ee8163)) (q (w 0xaca05dc0010561 0x401d40bf8002 0x33600081fc8077 0x99201bc001006d) (w 0x40e340d18002 0x35e00082d881ab 0x39206cc0010311 0x41b340df8002))) (q (q (w 0x39600081f081c3 0x7a000c0010335 0x29c3ea40e78352 0x5dc41640a78e96) (w 0x1d3c03a809a81d3 0x3b61ea81d880eb 0x20e04c80830ef1 0xc9414e80430e95)) (q (w 0x10e01b800703ba 0xc9402180610159 0x8c01787788087 0x2b2403e80428047) (w 0x2ad439840438016 0xc8c0188259020e 0x2ec03582d7038a 0x14405b80ab01ae)))) (q (q (q (w 0x1d3204cc00b006e 0x2c021809900fa 0x79402582128133 0x1e9416b801f0352) (w 0x1b2025c0d300ee 0x6a412e801f1d8e 0x72407e81e50092 0xc7470b8fcd0d26)) (q (w 0x77456480510096 0x2f407a870d01a6 0xdc4d98077024e 0x1d3c3f680250f92) (w 0x12e00587db000e 0x1a8412e8133061d 0x11455b83370092 0x112c3d2804b0042))) (q (q (w 0x49c05e80f501a6 0x1f2401b89b300ee 0x1c3a787ed004a 0x2572010c00b0fb6) (w 0x17c46d8e0f185a 0xfec0f982ed139a 0x183c0ac82790d92 0x1c3405e8021071a)) (q (w 0x26cc03b81dd024e 0x1c012874f0f92 0x2643f687db0f4a 0x860058ac9006e) (w 0x1f2403b811b1495 0x10c012874f0642 0x96c01b800700a2 0x3c0c06b40078042))))) (q (q (q (q (w 0x10e01b874d004b 0x8400387db00fa 0x1405640078016 0x1165b78da48043) (w 0x209a024cba71021 0x12e00380ad000a 0x11b42a486ed00f5 0x111c4538d6d045a)) (q (w 0x31a02fc51f098e 0x1a2a04cc18b1aee 0x17c0398377161a 0x35dc04c86151ada) (w 0x2940cc80e31a62 0x207c3df81dd10fa 0x2c0c584c7100e 0x1ce0c5814080bf))) (q (q (w 0x31e18283030d89 0x1cc0c58b4702a1 0x92c03980c701df 0x17c039c0051036) (w 0x4b2025c04b000e 0x183c01e82cf0916 0x25c01b803d898e 0x17e0258325000e)) (q (w 0x1c62880970079 0xf6025805f0316 0x2a4025c06b0389 0x2c6d2845f0bfa) (w 0x25e05b875880bf 0x27a054c64300bd 0xad402f804506b6 0x6140018525098e)))) (q (q (q (w 0x11604b87590016 0x2c00185730099 0x1c0568045009b 0x190c01d4045807a) (w 0x1740358015038a 0x2c04a80bf00a2 0xc040b180ee802b 0x195c00a802f019a)) (q (w 0x62c3db88171052 0xee01e8007008a 0xec01ec065000d 0x11609e875a8077) (w 0x201a02ec1cb104d 0x17e005880504be 0x2742b882fd0fa9 0x12400584670a8e))) (q (q (w 0x1ac03681c50062 0x35c05580bb000a 0x14402280ad016e 0xa2407c40318016) (w 0x38c34480990dc6 0x23f443e86bb014a 0x2d2c233805f0f7e 0xc403984c704b6)) (q (w 0xf4003803b006e 0x381c05b80a88063 0x16c3a8808501ae 0x2dc00a403d8016) (w 0x8c60989fc8093 0x1243a98051002a 0x2b401e805b0006 0x12633f8094807b))))))) (q (q (q (q (q (q (w 0xc8401783010199 0x62c12d8015005f 0xec3288049007a 0x1894024403b8062) (w 0xc6018803b0ca2 0x6b4017403b8fea 0x2d43fb825b004e 0x54018803b000e)) (q (w 0x1c05a87f70ff2 0x111c4e240158062 0x1e40d986bb0be2 0x1a409140278d22) (w 0x89401380f70892 0x95c43e87a50a3e 0x77436286c908ce 0x1fc43f6860f1032))) (q (q (w 0x1c018803702b2 0x1dc1b140278016 0x112469f8127029a 0x9c0b1887d01ee) (w 0x77436486c50dce 0x1fb440c803702b2 0x1fc43d2846704ae 0x1c01880150c1e)) (q (w 0x2c40140078016 0x9e05f8bc8802b 0xdea017cdd9000d 0xbc3f240318046) (w 0x64405b8a6a8077 0x2403d8c22807b 0x321c4e68af5155e 0x77443e862505da)))) (q (q (q (w 0x12616b80e68013 0x183c40c80370011 0xf2004c03b002a 0x4a00ac0070176) (w 0x1d62009c00b0096 0xec02e80150012 0xee15a803c8013 0x11741ee80c1033d)) (q (w 0x12dc1ab802d18fe 0x2433d8bc9066a 0x20a01ec00b000e 0xc04082a701da) (w 0x2e12025c0bf00a2 0xf401f804b0602 0x2601b8009000e 0xcfa01ec02f0086))) (q (q (w 0x385c3738adf1366 0x5cc4f1804f07da 0x16d428f854b0bc2 0xc843f087a1007a) (w 0x2412d802f0fba 0x7a021c00b006e 0x8e40118031085e 0xc8418080430fbe)) (q (w 0x1c3f4832305ae 0x96c01b8051007a 0x22017c02f0012 0xbe017803d81b2) (w 0x1b1436f8b390119 0x2943458695041a 0x216c49685df0caa 0x26b415e81dd07b6))))) (q (q (q (q (w 0xc84010887d0d76 0x17c004803704b6 0x10e300802f08ce 0x385c6b780a50d21) (w 0x21f402185930b22 0xc8415e80210d76 0xdc0ee825b135a 0x17c00483db10b6)) (q (w 0xf4300802f08ce 0x741a080388043 0x119c1ab8c7102b6 0x2c00384b7005e) (w 0xf62da80a08073 0x3bfc0af40438012 0x12dc2b880310a26 0x8400384f501d2))) (q (q (w 0x2044021804f8016 0x74410140438042 0xa4114861d1e62 0xa60288041005a) (w 0x193403681d1055d 0x12dc02880291096 0x5ba014c0070062 0x2972020c00904b6)) (q (w 0xc041e4865900a6 0xd0404880410052 0x64c287826302be 0x45c2da800d0086) (w 0x12dc40880390062 0x8407480090ae2 0x36005800709ea 0x84004803d1021)))) (q (q (q (w 0xab4111859a8053 0x13c0c9873d019e 0x15c408b800d0052 0xc425b80d5008a) (w 0x13d401080e9005e 0xc41e9800b000e 0x13d4074803700a2 0x24003802104b6)) (q (w 0x1f5470a8804801b 0xbc0108009001a 0x1441e940298016 0x3c0c0044039806e) (w 0x2c8400f403d806e 0x204401c8023007a 0x343ea80770052 0x12dc06a804504b6))) (q (q (w 0x2400384f501d2 0x7e40108051005e 0x8400a875b0012 0x1de47818062800f) (w 0xc0402c80810222 0x2412d80070642 0x2b643af4007806e 0xd0400c40098e9a)) (q (w 0x1c004400d88ca 0x561e282a28013 0x2200cc0071055 0x19c00c402180ce) (w 0xa403080448053 0x6419280750042 0x3843ac4021800e 0x6401080030116)))))) (q (q (q (q (q (w 0x1cea014c0110043 0x1405681f31626 0xa63e980b70052 0x209a017c50d01b5) (w 0x6401080290ee6 0xa60f983108043 0x172010c0210eb1 0x84300807d006a)) (q (w 0x20a201ac7f50016 0x12a01cc8270116 0x1894413803d8626 0xd600c80350072) (w 0x1bfc573849d1841 0x156c39d824d087e 0x122c2718b8503e6 0xdc40b801100ba))) (q (q (w 0xd400c80d10042 0xeba008c7d3000e 0x5946d88dc9047e 0x1dc093815300fa) (w 0x2c1c089b3169a 0x20ac04487588033 0x7247524021800e 0x205c4158019024e)) (q (w 0x840c2807700a2 0x6600380110fea 0x1c04980ab0ebd 0x7e011801e8043) (w 0xc33c85730c09 0xbbc01740358016 0x4c06a813f0b02 0x2ec06f801700d6)))) (q (q (q (w 0x4e02880b70156 0xebc294835512b5 0xecc36284a31c5e 0x2d3412681631b92) (w 0x33640e481e703ca 0x49c1c580bd01ea 0x4c3ac80770252 0x1edc02880370916)) (q (w 0x32c02e8803102e 0x441c0882b006a 0x4600580070032 0x2c3a580850fa9) (w 0x21c17e83688027 0x5e1eb80b70176 0x2cc05188df0012 0x2b640288619000a))) (q (q (w 0x18042b885250042 0xac00a40198016 0x30245998927063e 0x1d440048a1d0b1e) (w 0xc8c16b80d71c62 0x96c2a38019015a 0x5600580370022 0x2ec06b81f500d9)) (q (w 0x2b403f80050012 0x9ca00ccad900a2 0x62015cebb046e 0x4403a801501b2) (w 0x5a00ac0070042 0x28c3ad857111be 0x1440458619018a 0x327200bc00b0a4a))))) (q (q (q (q (w 0x3843ad804b0602 0xdc12d8017015a 0xc033875a802f 0x8400a8013002e) (w 0x19f45e340138022 0x2c40578005003a 0x18043ec875f0fd6 0x1c00984f5008e)) (q (w 0x3c44634815e802b 0x338c018861900aa 0x5e0058677096e 0x2dc0568a7301d5) (w 0x443e5874b0166 0x2c00984f5008e 0x3840724019800e 0x15c400a8019002e))) (q (q (w 0x4c30080110a8e 0x2dc00440178016 0x2c33b800510fe 0x163c01587368033) (w 0xb7406b83070ea2 0xdc19182eb05ae 0x4412d8019015a 0x1c00a80170026)) (q (w 0xec41740158016 0x11200bc0070ebe 0x21fc05b802d1792 0x2c0568677115a) (w 0x1dcc2c288048033 0xa200ec00b016e 0x6400e875b0cf2 0x29c6ec8033002e)))) (q (q (q (w 0x4e0088013002a 0x1f0c4118001011d 0x56005800700fa 0x544178a9100ad) (w 0x96c04987fb0316 0x5600380130022 0x1c005807d0135 0x17146ef86fe802f)) (q (w 0x6600382bd0a3e 0x5041428db30dfd 0x2bcc43e82bd047e 0x180402f80190d76) (w 0x96c1908e31000a 0x2c0038037135a 0x5c00a8ad9016a 0x1fb200cc0130022))) (q (q (w 0x38c400082eb0302 0x26b412d8321057a 0x2c0038017006e 0x5c0028af30032) (w 0x600580130022 0x54000803d1059 0xd0475f8778800b 0x6c1cf83a1068e)) (q (w 0x28c46f844d001e 0x22c30c85250ae2 0x3422f400f8016 0xaf40c3400d82ae) (w 0x1c340f58ed30dfe 0x3c39e80710856 0x201440d87f70a8e 0x3e00580070116)))))))) (q (q (q (q (w 0x8c00684f106d5 0xc4c00788110472 0x4002808b00a2 0x160098011002a) (w 0x143ea808b0fad 0x4a000c001002a 0x6008800103f2 0x3240d48239003d)) (q (w 0x1bfc11985c503c6 0xc0416b82bd05d2 0x96c06e83210646 0x17c008803700a2) (w 0x1600380011bb2 0x19dc456802d00dd 0x13d441780e90172 0x408f8005000e))) (q (q (w 0x9c01f40058026 0x1f5406180b2801b 0x3400287d90fae 0x4465180070002) (w 0x940044001806e 0x19c0224005806e 0x2b4010808b000a 0x75400840058022)) (q (w 0x1fda004c00100ee 0x17c00487f904a2 0x1fe2004c01708ce 0x25b434f87fb0116) (w 0xc05f85730c0e 0xe0400880050012 0xe00580070002 0xe00180d90021)))) (q (q (w 0x1bc05d80450e99 0x2b433b80c3115a 0xc008802101b2 0x7a406980488007) (w 0x96c03b89b30646 0x4001803700a2 0x41c0804d0022 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h120 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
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
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4143,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),(R u101 Z1986 101),Z3052⟩,⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R (R Z3315 u96 96) u120 120)⟩,⟨(R u91 Z541 91),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3746⟩,⟨(R u32 (R u14 Z791 14) 32),Z1818,(R u37 (R u21 Z2719 21) 37),Z4016⟩⟩,⟨⟨⟨Z35,Z4159,Z35,Z35⟩,(R u85 Z1109 85),Z2025,(R u121 Z3144 121)⟩,⟨(R u79 Z346 79),(R u91 Z1372 91),(R u14 Z2333 14),Z3422⟩,⟨Z567,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2511,Z3866⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z2777,Z4083⟩⟩,⟨⟨Z87,(R u85 Z1167 85),(R Z2060 u120 120),Z3199⟩,⟨(R u1 Z417 1),(R u21 Z1462 21),Z2383,Z3517⟩,⟨(R (R Z644 u5 5) u15 15),(R u106 Z1749 106),(R Z2591 u122 122),Z3917⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2824,Z4100⟩⟩,⟨⟨Z139,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3241⟩,⟨(R u14 Z476 14),(R u14 Z1510 14),(R u79 Z2417 79),Z3642⟩,⟨(R (R u14 Z697 14) u142 142),Z1785,(R Z2642 u123 123),Z3984⟩,⟨(R u20 Z1001 20),(R u101 Z1938 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4147,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),(R u101 Z1996 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R Z190 u84 84),Z1322,(R u37 Z2291 37),Z3319⟩,⟨(R u79 Z545 79),(R u91 (R u79 Z1591 79) 91),Z2471,Z3773⟩,⟨Z795,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z4040⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4163 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,Z2030,Z3168⟩,⟨(R Z379 u136 136),(R (R u91 Z1390 91) u123 123),(R u14 Z2345 14),Z3430⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2560,Z3901⟩,⟨Z883,(R u37 Z1878 37),Z2798,Z4087⟩⟩,⟨⟨(R u1 Z92 1),Z1180,(R u57 Z2080 57),(R Z3206 u122 122)⟩,⟨(R u65 Z441 65),(R u85 Z1482 85),Z2390,Z3524⟩,⟨(R u14 Z672 14),Z1754,Z2613,Z3927⟩,⟨Z936,(R u37 Z1908 37),Z2832,Z4105⟩⟩,⟨⟨(R u20 Z151 20),(R u57 Z1242 57),Z2183,Z3252⟩,⟨(R u106 Z495 106),(R u32 (R u14 Z1514 14) 32),(R u79 Z2424 79),Z3651⟩,⟨(R u79 Z760 79),Z1797,Z2675,Z3998⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),Z1957,(R u57 Z2925 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),Z2009,(R u57 Z3111 57)⟩,⟨(R (R Z295 u69 69) u78 78),Z1331,(R u101 Z2311 101),Z3325⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1597 91),(R Z2482 u108 108),Z3817⟩,⟨(R u79 Z810 79),Z1850,Z2765,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4167,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),Z2035,(R (R Z3183 u58 58) u190 190)⟩,⟨Z401,(R u91 Z1423 91),Z2358,Z3491⟩,⟨Z603,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u20 Z898 20),(R u101 Z1889 101),(R Z2803 u120 120),Z4091⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1191 32),(R u121 Z2102 121),Z3211⟩,⟨Z455,(R u85 Z1490 85),(R Z2406 u15 15),Z3610⟩,⟨(R u14 Z685 14),Z1761,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3932⟩,⟨(R u91 Z979 91),(R u37 Z1913 37),Z2852,Z4109⟩⟩,⟨⟨(R u20 Z158 20),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨(R u106 Z505 106),(R u14 Z1519 14),(R u79 Z2428 79),Z3666⟩,⟨(R u79 Z773 79),Z1801,(R (R Z2695 u84 84) u120 120),Z4004⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4155 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),Z2019,(R u121 Z3132 121)⟩,⟨(R u79 Z334 79),(R Z1339 u122 122),(R u101 Z2322 101),Z3351⟩,⟨(R u79 Z556 79),(R u32 Z1614 32),(R Z2486 u108 108),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1866 u108 108),Z2769,Z4048⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1157 85),Z2048,Z3188⟩,⟨Z405,(R (R Z1446 u84 84) u96 96),Z2369,Z3501⟩,⟨(R Z614 u108 108),Z1724,Z2583,Z3913⟩,⟨Z908,(R u101 Z1895 101),Z2813,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 (R u20 Z1199 20) 32),(R u106 Z2152 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z465 14),(R u32 Z1501 32),Z2413,Z3633⟩,⟨(R (R u14 Z692 14) u142 142),Z1773,Z2630,(R Z3936 u120 120)⟩,⟨(R Z985 u84 84),(R u101 Z1934 101),Z2863,Z4113⟩⟩,⟨⟨Z163,Z1288,(R (R Z2219 u108 108) u123 123),Z3296⟩,⟨Z521,(R (R Z1547 u78 78) u96 96),Z2439,Z3690⟩,⟨Z777,Z1811,(R (R Z2699 u84 84) u120 120),(R Z4010 u120 120)⟩,⟨(R u85 Z1065 85),(R u37 Z1972 37),(R u121 Z2942 121),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4144 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z3096⟩,⟨Z180,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),(R (R Z3316 u96 96) u120 120)⟩,⟨Z542,(R u32 Z1557 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u14 Z792 14),Z1825,(R u37 (R u21 Z2720 21) 37),Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),Z2026,Z3155⟩,⟨(R Z349 u69 69),(R u91 Z1373 91),(R u14 Z2339 14),Z3424⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3868⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1873 37),Z2778,Z4084⟩⟩,⟨⟨Z88,(R u85 Z1168 85),(R Z2061 u120 120),Z3200⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2385,Z3519⟩,⟨(R u79 Z656 79),Z1750,(R Z2592 u122 122),Z3921⟩,⟨(R Z930 u84 84),Z1905,Z2827,Z4101⟩⟩,⟨⟨Z141,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R u106 Z2168 106) u122 122),Z3245⟩,⟨(R Z483 u42 42),(R u32 Z1511 32),(R u79 Z2418 79),Z3644⟩,⟨(R u79 Z753 79),Z1787,(R Z2644 u123 123),Z3991⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1997 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R Z191 u84 84),Z1325,(R Z2299 u173 173),Z3321⟩,⟨(R u91 Z546 91),(R u91 Z1592 91),Z2475,Z3774⟩,⟨(R u32 Z796 32),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z4041⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4164 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2031,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z381,(R (R u91 Z1391 91) u123 123),(R u14 Z2349 14),Z3446⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3904⟩,⟨(R u20 Z894 20),(R u37 Z1879 37),Z2799,Z4088⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u121 (R u106 Z2093 106) 121),(R Z3207 u122 122)⟩,⟨(R u65 Z446 65),(R u85 Z1484 85),Z2394,Z3525⟩,⟨(R u14 Z674 14),(R u106 Z1755 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3928⟩,⟨(R u20 Z943 20),(R u37 Z1909 37),Z2849,Z4106⟩⟩,⟨⟨(R u20 Z155 20),(R u57 Z1245 57),Z2188,(R Z3258 u123 123)⟩,⟨Z499,(R u32 Z1515 32),Z2425,Z3661⟩,⟨(R u79 Z765 79),Z1798,Z2676,Z4000⟩,⟨(R u21 Z1044 21),Z1958,(R u57 Z2926 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1086 21),Z2011,(R u57 Z3112 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1336 u122 122),(R u101 Z2316 101),Z3326⟩,⟨(R u79 Z551 79),(R u91 (R u79 Z1598 79) 91),(R Z2483 u108 108),Z3818⟩,⟨(R u79 Z812 79),Z1854,Z2766,Z4045⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),Z2042,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z402,(R u91 Z1424 91),(R u106 Z2361 106),Z3495⟩,⟨Z605,(R u101 (R u65 Z1703 65) 101),Z2571,Z3909⟩,⟨(R u20 Z899 20),(R u101 Z1890 101),Z2806,Z4092⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u20 Z1193 20) 32),(R u121 Z2106 121),Z3226⟩,⟨Z459,(R u85 Z1493 85),Z2409,Z3611⟩,⟨(R u14 Z687 14),Z1765,Z2623,Z3933⟩,⟨(R u91 Z980 91),(R Z1931 u166 166),(R Z2855 u120 120),(R Z4110 u120 120)⟩⟩,⟨⟨Z159,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R Z506 u78 78),(R u14 Z1520 14),Z2429,Z3668⟩,⟨(R u79 Z774 79),Z1808,(R (R Z2696 u84 84) u120 120),Z4007⟩,⟨(R u85 Z1061 85),(R u37 Z1969 37),(R u121 Z2939 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),Z2020,(R u121 Z3137 121)⟩,⟨(R u79 Z335 79),(R Z1340 u122 122),Z2325,Z3359⟩,⟨(R u91 (R u79 Z557 79) 91),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2487 u108 108),Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,Z2770,Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1158 85),Z2050,Z3192⟩,⟨Z406,Z1447,(R u106 Z2372 106),Z3503⟩,⟨(R Z615 u108 108),Z1728,Z2586,(R Z3914 u120 120)⟩,⟨Z926,(R u101 Z1896 101),Z2814,Z4097⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u20 Z1200 20) 32),(R u106 Z2161 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z470 14),(R u32 (R u14 Z1503 14) 32),Z2414,Z3635⟩,⟨(R (R u14 Z693 14) u142 142),Z1774,Z2636,Z3937⟩,⟨(R u20 Z990 20),(R u101 Z1935 101),Z2875,Z4124⟩⟩,⟨⟨Z172,Z1305,(R (R Z2220 u108 108) u123 123),Z3302⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1549 u78 78) u96 96),Z2450,Z3692⟩,⟨(R u14 Z788 14),Z1813,Z2700,Z4012⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u121 Z2943 121),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4145,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,(R u101 Z1988 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z182,Z1317,(R u37 Z2284 37),Z3317⟩,⟨(R u79 Z543 79),(R u32 Z1562 32),Z2464,Z3756⟩,⟨(R u32 (R u14 Z793 14) 32),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z4037⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2028,Z3158⟩,⟨Z371,(R u91 Z1375 91),Z2343,Z3427⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1659,Z2537,Z3895⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1874 37),Z2796,Z4085⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2064,Z3204⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2387,Z3521⟩,⟨(R u79 Z660 79),(R u106 Z1752 106),(R Z2593 u122 122),Z3923⟩,⟨(R Z932 u84 84),(R u37 Z1906 37),Z2829,Z4102⟩⟩,⟨⟨(R u20 Z149 20),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3246⟩,⟨Z488,(R u32 (R u14 Z1512 14) 32),Z2420,Z3645⟩,⟨(R u79 Z757 79),Z1788,(R Z2645 u123 123),Z3992⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u57 Z2923 57),(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1998 101),Z3105⟩,⟨(R Z270 u5 5),Z1326,(R u101 Z2304 101),Z3322⟩,⟨Z547,(R u79 Z1595 79),Z2477,Z3810⟩,⟨(R u32 Z797 32),Z1847,Z2753,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4165,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1130 21),Z2033,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z387,(R (R u91 Z1392 91) u123 123),(R Z2350 u42 42),Z3449⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u20 Z896 20),(R u37 Z1882 37),(R Z2800 u120 120),Z4089⟩⟩,⟨⟨(R u1 Z103 1),(R u32 (R u20 Z1187 20) 32),(R u121 (R u106 Z2096 106) 121),(R Z3209 u122 122)⟩,⟨(R u65 Z447 65),(R u85 Z1487 85),Z2399,Z3557⟩,⟨(R u14 Z683 14),Z1757,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3930⟩,⟨(R u20 Z946 20),(R u37 Z1910 37),Z2850,Z4107⟩⟩,⟨⟨Z156,(R Z1256 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R u106 Z500 106),(R u32 (R u14 Z1516 14) 32),(R u79 Z2426 79),Z3663⟩,⟨(R u79 Z771 79),Z1799,Z2681,Z4001⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R u57 Z2927 57),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2016,(R u57 Z3117 57)⟩,⟨(R u79 Z331 79),(R Z1337 u122 122),(R u101 Z2317 101),Z3327⟩,⟨(R u91 Z554 91),(R u79 Z1599 79),(R Z2484 u108 108),Z3820⟩,⟨Z821,Z1860,Z2767,(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1142 21),Z2044,Z3186⟩,⟨Z403,(R u91 Z1430 91),(R u106 Z2366 106),Z3496⟩,⟨Z612,(R u101 (R u65 Z1704 65) 101),Z2579,Z3910⟩,⟨Z901,(R u101 Z1891 101),Z2811,Z4094⟩⟩,⟨⟨(R u65 Z118 65),(R u20 Z1195 20),(R u106 Z2148 106),Z3231⟩,⟨(R u14 Z460 14),Z1496,Z2411,Z3613⟩,⟨(R u14 Z690 14),Z1770,Z2626,Z3934⟩,⟨Z981,(R u101 Z1932 101),(R Z2856 u120 120),Z4111⟩⟩,⟨⟨(R u20 Z160 20),(R u121 (R u91 Z1274 91) 121),Z2207,Z3291⟩,⟨Z512,Z1533,Z2435,Z3670⟩,⟨(R u79 Z775 79),Z1809,(R Z2697 u84 84),Z4008⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),(R u121 Z2940 121),(R Z4137 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z2022,(R u121 Z3138 121)⟩,⟨(R u79 Z343 79),(R u91 Z1368 91),Z2329,Z3380⟩,⟨(R u91 Z558 91),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2488,Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),Z2771,Z4079⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1159 85),Z2052,Z3193⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),(R Z2379 u78 78),Z3505⟩,⟨(R Z616 u108 108),(R Z1734 u42 42),(R Z2588 u122 122),Z3915⟩,⟨Z927,(R u101 Z1898 101),Z2815,Z4098⟩⟩,⟨⟨(R u65 Z129 65),(R u20 Z1201 20),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z471 14),(R u32 Z1504 32),(R u79 Z2415 79),Z3639⟩,⟨(R (R u14 Z694 14) u142 142),Z1775,Z2639,Z3938⟩,⟨(R u20 Z992 20),(R u101 Z1936 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨Z174,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2221 u108 108) u123 123),(R (R Z3312 u96 96) u120 120)⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1550 u78 78) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u32 (R u14 Z789 14) 32),Z1814,(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨(R u85 Z1068 85),(R Z1983 u167 167),(R u121 Z2944 121),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4146,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R (R Z3100 u122 122) u123 123)⟩,⟨Z185,Z1319,(R u37 Z2287 37),Z3318⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R Z1579 u15 15) u27 27),Z2469,Z3757⟩,⟨(R u32 Z794 32),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),Z4038⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2029,Z3167⟩,⟨Z372,(R (R u91 Z1389 91) u123 123),(R u14 Z2344 14),Z3428⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),Z2541,Z3899⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1875 37),Z2797,Z4086⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1171 85),(R u57 Z2076 57),(R Z3205 u122 122)⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),Z2388,Z3522⟩,⟨(R (R Z669 u69 69) u78 78),(R u106 Z1753 106),Z2594,Z3926⟩,⟨(R Z933 u84 84),(R u37 Z1907 37),Z2830,Z4104⟩⟩,⟨⟨Z150,Z1235,Z2170,Z3251⟩,⟨(R u106 Z489 106),(R u32 Z1513 32),(R u79 Z2421 79),Z3649⟩,⟨(R u79 Z758 79),Z1796,(R Z2646 u123 123),Z3994⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u57 Z2924 57),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨Z289,Z1328,(R u101 Z2310 101),Z3323⟩,⟨(R u91 Z548 91),(R u91 (R u79 Z1596 79) 91),Z2481,Z3816⟩,⟨(R u79 Z808 79),Z1848,Z2764,Z4043⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4166,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),Z2034,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z400,(R (R u91 Z1393 91) u123 123),(R u106 Z2356 106),Z3488⟩,⟨Z599,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩,⟨(R u20 Z897 20),(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120),Z4090⟩⟩,⟨⟨(R u1 Z104 1),(R u20 Z1189 20),(R u121 (R u106 Z2100 106) 121),(R Z3210 u122 122)⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),(R Z2404 u15 15),Z3608⟩,⟨(R u14 Z684 14),(R u106 Z1758 106),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3931⟩,⟨(R Z962 u27 27),(R u37 Z1911 37),Z2851,Z4108⟩⟩,⟨⟨(R u20 Z157 20),(R u121 (R u91 Z1265 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3260 u123 123)⟩,⟨(R u106 Z501 106),Z1518,(R u79 Z2427 79),Z3665⟩,⟨(R u79 Z772 79),Z1800,Z2687,Z4002⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u57 Z2928 57),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),Z2017,(R u57 Z3118 57)⟩,⟨Z333,(R Z1338 u122 122),(R u101 Z2320 101),Z3328⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1609 32),Z2485,Z3821⟩,⟨(R (R Z829 u78 78) u96 96),(R Z1865 u108 108),Z2768,Z4047⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),Z2046,Z3187⟩,⟨Z404,Z1436,(R u106 Z2367 106),Z3500⟩,⟨(R Z613 u108 108),Z1712,Z2580,Z3911⟩,⟨Z903,(R u101 Z1894 101),Z2812,(R Z4095 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1197 32),(R u106 Z2150 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z462,Z1500,(R u79 Z2412 79),Z3632⟩,⟨(R u14 Z691 14),Z1771,Z2627,Z3935⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),Z2862,Z4112⟩⟩,⟨⟨(R u20 Z161 20),(R u121 (R u91 Z1277 91) 121),(R (R Z2217 u108 108) u123 123),Z3293⟩,⟨Z516,Z1544,Z2437,Z3689⟩,⟨(R u79 Z776 79),Z1810,(R (R Z2698 u84 84) u120 120),(R Z4009 u120 120)⟩,⟨(R u85 Z1064 85),(R u37 Z1971 37),(R u121 Z2941 121),Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),Z2023,(R u121 Z3143 121)⟩,⟨(R u79 Z344 79),(R u91 Z1369 91),Z2332,Z3420⟩,⟨Z565,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u57 Z2490 57),Z3854⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),Z2776,Z4080⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1166 85),Z2055,Z3198⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),Z2382,Z3506⟩,⟨(R Z617 u108 108),(R Z1737 u42 42),(R Z2589 u122 122),Z3916⟩,⟨Z928,(R u101 Z1901 101),Z2823,Z4099⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1202 32),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3239⟩,⟨Z473,Z1507,Z2416,Z3641⟩,⟨(R (R u14 Z696 14) u142 142),Z1782,(R Z2641 u123 123),Z3939⟩,⟨(R u20 Z995 20),(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨Z176,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u123 123),(R (R Z3314 u96 96) u120 120)⟩,⟨(R u79 Z539 79),(R (R Z1552 u78 78) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u14 Z790 14),Z1817,(R u37 (R u21 Z2716 21) 37),Z4015⟩,⟨(R u85 Z1069 85),(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
