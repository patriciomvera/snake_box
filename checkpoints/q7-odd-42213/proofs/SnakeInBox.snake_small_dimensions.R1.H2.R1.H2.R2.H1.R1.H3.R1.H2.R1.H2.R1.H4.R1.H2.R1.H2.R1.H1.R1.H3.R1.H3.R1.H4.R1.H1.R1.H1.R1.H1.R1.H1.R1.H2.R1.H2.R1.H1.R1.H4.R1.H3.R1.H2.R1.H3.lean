import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2739390 : Store4 := (node (node (node (node (node (lf 57349) (lf 3959873587) (lf 59930162520133) (lf 139647641436176)) (node (lf 44533509398541) (lf 4228341815) (lf 69826572574767) (lf 136351522422836)) (node (lf 417827) (lf 1695949) (lf 139104060407996) (lf 139654083887216)) (node (lf 8560118005452542083208) (lf 51682885648406) (lf 3195187) (lf 8560118005452542083208))) (node (node (lf 1089541) (lf 101167217803412) (lf 56631493189671) (lf 17046683676)) (node (lf 1946329107) (lf 4161241136) (lf 62129856946225) (lf 15033172035)) (node (lf 88255274414894044026257412) (lf 14027432133) (lf 141304224751857) (lf 88255274414894044026257412)) (node (lf 3288703013) (lf 1810525) (lf 3244363) (lf 3288703013))) (node (node (lf 2617319431) (lf 136351858458792) (lf 1117024664621465828) (lf 15436374118)) (node (lf 47832446984199) (lf 11953940561512599404548) (lf 1007699) (lf 123159664394326)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 3350935) (lf 56628540203047)) (node (lf 3154436111) (lf 16980353229) (lf 3244383) (lf 3154436111))) (node (node (lf 2751537157) (lf 68723570860061) (lf 13429788193594314162220) (lf 125355600674856)) (node (lf 14698373275) (lf 963883583311200390) (lf 2039929) (lf 15772450916)) (node (lf 22542605918217) (lf 132506252353741) (lf 3309861) (lf 22542605918217)) (node (lf 3288670225) (lf 17114603743) (lf 3252619) (lf 3288670225)))) (node (node (node (lf 548871) (lf 33538661834789) (lf 59380406698020) (lf 12080021532)) (node (lf 7674638256168252850316) (lf 8523341871) (lf 13503584177088541343790) (lf 13087719478)) (node (lf 1351717) (lf 1695939) (lf 69827243663423) (lf 1351717)) (node (lf 483373) (lf 2040023) (lf 3211583) (lf 483373))) (node (node (lf 1409392645) (lf 34638307581975) (lf 56631426072614) (lf 12080930868)) (node (lf 3556941829) (lf 491568) (lf 508967238280806448) (lf 15435874371)) (node (lf 125906229469349) (lf 15906611405) (lf 1157564759124345056) (lf 125906229469349)) (node (lf 4094009381) (lf 68725987057741) (lf 3178833) (lf 4094009381))) (node (node (lf 4765048839) (lf 8254890043) (lf 1941739) (lf 16107462768)) (node (lf 12282159239) (lf 1630279) (lf 679987) (lf 131955757547606)) (node (lf 88859811120685952352403462) (lf 62128917192783) (lf 3227925) (lf 88859811120685952352403462)) (node (lf 4058562945784431820814) (lf 53332690001999) (lf 3342687) (lf 4058562945784431820814))) (node (node (lf 335881) (lf 4094009373) (lf 132507057823917) (lf 136350717116456)) (node (lf 270231922305826828) (lf 5436399625) (lf 8389615675) (lf 139653278580836)) (node (lf 22542538801160) (lf 5839151123) (lf 3227943) (lf 22542538801160)) (node (lf 97318524493969) (lf 17114587343) (lf 10939924496) (lf 97318524493969)))) (node (node (node (lf 1335429) (lf 32988906012692) (lf 128108474179749) (lf 14362001436)) (node (lf 5570207763) (lf 12819325111) (lf 132507192058031) (lf 126456051843126)) (node (lf 55528894308389) (lf 1679437) (lf 69827176546366) (lf 55528894308389)) (node (lf 1532077) (lf 6376104027) (lf 3227973) (lf 1532077))) (node (node (lf 9463472261) (lf 34088551759894) (lf 128108608659625) (lf 1597475)) (node (lf 98966046916740) (lf 680003) (lf 141303419314353) (lf 16107044931)) (node (lf 6641602578041397330052) (lf 6376005711) (lf 3187075) (lf 6641602578041397330052)) (node (lf 12684992677) (lf 12839492374438441861196) (lf 3162451) (lf 12684992677))) (node (node (lf 11208351879) (lf 12685107355) (lf 62129722662989) (lf 17046683683)) (node (lf 180244) (lf 5839052807) (lf 2040023) (lf 125359358771296)) (node (lf 100616656707719) (lf 53331750395921) (lf 3227927) (lf 100616656707719)) (node (lf 1450033) (lf 69825364418639) (lf 3309933) (lf 1450033))) (node (node (lf 112161729912964) (lf 68723570810909) (lf 139104127590573) (lf 12080144436)) (node (lf 12819112079) (lf 5369282568) (lf 68726792364093) (lf 138553901154406)) (node (lf 128104984289447) (lf 1810581) (lf 3162411) (lf 128104984289447)) (node (lf 132503030833297) (lf 6510329948) (lf 9664225296) (lf 132503030833297)))) (node (node (node (lf 1597575) (lf 103916265447573) (lf 127558718357668) (lf 1925148)) (node (lf 10134659219) (lf 17114325167) (lf 8855513644349823500462) (lf 138550679928886)) (node (lf 55528357404677) (lf 6241755205) (lf 141304359002361) (lf 55528357404677)) (node (lf 1925295) (lf 8255168603) (lf 3227975) (lf 1925295))) (node (node (lf 11074183301) (lf 101717107974313) (lf 136905372803301) (lf 15033720928)) (node (lf 3691175943) (lf 1613893) (lf 9445818464107209818288) (lf 16912449603)) (node (lf 56628003282983) (lf 5302181903) (lf 3260675) (lf 56628003282983)) (node (lf 3288719399) (lf 139103322218715) (lf 3244381) (lf 3288719399))) (node (node (lf 2751537159) (lf 4094124085) (lf 62129722466349) (lf 11274838056)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 2089143) (lf 136354475212896)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 3162395) (lf 8486285992611741450374)) (node (lf 3288703017) (lf 140202833862875) (lf 3244399) (lf 3288703017))) (node (node (lf 11745239183) (lf 139100905971885) (lf 69826572574823) (lf 125356405981236)) (node (lf 15033704592) (lf 647235) (lf 68726725247036) (lf 16913358972)) (node (lf 128105521225897) (lf 52232641470535) (lf 3309867) (lf 128105521225897)) (node (lf 1080961229026328720) (lf 9445746397716005126304) (lf 125353990062096) (lf 1080961229026328720))))) (node (node (node (node (lf 155653) (lf 3691405331) (lf 55531981545509) (lf 286748)) (node (lf 360297316978098184) (lf 8523341883) (lf 69826438291535) (lf 138550545711156)) (node (lf 811043) (lf 1679555) (lf 1153060608667254972) (lf 138555109113976)) (node (lf 8560118009301034123400) (lf 47834259308566) (lf 3227955) (lf 8560118009301034123400))) (node (node (lf 1409359877) (lf 103366241058964) (lf 61029808136231) (lf 11274616867)) (node (lf 3556941843) (lf 507964) (lf 62129722499121) (lf 15033983072)) (node (lf 99517413531813) (lf 15906513101) (lf 141304224751841) (lf 99517413531813)) (node (lf 4094042157) (lf 68725987057755) (lf 3260747) (lf 4094042157))) (node (node (lf 4764803079) (lf 4228358203) (lf 1117020816129425576) (lf 1925155)) (node (lf 10256777044238822162438) (lf 15369609413) (lf 1007667) (lf 125358687682646)) (node (lf 56628540137479) (lf 1712209) (lf 3178765) (lf 56628540137479)) (node (lf 7449468967) (lf 1826911) (lf 3277151) (lf 7449468967))) (node (node (lf 73733) (lf 4094074925) (lf 13429788191944442740780) (lf 126455112319016)) (node (lf 119859250946194) (lf 1035945575395639430) (lf 17249018089) (lf 131956697071716)) (node (lf 26940786663433) (lf 132506252353681) (lf 3326245) (lf 26940786663433)) (node (lf 7583703081) (lf 17114587355) (lf 3187075) (lf 7583703081)))) (node (node (node (lf 548883) (lf 29140480991253) (lf 486444291670442020) (lf 12214255644)) (node (lf 7674638256168252850312) (lf 69823216705591) (lf 13503584176538181550126) (lf 117659958689846)) (node (lf 29140078370853) (lf 1925327) (lf 69827243532351) (lf 29140078370853)) (node (lf 1342104577880981538) (lf 2040033) (lf 3277119) (lf 1342104577880981538))) (node (node (lf 2483200005) (lf 34088551858214) (lf 60480052314150) (lf 12214255651)) (node (lf 10182836931262867980292) (lf 1597507) (lf 62129789599792) (lf 15436636262)) (node (lf 125905424130181) (lf 15906480269) (lf 1157564758855909600) (lf 125905424130181)) (node (lf 7315234853) (lf 53332555702301) (lf 3211601) (lf 7315234853))) (node (node (lf 10134560903) (lf 4228341811) (lf 1958123) (lf 16644333688)) (node (lf 14429642887) (lf 5839118407) (lf 67076786634802) (lf 136353804124246)) (node (lf 100617059377319) (lf 6510223437) (lf 3277077) (lf 100617059377319)) (node (lf 12819243183) (lf 69825498701911) (lf 3342691) (lf 12819243183))) (node (node (lf 92918464454791) (lf 8389107757) (lf 139104396091597) (lf 138549740404776)) (node (lf 414364153013288980) (lf 5436383241) (lf 8523833435) (lf 15772467302)) (node (lf 26391030841352) (lf 6107586579) (lf 3260711) (lf 26391030841352)) (node (lf 132503030849705) (lf 1843297) (lf 92368640737296) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 29140413874196) (lf 130307497435301) (lf 15033171996)) (node (lf 1812127763) (lf 17114325179) (lf 140203907735759) (lf 15772074038)) (node (lf 55528088969221) (lf 5436448837) (lf 69827176415294) (lf 55528088969221)) (node (lf 1925293) (lf 6241869907) (lf 3293509) (lf 1925293))) (node (node (lf 10000343173) (lf 105015777091751) (lf 136905372803303) (lf 1335363)) (node (lf 1237015) (lf 811075) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 3195139) (lf 8412490009117514285188)) (node (lf 11611185293) (lf 12839366271999406604316) (lf 3277139) (lf 11611185293))) (node (node (lf 7305658333200028598407) (lf 12819325083) (lf 62129722662957) (lf 17046986878)) (node (lf 1476558856) (lf 6912794631) (lf 2039991) (lf 126458870415456)) (node (lf 127004935774343) (lf 7584096337) (lf 3277079) (lf 127004935774343)) (node (lf 3288719401) (lf 12913153249393756520526) (lf 3342701) (lf 3288719401))) (node (node (lf 1216014783430647814) (lf 68723570745373) (lf 8855504637150434525356) (lf 13087703092)) (node (lf 999887088542466190) (lf 5369266184) (lf 68727664902236) (lf 139653412798566)) (node (lf 101716705222821) (lf 1613973) (lf 3195179) (lf 101716705222821)) (node (lf 132503030800529) (lf 6510329936) (lf 13087408144) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 103915996881045) (lf 129757741613220) (lf 16107044892)) (node (lf 10403094675) (lf 1144019321196298414) (lf 9372022478413690945710) (lf 139650191573046)) (node (lf 55528894275589) (lf 7315497029) (lf 141304359002353) (lf 55528894275589)) (node (lf 1532067) (lf 14832853147) (lf 3293511) (lf 1532067))) (node (node (lf 13221798021) (lf 136901614280873) (lf 132506789388457) (lf 15301640227)) (node (lf 5838659591) (lf 6778626117) (lf 9445818464106941382832) (lf 16913031292)) (node (lf 30239321546759) (lf 7449862223) (lf 3293443) (lf 30239321546759)) (node (lf 4228259887) (lf 16980353243) (lf 3277149) (lf 4228259887))) (node (node (lf 73735) (lf 4094124061) (lf 68726792429645) (lf 13087604776)) (node (lf 1270064576834273307) (lf 127008023109831) (lf 1892567) (lf 138553498501216)) (node (lf 8486322024707295297670) (lf 132506252353743) (lf 3293467) (lf 8486322024707295297670)) (node (lf 62125695672361) (lf 15101321435) (lf 3285391) (lf 62125695672361))) (node (node (lf 13892722831) (lf 103916332548268) (lf 62129856897103) (lf 126455917625396)) (node (lf 1335331) (lf 745551) (lf 140754468831452) (lf 17047576702)) (node (lf 6789194545579406164104) (lf 47834326425623) (lf 3326251) (lf 6789194545579406164104)) (node (lf 3691421747) (lf 6913040483) (lf 126453501706256) (lf 3691421747))))) (node (node (node (node (lf 548869) (lf 92484965266054652776169490) (lf 59930162274341) (lf 1335324)) (node (lf 6493974569610265067656) (lf 4228309039) (lf 69826438291503) (lf 139650057355316)) (node (lf 1351843) (lf 1794253) (lf 2089087) (lf 139654620758136)) (node (lf 8560118009301034107016) (lf 51682885550102) (lf 3277107) (lf 8560118009301034107016))) (node (node (lf 2483101701) (lf 846777897163456660) (lf 60480052543558) (lf 11275624488)) (node (lf 1946329093) (lf 4161241136) (lf 62129789829200) (lf 15301640259)) (node (lf 125905692598437) (lf 15906480325) (lf 141304224686305) (lf 125905692598437)) (node (lf 3288702989) (lf 53332555816989) (lf 3293515) (lf 3288702989))) (node (node (lf 2617434119) (lf 4094124083) (lf 1117024664621465768) (lf 1925283)) (node (lf 12282159251) (lf 15369543813) (lf 811091) (lf 126458199326806)) (node (lf 88858040197222780681601030) (lf 6510223439) (lf 3244301) (lf 88858040197222780681601030)) (node (lf 4228243471) (lf 53332690034775) (lf 3293535) (lf 4228243471))) (node (node (lf 2751602697) (lf 4094074909) (lf 139104396091621) (lf 15771959336)) (node (lf 33537050976269) (lf 5436399685) (lf 8523849851) (lf 136354743648356)) (node (lf 26940786647049) (lf 1008921229322190992) (lf 3162407) (lf 26940786647049)) (node (lf 7583703057) (lf 14967038159) (lf 3219847) (lf 7583703057)))) (node (node (node (lf 9518817198302440767492) (lf 33538661720085) (lf 55531914428452) (lf 548892)) (node (lf 7674638256168252833928) (lf 69823216672815) (lf 140203907735783) (lf 123157516910646)) (node (lf 55528357437477) (lf 1794243) (lf 69826438225983) (lf 55528357437477)) (node (lf 1433773) (lf 16644833494) (lf 3350935) (lf 1433773))) (node (node (lf 4630683653) (lf 34088551858198) (lf 1071984270166769830) (lf 12215148598)) (node (lf 12147925139) (lf 565315) (lf 62129655382064) (lf 1925187)) (node (lf 125906229502117) (lf 1695823) (lf 1157563659344281824) (lf 125906229502117)) (node (lf 7315365933) (lf 68725987057693) (lf 3244369) (lf 7315365933))) (node (node (lf 11208302727) (lf 4228341787) (lf 1941613) (lf 16912449571)) (node (lf 14429905047) (lf 6912860231) (lf 2089209) (lf 138552827412566)) (node (lf 96218610196615) (lf 7583965261) (lf 3293461) (lf 96218610196615)) (node (lf 11745419407) (lf 69825498701903) (lf 3178861) (lf 11745419407))) (node (node (lf 92918464454789) (lf 8389107741) (lf 139104396091565) (lf 139649252048936)) (node (lf 414364153013288972) (lf 5369282628) (lf 8523833403) (lf 131956831289446)) (node (lf 26391030824968) (lf 12470404365078690807826) (lf 3309863) (lf 26391030824968)) (node (lf 132503030849681) (lf 53332690051153) (lf 98965710602256) (lf 132503030849681)))) (node (node (node (lf 1204359) (lf 32988905898004) (lf 129757943210180) (lf 15301640220)) (node (lf 5570224147) (lf 12819292335) (lf 140203907735727) (lf 131953610063926)) (node (lf 29140078338053) (lf 6241787981) (lf 69826371108926) (lf 29140078338053)) (node (lf 1433763) (lf 8255152219) (lf 3342661) (lf 1433763))) (node (node (lf 11074117765) (lf 12282290327) (lf 132506789404841) (lf 14362001443)) (node (lf 3691175955) (lf 1614019) (lf 9445818464107210014896) (lf 16643981379)) (node (lf 1368103) (lf 6375989319) (lf 3227907) (lf 1368103)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3342675) (lf 15906349229))) (node (node (lf 1122313) (lf 104466222637210) (lf 68727060930637) (lf 98967321215016)) (node (lf 180232) (lf 56630687948871) (lf 2089191) (lf 15772418144)) (node (lf 100617059360903) (lf 6510223377) (lf 3293463) (lf 100617059360903)) (node (lf 62125695688745) (lf 12913288357932669026382) (lf 3162479) (lf 62125695688745))) (node (node (lf 9731956871) (lf 95509714816837451367415836) (lf 9298240007368015970476) (lf 117659824472116)) (node (lf 999903581619536014) (lf 647245) (lf 68727664902204) (lf 16108052592)) (node (lf 128104984289445) (lf 14765555860) (lf 3244331) (lf 128104984289445)) (node (lf 797232803100295312) (lf 6510313552) (lf 117657408552976) (lf 797232803100295312)))) (node (node (node (lf 1597587) (lf 103366442524836) (lf 1062977070777794724) (lf 16643981340)) (node (lf 84672462880915) (lf 4228358193) (lf 1974385) (lf 14362001475)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 141304359002337) (lf 88253503491431971867082756)) (node (lf 1925307) (lf 14967070875) (lf 3162443) (lf 1925307))) (node (node (lf 1105927) (lf 136351858475188) (lf 136904835899561) (lf 15302156388)) (node (lf 5838921751) (lf 5167947781) (lf 9445818463007429755056) (lf 17046683715)) (node (lf 56628540153895) (lf 7449731087) (lf 3318163) (lf 56628540153895)) (node (lf 7449485359) (lf 15101305037) (lf 3293533) (lf 7449485359))) (node (node (lf 2751537159) (lf 8389107771) (lf 68726792429613) (lf 117659019165736)) (node (lf 1270064576834265106) (lf 118211393151111) (lf 1892535) (lf 139653010145376)) (node (lf 1384489) (lf 123709085573265) (lf 3178789) (lf 1384489)) (node (lf 3288702993) (lf 140202833862863) (lf 3309935) (lf 3288702993))) (node (node (lf 13892706439) (lf 138551150198956) (lf 62129856897071) (lf 15772057652)) (node (lf 303139) (lf 745539) (lf 140754468831420) (lf 136355548954736)) (node (lf 8560118009301034123428) (lf 52232641372183) (lf 3178801) (lf 8560118009301034123428)) (node (lf 3959857203) (lf 13060754226330580041762) (lf 15771762704) (lf 3959857203))))) (node (node (node (node (lf 155655) (lf 1482805) (lf 59380406698052) (lf 11274616860)) (node (lf 7674638247921714299016) (lf 8523341879) (lf 13503521126143398363182) (lf 12214362166)) (node (lf 1368227) (lf 1925325) (lf 69827243663455) (lf 139654889193596)) (node (lf 385069) (lf 1843415) (lf 3277117) (lf 385069))) (node (node (lf 4630585349) (lf 1499191) (lf 60480052543526) (lf 12080021539)) (node (lf 3557007381) (lf 507952) (lf 62129789829168) (lf 15302418532)) (node (lf 99517145063557) (lf 13758931085) (lf 1157564759124410592) (lf 99517145063557)) (node (lf 7315267629) (lf 68725718605853) (lf 3342667) (lf 7315267629))) (node (node (lf 4764917767) (lf 4094124059) (lf 1117024664621449384) (lf 16107044899)) (node (lf 14429642899) (lf 1026932878448541828) (lf 811059) (lf 15772336214)) (node (lf 88859811084653856798556166) (lf 7583965263) (lf 3326223) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 69825498701915) (lf 3318163) (lf 7449600047))) (node (node (lf 139273) (lf 8389107765) (lf 132507057823949) (lf 131952670539816)) (node (lf 51131384569877) (lf 4765294601) (lf 8389615707) (lf 138553766936676)) (node (lf 26391030841380) (lf 6107619411) (lf 3211559) (lf 26391030841380)) (node (lf 91882494582086001678942224) (lf 17114587351) (lf 9663905808) (lf 91882494582086001678942224)))) (node (node (node (lf 1106053) (lf 32988906012708) (lf 59380406452260) (lf 1597468)) (node (lf 1543675923) (lf 11732696719070832541742) (lf 132507192058063) (lf 125356540198966)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 69827176546398) (lf 29139809902597)) (node (lf 1417379) (lf 1794139) (lf 3178821) (lf 1417379))) (node (node (lf 4630814725) (lf 30239925518358) (lf 132506789404901) (lf 548899)) (node (lf 12147925125) (lf 581699) (lf 141303419363561) (lf 1925315)) (node (lf 125906229436549) (lf 5436465223) (lf 3162371) (lf 125906229436549)) (node (lf 12685025453) (lf 68725718491165) (lf 3293521) (lf 12685025453))) (node (node (lf 13355786375) (lf 12819341499) (lf 68727060930661) (lf 16912769148)) (node (lf 1543675913) (lf 6912925767) (lf 2040039) (lf 139652339056726)) (node (lf 127005338443943) (lf 62128917192781) (lf 3162391) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 69825364451415) (lf 3195245) (lf 8781505959783715618958))) (node (node (lf 9887797121270329483268) (lf 68723570810925) (lf 139104127590605) (lf 100067638165556)) (node (lf 10805797015) (lf 4698177544) (lf 2072701) (lf 136354877866086)) (node (lf 97318121824421) (lf 1810629) (lf 3326247) (lf 97318121824421)) (node (lf 132503030833321) (lf 53332622934096) (lf 100065222246416) (lf 132503030833321)))) (node (node (node (lf 1335431) (lf 103916265447589) (lf 129757943210148) (lf 15435874332)) (node (lf 3025491222364862709779) (lf 17114325175) (lf 132507191861423) (lf 136351656640566)) (node (lf 55528894341157) (lf 7315529805) (lf 1153061708313116862) (lf 55528894341157)) (node (lf 1532079) (lf 6376087635) (lf 3162439) (lf 1532079))) (node (node (lf 13221601413) (lf 855785096552431766) (lf 136904835915945) (lf 14362632278)) (node (lf 5838659603) (lf 1630403) (lf 8892402629997261095088) (lf 16644595832)) (node (lf 30239724216359) (lf 7449731143) (lf 3252619) (lf 30239724216359)) (node (lf 1433647) (lf 15101305051) (lf 3178845) (lf 1433647))) (node (node (lf 1140924423) (lf 1548349) (lf 68727060930605) (lf 100066832859176)) (node (lf 163848) (lf 56630687883271) (lf 2089175) (lf 131956428636256)) (node (lf 8486322024707362447522) (lf 7583965201) (lf 3326231) (lf 8486322024707362447522)) (node (lf 7583703087) (lf 12913288357382577635406) (lf 3211631) (lf 7583703087))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 1957999) (lf 123157382692916)) (node (lf 15100813457) (lf 630851) (lf 68727664771132) (lf 16644923512)) (node (lf 128105521160357) (lf 1761367) (lf 3260715) (lf 128105521160357)) (node (lf 1080961229026328744) (lf 17248821457) (lf 123154966773776) (lf 1080961229026328744)))) (node (node (node (lf 873787397950718084) (lf 103366442524820) (lf 1892455) (lf 16912449564)) (node (lf 1220629) (lf 4161241136) (lf 62129856946257) (lf 14362894422)) (node (lf 88255274378863047984037892) (lf 3984911095072614285324) (lf 141304358904033) (lf 88255274378863047984037892)) (node (lf 1053944579064430754) (lf 122060556427418) (lf 3195211) (lf 1053944579064430754))) (node (node (lf 1543577607) (lf 136351858475176) (lf 136905372803241) (lf 15435874339)) (node (lf 47832446984211) (lf 6778560517) (lf 1007715) (lf 17047249022)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 3326211) (lf 56627600613383)) (node (lf 4228243495) (lf 16980386013) (lf 3211615) (lf 4228243495))) (node (node (lf 1140924421) (lf 68723570860085) (lf 13429734148748914294828) (lf 123156577386536)) (node (lf 12550627475) (lf 127008023044231) (lf 1761463) (lf 126459138850916)) (node (lf 26940786663461) (lf 132505178595473) (lf 3227941) (lf 26940786663461)) (node (lf 7583703085) (lf 15101321423) (lf 3342703) (lf 7583703085))) (node (node (lf 1187857) (lf 1564735) (lf 69826572574799) (lf 131953475846196)) (node (lf 319523) (lf 1486237360290627650) (lf 140754468700348) (lf 138554572243056)) (node (lf 8560081976655523119240) (lf 51682885648454) (lf 3211569) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 1876069) (lf 136349106503696) (lf 3557187603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1872384c2cf06fd 0x1394289470b84ca 0x1c3e26085128e1b 0xe12388c2cf05dd) (w 0x11e42884713859e 0x1c403b80868e2b 0x19c06a4077861e 0x1c5e261822c810f)) (q (w 0x8b238cc4c90701 0x29c108471b83f6 0x132438fc2650e3b 0x15ae2ed856a8e43) (w 0x167a391c3fb0849 0x17942b947258bca 0x1ca6260850e8e4f 0x1b840cf472b86fe))) (q (q (w 0x1cb608281230252 0x14a397c2870a25 0x147427f405382a6 0x7140e0822a8e63) (w 0x7160fd82128383 0x1cce1d0844d0a01 0x1cd626684d10d9d 0x155239bc4650a05)) (q (w 0x171c2d2453d8a7a 0x15560c582ff0af2 0x1caa39cc0ad043d 0x15ea19cc339067a) (w 0x103219ec18b0a82 0x17842a8457b898e 0x155e2a085568aa3 0x1ade32586b7003d)))) (q (q (q (w 0x8da395c3cb07e5 0x1134281473b8296 0x1cfe27585128e7b 0x1cc22bcc5790315) (w 0x11e428a4741877e 0x1d1608882148e87 0x8423a3c44f09f1 0x78c153474983f6)) (q (w 0xaa23a6c2870e97 0x139427b474f83a2 0x1d4e14382a68ea3 0x83a3aac2870455) (w 0x178c2b847578222 0x150e037818b0a86 0xdfa3acc4c309ed 0xd4c1f9475b8796))) (q (q (w 0x175a3afc3cb0ebb 0x121c3b0c2ff0e4a 0x1d9615c82ec8ec7 0x1cba3b3c26d0551) (w 0xf2c3aa87698986 0x1db60fd822a8ed7 0x342ba85e10a69 0x1dc613c819e8edf)) (q (w 0x1dc23b9c3a106e9 0xeb41fa477184ee 0x1dde13384f48eeb 0x10223bcc1fb041d) (w 0x78c256477b897e 0x140412b82a48efb 0x1dfe088840c854b 0x3d407982530535))))) (q (q (q (q (w 0xa6e2a0853e81e7 0x1a5229fc2870ed9 0xfd22a0c68f089e 0x99c154478186a6) (w 0x1a41a982f08f07 0x1e1e03482f08f0b 0x8ba3c4c0bd0709 0xf2c3c4478b83f6)) (q (w 0x13d23c6c6950f13 0x29c06b478f88ae 0x1e4e25084f48f23 0x14d629b85350019) (w 0xbba29bc3430975 0xcf42ef479580d2 0x1e6618d84f28f2f 0x67a3cdc1d1054d))) (q (q (w 0x1dbc0c5479d829e 0x1e7e1a982ec8edf 0x8aa2bac5750315 0x12fc20347a1898e) (w 0x16862d082fe8f47 0x35a3d2c3550c01 0x6c410f47a780aa 0x1ea623884168363)) (q (w 0x1d543d5c4c30a25 0x14c4297800c8f5b 0x14c605e83828a5f 0x3423d7c0b901a9) (w 0x1ece05987b1813e 0x9ea170c2b705c1 0x1e5a3dac251036a 0x144c0e384870506)))) (q (q (q (w 0x2a406b47978a1e 0x1ee603180d68f6f 0x1b1a3ddc0a70c35 0xe841f8476b8ed6) (w 0xe0c264822e8f7b 0x10623e0c0bd0f7f 0x1a406a42c5858a 0x1f1608881688f87)) (q (w 0x1c9e0c587270b7d 0xaa23e3c27f0545 0x1d6410847c983ca 0xd4c3ba860a8f97) (w 0x29c13382108f9b 0x15662f185588f9f 0xeb43acc7590f9d 0x1f4e30587d184ce))) (q (q (w 0x3423e7c1fb0f9d 0xf2c1f847d5814e 0x1f661aa83f28faf 0x35a3edc1e30551) (w 0x1e4431047dd80d2 0x1a43e247df80d2 0x19741e5866c8fc3 0x1f961b3875a8fc7)) (q (w 0x12ea3f3c26d09f1 0x113c27947e98a42 0x115c13784f48fd7 0xbfc39285be8fdb) (w 0x7942f7472587ae 0x1fc6034816a8fdf 0x10223f9c0a70c41 0x10923fac213098e)))))) (q (q (q (q (q (w 0x22a3fbc383098a 0x11e428747f980f2 0x1ff615c841a8ff7 0x15523ffc3fb084d) (w 0x10a2400c483090a 0x11e43ff4803898a 0x201e23c8426900b 0x143a404c4770855)) (q (w 0x113c27a480b89ca 0x203e03c81ce901b 0x13fa408c8030705 0xefc2814813877e) (w 0x205e15c840c902b 0x202a40cc46509f9 0xae4179481b88f2 0xa6e14d800c903b))) (q (q (w 0x10aa40fc4e509e5 0x1e407a4821859e 0x20960cb827c9047 0x12aa097c12f0441) (w 0x882413c35708f2 0x9fc11b41b18362 0x20ae23c84a69053 0xa5411b81cd01e9)) (q (w 0x20b61fd8428839b 0x1394288482f859e 0x1a64136860a9063 0x1bc413686169067) (w 0xd40d98132906b 0x41c0ab4035820a 0x55e225849a8267 0xb1a0d9c44b0931)))) (q (q (q (w 0x41c0ad42c7856a 0x566083815882b7 0x11ca15bc2b705c5 0x112423a42e38892) (w 0x4c6082813088e7 0x5220a2c0ff0289 0x3fc0a3414981fe 0x8160808204828f)) (q (w 0xb021b6c2b106d9 0xabc16c42c1855a 0x47607e811c85b3 0x48208fc0fd023d) (w 0xf4419c412181fa 0x1de00c80768673 0x3223ac53b0019 0x14e400644998a66))) (q (q (w 0x126e2b8818a801b 0x62a299c5730315 0x160c102418b8aee 0x14ee2c282048a73) (w 0xbfa102c5810409 0x167c17f45718b3a 0x15de2d182fe8ae7 0xbfa2c0c5a505fd)) (q (w 0x16cc1b642ff8b4e 0x16162da836c8b07 0xff21b6c5b106d9 0x178c2a743fd8b96) (w 0x15962f185648a9f 0x17522cbc5e30b2d 0x178c24d459d8bc6 0x15c62f185708937))))) (q (q (q (q (w 0x173a1b6c5e306d9 0x179424c459f8bca 0x14ce2f285328933 0x15ca102c5e50409) (w 0x17842a445738bca 0x157e2f0855e8a93 0x16422b4c5e10ad1 0x17842cc45918bc2)) (q (w 0x14e62f085388b33 0x62a006c5db0019 0x176c2bb418b8bb6 0x15362e3854c8aef) (w 0x164a2adc5c70ab5 0x171c2cd45938b8e 0x168e2e385ae8b37 0x17122d2c5c70b79))) (q (q (w 0x171c23a45a78b8e 0x16062e3858088eb 0x158a2a3c58d0a8d 0x16342b745638b1a) (w 0x1636357801e8adf 0x7a184c309003d 0x18c400f42b5856a 0xaae155801e8b5f)) (q (w 0x7a181c303003d 0x196c00f430d861a 0x16ce353801e8b63 0x7a2dac6bb003d) (w 0x1acc00f45bd8d7e 0x171e34f801e8b8b 0x7a2e5c689003d 0x1a8c00f45cf8d56)))) (q (q (q (w 0x176e339801e8bab 0x7a2f0c5f3003d 0x74187401f8c1e 0x4e009830e803b) (w 0x163200cc019061d 0x3ec2d7430f8c8a 0xaae31982aa8b1b 0x16c21fec10307f9)) (q (w 0x18f42d945af8c4a 0x16ce32785b48b63 0x17122dac6530b79 0x18dc2e345bd8c92) (w 0x171e31685ca8b8b 0x17522e5c6410b9d 0x18a42ed45cf8c72 0x176e2f485e08bab))) (q (q (w 0x1da00fc605003d 0x4443fa400f801e 0x4442bd820e80ef 0x7fc0fe876e8bc3) (w 0x854108810f0bc7 0x6400e86b68bcb 0x13ea2f4c6f70026 0x6d427f45f388ca)) (q (w 0x1552318c2e30c1f 0x102420681a70636 0x196e167867a8c8b 0xe141b482d10a69) (w 0x49c11046738702 0x99c13686088d13 0x18c631884fa8d3f 0xaa2351c2b906e9))))))) (q (q (q (q (q (q (w 0xe410e46a784ae 0x102425f84f28d57 0x1ace1a982f28d5f 0x1aee09c813f0edd) (w 0x1cfa35fc0b50a69 0xd3c17f473f878e 0x114417f43498692 0x20de28484ca8feb)) (q (w 0x1ffa41cc0a501ad 0x1ccc256483b827a 0x8043b7473387ea 0x20f60b4822b0226) (w 0x59a41fc50d07e5 0x272420c0ff01fa 0x342a940c7818e 0x114421c0c30aa7))) (q (q (w 0x16042e88462908b 0x18402c829a908f 0x80405a822c9093 0x4ec09b833d0536) (w 0x5b40b58113021a 0x2136101822c9097 0x2124425484f816a 0xf1c1f84849909e)) (q (w 0x100e20184ca9097 0x161a428c4c90459 0x152a13ac2750316 0xe944254587801a) (w 0xc9e19380709097 0x5ac05080a51089 0x10a2422c0d701aa 0xd4c3994853827a)))) (q (q (q (w 0x2b405782aa8e67 0x207640e837490ab 0x109242bc0a108e9 0x8aa42cc3fb08f2) (w 0x642da485b8986 0x1ba242ec6fb0026 0x102431d485f8812 0x1292430c0fd0206)) (q (w 0x2e435f48638676 0xae404f87728d7f 0xd4c17980d707ea 0x113c203477380d2) (w 0xab415986a50d72 0x219e10084ca90cb 0x13da434c4e909ed 0xeb4308486b84da))) (q (q (w 0x6ec0de851090db 0x354022816890df 0x1734230487180b2 0x69c18b88738ae2) (w 0x21de0d3887290eb 0x6ec0dc885b10dd 0x21e624d857c90b7 0x16a243dc02d081d)) (q (w 0xa2c11545a98ae2 0x131c0af822a90fb 0x118243fc407081e 0x80443e4881834e) (w 0x1734206849b02be 0x118431782ad0566 0xa54407487d90e6 0x3540b1822e901f))))) (q (q (q (q (w 0x221601680d69107 0x221e15782ad0f29 0x21c4061855705fd 0xbfc141833c8aaf) (w 0x88c12b81d30546 0x21842ab81090342 0x35443a809f011e 0x1a41a5888701ae)) (q (w 0x155e1e383310ee6 0x21fc15f829b05fd 0x23c05c8861050e 0x221c06b80d510ea) (w 0x1dcc2ab80690696 0x1e522abc3c70662 0x30c4388047080a 0x69c23085cd0a9e))) (q (q (w 0x1a406a80d7011e 0x30c15f855290eb 0x23c4438871081e 0x154e03480d501ae) (w 0x92c43fc5390ae9 0x11c20187949113 0x95c15188891086 0x154c08481130446)) (q (w 0x76439283970732 0x23c43a886103a6 0x221c06b80d5013e 0x1dcc10380690696) (w 0x132a201c5570662 0xafc200852f0202 0x122441d82d90f2a 0xe642cb859d03a6)))) (q (q (q (w 0x118443985cd072e 0x23c4438331034e 0x1a406a80b901ae 0x15e412d80aa8803) (w 0xa8c00684750a96 0x5a42078229057e 0xa042bc4553811e 0x57c089883d08ea)) (q (w 0x21840e981d90aa6 0x35404780b90802 0x1a41a5888701ae 0x1dcc10385570806) (w 0x1442200c3f507e2 0x6e41184403890e 0x191c2aa45538376 0x144423b84b90d62))) (q (q (w 0x74414e825d0a4e 0x1394437850509de 0x3f40b445578346 0x116c2ab459d81fe) (w 0x1d441e384f3089a 0xd0c3b983eb09ca 0x13e22abc3f50662 0x21d622e883d8346)) (q (w 0xb62445c25d10d1 0xafc06187951076 0x1e5241dc0ab0002 0x1e8c279488d85b2) (w 0x20ea447c45b0626 0x23c27384f704da 0x221c06b80d50aaa 0x166c2ef848900d2)))))) (q (q (q (q (q (w 0x15e419e854d0a7a 0x222c1fa888f0662 0x1676034859c8a9b 0x21d410381d30a9a) (w 0x161e2c380aa8a9b 0x10043b985570a99 0x153608482228803 0x10a2200c40107e1)) (q (w 0x6e43ff4557808e 0xfec204483b837a 0xcd419d842490eb 0x224e2c387dc9123) (w 0xa6a442c0611109 0x44c06b80d5011e 0x1142ab489582ca 0x225e1fd84068aaf))) (q (q (w 0x168243dc11310f5 0xc742074899868a 0x2841da489b8632 0x16842bb85350b76) (w 0x17342a780c2913b 0x21de18e88768a9f 0x62c1d5854b0155 0x95c15182830aaa)) (q (w 0x35c04f808f0446 0x4240b2811301aa 0xe440ec81d3040e 0x175c201489f879a) (w 0x12fc2aa85730506 0x227c44d840910ea 0xe441e6887710c2 0x7640e984010ee6)))) (q (q (q (w 0x220419e85d28807 0x22861d280aa913f 0x152c45083450aa9 0x95c15182830316) (w 0x35c04f808f0446 0x3f40b2811301aa 0x7640e982070212 0x1cfa2a5c3f3062a)) (q (w 0x21de44f88770506 0x102443a84bf0f2d 0x227c204487790ee 0x14542878283097e) (w 0x167418a88770666 0x1dcc20183f30a96 0x100e0ec81d30802 0x152e14184ed0a25))) (q (q (w 0x220443e854f01a9 0xbf4206840702ca 0x2c15682b305ee 0x76420182f90012) (w 0x101a201c77303a6 0xfec2ab454f863a 0x11c351879490ef 0x27c1d0884310fb)) (q (w 0x35406b8113011e 0x522450c40102ca 0x174c2b3888110ea 0x35c047829b0932) (w 0x95c15148a382d2 0x21c403488a2914b 0x228e0e987c31136 0xfec2e685650291))))) (q (q (q (q (w 0x5a4207840d1102 0x226c4518061110a 0x10043b988a110e2 0xa042ba456583a6) (w 0x14d411282570546 0x35c05a80b9013e 0x4240b2811301aa 0x224a450c1d903a6)) (q (w 0x15e414082a304b6 0x228e0ec81d308ea 0x16941da82fb1119 0x22042e685d10b2e) (w 0x35c207813d014a 0x228c030888502d2 0x21c444d87c3016a 0x1594113823f1142))) (q (q (w 0x10043b9815d040e 0x146c22684fa85f7 0x194432388610acb 0x159420345978c9a) (w 0xacc35c86b10d7a 0x100c2cb82fb055a 0xbee20083a10ee6 0x15b4201c53d0185)) (q (w 0x14f620683fb0292 0xf341f983330a1d 0x11740d184f48acb 0x1dce14182a28b2f) (w 0x161a3d1c7a309e9 0x35c04f808f10fa 0x81c0b2811301aa 0xe841d6860d0c06)))) (q (q (q (w 0x21f6047858690c3 0x5a201dc03b0569 0xc03088850a7a 0x14f443e87dc8a7b) (w 0xeb4301860d040e 0x224a29ec7c310e2 0x13c41514893816a 0x22140b4840f0452)) (q (w 0x14f43e1889300c2 0x180c10381d310e2 0xbec43083ad0c1a 0xd5417942fb8802) (w 0x11743bd85968803 0x165e05685b08a7b 0x5a2430c0590f5d 0x35c09e88718056))) (q (q (w 0x11d426d80610dbe 0x2184352863b016a 0x80c0308474910b 0x15e4442888301aa) (w 0x220e43086a50c76 0xa04151825b0c29 0x74c26f868f1106 0x642d8488383b2)) (q (w 0x220a442c013003a 0x117c27942fb85f6 0x20f60d3883c9107 0x224e089806102d9) (w 0x35406b804510f9 0x16ca420c84102d6 0x4240b648a1815e 0x27c35148a38446)))))))) (q (q (q (q (q (q (q (w 0x5b404f854c914f 0x41401d48a981ae 0x210644988408077 0x144a449c5d9090d) (w 0x13b428848ab879a 0x22be23684fc915b 0xb6c1a048b184f2 0xf9403d835f091e)) (q (w 0x123e28d84fe85b7 0xaa412b80691151 0x177c24342fb85f6 0x22ce1f5838c9153) (w 0x1d9c30842fb85f6 0x22de12e8772916b 0x22e60e981d90af1 0x22c245dc289054d))) (q (q (w 0x642e248b18a36 0x22f6363801d0026 0x2aa2c5c58b051d 0xbca055c0c30002) (w 0xa1415340c380d2 0x97414082a2917f 0x230e12d82a29183 0x8b2462c54b0aa9)) (q (w 0xafc17747698ed2 0x23261fd840c918f 0x5a2465c2bb05fd 0xc5c27948cd827a) (w 0x23461c482fa919f 0x22ba469c2870e19 0xfc2457c19f0ee2 0x235e30588d5875a)))) (q (q (q (w 0x21aa46cc013058d 0xf1c2c0486b875a 0x22540b448db879a 0x22fa424c84910c2) (w 0xf1c2d0489583a6 0x1cfc2d048bf879a 0x237645f83f3068a 0x8c415f82bb0d7e)) (q (w 0xd2c17948df850e 0xbfa46fc8df11c3 0xf341e388df1092 0x1eb614387ad050e) (w 0xfca424c6bf01a9 0x212446e48df868a 0x212614382bf0576 0xf3445f85991119))) (q (q (w 0x4ec424813d11c2 0x11dc28a45998f5a 0x212615381d10976 0x2172446c39107ad) (w 0x21aa42ec6fb003a 0xf9c35e486b89ca 0x86610c84fe91bb 0x872470c35107e9)) (q (w 0x2bc00f48e3820a 0x239e13682a291cb 0x2392474c26b0551 0xa1c3b448e5815a) (w 0x1aae355821e8ed3 0x23ae084813d02cd 0x10243ff815f094d 0x11ac1e084fa91db))))) (q (q (q (q (w 0x23c626682fa91df 0x23c4367886b0c21 0xd0c424486b91a2 0x1a7431a859907e6) (w 0x1a2c14386c300d2 0x21ac366852109a6 0x234447886cf05f6 0x2126269868a8b33)) (q (w 0x1eb2435c8d105f6 0x10cc362886b027a 0x1a7431a82fb0b32 0x23c436786c300d2) (w 0x211442042fb91a2 0x1b240f182a7050e 0x1a447886cf05f6 0x1b0c34e8635040e))) (q (q (w 0x11e447642fb91a2 0x19c200443387f6 0x198411c868e8803 0x1eb602d80d48b33) (w 0x21061f584d70a4d 0x101a422c83b054d 0xbb2435c2bb08b6 0xbb2468c2af055a)) (q (w 0xb3417648ed866a 0x23ce44883f291e3 0x5fa43cc87903cd 0x50411548f580aa) (w 0x50c11748f7850a 0x15e42ba84750d7e 0xccc197842491f3 0x101a479c8f311f7)))) (q (q (q (w 0x122247ec2ad0566 0x123425b48ff8bae 0x7741544901886a 0x240e0d5811c83bb) (w 0x1c2482c4c109ed 0xc6044808b0062 0x129a044c0b3046d 0x149427d408b889e)) (q (w 0x242622787a2920f 0x2422485c44d0839 0xb34212490984ce 0x200c384490d88f6) (w 0x9fc0598237026a 0x113c40f48038e26 0x244623f850e921f 0x19cc05b80bb0535))) (q (q (w 0xcfa489c5a105fe 0x11fc16583398672 0xe8c1e283f0867f 0x245e1d48780922b) (w 0x20f6135883d0551 0x246615882af0a61 0x1a7248dc2870d79 0x1e4c288491d9232)) (q (w 0x125624a85168f27 0x1e7a48fc3871239 0xa8a3cfc2ad055e 0x13ec12b851b1236) (w 0x101c352491b8a02 0xacc156844d08ca 0x1e7c358891b1243 0x1a82491c6b90736)))))) (q (q (q (q (q (w 0x248e4918925923e 0x1494493c36307f1 0x248e49186869253 0x1a1a495c4e50995) (w 0xa14393491f923e 0x222c41e82a307ae 0xeb413683f10ea2 0x18bc17c89190c1a)) (q (w 0x2042a1492d85fa 0xa8c15482850103 0xfd4076888b107a 0x1a8430683ad04da) (w 0x143178923123e 0x150e06c868705ee 0x3b441e80810551 0x18bc1d6826d07ea))) (q (q (w 0x1ac2040c2f7000a 0x125445749238f3e 0x22be35686330a36 0x24be15882af0eb5) (w 0xac4433c24910cd 0xabc1c149318566 0xf7428b49338562 0x9b43a849358926)) (q (w 0xab415782ee926f 0xacc15788529273 0xacc156840c90a7 0xf8428b493b8d4a) (w 0x124c1f48516927b 0x9441e084fe927f 0xa0404089249283 0x183413682a3050a)))) (q (q (q (w 0x20635c868701b2 0x249608481291275 0x95c10f8223047e 0x248a49dc4e10546) (w 0xa1c35e88dd115e 0x246434e893b04fe 0x247c35080df0d0e 0x1832040c09b0102)) (q (w 0x22be33881fb0e3e 0x8fa040c6870102 0x215410f8223024e 0x1c7e0fd871e91bb) (w 0x38c12888dd0ce2 0x20415584e10a86 0xa8a040c60d0d0e 0xe2448e454384ca))) (q (q (w 0x24be49786a09277 0x1ad449dc93b0d0d 0x99c10740818102 0x1aa442986589287) (w 0x25160f082a690a7 0x251e35484770849 0x105a4a4c2870e29 0x13944a4494b88ca)) (q (w 0x253605e822c9293 0x234a4a7c0bd01a9 0x246434349518796 0xf5c0d2872692a7) (w 0x9b415483f101da 0x183428d86b9075a 0xa1435e879f0d62 0x18bc17c8281050e))))) (q (q (q (q (w 0x1e7c0f340ed85fa 0x68c100849b0afa 0xa9c151822d0aa6 0x354443806701da) (w 0x1a1c4a980d90c5e 0x3b621486a881b3 0xd7c20a84af0681 0x1f407980f906de)) (q (w 0x38c00c819705ba 0x119448d839b0782 0x149c29580b30d5a 0x1a7406c83eb0a0a) (w 0x54343893b12a6 0x227c20340d98102 0xa8c42d82691262 0x183406c86a5054e))) (q (q (w 0x149c29584ef093a 0xab43178505050e 0x24ec1f582f70566 0x135c35e40d98d0e) (w 0x254c34e80d901e7 0x11ac1e0891a81b3 0xf9c00c85270a56 0x1ab406c839d07ca)) (q (w 0xfac343893b0102 0x6206cc9530d3a 0x5dc11141a59282 0x24b435c4177843e) (w 0xf940d242dd8d0e 0x54356839d01c6 0x7cc1af800e834b 0x1e7c32c86b100d6)))) (q (q (q (w 0x1f407a80f9110e 0x64065819104a6 0x13f41cd832901c6 0xfac00a86ad09fe) (w 0x13ec4908922801f 0x3c12880e30736 0x36416e81a5002a 0x3e343891d0102)) (q (w 0x3e007891f0d41 0x56217843b10a5 0xe7a03ec2870541 0xac4495408187b2) (w 0x9ac3c740d98566 0x3e6143822c81c7 0x69605e819183f6 0x94e15982af0849))) (q (q (w 0xb760f283570955 0x94a1abc1b508e5 0x78c255435f88f2 0xe7644386588737) (w 0x95c151828701e5 0xf5e49d868711ba 0xaaa1f2c62f10f1 0x3c42a83d7018e)) (q (w 0x31e492839c801f 0x12f425c8435128d 0x174c23084ef1082 0x6ac08e81f30ac6) (w 0x103422683430be2 0x1a9420388d10802 0xacc1568005055e 0x24ec48f86a105ee))))))) (q (q (q (q (q (q (w 0x160ae8207093a 0x5fc09a815301d9 0x100402a85f103e6 0xabc00280151272) (w 0x1a8434382b3055a 0xe74063800f123e 0x1a1c4578687123a 0x1648f86a11246)) (q (w 0x12ea007c15d0885 0xd0c1fc40158926 0x3b62928736818f 0xdfc1cec4df0d39) (w 0x1415882af0a1a 0x119428d84fa87af 0x11ce0e1848887cf 0x13ea257c2670bc1))) (q (q (w 0x17c61df85638a3a 0xf92343c5690291 0xa9c15181fd04c6 0x12141eb80670996) (w 0x94c177835f0a0e 0x136426e86bd0d52 0xacc15682b1055e 0x15b2129c887000a)) (q (w 0x94c1bf43e58b46 0x94e34e82af0562 0x1428384d90d79 0xa8c122887e8a0f) (w 0x89c005862f1112 0xf5c14745a3800a 0x16240a281d9054e 0x62429d82050ad6)))) (q (q (q (w 0x89c00580090b46 0x141c26581c3000a 0xac415784250852 0xac4157837f0566) (w 0x1aa2102c2530d3a 0x14102825389ba 0xa3e11c821e840b 0x81610284df0009)) (q (w 0xf5e11c81290441 0x8ba1b9c3730831 0x1d402945078e32 0x7ac0c1405385be) (w 0xe4417f414f829e 0x70c0a242df863a 0xbb229dc4250852 0x11541a684f30632))) (q (q (w 0x276056809c8b13 0x168e05e87190459 0x13ec0da824f033d 0x178c108462f89fe) (w 0x1c9e13784f68bc7 0x9bc10781ab09f1 0x214e16784288f1f 0x188a42ac0c90b19)) (q (w 0x3fc42948798b3a 0x201c31f48538206 0x188c218843b0c8e 0x191e08180ff0b3a) (w 0x18d2344c0af0d11 0x10d431f885309be 0x201e26c86508c7f 0x201a220c4dd0881))))) (q (q (q (q (w 0x18fc22046478c8e 0x134c2ce86230c8e 0x49c01981808883 0x110404c823510aa) (w 0x1540c240338472 0x110415480d703a2 0x8e410e8257013e 0x8d614a82368133)) (q (w 0x26c2c644418296 0xa4411b825502a2 0x86c0918441033e 0x3ec01980990072) (w 0xdd2019c2390c86 0x1d441d08039902e 0x190c07d87710c9a 0x26612b810301fa))) (q (q (w 0xa5411b80c510a9 0x88409380990296 0xf5c31d8239043e 0x1a22019c8070066) (w 0x1ca41c040998472 0xce01988788137 0x1942032c06501ad 0x40407f875509ae)) (q (w 0x40e1df84fa81f7 0x3ec11780bd0c69 0xcc315810101fe 0x3ee09687a88067) (w 0xbb2029c06b00a5 0x15dc2c140ff8636 0x13941e5850e825b 0x163605e850684ab)))) (q (q (q (w 0x180a2cec2570e79 0x189c07e820f04ca 0x1fe2019c1010066 0x13043ad40fd83d2) (w 0xfca080c565065e 0xd8425e41e98686 0xacc1fe460388d6 0x188e29085f287fb)) (q (w 0x53a029c0cb00a5 0x68429e40cb886a 0x14f60ef88e8829f 0x223a19fc3d1067d) (w 0xd1c19f4627862a 0x18ae1fd877e867f 0x18d601980a510ad 0x90c04785570edd))) (q (q (w 0x59c109820f0376 0x4f40fd876d045e 0x68c107463b8066 0x4f40fd863b02ce) (w 0x18ec01182128c77 0x5a4113800503f6 0x18ee08883fb027a 0x249a31fc11b0425)) (q (w 0x4f441746438a3e 0x14de23b85368c8f 0xb3c1b480b70705 0x90c122822a8c9b) (w 0x6ec3d084268457 0xb3c2124651837a 0x34a39ec3fb0e53 0x1b84442476f817a)))))) (q (q (q (q (q (w 0x11b413c85028eff 0x201e02081448f43 0xf5240bc0b70701 0x1af4429c5730b7e) (w 0x215e167838290ab 0x21e615d8451080d 0x80c117487f898a 0x6840904885817e)) (q (w 0x113c3bd880c8243 0x223e26089108ef7 0x129425581a7108d 0x160e1cb8582915f) (w 0x234627583cf0a1d 0x155246ec7170a21 0x244601983cf07a2 0x246e1f9831507e1))) (q (q (w 0x20023cbc0330f2d 0xcc2f248018066 0x1aee01986ba8bcb 0x14ba322c0330c89) (w 0xcc006452f8066 0x12660198498801b 0x14d214dc0330535 0xcc23a45358066)) (q (w 0x15e6019857888eb 0x15d219ec0330679 0xcc24d45758066 0x14ce01985328937) (w 0x19ca0c5c0330315 0xcc42146738066 0x231601988c49087 0x22222aac0330aa9)))) (q (q (q (w 0xcc45c48898066 0x9d601982749173 0x161a44ec0331139 0xcc43e45878066) (w 0x227e019889e90fb 0x23e235fc0330d7d 0xcc48948f98066 0xce01985e29227)) (q (w 0x1a422f1c3450aa9 0x15b40a3491d899e 0x15dc2dd491f88ea 0x248623a85788b77) (w 0x155c23a856d0289 0x11d42b04923811e 0x1a6a493c11f124b 0x24b6269892b899a))) (q (q (w 0x24c62ba85690289 0x12aa49dc3d10a29 0x133c379494186a6 0x642e74947899a) (w 0x254e36a801d0026 0x22e24aac29b05fd 0x255e15182a90502 0x256611784c7084d)) (q (w 0x10b43cec1070f39 0x15c42db83b292b7 0x844015892692bb 0xcc42524927841e) (w 0x9ea4afc47f0a1e 0xca4b0c18d032e 0x85405d80250342 0x162a4b1c0d101ae))))) (q (q (q (q (w 0x45c107418b8316 0x259611c821c8b17 0x259e1e483c50b41 0xdd24b4c1bd090d) (w 0x139438a496b815e 0x25360fd894c92db 0x13f24b7c11102d9 0xf2c38644fd8892)) (q (w 0x25ce1d6861892e3 0x1dba027c04f05c1 0x13f437c42e180d2 0x25d63fe82f289fb) (w 0x5aa045c4790115 0x4243fe4977827a 0x1ff6224816d05e6 0x25e62248445082d))) (q (q (w 0x1e2a4bdc4570aa9 0x40a4bec0bd027a 0x133437d497f8892 0x260e10e867c9303) (w 0x4f40b381090222 0x1b524c2c4d90d26 0xb2421649878716 0x4d426d876a9313)) (q (w 0x19923b5c44b085a 0x1a43fe498b8fe2 0x263622484fa8ffb 0x1fc20b7c16f082d) (w 0x2f43b4498f83a2 0x9b427e49918796 0x13f60e882a904ae 0x105a4c9c4d50df5)))) (q (q (q (w 0x6740cc86e10e5a 0x2144298419d8892 0xa1c428c0bd0e5b 0x265e1328618932b) (w 0x1e6c4c9c2871325 0x266426e86929333 0x162e131858a9333 0x7443a9499b9262)) (q (w 0x1c5425f8728933b 0x7cc37a899f88f2 0x26864cc86eb0bfa 0x1bac23c82cf0fed) (w 0x1ecc11b49a39332 0x265c33e8239043e 0x1e6c13f874f04ae 0x88a3d9c99d0d26))) (q (q (w 0x34404f821f02e6 0x7441548257017a 0x136434984d70d8e 0x1d3a0b9c7b30df6) (w 0x5cc33e874f932e 0x1ece142855482e7 0x1bea4cec02b0239 0xa824d2c28709ae)) (q (w 0x1c3c38449a784ce 0x26ae29a88be9353 0x23ea4d6c3890d8d 0x16b4370835907f6) (w 0xae41898535083a 0xbbc09f8109005e 0x19343c3816b02da 0x744356844900d2))))))))) (q (q (q (q (q (q (q (q (w 0x16b64cc86eb059e 0x16b44d7c3870d8d 0x1fc0fb849d0daa 0x19940cc819303ea) (w 0xac42145ad82e6 0x35406b813f011e 0x1a44bb816b02da 0x199435683771363)) (q (w 0x7440b989990dd6 0x26d6087816c9367 0x35c0b6802b1225 0x143c24180691236) (w 0xf2c38484c106ce 0x1ab42d689b30d8e 0x19944cc86eb03a2 0x136437d45ad82e6))) (q (q (w 0x1fc22d6c5ad136f 0x7442d68693027a 0x5cc4cc86eb0cca 0x7444d282a682e7) (w 0xb5c06088108b5b 0x15d40d482a89023 0xa0414288110a6a 0x16b43638885054e)) (q (w 0x266437581d10d5a 0x4f44bb8167004a 0x1bac0e884d90d26 0x1a9c10e45ad9332) (w 0x5d40e8874f0cfa 0x5cc2d6866502f2 0x16b62af857482eb 0x24f23a7c7670c31)))) (q (q (q (w 0x25de225893d84fe 0x1a4a4dcc06902d9 0x13f430c49bb89be 0x222258c1730962) (w 0x26844d1808984fe 0x7e40fb807f02f2 0x6640c984b10dea 0x1b1c0ba86fb02e6)) (q (w 0xb3c42841739366 0x26cc36386eb02f3 0x5cc34982871332 0x5ba0b9c1750df6) (w 0x1364099816f82e2 0x11240cc882f0dc2 0x26643758173026a 0x5cc224816e82eb))) (q (q (w 0x135c0ba86c682df 0x424119898282eb 0x14407a8257132e 0x4cc07b82a102ce) (w 0x1b5433281f502b2 0x5bc05983c30a1a 0x131442b837f0eb6 0x20bc214842b0dc2)) (q (w 0x7440cc8193059e 0x5d437d8173026a 0x1464d789990dd6 0x149c1d0850d0549) (w 0xd5425983f507e6 0x1bd40f985fd06ca 0x5bc37087ff08f2 0xc2c183844b02e2))))) (q (q (q (q (w 0x5cc09a81d10892 0x1bac02886d509c2 0x262c0ba86fb1332 0x1460b9813503a2) (w 0x83a099c33d0bbd 0x134c0ad41598212 0x14437b89990332 0xa1c4c0416f82e6)) (q (w 0x5bc0a886930f36 0x14602886f702e6 0x263a0b7c20d0551 0x1443328173026a) (w 0x5c60f189b880a3 0x1fda0b9c4e509e9 0x5d61678479017a 0x133426886fb0d8e))) (q (q (w 0x12d437a84cf0dd6 0x64e224844b00a2 0x64e0c984d30d25 0x1bec290875f0de9) (w 0x64c29186d50a32 0x7d60ef85548333 0x15b20ccc1991359 0x7e629d81f788ea)) (q (w 0x1b1c25b83cb03d1 0xe2c1c486d50a52 0x64c02884490896 0x64e26686fb0332) (w 0x21620ccc1090429 0x25cc27941e9859e 0xa9613f896c8467 0x133437d81e91359)))) (q (q (q (w 0x10f4370843f0dea 0x10de0c984370dd6 0x1992258c9730f01 0x1cac37d4437886e) (w 0x112c25c8343099a 0x1bd436380510892 0x1032259c389130e 0x168429a8113057e)) (q (w 0x64c27184b28227 0x19f43af82fa8327 0x1a40b683ff0222 0x25d437044b383c6) (w 0x1bec0b681090966 0x78c2248069099a 0x64e0c98353086e 0x10de22984510aa9))) (q (q (w 0xfd20c9c193130d 0xb3c36344b392e6 0x17f403384d705e2 0x2f44d744e38686) (w 0x146603186be89fb 0x342294c0a311f1 0x240c20346f7816a 0x120c287479b881a)) (q (w 0x135c1c64903879a 0x64c42086c692e7 0xb443e484189de 0x12dc1a184b290fb) (w 0x1bd402884490896 0xa6c2ca82c092eb 0x175c48a85729303 0x20bc39e81c30912)))))) (q (q (q (q (q (w 0xfec43588f31082 0x1bd4356843b0dc2 0x13bc1f585270a0a 0x136434948418326) (w 0x135c36380bd1307 0x2104332806901aa 0x13bc1f5852712ea 0x135437548418326)) (q (w 0x13bc1f585271082 0xfdc25b48418326 0xfde02884490896 0x13f606a84fd1375) (w 0x213c242814f1241 0x1ab41438831054e 0x16c4dd8975916e 0x14ea27ec4fd00c6))) (q (q (w 0x16c24c89750ace 0xb3c32682f100c6 0x57435684fd0d8e 0xf9429d44fd87f6) (w 0x16c174897506b2 0x23ec435806300ce 0xafc49143e587f6 0x1cf405e82ef090a)) (q (w 0xe1c36382cf105e 0x1ab41f280d501ae 0xf9637083fb0daa 0xb3c1b383cf06fd) (w 0x1b841f284fc92eb 0xfdc21a843b0dd6 0x1b5428f86fb02ba 0x23c49043e58dea)))) (q (q (q (w 0x9ac02482890056 0x5b445b80d501ae 0x78415487f1054e 0xd0c1b187870bfa) (w 0x17321fbc0690d5a 0x117c43789878936 0x13d4154831d034e 0x262e45b84e50ea2)) (q (w 0xb4418842305dd 0x5a40b686bb053a 0x9ac33e82230212 0x27c4c5825704ce) (w 0x22dc06a80d7011e 0xffc33280690d5a 0x263e0ff88429317 0x64c20f898b0885))) (q (q (w 0x1bec33283f7096e 0x112c37a80510daa 0x11d445c498b8892 0x1f143db82a9008a) (w 0x35404786ad04ce 0xaa24ccc06901ae 0x161c23a826d1172 0xbcc02382bf1343)) (q (w 0x23c03486ad0f0e 0x26b626d86ea9347 0x26ce08681d902d9 0x26b43cb837d0d8d) (w 0x2ec4d049bd865e 0x1e5415f83870d8e 0x23c4cc89a3137a 0x1ab445b80d501ae))))) (q (q (q (q (w 0x10bc37089b309ca 0x1441fb84b70dd6 0x1a4224844b0dea 0x16a62d483589333) (w 0xf94332898b1331 0x210436a851f0df6 0x12cc36a43e58dea 0x4fc16b882c8967)) (q (w 0x7844bb82a69083 0xd8c1fb85fd0df6 0x144224844b0972 0xea419a85a087ef) (w 0x1b541fa83f30746 0x23c016853507ee 0xbcc06a80d7008e 0xd0c356878700d2))) (q (q (w 0x144224844b0972 0x138c27e86fa87ef 0x10d4375834306c6 0xfdc332843b0dc2) (w 0x112c02884b50972 0xd0c25986f50892 0x112422583e50972 0x1a8a1f2c6f500a2)) (q (w 0xb3c3eb82ef0742 0xa8c12d861887ef 0xc641fa44b38506 0x26c2271c34b05e6) (w 0x13f635688db1172 0x22e414382d30805 0xae415482a305de 0xe84280837504ae)))) (q (q (q (w 0xfdc25984fd07e2 0x27c28d86fb0892 0x138c06a80d7011e 0x149436a866500d2) (w 0xfde37a83e50df2 0x19f429a80450f89 0x22fc43982fb10f6 0x1ab41e383cd0796)) (q (w 0x100e370808f00d2 0x160446288b91175 0xfcc1a2879709d6 0x1b844d984030a96) (w 0x1ab41fb86eb085e 0x35c06a851b0df6 0x1b54332806909c6 0x1bd41f286f90a4a))) (q (q (w 0x11c01689aa87ef 0xd0c3c382f307e6 0x23c27183f7096e 0x1b5403480d501ae) (w 0x112c28d85250df6 0x1bd402886ad0892 0xfde33283e50df2 0xfdc1f281030df1)) (q (w 0xe844c644038892 0xd0c20186d507ea 0x112422583f70972 0xf9437c86f500a2) (w 0xafc015840c87ef 0x35c43b808f0a6a 0x100e1fd86ad01aa 0x12ce35686bf1375))))))) (q (q (q (q (q (q (w 0x12cc06880a10c31 0x100c031805b0a6a 0xf2c36386ad117e 0xaec2a783f48967) (w 0x137c36344fd8696 0xe4c39787090d26 0x3422a7c3f1072a 0xba444e853b0d7e)) (q (w 0x15b4201806300b6 0xfc42a785810b42 0x23cc27e84b307e6 0x26ea201c6ad07f6) (w 0xf2c15186c7050e 0xd0c33e83f3132e 0x1b8421d84b7033a 0x12ce02884490896))) (q (q (w 0x18c02d84990afd 0x68c178854f83ce 0xa8c42782c910b6 0xa1c3b5807f054e) (w 0x12dc349834306ca 0x100c375843509ba 0xc2c183844b0966 0x57402886ad0892)) (q (w 0x149436a851b0df6 0x26ba03fc6f50df2 0x17f403382f1059e 0x13ea185c34306c6) (w 0xc2c36a83f50742 0x12e421a83430dd6 0x1be41fb807f096a 0x112422586f507ca)))) (q (q (q (w 0xa0c456407f80a2 0xcbc447837e8617 0x11241df850086cb 0x78c36a82a904ae) (w 0x1be21f2c07f0cca 0x19940f183e50e9e 0x1ff437043e580fe 0xfde03f844f093e)) (q (w 0x100e06b806108e9 0xfc41d0852b1319 0xfac03f8505093a 0x26b2225c6f90326) (w 0xd4c03f84ab08f2 0x1fc22583cb0d8e 0x1fc33283e503c6 0x143c25083f68897))) (q (q (w 0x2502259c4e500fe 0x26ea1fbc07f07ee 0x12842aa88310516 0xf2c36383f703aa) (w 0x115425983c7079a 0x8cc03f86ad08ae 0x19941f2844b09ca 0x1bec22485f08467)) (q (w 0x1bac475897887cb 0x64c26c84d50d26 0xe4427943f78cca 0x2614370444b89ce) (w 0x136437583f7047e 0x127415484d504ae 0x64c33282330df6 0xe8c1a4423380fe))))) (q (q (q (q (w 0xa6a1fbc3f107e6 0x8ca259c0b70176 0x8ce03f866503c6 0x1fec25ac4dd0dd5) (w 0x12d225bc07f09d6 0x1fc255852b88f2 0x199613486188bfb 0xd94332834d0aa9)) (q (w 0x1ab425b82a90bfa 0x1a4c141828900fe 0x14744bb4365850e 0x1b541b286fb096f) (w 0x1454295869286cb 0x1bea295c07f0b46 0x11241b2852b0be2 0x118a1b2c6f90daa))) (q (q (w 0x12042ba4463862e 0x1b541b289ae8a57 0x2ec498842686cb 0x11e43fd809b097e) (w 0x1fc14184b5896a 0x17f6113823302ba 0x12dc37d82870d26 0x1fc2a584b4896f)) (q (w 0x8cc2d1869302ba 0x77c0eb84b707ca 0xd944d786f900fe 0x38c2fe43658daa) (w 0x234c27282890d26 0xf961b289b700fe 0xb5425384550aa9 0x264c07186eb0846)))) (q (q (q (w 0xe141c084c106ce 0x2f41408507050a 0x1fc35683e50d26 0x8c29a44b586ca) (w 0x3442ba804906d2 0x141c1c2838101aa 0xf9434980bd0502 0x1ab425a81df03ae)) (q (w 0x260c37d43e580fe 0xd941f2870d0b46 0x9ac0ef82a086cb 0x12d61c386d487cb) (w 0x1fc3ae83650d8e 0xc5418e84a486cb 0xa0c15481df1222 0x1fc356850d0512))) (q (q (w 0x1bec15184b786ca 0x1124280825709b2 0x168e36a86f9077e 0x1eb22fec2d10a69) (w 0x28c29a86658176 0x95c35689630152 0x1bd61df84490a02 0xefc1eb82c706e9)) (q (w 0x24c06e474f8132 0x1d3c04f80eb01a2 0x156c37a867d0c32 0xaa40ef85790aea) (w 0x1fc18382890506 0x136437d83cf0466 0x1124280825706ca 0xaec1764093877e)))))) (q (q (q (q (q (w 0x168c04982a281bb 0x11241df850104ae 0xa8a049c6d50df2 0x95c37d80eb850e) (w 0xefc4bf85010a3a 0x1be422480930d26 0x24e36a89af0daa 0x1efa183c3cb136d)) (q (w 0x156e05e80430082 0x1fc356889d0f01 0x8c1b283c50792 0xfd41d586188b47) (w 0x156c2d146d5869e 0x1a4c05e80d101aa 0x24c36a8365060e 0xe843c0430780fe))) (q (q (w 0x269415182570a02 0x137c349807f0892 0x24c37c83070d8e 0xc1e35688528127) (w 0x95c37081090ef5 0x8e414783d70442 0x112603f80930466 0x8042d1c5330acd)) (q (w 0x120402486d5828e 0x25b44188231045a 0x139414380e310a2 0x1fc049823302ba) (w 0x5443e382368deb 0x186418780b304da 0x26404f80ad01a2 0x24c11982390892)))) (q (q (q (w 0x10c442b86ea861f 0x112c22786e1033a 0x24c1b28233072e 0xcec3fb419d80fe) (w 0x264c18386eb066a 0x213c1368586860f 0x193424c44498546 0x1bac17a83d50b7e)) (q (w 0x6742248993060e 0x34406a80230ab6 0xc3c34980bd0dea 0x19f404983650d5a) (w 0xc54252419d8d8e 0x1d4217ac45509e6 0xa8c4db8093096e 0x67404986c704ce))) (q (q (w 0x99c0ac817a860f 0x35409a8055047a 0x1a4c0fd80bd045e 0x1b1c0ce8207060e) (w 0x64c049823300a2 0x56619888ec80a3 0x51a028c4b500a1 0x12c402841938b46)) (q (w 0x15e2028c07f0126 0x1c5203fc2890506 0x1c52049c1351052 0x4d4118419d89da) (w 0xc1e25f84268467 0x12641318115041d 0x155208ac5670a66 0xea4470430f8746))))) (q (q (q (q (w 0x11260a1881086cb 0x12c60df81c7084d 0x12d602c80bb01a5 0x12de19d83310955) (w 0x12cc14d82d70705 0xbfc1e7854a8c33 0x1a4e1ca84ca8cfb 0x190a356c3371015)) (q (w 0x117427a464387c2 0x5b40dc81488d8f 0x1240b446e182d2 0x1bd627484f48dd7) (w 0x4860b4812102d5 0x1bca37cc4230461 0x1a1237dc4dd09b2 0x1dae337874f89b2))) (q (q (w 0x8523bdc2650429 0x1b1a3d6c263022e 0x57c3ff46c784d6 0x1efe12e86f482bf) (w 0x21c2343c6870ae9 0xac0b647c58046 0xcdc25247fd8046 0x98c10a4811865e)) (q (w 0x70c25448298216 0x1ba2254c1d502d6 0x15d2438c68f09b2 0x1a5243dc1db03aa) (w 0x22762f9888f89b2 0x5a2375c0430dd5 0x1bac1c18045007e 0xb4402e82ee8dd7)))) (q (q (q (w 0x1be03780e891c3 0x2132074c42f0829 0x11c409840bf817e 0x67e028819e8263) (w 0x4a238c0510ee1 0x14400c401380a2 0x76028801c8033 0x18ba3b8c05111b1)) (q (w 0x1444ad462f80a2 0x146028879c909b 0x1e7632984d50c81 0x15e246cc0c9046d) (w 0x742e348eb850a 0x24a434a48ed8026 0xfc178495b8bde 0x4c00e85ae92c7))) (q (q (w 0x25e614c849492ef 0x155c29d497f88e2 0x261613384f89307 0xbfa4c5c4c3041d) (w 0x10c420c498d8626 0x96413185789327 0x26661368606932f 0xe0a4d0c0c50b61)) (q (w 0x11dc28b49a385a2 0x30606089a2934b 0x123e28d897f091d 0x103a4bfc25d0545) (w 0x4a44c9440f889e 0x15e02b80d49327 0x268e0f581ef033d 0x25924d5c4d90cad)))))))) (q (q (q (q (q (q (q (w 0xa440cf49ad8252 0xfec29d4291852a 0x11c427f49af8ace 0x26de26c862c9363) (w 0x23b24bbc01912ed 0x75c15348ed8032 0x51a4dec2851377 0x221405f89bf837e)) (q (w 0x27060a888d8910b 0xa6a4e1c05502f5 0x3242e740218042 0x120428849c5818a) (w 0xe0c01f82ee938f 0x48c14849c985a2 0x11c24e5c47112ca 0x6ac10749cd8e76))) (q (q (w 0x144425082a0939f 0x99c27a87ed00fe 0x25a415049d189ca 0xd6c1fc49d38a22) (w 0x21bc15049d58a4a 0x276624084a693af 0x16824edc4dd0c81 0xc5417649dd8ad2)) (q (w 0x32406286b693bf 0x1ea609287a893c3 0x17a24f1c0bd01a1 0xf7c4ea49e587be) (w 0x13ec19183f893cf 0xc8e28e83e10c62 0x105a4f4c5250be5 0x27624f5c4650876)))) (q (q (q (w 0x50421349ed90de 0x11544bd49ef88fa 0xf641ee85e892f7 0x27ce03382f093e3) (w 0x27624ebc28913ad 0x16c06949d983ae 0x11dc21649f58176 0x242e15c890a93ef)) (q (w 0x17024fcc2d112a9 0x1eca2e0c3d50a6a 0x261c22f47b38502 0x27ee26a869a930f) (w 0x24824fec56912cd 0xb244fb41438286 0x36c2ac855c8593 0x84c131811e81b7))) (q (q (w 0x16b408f45598422 0x27de23a807e8b5b 0x852475c28111d5 0x136438249ff804a) (w 0x209a501c3cb1403 0xb5c3fb4a0583ca 0x77c4984a078176 0x1da504c2830512)) (q (w 0x106203bc2150b3a 0x27aa098c4150262 0x12fc3fd459d8252 0xa4e149819e9417) (w 0xb223fcc1ed0ff1 0xa0c40042c9826a 0x105a506c5130a1e 0x11d44cb4a0f885e))))) (q (q (q (q (w 0x284e18b88469423 0x9ea50ac05901a9 0x14342554a17849e 0x286e0eb89969433) (w 0xc9a02ec05d02d5 0x14943014037806e 0x180e07b8642864f 0x1942321c1a7113d)) (q (w 0x1c44246518282 0x221626c8700800f 0x47244fca130955 0x19c06b4925924a) (w 0x27961ed89e49427 0x122a50ec3e1091d 0x43c109448b8266 0xd761ae83f8943f))) (q (q (w 0x288631781cb0975 0xcf2511c55b01a9 0x87a512c1df03ae 0x3242da4a2788e2) (w 0x28ae26a86529453 0x1244065804f1099 0x96449340cb832e 0x1f7433641898312)) (q (w 0x1de0888076909b 0x84a516c2650c41 0x1fc1534a2f83fe 0x28c612c82631172) (w 0xbf41f882650769 0x1842d2847505ee 0x1d1406b8a3100b2 0xf2c2778111145e)))) (q (q (q (w 0xbde05b80d080b3 0x1eb410a811b0065 0x28be05d83808e8b 0x19da518c07f0545) (w 0x124425d4a338716 0xaa40b28214946b 0x594132860a82cb 0x183e30784fa82cb)) (q (w 0xd1417487e51225 0x4041f947e580c6 0x19bc0b286568203 0xa8c50d82a682cb) (w 0x13740b24a1b80fe 0x1364310416581ae 0x28e608786e0946f 0x67a03dc07b01e9))) (q (q (w 0x75c3a241cb8396 0x28f61c586969477 0xaa406b81d111e9 0x28fe0ef807e91eb) (w 0x1384520c3770719 0x291609582c49487 0x1034204831b1221 0x131c10487ab138e)) (q (w 0x23443fa42098986 0x15d424089d91276 0x82431f84b30a6a 0x2ec05b87ad04b2) (w 0x82451d82a08413 0x232c17642098176 0xdf41c883c90966 0x96c13485788feb)))))) (q (q (q (q (q (w 0xa8c51f82a89197 0xaec1a6831e9477 0xafc2bd431f88a2 0x1682228c11b0c7e) (w 0xe04339836710fe 0x2ec4fb82088af7 0xc8c34d80d1016e 0x1a5400283bf01ee)) (q (w 0x1a3c3d68451086a 0x18fe50985ef0862 0xd4c06887f50eb9 0x1431f868d0f02) (w 0x1a3c22884350d2a 0xc9c476463f8862 0x256c4f381f307b6 0x3dc03f82090d2a))) (q (q (w 0x284c22885ef08ea 0x2ec05b83bf000a 0x9c20642098f5a 0x826104868e8feb) (w 0x286c51d8187132d 0x35c031847510ff 0x1a6c05d80b7000a 0x27a434a80d109aa)) (q (w 0x34426a869b0412 0x826337863f077e 0xf2c1f9891b0fc9 0x1a344fd80d7000a) (w 0x5960b284dd0412 0xf3c2c0834d01b9 0x7f4108420986fa 0x11dc4c488508c7f)))) (q (q (q (w 0x2f411980bd11ba 0x5923f2c4350467 0x90c0c9416593c6 0x1d240df855b0352) (w 0x7144a6822f0ede 0x26a476c0bd03f6 0xb263c485070592 0x98c10a81a10551)) (q (w 0xf2c05e82c88a0f 0xefc45284fe8593 0x262626e860a92b7 0x18524f3c165014e) (w 0x3dc4944a1b814e 0x5be0b7816c9253 0xdd251fc1e300d2 0xaec4fc47718ee2))) (q (q (w 0x24ca4fcc2f305e2 0x224a49cc939019e 0xe1404d8673066e 0x224e08886e0866f) (w 0x19ba523c58f0581 0xbba4f3c9e709ba 0x2ec50a4a498626 0xe040e3870e942b)) (q (w 0x102a19bc3370136 0x19e421b802d0056 0x10c42638201123e 0x8c405f89c7079e) (w 0x8cc19f82d1045a 0x1420f88510ed2 0x2f41438717044e 0x1d2c32a402b82ba))))) (q (q (q (q (w 0xae143867f0056 0x14ca205c2870fc9 0x121c03485d71366 0x10bc10081370cf2) (w 0x8b411888dd07a2 0x102c32a87690466 0x694143802b093a 0x279c05e8165083e)) (q (w 0x102e14188b88057 0x194a387c2a90546 0x28dc30547e589b2 0x292e26a862093cf) (w 0x292a351c6a305dd 0x5960b280a70056 0xac526c4d50d09 0x94413d402b82ca))) (q (q (w 0x211e0d5884684f7 0xf3c527c3670701 0x12ac22c852a94a3 0x168443d834d095a) (w 0xfcc42588988a57 0x229c2f048999236 0xcf4454407780ee 0x22a62328a0e914f)) (q (w 0x278a529c2650ead 0x13141bf4a55814e 0x3761a580dc94af 0x17fa52cc4c50071) (w 0x29543034a5b80ce 0x2976058837494ab 0x185a14cc2990c5d 0x2472317c6df14a6)))) (q (q (q (w 0xdbc20a491d89a6 0x1072529c4650c46 0x13543484a5f86de 0x2c600e80b094c3) (w 0x1da4fac9f50065 0x95c27f4077877e 0x35a03bc3bf00ee 0x4c0584a1b9436)) (q (w 0x14dc3c340b18ee2 0x110c33d865b0e7a 0x18f229bc6790caa 0x9ec040477180ee) (w 0x1b7a531c3bf0cda 0x13544bec68f12fa 0x298c03b86e909b2 0x1dc4bb4a6388da))) (q (q (w 0x110c510477f8efe 0xf7424984d50a2e 0x19b2510c35b077e 0x1dfc51086e900ee) (w 0x18923bfc46b14c6 0x40e081877f0ee2 0x19b23b8c3e912f1 0x1dfe1df8625143a)) (q (w 0x1dfa510c3bf1439 0x28723bfc0bd0f86 0x1dfc1df84d90c5a 0x299626e86f294c7) (w 0xdd415c8795059e 0x27c3ee4a67877e 0x19b434d8a6714d3 0x8da531c77f14c6))))))) (q (q (q (q (q (q (w 0x2f43e142198432 0xa444f0821894cf 0x11444fa42198c96 0x67a4fac215022e) (w 0xf64040825112f2 0x2a42ad847484a3 0x94439843d98146 0x23bc05883bf0c1e)) (q (w 0x9ec1cf40b1877e 0x241c27f846d07b6 0x1cf43794251877e 0xc9c25c843508ee) (w 0x2174235890684f7 0x2c61df80b104a2 0x131c1fd891f045d 0x156c1ba82b9080e))) (q (q (w 0x35404f80a50142 0x35a128c0bd01a2 0xdd404f821b1386 0x26411c814b058e) (w 0x13fc22682510d36 0xefc0ae8305120e 0x188435e81eb036e 0xd8413d421b8dd2)) (q (w 0x1ba410d885d08d6 0xefc4d881eb1442 0x9ee2b485d88437 0x145a14cc2990a2d) (w 0x124c30783dd142e 0x15e2182c3bf0e62 0x354142828107b2 0x2f44a6858b01a2)))) (q (q (q (w 0x29c509436183f6 0x3dc310860107b3 0xc1434283df13aa 0xe5c3394305877e) (w 0x17642b984b30c32 0xaec24485d70bbe 0x101c3268723057e 0x1af437983fb059e)) (q (w 0x113421a8a1d0dd2 0x7ac24b84b90976 0xcb424e89b1036e 0xadc1a0446d86b6) (w 0x145c26a89d501e2 0x5c329849307ba 0xefc1bb830508da 0x29c30340f186b6))) (q (q (w 0xc1609e87c0856f 0xd0609e82cf0f81 0x24341eec36712a9 0xdd2236c8570c9a) (w 0x186a249c749013e 0x11341df86e304a2 0x6dc11380050be2 0x9fc4d2449788e2)) (q (w 0x2f4339c8510fee 0x285c0d9851692ab 0x2a4228496192c2 0x26961e1838488a3) (w 0x25520c1c1f30305 0xa4a4aac0bd134a 0x11d2149c93f0ee2 0x7fc01688b90dd6))))) (q (q (q (q (w 0x178410a84c903fa 0x1cf2088c1110eae 0x28b43ab45e188ee 0x266a3abc1fb0cda) (w 0xc249fc8770992 0x255a018c18d03da 0xeac1fa49a59196 0xa9a4eac34b1387)) (q (w 0x22544d24a1783a6 0x269614188c2912b 0x21d2510c8cb0551 0xaa43a286430416) (w 0x28b603089b28c87 0x100e31a82f70805 0x100a510c8b91441 0x100e2a58a21142a))) (q (q (w 0xa0c286815f0c89 0x57e1fd82a90546 0x21d41be81611059 0x18d422680d101ae) (w 0x57c12b88cb0a06 0x100c1e783d11082 0x5861448a1682bf 0x67a281c2cf0f29)) (q (w 0x13043844a1783da 0x238c3144a218ff6 0x20ac23184aa91c7 0x77c475446388f2) (w 0x270a535c2a90546 0xfac521434f869e 0xed62dd83b49387 0x1eda41cc0611071)))) (q (q (q (w 0xb543914a6d80c2 0x1e40184a6f88f6 0x1f6c12b87328063 0xf2c080473383c6) (w 0x9a40ec82a88203 0x29ce18e83f494e3 0x29d628781c7090d 0xe122c7c52f0b1d)) (q (w 0x1c2416784c51306 0x29e61d283f094ef 0xfcc1f883a50691 0x29ee23c88d0874b) (w 0xd9c2b489030b41 0x29f63848a770982 0x160453589bd1195 0x15cc0e188fe94ff))) (q (q (w 0x29aa47fc73d105e 0x9c1604a819196 0x201a541c2f105da 0x11f417884fd13fa) (w 0xb3c39e882f07f6 0x16444b349fd86a6 0xfd417683191506 0x2a1e1a78a7e950b)) (q (w 0xed2544c2cf12a9 0xa6a545c4a5063a 0xfd2546c0a90146 0x27f45424a8b9516) (w 0x10924fec353059e 0xa9a542c4c506f2 0x2a3e0a281d7037e 0x46e3db811b0fe9)))))) (q (q (q (q (q (w 0x21d23fac91b14f9 0x1536280844d0a9a 0x2702514c0c51451 0x7ac51a4a7d8522) (w 0x27044d04a359362 0x26c4148873b1343 0x289a548c2390f42 0x8e40a581510b2e)) (q (w 0x29c3bd45978132 0x7f42d64a938d0a 0x84428382150376 0x99405382a90546) (w 0x27fe4ff80d68b5b 0x16b613280a70b5a 0x1a34368863b0ced 0x1ba231dc6d30cbe))) (q (q (w 0x191c33c47578eae 0x2a5632a866f0cf6 0x2f44aa81910ead 0x6463318657059e) (w 0x2a540c8807712f9 0x6464e1863b0a4a 0x195c31dc2cf1329 0x57c34747578cc6)) (q (w 0x1d5c07586910c16 0x1427f825714c6 0x6445218525077e 0xefc29289b1036e) (w 0x19020afc1911486 0x189431e862d0c8e 0x95c075415f82be 0x290c1df89068323)))) (q (q (q (w 0x26d20afc15f08ca 0x16441ac82c103c2 0xc4c2b985a10b56 0xf3c1acc2ef05e2) (w 0x18d4205459187a2 0x102e06b82a30552 0x22e431a82f708e9 0x16ae15182a90506)) (q (w 0x196412b82b713e9 0x1cf441781c30caa 0xefc33184ff0cc2 0xd6215bca430a4a) (w 0x1c24262836711f6 0x1a43c383598b22 0x1dc08186a5059e 0x149424e89c309c2))) (q (q (w 0x1dac14186ba8207 0x1e540e882bf0542 0x1a4326882d1366 0x19c432d86790a6e) (w 0x149411384e10206 0x95c521815f056e 0x19ec03b86de8207 0x40c27f45378a4a)) (q (w 0x14941df82b70a6e 0x290c1df89e91486 0xd0c4f985ea8207 0x153215bc4bb101e) (w 0x17ac12b8a13013e 0xadc0e881ed0552 0x1cf44178477026a 0x198c33089b1059e))))) (q (q (q (q (w 0x40c29283bf0c4a 0x13842218a4302be 0x1aec14d867c82bf 0x20bc4d982bf11f6) (w 0xade18983fb1082 0x35416080bb0b1d 0xc4c15b86151072 0x1a432685030f0e)) (q (w 0x1e5215bc887059e 0xdf425989f9131a 0x35404783d1079e 0x20e40db87dd0806) (w 0x1b7c30b89b100d2 0x298c15b86a90c82 0x40c29283bf02be 0x290c1df89e91486))) (q (q (w 0x57e4aa89aa8207 0x4c2221c0a70c2d 0x10ac09f82ff0042 0x1e1c15c8313067e) (w 0x221c16785030c9a 0x19b2010c47911a2 0x198416781e902be 0x78c24441318cce)) (q (w 0x11d412d85dd0552 0xafc47d81390d76 0x210439e882f1366 0x1e1c4f3887107f6) (w 0xd04034864d0a06 0xade44382cf056e 0x24a098c1030262 0x1fdc21584bf0166)))) (q (q (q (w 0x19b43ab84790e52 0x24e167866702be 0x1a5426c83590e01 0x26021acc2cf0cfe) (w 0x5b43b5813f021e 0xd640f180210fe2 0x1a428187870626 0x193404988870682)) (q (w 0xffc22289c3059e 0x40c09884e10482 0x9fc41189b08043 0x12fc05980f70e2a) (w 0x1ca43fb83c30bd6 0x19b423c8a2105ba 0xefc312866702be 0x12cc2ca4093859e))) (q (q (w 0x43e41c80d50582 0x20ac0b688d1108d 0x279c0f1834708f2 0x1e1c189810f0c36) (w 0x221c1a080690a06 0xffc27782cf0126 0x290c08181310042 0x198442c866c8043)) (q (w 0x147416782b70cce 0x24e52181030042 0x20ac25583170ae5 0x24c40a281df0ace) (w 0x1c541418289050e 0x10ac46884bf008a 0xcfc23c87290fee 0xb3c32c86670cda)))))))))) (q (q (w 0x4fc01789808263 0x1e1c3f8816d069a 0xb3c32680690a06 0x43c30d415f83c6) (w 0x1a428187870626 0x4c444382cf07fe 0x4c4443815f0a3a 0x8404983ff0a3a)) (w 0x10ca430206 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,10847144930335655264275),(6,1805979735667294212),(7,1117020816129425449),(9,119860593524869),(10,77380661380308926557970608),(12,119860593524871),(14,119860593524883),(15,80273342496796),(16,9335088421578426081367),(21,139103724535895),(24,8892267504412428337297),(25,163426221028526477310974541828),(26,125355601207437),(27,13221855373),(28,990873288660762660),(29,108312969494662),(39,117661570228361),(40,1040433780048076967),(41,1040449722765156487),(43,1476534279),(44,626436046999854383460751056916),(46,26391030841351),(50,2751627281),(55,5435873958800129789736256259883012),(59,9445872500146851717161),(61,8191286718314249896081),(62,69823015346224),(63,222109872152620),(64,1148541614803345562),(67,180241),(68,828762947890700311),(69,4686036006804967432240),(76,100617462030469),(77,572017632124526614),(78,99516138307731),(85,5639193238710747512046143391571986),(88,5192923329040899391451792554606718),(95,47832917008403),(96,47834259185671),(97,5369266217),(99,9445746397716004733009),(101,4888635188481643205669913334481065),(108,69827377520690),(109,1319604172735348763),(110,55531847393350),(113,68727664943149),(116,1085497268072390852),(117,8523317303),(118,9335137994716412084412),(120,5192923329040899391452341571928151),(121,14429438019),(124,69822679760918),(125,1139538264442970285),(126,7674633757517434462344),(127,59928753053766),(128,69825498636367),(129,9335137995262341881943),(135,247614304797868557029150531592),(136,30528586976008776435769385),(137,2048766033420227623067066044661766),(138,730404572594459034393302417414),(141,55531914305541),(142,10773132750418941878276),(143,10773348923201055662084),(144,88255274414892394825711620),(150,27204004155151489599815698),(151,1031425481885515909),(153,201764276387884),(161,2089251614792761457312859383021572),(162,10846928735012546469894),(163,10847144907794660253702),(164,10847144912193109417990),(167,68726255132717),(171,1144045712428351662),(172,6375989316),(173,1035927981531652230),(176,8523210793),(178,1139537711398051893),(183,238717171281338376),(184,7583637540),(185,69827377856572),(186,572019281995948087),(187,1049442079418425492),(188,56630687809591),(193,72846340749786860317974664),(196,247607957310054215329660420102),(197,4648863265240792809516),(200,12684615735),(201,30829748429675369062522886),(204,90713736257556),(206,572019281995743291),(207,102266259734690),(210,69824827285557),(216,101167217877140),(217,1080995317645164718),(224,30239925592079),(226,30240126828564),(229,860289795288826018),(230,8191183131675536392342),(238,4026900497),(244,572019281996062807),(250,279801652587471656641779605550),(251,1328598175166021636),(252,2089330846582459044890558647549956),(258,67),(260,8214690360404786082594423254302743),(268,348491185592990015188910756802658921644152),(269,348491185451032967698621113610765146767447),(277,33539064520742),(281,8560329651539981877303),(282,828762948495523990),(296,4462397538380440111413800680620061),(297,12281757763),(298,572025879535558743),(314,37478951172067865758367772),(317,3006759),(327,846777347407683732),(328,105015642783906),(329,9445881516149313994914),(332,77380661434355421560930466),(333,1842008532686258180),(338,860257356205662311),(341,80273342496835),(346,887298196832829572),(352,1459221259950268420),(354,127558718095493),(355,125358017388676),(356,8560329651540653170743),(364,12027736550504854511622),(365,1085494518219399313),(367,15053034108739421585474),(368,47832447131668),(369,1080994217999302828),(378,563017031214809165),(379,5838635027),(381,1026920227353051177),(383,1837518131225526338),(385,923326993851793540),(386,463918595073040425),(387,67627347927078),(388,932334193106534532),(389,8523726907),(390,986377388634980484),(391,2535541388934483507192223299387436),(399,508962289404715020),(401,77078356133923176916418720),(403,9335137996365679403184),(411,314470623664994976676175855620),(412,38387453479846891496267846),(414,224854020571180),(415,69826572378191),(416,56630687752233),(420,15053052124237241393218),(423,62128917159965),(427,1135039063399170237),(430,77379554490089513927573649),(431,69826572509251),(432,454911395549863989),(434,68725986926609),(438,1751949738842415122),(441,127558718095509),(461,62129789599785),(462,12281626691),(466,15053052124237509705757),(474,37480131907818066910134300),(491,1031424932129874068),(492,3557007377),(494,215426654924447556743284703236),(498,68727060545581),(499,1148557009375502556),(507,15053106176229332729922),(510,224307217989731),(512,6510116881),(513,38386863152499788244918301),(517,38385830013220725534556166),(519,563012082606833700),(537,4685981960860659916841),(539,279807395833728110513388732462),(544,828762948495548566),(545,126450682732565),(548,56630687752199),(549,68726725271643),(552,6778429445),(561,901258736569831098272281133100),(566,2292167330482624202579765897510916),(568,1139514621721690274),(569,13503584177088541343783),(570,1823994134176776196),(581,38085258954455229361668140),(583,77078356138423477673042082),(585,990899674188013621),(586,9445881516150320775343),(587,2843689418449443260338083884685173157238595624),(588,1769950938648330244),(589,213858904293420),(596,4169450593401734242312),(599,563005483322351657),(600,56631426015279),(601,1842020080779714564),(602,47831507435527),(603,62128782958640),(625,6510190600),(638,55531914666061),(641,56630687858729),(643,3557138452),(652,1787965339640979465),(660,17115149228382302116588386545446330372),(661,980486898678163469706608459817),(663,1751936540138848260),(664,47834259308599),(665,216057927548972),(666,1787965337157812228),(668,14646976032994075500562),(669,88859848212345678522023942),(670,8389533741),(671,69822679785510),(672,8855464076159572877366),(673,4161183773),(675,3350799),(676,3252501),(677,8523595835),(679,2271793298505211346592742542278665),(680,3252503),(681,30239858483222),(682,27203708975714514577506348),(683,56631425687559),(684,88255274419400942389723140),(685,47832446869511),(687,3252517),(689,1148557009039925468),(690,69827176439887),(692,3252519),(693,3285287),(695,3350823),(696,1751949738305486914),(697,1769964136814968898),(698,217707194990636),(699,1805992933833932866),(700,222105241501740),(701,279804977723820953424223191044),(704,1824007332343414850),(705,1801492083522560018),(706,1837518131762454546),(707,19949194611137382822494212),(708,563017031214538822),(709,55528894382125),(710,51682885427238),(713,3318085),(715,626466575402444028392106115172),(716,8412548563055132721192),(717,3318087),(718,1139543212245295273),(719,3219821),(720,1783474935697080386),(721,162181857787948),(722,3318109),(723,3318111),(724,277327586340374700401187373072),(725,314463066550303664258165030916),(726,54979138486301),(727,756685010740740136),(728,1026900988382969956),(729,1134987379439861884),(730,1143994578694602878),(733,1571805753210667074),(734,1080944183911415920),(736,2555821323262962247527900939075588),(738,963850593599782998),(739,819735405523927094),(741,1035908187637710950),(743,1008886589873487968),(746,810728206269186100),(749,657604719426961424),(752,131398552559703),(753,240187571441019952287264915500),(754,163426221028526477312383942662),(756,1117012568181407864),(760,140204713017569),(761,1153060609002873052),(766,14647106646730057334788),(769,1148550411231920273),(775,140754468700333),(780,123616465476733269268643844),(785,1139547611097506012),(787,68726255394893),(789,463926291520200745),(791,8486529150700084412457),(792,9445872508401713119436),(794,1823994134915096582),(797,69825901289527),(799,32989308690452),(801,1382798665925138372494442268349632349083123718),(802,2048766033420227578026672261546020),(806,6912925715),(808,56628540219439),(813,1035926876180766772),(818,712711),(825,633902377325933420680353079318),(835,30829748465705265861550086),(836,101167217844357),(841,441403896880578610),(847,12080619581),(849,120956211740680),(851,1548336),(853,103366442524805),(854,572025878461669447),(855,563009333827960868),(857,62128917086216),(859,1116972980930379896),(861,255035597508832471487120293892),(863,1787965339640979460),(867,68727664844845),(874,252556392626012362523747344390),(880,88859811120683203371794438),(885,391858250309730311),(890,68726724984891),(891,3691151379),(892,4095641094161963606038),(893,12281954406),(900,56631157776466),(901,136347495407669),(902,69827377741886),(903,222109872128041),(904,56630687858696),(905,56631157776406),(906,572024230469492798),(907,67624126308374),(908,51682885394454),(909,34088551882774),(910,32988906012701),(911,3691421725),(912,5570469917),(913,60480052568134),(914,38084668604606074516504642),(915,563017029805056045),(916,60480052543575),(917,69825498636368),(918,391851654649405462),(919,69827176415287),(920,1148557008301686972),(921,139095805009961),(922,16711139414),(923,9445872508951536042172),(924,103366442524819),(925,7010591510958125162646),(926,60480052568151),(927,69825498669118),(928,140204712927420),(929,572019281996005438),(930,30527812185732234109681670),(931,563012082607030332),(932,32989040254996),(933,7583809577),(934,69826572116009),(935,100617394569268),(936,69827377725500),(937,8523276336),(938,69822679760934),(940,563000534983155741),(941,572010484829143110),(942,7584096350),(943,69826572460119),(944,1652870546503336002),(945,277332120254960645426268094510),(946,13221101638),(947,8389001245),(948,69825297047574),(949,98964502659124),(950,34088551882790),(951,47832446959624),(952,1153061708514320559),(953,8523317307),(954,68725986951197),(955,68727664902197),(956,32989040255012),(957,29139474292756),(958,62129655382057),(959,626470505960884277576018354231),(960,7584096348),(961,8389042224),(962,62128917102633),(963,5369282601),(964,572010484829044791),(965,30240126844950),(966,72542264363739312596639814),(967,563000534513369133),(968,3557007368),(969,38388007008284184792236081),(970,4698177577),(971,38387896282777701094899756),(972,563017029805252677),(973,88255311515560969450618884),(974,10939777126),(975,7584096323),(976,9445872508950931742893),(977,563009333827764284),(978,1143993478645817425),(979,1122324),(980,1139538264442904745),(981,69825297104947),(982,55528894341140),(983,3691053063),(984,1220630),(985,27203708975714514913124396),(986,130304812941467),(987,3556835333),(988,163845),(989,131948911960085),(990,14831853662),(991,8389492795),(992,47833453879334),(993,335894),(994,22542538678277),(995,1564732),(996,7583793169),(997,563000534983155732),(998,819723859242262582),(999,68723168157725),(1000,68725986730013),(1001,819723858168168501),(1002,3557007382),(1003,69825498677335),(1004,6510329873),(1005,7583793193),(1006,335892),(1007,139646432878633),(1008,55528894308390),(1009,9371909852130196578344),(1010,12282257534),(1011,68726725247005),(1012,76473745654672370307825840),(1013,563017031214735452),(1014,563017031214342189),(1015,819734304602374193),(1016,3221561382),(1017,139646432878613),(1018,314467903397433403023437512744),(1019,495452589698629654),(1020,8892267488468502978696),(1021,572024230469492830),(1022,26391030702085),(1023,60480052568102),(1024,314470321470415540720478142508),(1025,55617339674526364237086783),(1026,572019281996062758),(1027,10846928735012546469897),(1028,131398552305702),(1029,69827377872990),(1030,563017031214735420),(1032,62129655373895),(1033,140754468741308),(1034,1153060608667295932),(1035,51682885648403),(1036,1153060609002873020),(1037,572025879736934494),(1038,120956211822600),(1039,69827377856604),(1040,60480052453414),(1042,138551150108844),(1043,572019281995628561),(1044,29140078370836),(1045,572019282331623472),(1046,56631627399206),(1047,56631627538470),(1048,69827377872958),(1049,138550679412790),(1050,138553900974141),(1051,4685972948162437439538),(1052,2751700997),(1053,56631627227183),(1054,8389361709),(1055,572018182081609791),(1056,463926292795170823),(1057,25994340335139282386731012),(1058,56631627333679),(1060,136903559659574),(1061,69825498669085),(1062,139649252048916),(1063,4161200147),(1064,47833453936695),(1065,38084705520614419095715906),(1066,76771438557433324471173196),(1067,56630687973398),(1068,572019281996062790),(1069,69822679752751),(1070,1144034165945630846),(1071,9371972879435973804068),(1072,3691323399),(1073,508966137896763471),(1074,138553766846531),(1075,441397847553171511),(1076,68725651243067),(1077,68726255534157),(1078,963839046244343894),(1079,69827176046639),(1080,125352782102582),(1081,307042983687519092713074475052),(1082,59380540940324),(1083,56631627014151),(1084,62129185767501),(1085,1783487578738401321),(1086,20856405592772658254225414),(1087,222109872562229),(1088,13429788193594314162225),(1089,901258132033129809413424119852),(1090,131953677287536),(1091,548905),(1092,19042574141505591390339090),(1093,8389361723),(1094,12913288357382778961998),(1095,140203839586358),(1096,56631426277455),(1097,727939574434689301093657149446),(1098,222105040134173),(1099,59380540940356),(1100,14610393316863263653917),(1101,55531578957860),(1102,77380661434350473623502902),(1103,20605326119331164229889256190315462700),(1104,9297974246605583335548),(1105,6936791004614427484168),(1106,1548350),(1107,33854018585804027250196524),(1108,1139543212379906212),(1109,572024229395554366),(1110,69826370846779),(1111,2515298598550835422096582739853378),(1112,1148557009375109293),(1113,16644751457),(1114,117656133484592),(1115,8523849787),(1117,8523218991),(1118,981902380337037398),(1119,14610393316863330844738),(1120,8389091383),(1121,4161232925),(1122,314465183056012789434508754988),(1123,55530034888709),(1124,56631627382820),(1125,222105442828317),(1126,463901000940683272),(1127,563017029805285453),(1128,69826371084375),(1129,69827377741879),(1130,68725987065885),(1131,819723858168496182),(1132,855785096552431751),(1133,14942434710190102773826),(1134,572017629976780822),(1135,6510329935),(1136,47833319546887),(1137,103366442377268),(1138,99515802632220),(1139,8389115933),(1140,8389001261),(1141,222105577119788),(1142,3763527634444456624148),(1143,140754468872397),(1144,56630218186820),(1145,56631426293839),(1146,8560050449808729014292),(1147,56628540227631),(1148,2089251614792761475328357739675652),(1149,56631426162767),(1150,7248584771),(1151,2555860939762476901350322098241602),(1152,77077913394052657503928489),(1153,572024229798355023),(1154,68725651431484),(1156,563012082606833717),(1157,1044961018638082117),(1158,62129319985231),(1159,572025879736918108),(1160,314465485176778215952195371052),(1161,28413077566733106960416772),(1162,68725987041367),(1163,68727060832333),(1164,5839020087),(1165,6510329933),(1166,16710942774),(1167,252559716987521837668862312452),(1168,19949416053143705013501956),(1169,17115798285296357108853676720672382980),(1170,163423802844818829279664062468),(1171,2028404386586195586886435954900998),(1172,9335137992517187502225),(1173,136901412503606),(1174,16711139382),(1175,123153825849411),(1176,17531416839961858464342022),(1177,5839020054),(1178,9445881516150522241214),(1179,69827377725469),(1180,5839020053),(1181,572017631654699070),(1182,1153061708313141311),(1183,17115859174616338620593948362111508503),(1184,62129789739056),(1185,68723033915428),(1186,4161085457),(1187,16711139430),(1188,572025879736934455),(1189,1139543212447015076),(1190,47832917008437),(1191,5838921736),(1192,572025878663061559),(1193,1008926177124515936),(1194,9445881440274957778999),(1195,222105375793193),(1196,495452587550883862),(1197,140754468741182),(1198,29017651170515662687191068),(1199,572024230469533775),(1200,5192928280498898851534731417649324),(1201,43985162919943),(1202,846777347407683748),(1203,14610258207774461231170),(1204,13503521126143398363185),(1205,120959433875589),(1206,572025879736934462),(1207,454892702644117512),(1208,572025878663061566),(1209,17114792160),(1210,69825901322327),(1211,981897982156013608),(1212,1153061708514443439),(1213,309519165997544756919495245870),(1215,8389115963),(1217,88859848212345678522023959),(1218,68726725247029),(1219,33853944789819433645621292),(1220,15502589980),(1221,67623992074276),(1223,212945636025596127444004290564),(1224,69825498636343),(1225,1040457421158785193),(1227,222105442885678),(1228,92367365840936),(1229,2048666987335829961805140569939974),(1230,10773132750418941878293),(1231,572019281995948094),(1232,564558088679791171015590051940),(1233,1085469776657326242),(1234,8523309085),(1235,68723637919792),(1236,572013783833829438),(1237,140199007273000),(1238,1031427681043259561),(1239,118478530806414892184436742),(1240,9445872497403442348194),(1241,55528357437448),(1243,17114095670),(1244,3221561380),(1245,7583809583),(1246,7583752239),(1247,10847144917140509089798),(1248,855785096552456327),(1249,8120967255),(1250,1008906931979452512),(1251,572024230469156911),(1252,47834259292167),(1253,76471605571119701638324386),(1254,5131920104067335264631718816268438),(1255,490925348289396781),(1256,1819524076835577909),(1257,906210496653181138926179958844),(1258,6510190621),(1259,69827176136751),(1260,69826572550191),(1261,12282257510),(1262,1328611373332660290),(1263,51132458647620),(1264,1116993323036344440),(1265,5838921748),(1266,1117016417612955768),(1267,8456159260),(1268,1139543212245655772),(1269,1139543212245196964),(1270,572024230469533743),(1271,508963389318815791),(1272,9408956494009484279928),(1274,30528586976008776435744788),(1275,38385830026733172945895428),(1277,127005807853622),(1278,279805582297447258925889404968),(1279,32988905766917),(1280,136351723798648),(1281,9150409285268954406999),(1282,69826572509201),(1283,60480052453383),(1284,314470924457423677706564067334),(1285,572019281996046430),(1286,314473646016437503046470615084),(1287,1085497268072390820),(1288,19949526765134444174032900),(1289,163857),(1290,5838807047),(1291,8892168410377017901201),(1292,4685981953712290521136),(1293,125351036887048),(1294,77078356138425126940483746),(1295,238718270792957957),(1296,572019281996005463),(1297,47832446976007),(1298,224857711657009),(1299,9334881263145949872276),(1300,1144014920800567422),(1301,15503483006),(1302,55528357437445),(1303,51682885648391),(1304,222109872128044),(1305,136901278040116),(1306,42540427911504256962016693910248956066),(1307,12281954332),(1308,727939572700690847966047551493),(1309,222109872562236),(1310,123707272921142),(1311,62125964075029),(1312,16644833367),(1313,15033376855),(1314,127558718136453),(1315,1747451636101980164),(1316,44535388880904),(1317,15503179804),(1318,127005673635892),(1319,51683154124822),(1320,69825095983126),(1321,1139547611097530597),(1322,756652569845473320),(1323,54432134520902),(1324,990873288660639780),(1325,136349106503689),(1326,990899682241822852),(1327,1062977070777999524),(1328,140199947190326),(1329,76473450434678256540041303),(1330,139650258681958),(1331,5838921769),(1332,1220649),(1333,222108932603959),(1334,3557105669),(1335,508963389520404559),(1336,3020234781),(1337,59929893929037),(1338,906210496653181138927253831743),(1339,10847149437785720930344),(1340,53332622925853),(1341,572019281995980887),(1342,6789226072426266509447),(1343,34155475169369098711130141),(1344,1819516375556014109),(1345,1459221260218761286),(1346,495452590235639891),(1347,34155733477830425684926493),(1348,1153061699252314167),(1349,2515298598550724741632140482461724),(1350,1842008535035191302),(1351,10847194451788607840262),(1352,348491185451032966186615288865088039059556),(1353,1144013269854617629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739390,get4 s2739390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bcc049c6a70e61 0x232a098c1e3077e 0x58406a84030412 0x1a40f1833f0552) (w 0x1aa436f81310c2e 0x290c01086630dda 0xefc04941318206 0x242c061409383c6)) (q (w 0x18d4465415f8efa 0xaa40b088e10413 0xd3430b810f0fba 0x1a40b6810902be) (w 0x4c41ff80930de6 0x198c35486ed03c6 0x13842228a430042 0x196c4aa40218206))) (q (q (w 0x1cf428687128207 0x159c0ff84988263 0x12c428581450996 0x12fc1be842482bf) (w 0x1494078821a8483 0x18c418089608437 0x1474398860f07c2 0xbc49242b7877e)) (q (w 0x21d444b82a10342 0x17c4398844d04ae 0x1f9431642dd877e 0xb3c4c181308603) (w 0x77c415435987f6 0x234416b8931086e 0x11e442c8a6f0ffe 0x266a201c2890506)))) (q (q (q (w 0x1c8c28782d70986 0x111614482830ffe 0x108c1c2893f06fd 0x24c405487ac8977) (w 0x1c8c54282d702be 0xa0c1fd850d0ffe 0x2b4513415f8512 0x27142e7850b8e76)) (q (w 0x18e411c80991382 0x270c2a186128a6f 0xa5614a89ca8a9b 0x23e229bc6390a6e) (w 0x7ec2c5864d08a2 0x40c34244519232 0x86c54486528207 0x149414084510206))) (q (q (w 0xfec25880211486 0x3c410380b08207 0x86c05844518a4a 0x149407881030602) (w 0x2c60bc80211486 0xc0410d84510ed5 0x2c60108a430162 0x18f410d84510cf1)) (q (w 0x2c60108a430162 0x1c641b4858b13ed 0xc6c32140f18702 0x265c08b840d10ea) (w 0xdec23a84cb00fe 0x10a416b80f1016e 0x18ec22285090976 0x46c144828307f6))))) (q (q (q (q (w 0x3c61fd863b02be 0x352081c49d040a 0x45e0338a131246 0x13bc081852512b5) (w 0xd6443b81f68207 0x231a098c64d0262 0xb3c098815f80c6 0x5e6102813182ba)) (q (w 0x284c08b802d05dd 0x24a42f6811780ce 0x26a441784850786 0x7de1fd865b0e7a) (w 0x96c4b281090c89 0x17bc15382a304ae 0xf3c49481170bce 0x20bc24284830786))) (q (q (w 0x7dc167873d1352 0x5e41fd83bf040a 0x2c431d815d0206 0x452081c0211486) (w 0x1c2453b80bb0992 0x77208ac64d0e26 0x17e405d893104c6 0x143449487f70856)) (q (w 0x18ec16781150786 0x4561448283040a 0x45e31e80991521 0x19e408a85430c29) (w 0x18ec081868f022e 0x290c1df85250162 0x205a058c02102ba 0x1364346410386d2)))) (q (q (q (w 0x34431a8a80822b 0x5e605e8449022f 0xfec2588613022a 0x4564e186dd0d42) (w 0xfec4f781790c25 0x7e20fbc9c30d42 0x19da0fcc2cf0c9a 0x7dc346854d0a6e)) (q (w 0x4564e186d7022a 0x1cc20fbc91906c1 0x1c0433f8359892e 0x2a221b0c3bf0c92) (w 0x5e4310437b8a3a 0x7dc48c836106f6 0x12c4010811502ba 0xada0fbc0b107f6))) (q (q (w 0x7e21b0c2070162 0x1c84310437b87f6 0x111605d82d70706 0xd84222811b06f5) (w 0x4540fb83fb02ba 0x17c208dc0210162 0xd8635e88fd089a 0xc8c15480f70fdd)) (q (w 0x1cc4447825709b2 0x142c2da437b877e 0x8e404c89c11452 0x46c1bd869b0d0a) (w 0xd8413f81f70602 0x46e0588021022a 0x81c2a182b70c41 0x46c0588021022a)))))) (q (q (q (q (q (w 0x11241b082dc83ef 0x45c31042b7909e 0x8c40a082b70e02 0xade1b080bd0892) (w 0xb761df88a50e61 0x48c1b0ca7d0b69 0x95c1478965015a 0x1a1411c80990546)) (q (w 0xadc16e86530d36 0x57408a811b03ee 0x21c208ac0b10042 0x1ba439882570926) (w 0x46e4e186d1077e 0x18540db81790d1d 0x46c33c89b109b2 0x1cc40da82e3064a))) (q (q (w 0x1ba41df85f10a3a 0x1b44352863d0dc6 0x45605889c3022a 0x3c631d840301e1) (w 0x186a08dc35f0d61 0x13bc0ae80f10a86 0x4c2078c1e90236 0x16f2098c11b0c76)) (q (w 0x2594056812314fa 0x2641518257051e 0x192434a867f0472 0x3c409881e902f3) (w 0x16b430a40f18c76 0x84078815d0263 0x8da0dac0b1022a 0x2642cb82951342)))) (q (q (q (w 0x1a3c0da86790b32 0x45431d80f10c7a 0x2c6010815d0162 0x10aa078c3bf13d1) (w 0x1d0a08ac7f70452 0x6d623c87150482 0x77c2b984591055 0x7de0a289310ace)) (q (w 0xcfc3fb842b008a 0xa0c23c88d1059e 0x184a120c99f0512 0x270c1ff815d0b5a) (w 0x50408b8612852b 0x1a8405e84490f82 0x136434682cf1386 0xa5433b859d0dae))) (q (q (w 0x14dc34642b79386 0xadc36e863b05bb 0xa564e182950cee 0x21443fb850d0709) (w 0xcec2e042b7817a 0x1c4c3fb80a906ce 0x278c22489190a62 0xb8e32682cf017a)) (q (w 0xefc380851d1139 0x6260fe8188864b 0x170c178856b100d 0x10a442983d5069a) (w 0x1c4c42b84c506ce 0xb8c4f3435f859e 0x5741ff85ad1386 0xbba171c0210162))))) (q (q (q (q (w 0x118a15ec2bd00c6 0x126c49385cd053a 0x273c415437b8312 0x1c541bd81df04c6) (w 0x7dc21384c7097e 0x36a1bdc4790312 0x25c1088559048e 0xe00181ff0146)) (q (w 0x61c0eb889f13b1 0xde400180db86f6 0x16b43fb809b05aa 0x281c0d2815d07fe) (w 0x36a001c47911a2 0x36e23c88d105aa 0x1c541e8828903ed 0x10ac21284bf1416))) (q (q (w 0xc05b818901b6 0x186c23c8a0711a2 0x16b417181a50236 0x3c41ff815d09de) (w 0xe01080b1052a 0x214c2df82bd0931 0xe141b3833b07aa 0x112429880050fee)) (q (w 0x19341678227017a 0x11f423d835e81b7 0xb3c42b87f70562 0x126431a87b88313) (w 0x2a3c0fbc5670ada 0x9fc18089cc848f 0x26b411c82570546 0xf844048298857b)))) (q (q (q (w 0x18b434d82470a3a 0x2ec4f382bd000a 0xc943b581890166 0x270c167864d01b6) (w 0xa5407883bf02ba 0x2b44e085bc8313 0x9fc04c823907ae 0x9040bc86950cfe)) (q (w 0xc0c4863b0236 0x2c414a80f102ba 0x110c47640038042 0x2c6001802102ba) (w 0x1bcc05884d90d21 0x6dc12840b18006 0x185c26c84710d22 0x1cc422680b10cf6))) (q (q (w 0x840ae86f30be2 0x1b4c1df86410d52 0x2c600186df1386 0x1f5414480bb0e89) (w 0x185c2a180a704ca 0xc05886df0d52 0xd8c07b80fc8313 0x21c06a85fb00aa)) (q (w 0xefc32085251362 0x39c072831e81fb 0x14d41e78a3b0b42 0x28402d857b08ea) (w 0x39606880d50046 0x3f4376833f0c2e 0x172a073c6df0d52 0x2594056812314fa))))))) (q (q (q (q (q (q (w 0x8e42208471144e 0x2cc05e86910132 0x19ec07380998c82 0x1b4c01080b10312) (w 0x185a058c9c30006 0xffc0ae80e78b5a 0x3f600180b10042 0x2f40c4ca23022d)) (q (w 0x13642388691036e 0x1cc407e867b0c2e 0xefc32086a90de6 0x1b4c05880f10dda) (w 0x271a123c0031386 0x1a4414381170e2e 0x35404f805b07ae 0x26430b86a901a2))) (q (q (w 0x1bb412380fd0cf6 0x1b4c01080b101e2 0xac010c9c30006 0x26614382328057) (w 0x95c075877f1485 0x290c29283bf09fe 0x298c52140b18056 0x102c05d80d481fb)) (q (w 0x13fc0348257048f 0x82128c6570c16 0x2c407e825109ba 0xac52183bf0a4a) (w 0x3f626a866c8163 0x294430847512ad 0x3f452580d10142 0x5c6084817081fb)))) (q (q (q (w 0x1cc411287010cda 0x3f61df80fd04ae 0x89c11f80bd0132 0x111c521802b0042) (w 0x94627082050162 0xa5632b84d90cd9 0x1a540f186a709fd 0xa5410280b109ba)) (q (w 0x8452183bf04a2 0x1a435388a28533 0xa6428e870103c6 0x2c4521802b052a) (w 0x11d214ac251040a 0x26ea14cc6350f72 0xa6451d88cb0512 0x181c07280bb016e))) (q (q (w 0xaf63308667067e 0x1a426e82470c15 0x1bac31a42e384ae 0x91c52c87dd1196) (w 0x6e40f186e30c36 0x424034816902da 0xa5415e82e30446 0xac1df802104a2)) (q (w 0x2c610280b11486 0x278c128c4dd0cad 0xa5604f87dd013e 0x15d2058c0210162) (w 0x65c4d842bd82c2 0x28ac10d41978336 0x290c01580210162 0x13c10b817e8437))))) (q (q (q (q (w 0x12441ad842d0196 0x10d44d88a351346 0x14943d0819700a2 0x32e26e862c809f) (w 0x264065804f09fd 0xddc21a85250436 0xac52183bf0042 0xd64380404f8162)) (q (w 0xac52183bf0c92 0x85e02780b102ba 0x1405e81890c41 0xa1426a8189844e) (w 0xb8e12b82a30437 0x1cc40c4821b1375 0xefc010821705c6 0x77c24342179486))) (q (q (w 0x15bc03e85330bbe 0x5dc0a382570ace 0xf4402482010386 0x2144118822d11ba) (w 0x85c04c82870ed2 0xac010841f017a 0x27ea0bbc0b102ba 0x2dc14c421789ba)) (q (w 0x39451d80bb0437 0x1a3c34a860b067e 0x95c26e82e3800a 0x232c03f89ba8603) (w 0x39405d80b70532 0xcfc171860b04d2 0xa3c002868f0d2a 0x840bb82170602)))) (q (q (q (w 0x39602780b10056 0x232a0bbc4dd0d35 0xf410dc0d10436 0x142e3860b05c6) (w 0x15e2171c28909ba 0x75c26e80050532 0xa9c05d80b704d2 0xc0606889a50546)) (q (w 0x85c17181791312 0x27c05680af13c6 0x81c010804f01ca 0x88a027c0b10056) (w 0x1a32058c5010826 0x84034894f09ba 0xb72072c9c30cbe 0xac26a86dd0132))) (q (q (w 0x13c4e180e50862 0x3ac07e40e58042 0x8fc05e8227000a 0xac01084e1044e) (w 0x13c12b89e901ca 0x8fc10f80e5077e 0x3f601584e1044e 0x1a6a0bcc6650c69)) (q (w 0x8430584d5048e 0x221c03484dd04ae 0x85e07e802104a2 0x1a52123c2510041) (w 0x1a40b681e309ba 0x3b41118109048e 0xac1df80fd042e 0x3b6010804f01ca)))))) (q (q (q (q (q (w 0x3b207ec09f13c5 0x1c02076c021052a 0x6dc21880990312 0x23d40bc8a3a8313) (w 0x62430586950d36 0x95c13b847100a2 0x1409484310f52 0xefc1eb80b100a3)) (q (w 0x264c07280f109aa 0x8402780ed0056 0x14626e80508163 0xc04144821b11e9) (w 0x3f430586950d36 0x54c02889ad000a 0x27c05682b5007a 0x291407884d50162))) (q (q (w 0xac21881291326 0x8402780e501da 0x32c04c8a2a8057 0x13c07684310056) (w 0x288433640218042 0x197c33187e30cce 0xd04317402b86ee 0x195201eca5503f6)) (q (w 0xf601e867b0682 0x1a5a027c3cb1441 0x146266802109b2 0x142058c7bb0fb9) (w 0x1e443094051807a 0x15f2065c65f00d2 0x3b60f380e58936 0x19643f187f50cd9)))) (q (q (q (w 0xf7207ec3770cc6 0xd2c3ef875b0c1a 0x1e4416783f3068a 0x4fc3ee80a90146) (w 0xbc20a9c069105e 0x1af429a85a10696 0x54c1e583c9078a 0x20bc05180a9027e)) (q (w 0x286c03482cf0fba 0x15b4449415380d2 0x2a419b80bb08ea 0x1f741e580690146) (w 0x54c35486df0de6 0x2c207ec49d01fa 0x1620a9c2cf0f0a 0x1b7c37986ed147e))) (q (q (w 0x32c07e802b02a6 0x1872015c03d00a2 0x146034803d8f22 0x2942598a7905fd) (w 0xd2c304805981ae 0xf2c1f980d5068a 0x8434084cd0d0a 0x19dc32a80690ce2)) (q (w 0x7a437e402b8056 0xe2c33440cb8e0a 0x1b920a9c02101fb 0xe2c292802100ee) (w 0x1c1203bc02b02a6 0xd0434b84d903d2 0x8437286fd0042 0x1dc01080fd0716))))) (q (q (q (q (w 0xe2c37740778056 0x1de015802100ee 0xac03b838b0d01 0x16406a402b8042) (w 0x280c1f983450696 0x187403483050d2e 0x8436c86b50cd2 0x13343364077859e)) (q (w 0x1e24269865682a7 0x54e167865f02a6 0x24b20bcc4d30d35 0x182a0c4c2cf060a) (w 0x354182800500b2 0xf2c1f9834b068a 0x6242698069059e 0x626269868c80b3))) (q (q (w 0x54c167830500b2 0x253c48e405980ee 0x198c01086ef00d2 0x55435b405980b2) (w 0xdd44b58219015a 0x26c43d085030572 0xd0434b80210c96 0x19a40158059077e)) (q (w 0x31a015c0210dde 0xf0c2ff878701ee 0x13643828a21104e 0x1bf41a0869703c6) (w 0x19a437782cf0056 0xe2c02c83bf0042 0x32c377402b80b2 0x148c292851d0dca)))) (q (q (q (w 0xae01080590056 0xa8a02cc4d50e09 0x1fc0b080779196 0xd141a5884b0b02) (w 0x31e3058a710e56 0x1a5a065c4cf0055 0x19a426e815394ce 0xae065802b0042)) (q (w 0x32e276828b0a25 0x295a097c0af025d 0x1d1a0aac8fb0662 0x7ec4c74217875a) (w 0x35c108803f00c6 0x1ed41cf421981a2 0x86e1dc84ff09f6 0xa4439d80ef073d))) (q (q (w 0x27c40e40ef8472 0xee42fa806701ae 0x45c34542478686 0x3540e7805b0296) (w 0x2cc0e884770cba 0x3d415484a50efa 0x1e436482a304fe 0xfe41a182471252)) (q (w 0x13ec22684ff04ae 0x1e61dc81b70d3a 0x3bc36782870d15 0x784364865d12f2) (w 0x18dc15182a903ca 0x95c03c80f70bea 0x13fc31b847104f2 0x86c01086110772)))))))) (q (q (q (q (q (q (q (w 0x8431b4079870e 0x1e61ed807881df 0x145207ac3070a21 0x3420e7c3cd08fe) (w 0x10220f2c0d50046 0x76447441198232 0x9ac12e89108437 0x23e403186b2848f)) (q (w 0x129445784590636 0x1792128c3c706a6 0x9f214ac82913ae 0xb7604e80df81be) (w 0x10a2171c3a305fd 0x21dc06a80410086 0xc162a982a68603 0x35410080411241))) (q (q (w 0xc14116823103ca 0xeb400f4041909e 0x240429384bc863f 0x8433a4325886a) (w 0x21d40d38166866f 0x11e42e5410d821a 0xd7e143851086b3 0xdfa1bcc3a909e5)) (q (w 0x277a1bdc3670722 0x128c541439f8632 0xa1c46e43b9889e 0xf5e082841687ab) (w 0x20621edc8fb11e1 0x119420d43dd8a36 0xcd42aa43f9820a 0x102e15c87108807)))) (q (q (q (w 0x1fda216c3530ee9 0x110623c896d0112 0x15cc2df89fd1119 0x10c42e581b3065a) (w 0xe6c2528625063a 0x6c3c0875d0722 0x18cc0ca80170022 0x656324835308ee)) (q (w 0x6ce01084d70b89 0x143432985170a5a 0x6c00886b708ee 0xcb613f83c3002e) (w 0x17141cdc4d70ca5 0x5c00d80110042 0x18cc46d807e8887 0xae40ac8554888b))) (q (q (w 0xf5c0ca841b0502 0x14b422785170c7a 0x111432984430c9e 0x77c0eb844d063a) (w 0x9fc1968941094a 0xfac3198105093a 0x1d741c883c306a6 0x6c00886b70f02)) (q (w 0x218c2aa4159802e 0x18cc4bf83a909e2 0x75c0ef83910546 0x146406b4195854e) (w 0x259404f860b01a2 0x265c46586290446 0x18cc08285810b42 0xf341cd432d84ae))))) (q (q (q (q (w 0x136c1ac86528887 0xcb41d58a8b09ae 0x193c01085c50886 0x78c0eb8625032a) (w 0x1d743c08391054e 0x5c008801b0546 0x194a0cac3530c66 0xd661e5832d899a)) (q (w 0xd64221c4d10b89 0x192c00b80110036 0x6561a983f3032a 0x19021acc27d11c5) (w 0x11160ca8159099e 0x6540ac804f0659 0x6540ac8443088a 0x56600b80110036))) (q (q (w 0x194a0cac28b1159 0x172c4db8237054a 0x6c2e384dd0472 0xa2e08380170022) (w 0x18e2152c26d0c09 0xd62221c1590716 0x18e21acc19b031e 0x11162e28159070e)) (q (w 0x4422186b70042 0x9f4223c0170036 0x18920c7c18f0336 0x2cc05e81e30516) (w 0x7c13680d10552 0x63c0828223013e 0x6c00884470c9e 0x6c00b8445002e)))) (q (q (q (w 0x140c4ed418f8022 0x6c00885af047e 0x1e4c03e419b802e 0x181213ec4e5050e) (w 0x8432785c70f9e 0xa2e008801b002e 0x1adc0c785d509b2 0x5c00d80110886)) (q (w 0xd9c1e78a2e888f 0x29c05183b308ea 0x276a228c5a50152 0xae44e482950482) (w 0xa2c11381050836 0x1324226880d0c7a 0x13d422a84510422 0x194c3a889d109ca))) (q (q (w 0x99c3198159088e 0x63c2ea80210c9e 0x6c00884430d6e 0x6c0088445002e) (w 0x13f41284159802e 0x169c19a83d30aaa 0x12fc1cc8579084a 0x25b438a88ad0986)) (q (w 0x136c2e584790e86 0xa9c42781df03ae 0x16d41bb82ab050e 0x137c2e3418f89ae) (w 0x11e43fb418f831e 0x172c16784cd0b6a 0x63c45e80bd099e 0x56418683030612)))))) (q (q (q (q (q (w 0x94626c85b48483 0x22f426785cb009e 0xc341818309031e 0x90612085c702b2) (w 0xc24120838b12a5 0x9060ac830d0606 0xa2e120818f0719 0xe8400f82710eb1)) (q (w 0xe6623c8728852b 0xad4103829514b9 0x63c45e80210b66 0x56418683030612) (w 0x8da20dc2410d6e 0x4d413f85c70472 0x10ac4b682b70166 0x11e43fd8a8510ae))) (q (q (w 0x842d984e5059e 0x63c45e82410d6e 0x56418683030612 0x9cc4f68554856f) (w 0x9861d783a704c2 0x20341d0837511ca 0x264c2d887eb089e 0x139419f82b70b96)) (q (w 0x842d982b50556 0xc0c184818f117a 0x90435b8159061a 0xdd413688e4856f) (w 0x16cc3f5880d0742 0xc240c788bd0042 0x90435b830d0606 0x56415a89930b62)))) (q (q (q (w 0xb2c4ee81468887 0x304298822f037e 0x21ac2e380bd0e2e 0x12fc26084e709b2) (w 0x264c2d884430986 0x16cc15a82ab0b96 0xc240c788bd0042 0x1adc0ac830d0606)) (q (w 0x16bc15b85b50482 0x11161f580da8887 0x1114128c2510b8d 0x106c2ea82b70886) (w 0xc240c788bd0b5e 0xa2c0ac830d0606 0x299c26c85c68517 0xc0c184818f117a))) (q (q (w 0xade1458159061a 0x29a41ba83a1126d 0x16d414582b5003e 0x1adc01085b3056e) (w 0xc240c788bd0482 0x63e0ac830d0606 0x9061b3844b06fd 0x35a145c4c10705)) (q (w 0x13d215bc0d510fa 0x9ce19e897b04e6 0x207c4af82611019 0x1262130c44f09ca) (w 0x20ec14f441b8146 0x211214fc3fb0962 0x1a6a221c3fb0962 0x1cd44a384478682))))) (q (q (q (q (w 0x28417b445989a6 0xe244f186ce88c7 0x60e21f818288fb 0x2f41fd887908d9) (w 0x19c30081830e02 0x4d406a80550046 0x2f423e87c10892 0x1ba4342823b0d7a)) (q (w 0x8e1c486cf059e 0x60e031805b03f1 0x1c12011c02302f1 0x4a401186f3099e) (w 0x1b3a011c7050d0a 0x1164336417994ce 0x11661d483f483f3 0x2324379446d8696))) (q (q (w 0x121e136862088fb 0x7e2248c7e70c41 0x662011c7050046 0x66631080a704ca) (w 0x1de20fcc77b0c41 0xf241c2449384ce 0x8e0cc8022892f 0x66604f81291099)) (q (w 0x4240cc81f90d09 0x1a44664199813e 0x1a14094866d03f3 0x1bcc26f869b0f9e) (w 0x1c1c26d86210212 0x4a43bc86848977 0x35411481690cda 0x140434d82570546)))) (q (q (q (w 0xdbc209810909be 0x1fcc0e241698976 0x104e26f869a86df 0x19b4094868506de) (w 0x5a6084816900d2 0x7440f989b90cd9 0x1194248870686df 0x6641ba83a1089a)) (q (w 0x11406a449182d2 0x124420a44bb80b6 0x1e04380441582d2 0xdd41d084150923) (w 0xe1c36e819902d2 0x19b421d849082d3 0x137c379869b03f2 0xe1c36e810909b6))) (q (q (w 0x5a420883750742 0xddc17d41698332 0x6643ef86848333 0x1b720ccc1690cda) (w 0x6660cc8411870e 0x10341fd84db0de5 0x105637482b90212 0x105223ec47d0dd1)) (q (w 0x2a4c310441582d2 0xf0419483248923 0xdbc1c782db10ba 0xd2c38087250c02) (w 0xfc41a1834506aa 0x1af41d083f50f02 0xb6e36e837709c2 0x284c2da80530c01))))))) (q (q (q (q (q (q (w 0xb6c1ba809f015a 0x6b40d382a880a7 0xbac1ca83f485b7 0x2d41b580d50996) (w 0x80e2c084750406 0x3423085830eb9 0xa8c427897f10ce 0x80c2e8857911d6)) (q (w 0xc0415d82bf05b6 0xfec221887511e6 0x49c02986f308fa 0xddc08486bd0922) (w 0x105437483870dba 0x1a6c01181690332 0x16c3d7400d89be 0x5a6006817880a7))) (q (q (w 0x3920bcc33d05bd 0x19c2a981e70502 0x117406a82a90546 0x1a1409486e9089e) (w 0x1c1c08484f10ef2 0x39633680bd0042 0x1a1425f812910bd 0x121c084877909ea)) (q (w 0x19b4010870701ca 0x1ba4094868481cb 0x66608486af130a 0x12417385870edd) (w 0x2f442880bf0462 0x159c32680068407 0x23ac299805308ea 0x80e15f8203050a)))) (q (q (q (w 0x30414285a3137d 0x131c262822d045e 0x1ba423e840d083e 0x80e13682028183) (w 0x139c38b82cb0f65 0x80c48284f70706 0x1ba422e845b0182 0x42435e82070252)) (q (w 0x3940cc888b017a 0x8438381690cda 0x1a14011800d0d9e 0x1b3c01087070926) (w 0x3060848023001a 0x8e432980ad06c1 0xe84263803881cb 0x394147825709ee))) (q (q (w 0x8426187070d0a 0x1a1409181270d9e 0x15c0f340398212 0x14cc23a857f0176) (w 0xaa415181bb0af2 0x7f410a80a902d3 0x19b401c826703fe 0x8438381090d7a)) (q (w 0x4444dc40398d9e 0x2224151411184ce 0x66405b80d48333 0x3044dc81d300d2) (w 0x1b3c01087070222 0x1af40848023001a 0x9b403482b68333 0x103437581110332))))) (q (q (q (q (w 0x1af4227845d0072 0x1b3c01087070212 0x30434d8023001a 0x62a01cc4c9098e) (w 0x59c153824b037e 0x92c15141118212 0x117c2e6849b04ba 0x3436780210e0e)) (q (w 0x30a0b3c0390046 0x74c0b3831b062e 0xb6c060811103c6 0xa8c0dd818a8223) (w 0x99c0fe82db0552 0x44433681290d0a 0x8438380390dd2 0x304011800d0d9e))) (q (q (w 0xe424384f48073 0x1b3c01087070986 0x1c1a01cc023001a 0x343678021090e) (w 0x1baa088c2a90046 0x167c24c845f14b2 0xfec02a86e082cf 0x296401a84cb011a)) (q (w 0x18d42e8845f07fe 0x42404f81670ace 0xd629a854500de 0x2dc1b480a1012d) (w 0x3dc1b18a15006a 0xe8418e83ad0dba 0x222c27486f5049a 0x20e430087010316)))) (q (q (q (w 0x19b40f081e303b2 0xa8c0dd81d10d7a 0xd6010870704da 0x28a42da82dd051d) (w 0x48c09389c101ca 0xa8c13f80350472 0x1a14088862104da 0x30434d80391286)) (q (w 0x1b3c01087070212 0xb02006c023001a 0xcac20e40238626 0x1f6a01ac071006e) (w 0x2644342403784ae 0xe6269866f099a 0x1be29087bd0be5 0x28cc01c83890ce9))) (q (q (w 0x20ac0d088748073 0x76c256407188a6 0x25e1a984a4811b 0x306031805b0a69) (w 0x17c041802901ad 0x20e53a85128053 0xb62072c51b11dd 0x44617682f30086)) (q (w 0x2461cb80910259 0x19ba096c8d50c11 0x18c0b3c6bf09be 0x35c1f988bf0333) (w 0x19dc33880d113aa 0x16820edc609070e 0x212c06880d70332 0xd141a586710c12)))))) (q (q (q (q (q (w 0x6661c3867703b6 0x10407581a3054d 0x22fc44c41db850e 0x2844ea853503c3) (w 0x79406a805b0c12 0xe1c33b81990ce2 0x19c40b388be8407 0x66410180cf09c6)) (q (w 0x1a8a0b3c3870cee 0x22641d08535008e 0xe1c33b867107e2 0x23c04f80a502ce) (w 0x18240cc8203019e 0x666060889882cf 0x80e0b384d70d09 0x2482125c47901e9))) (q (q (w 0x9361fd883b0602 0x552147c0a90835 0x6bc0e54155865e 0x940e241af849e) (w 0x1ae20e5c7b70152 0x22a4324424f8042 0xade327810502b2 0x192216ec18f0b79)) (q (w 0xe443b1415982b2 0x14440de84a10676 0x1ddc18e82a10a26 0xc6e133875109ca) (w 0xc961db83bd12ed 0x13e40dd83170aa9 0x20f444582a90546 0x20e450a85348653)))) (q (q (q (w 0x8b40b186d48657 0xe7c1be80430462 0x58e18a831905e6 0x13d44e9831d0ec1) (w 0x13dc1c884e50ea2 0x20c4386833b09ca 0xcbe15282a2862b 0x5c008801b0365)) (q (w 0x20b423987228367 0xfcc1d185e2868b 0x8ba1aac91b07e2 0x10aa1b0c22d137e) (w 0x58c256436b828a 0x91c4bd834d103e 0x1204071827d04ba 0x1cbc19d83cf050e))) (q (q (w 0x216c099416389ca 0x1a7c18a413392d2 0x19bc143867102c6 0x58e19b86830cea) (w 0x9ac15081a709e9 0x117c15f82ec8543 0xbb62c0833f0666 0xe7c40f831701fd)) (q (w 0xccc4b1853481ff 0xd9c1b4855505da 0x174c405838506fe 0x15e419e85751222) (w 0x1c340e3880a85db 0xedc1de85e886df 0x5661fc815886fb 0x125a001c41f0005))))) (q (q (q (q (w 0xa14182438f8596 0x60e0348182860b 0x5ca087c2ad021d 0x9ac0ee42ad889a) (w 0x9cc1d9881e83bb 0x16dc17f84e512f6 0x63441242738ae2 0x139c1c884f6831b)) (q (w 0xe5e0d08408872b 0x91612282430459 0x1ab21dec4df0d21 0xcc440543f9866a) (w 0xc30f43338666 0x1036010866a8007 0x71e0df81c70855 0x8e178802305dd))) (q (q (w 0xa8a20ac3870d99 0x10420dc2a70346 0xa6c4b383a488a7 0x26a21d2c5870a6a) (w 0x117616783cb1006 0x11d422fc6350ded 0x2a1a239c839112a 0x35c02f81e7039e)) (q (w 0x126c23a86350afa 0x1d4c39f885b1196 0x96c13480b9016a 0x9a614380eb03b6) (w 0x89c00281cb1421 0x9a6239826888fb 0x140ed80b90c3e 0x2e41344473844e)))) (q (q (q (w 0x9a6113800503b6 0x25a41a4839f07e9 0x15cc2cd85df05b2 0x51c2b3856d0ade) (w 0x924115830b1156 0x68c39f899104ea 0x140ed80b908fa 0x213c3a9885b044e)) (q (w 0x107c13480eb050e 0x15544bd837883b7 0x20c412e88ab0266 0x1420f81db09ca) (w 0xa1c39f885b044e 0x4ce07587530346 0x4ce09982690c2d 0xf1417f834908b1))) (q (q (w 0xdba0edc3f70792 0x292417842498796 0x175c2ec85730182 0x160451d42d98912) (w 0xd261d383af04da 0x19d2172c2e506fd 0x189c179436f82ce 0x7c450b43798576)) (q (w 0xea429e855483e3 0xfde14082850f02 0x35210bc26d042d 0xf2446f44598182) (w 0x121e16d817288fb 0x1a0a248c69f0545 0x2444506412d825a 0x1d9c1418289034e))))))))) (q (q (q (q (q (q (q (q (w 0xebc27286710922 0x9b43a88173074e 0x19d426e867b0c12 0x1a040b383370d06) (w 0xca41fa44918072 0x10aa194c3ad04da 0x1d3a215c1b9037a 0xcdc09644918922)) (q (w 0xea446783ee825b 0x124e142849a87df 0x9e013802f02d9 0x4b2046c4570119) (w 0xf2401c868106ee 0xf14194412d8cee 0x1a0c338860911aa 0xe43408377066e))) (q (q (w 0x19d2096c12d0cee 0x58a096c12d0406 0x1a0c4188231027a 0x59c33a8337017a) (w 0x1a04248866f050e 0x29340b1c6550072 0x125e49e812c82db 0x126605e84d70ce9)) (q (w 0x19bc09e84970462 0x12644ac44978922 0x19bc09e849708ee 0x147c0b6867b0922) (w 0x4b432a81630d0a 0x56e026815a82c7 0x19bc33d84450259 0x80c096c4910cea)))) (q (q (q (w 0x1be4428416d8a0a 0xcdc05e86831062 0x19bc01c86810cea 0x1a1414381670922) (w 0x1244337867b02da 0x59e0b3833682db 0x19bc143823306dd 0x58c0b684350922)) (q (w 0x214a0b1c16d149a 0x12b44088381069a 0x77c26084e70516 0x4b20b6c0e308ae) (w 0x4b6101868509aa 0x1a0409681670d05 0x1a7c13e40398072 0x4b4248866f0072))) (q (q (w 0x1e6201cc1630cfe 0x2b4450412d8632 0x59e05a88f882c7 0x14aa101c4e303c1) (w 0x1f142c343378a6a 0x29435f87c286df 0x80e03482030fba 0x7221b9c3730449)) (q (w 0x70424281410ca2 0x72c35f4141851a 0x72612f88688383 0x1c6c11781bf0285) (w 0x8437f414383f6 0x13402582368923 0x9e01386ba8097 0x5cc24bc1ab0429))))) (q (q (q (q (w 0x246c1da449984de 0x134601086c48983 0x1b0a278c0210d81 0xe2c34644f38042) (w 0x5844cb870e89f7 0x130c3bb450188ea 0x142e1c586da8a13 0xcf2289c8db10fd)) (q (w 0x1424108451984d6 0x149e0f187668a13 0x184217dc2fb0071 0xf2c46b452b84ca) (w 0x1a43c886108a5b 0x14f626687068a6f 0x150e3cb82cb05d9 0xca22a2c8d50c0d))) (q (q (w 0xf14527454d872a 0x15ae3e284748aa7 0x1f6a04ec09d0071 0x2664335456d84d6) (w 0x162e13686108af7 0x1162216c42d0c21 0x11fc4bd4459800e 0x164638f86108b1f)) (q (w 0xe22b8c571148d 0x2b411045978476 0xb5c504423b8476 0x124e140849285af) (w 0x1ea2ccc6ab0071 0x2a4069407b87d2 0x29435f43e980c6 0xa9c21588ca8b3b)))) (q (q (q (w 0x121c03f442b8546 0x9940538218890f 0x1c94286842a8433 0x1162215c9d50b02) (w 0xfac0b685750ad2 0x196420f84cf071a 0xa0432e80bd0cce 0x197a0b6c285050e)) (q (w 0xd9c448844507ee 0xb3c42b8385098a 0x199c32c816d0cc6 0x5b6143865d017a) (w 0xe242a284cd0fc5 0xe8c1f8438d8cd6 0x111632680c087ef 0x1166240886f0955))) (q (q (w 0x141a255ca19054d 0x6844c54545814e 0x98c16d82a90eee 0x4b41a682f28b3f) (w 0x48e09180388b47 0xe210ec21d0071 0x87c01c42218442 0x88e1118038843f)) (q (w 0xe2112c2250071 0x2bc01c40ad815a 0x49e0938038815f 0xe211cc2390071) (w 0x4a401c427784ee 0x8f6103823c8253 0xe213cc2790071 0x11c401c41b18362)))))) (q (q (q (q (q (w 0x169e458803888e3 0xe22d7c6890071 0x26b401c448f891e 0x16f650e80388b6f) (w 0x59207dc0fb0071 0x65c01c4165840e 0x81e4d88038832f 0xe22dfc7390071)) (q (w 0xdcc01c412f825e 0x58e0b1803886e7 0x1da01cc23b0071 0x1de143875310b6) (w 0x8ee19983f905e1 0x17122e0c10b0429 0x1072062c0c9018a 0xc8623384bd0642))) (q (q (w 0x1462233c0a9143d 0x18d417b451984ba 0x1fc2ba8a150a6a 0xbde0b088390506) (w 0x170e23186b50655 0xe5a2eac47907a9 0x105436d4397834e 0x1cc1a88028882b)) (q (w 0x236c1aa402983ce 0xd462b2855480e7 0x181c1f883c90a99 0xd5632e865f0af6) (w 0x13c22a6c4c309e9 0x108c3b144f1877e 0x16343c4809b07f2 0x207c14683a90746)))) (q (q (q (w 0xf2c113800512e2 0x21b440f409b817a 0x16361338508851b 0x35a138c2710c39) (w 0x1f5430e45d780c2 0x19641aa866a8bbb 0x84266866886ab 0xeb41aa45e38cba)) (q (w 0xdaa1aac3eb0cd6 0x5e21b5ca0703ee 0x15ec27b817305b6 0xa2427284ef0cb2) (w 0xf442bd82a30506 0xa8a0bcc40d09de 0x180c2f54487890e 0x23ac4d545e583ba))) (q (q (w 0x147c49a83250bca 0x9fc14c84870cda 0x196413682a30cca 0x103446a865f0206) (w 0xd243a843258c0e 0x195c26c866d067e 0xa8c32c866702da 0x5b61c3865d081a)) (q (w 0xb3c08a864d06d5 0x145c23b848d0cc6 0xf0c0bc866d0a3e 0x9fc0dd816d064a) (w 0x181c2bd87670546 0x197420680210cb2 0x13942a1416d870e 0xddc1aa860682f3))))) (q (q (q (q (w 0xc960b6865f0042 0xe8c0d388b706a1 0x1ddc4eb82a90752 0xd2627282670ea2) (w 0x23521a8c3c707ed 0x139c1fa83290662 0x1972194c3ad09ee 0x195a198c32509ae)) (q (w 0x1974303826909be 0x197c198866d064a 0xe24334416d82da 0x5b407e432582da) (w 0x19a42f1838c81fb 0x3f432f832502da 0x13c03786668663 0x197426786630056))) (q (q (w 0x19b40b68669071a 0x197c19283310fc6 0x124498406f81fa 0x1de14c807681fb) (w 0x5b643781b9060d 0x1c6a0dcc4851061 0xd72183c76d008a 0x1ec4111432587be)) (q (w 0x8b426384090212 0x2f43728705050e 0x213c03b43318042 0x184403bc28700a6) (w 0x113419883558d9e 0xe2c00288150e82 0x141aa4331844e 0x12ec08b4355844e)))) (q (q (q (w 0x75c11380050462 0x187414380bd0ea6 0xd5401087050dfa 0xcc429285230a3a) (w 0xd5607587048663 0xe2c32585bd0e09 0xd761518287077e 0xd721b5c38b0df9)) (q (w 0xc8a1aec36b04ae 0xd543e485ff01ee 0xd7424e83bf0716 0xc8e19882570042) (w 0x29ac08b80b50531 0x14741f084950d92 0xa8c13f82870d9e 0x184423881b700a6))) (q (q (w 0x89c00283230c6e 0x1772191c33104ae 0x16441c58331817a 0xc1c0c943558646) (w 0x842c88322860f 0xe2c365432386aa 0xd7623584b886ab 0x1ada1b5ca6d0a01)) (q (w 0x214037806d00d6 0x2442042c1d103c6 0x206c17a830b0512 0x1394071847912da) (w 0x120c1e8833885eb 0x16dc03743338666 0xe36143831a8673 0x2d605a80b90a5d))))))) (q (q (q (q (q (q (w 0x133c362824b0d91 0x11c421424b850e 0x10e429b82fa875b 0x297a1efc38b0d82) (w 0x1b0417d862308ca 0xf7e1ef85370716 0x1a2c1ef810903f1 0xf7e26786c509a6)) (q (w 0x87e04f8191043d 0x275403186bf03c1 0x87c0f0c0d701a2 0x1a742cb87350c22) (w 0x134c345838b0d82 0x14ac10fc3df00de 0x134c3bc868a881b 0x87e084821f081a))) (q (q (w 0x103626985910d15 0xdc420685970441 0xdc610f83df00de 0x16bc0be814d0b89) (w 0xe40cb82071346 0x10fc29086370b2e 0x65e07586ce8073 0x87c1b8840d0071)) (q (w 0x1b3a01cc3df00de 0x1b1409e824b099a 0x1a2c0378039099e 0x1e04360421f89a6) (w 0xe8401c86c90716 0xf341d581f48497 0x13ac27687811282 0x6dc1af82870a2a)))) (q (q (q (w 0x1a2c23c869d08e2 0x1334367863709a6 0x1b2426786c50c22 0x7d61c586c10072) (w 0x7d60fa824b09fd 0xdca125c2871091 0xdc62cb843d0252 0x130c0a08437012d)) (q (w 0x144439f88ad039e 0x1b1412584790d3a 0xdc436186c9099e 0x133436780391092) (w 0x7d429186c1043e 0x212426686cf0322 0xf9c1914039881a 0xc8c34541cf877e))) (q (q (w 0x7d4452873683eb 0x1a2c0e786cf050e 0x22ea0e7c525077e 0xbfc243851910de) (w 0x13941b283510b02 0x6160c2806e83eb 0x1ba10fc1090439 0x60403741298252)) (q (w 0xd7c19d88a68303 0xd9626187ab0497 0xa8c2a281bb0065 0x35c06882a9007e) (w 0x18421b8c0a704ca 0x4b444b43ab8042 0x84345412d88b6 0x11ae31582fa87bf))))) (q (q (q (q (w 0x11de22682a502e5 0x192c243c4d30c59 0x5e225cc0210646 0x5e62a582ed059e) (w 0x275c0bc88b71221 0x139415286c702e6 0x172c281806e82f3 0xaac0c7817885db)) (q (w 0x12e42d985b10622 0xad41c385c50586 0xc4615a87e502f3 0x171c26a8a890b95) (w 0x147c1c385c50622 0xb7415a81790ca6 0xc4628185ca82f3 0xb7421d842f05d9))) (q (q (w 0x5e416342ed8572 0xf5c23b85b282f3 0xec16e84391296 0xf5a163c179056a) (w 0x16cc15282ed055a 0x192a156c2b50042 0xe1c2e282ad058e 0x26da0bcc179056a)) (q (w 0x1e7428f82cf12aa 0xad416e81790ca6 0x126a0bcc3870b8a 0x21cc2e683c70a96) (w 0xc5c53942ad88c2 0x6ac22188f3055a 0x172c1fd88971192 0x16c415c82ab031e)))) (q (q (q (w 0x173c2e284d70b6a 0xb1e2e284db02f2 0x7a176c4db0b89 0xe541fb43178fa2) (w 0xaa40f3857f0ae6 0xaac0c78443054a 0x116c46481ab056a 0x10041fd83db112e)) (q (w 0x173c2d885cb0572 0xbb42e5846b02f2 0x5e42e782b9058e 0xd4446242c78b62) (w 0x13941e582ed8aca 0xae4267831086a3 0x66c1ac4311858e 0x16cc188815d095e))) (q (q (w 0xad415c815d0056 0x26da0cdc2c70b62 0xf6c47f4311817a 0x5fc21a85cb07f6) (w 0xc442a980d500aa 0x6ec22d83510ca6 0xaa43d181d1034e 0x842d982a5065e)) (q (w 0xae4155818f05ba 0x16c415a81070076 0x1bc16381790b9e 0x19c2ed41a78336) (w 0xec02a817f03e6 0x1bc16e843f020e 0xad40d3864b0336 0x133c20585ca8337)))))) (q (q (q (q (q (w 0x66c15a81a70c96 0x3ac196419b858e 0x252c2d982b5054a 0xb7401d819b0872) (w 0x17120d3c2b5090e 0x137426d85c70136 0xb745078a2b089a 0x66c15a803b031e)) (q (w 0x7a04dc1790b9e 0xc7c27c42a5814e 0x1134152822304ae 0xec0bc85cf013e) (w 0x5e418f85ce858f 0xc443a8839a8623 0xad401d822304ae 0x139c39388828623))) (q (q (w 0xa6c2e982ff0746 0xd2c18880a30152 0x30c2e282cd05a6 0x10ec03785030f2a) (w 0x26c2e582c707ae 0xaac0c782dd013e 0xffc0bc85cf0572 0x5fa04dc2b50336)) (q (w 0x1bc21d81f30f4e 0x10042ed81070fba 0xad401d82b905ba 0x26c0bc85cf0336) (w 0x88426f823e8137 0x1f0c04f808f06d6 0x16d43ca82d30fba 0x3bc2e5806f09ae)))) (q (q (q (w 0x26c32782b713d6 0xec15c82ab05ba 0x69c35b819b056a 0x1a43c886048077) (w 0xddc1c385cf05f6 0x26e037803b02b2 0xec0ac802b0b89 0xab2015c5b30136)) (q (w 0x10ac1da409b85b6 0xfd41f98425078e 0x26c20382eb05ce 0xfec22188f309fa) (w 0x7cc0bf84350b96 0x284c06b85db00aa 0x41c082818f05ba 0x16d41c385cf06ee))) (q (q (w 0x16c4155802b0366 0x26e2d9803b02b2 0x29c31682390441 0x26c04f860504d2) (w 0x6cc2da83870b9e 0xae2d9802b020a 0xae01583890c95 0x16d44c8838b0b9d)) (q (w 0x26e26985c7099a 0xac2e280ef0c96 0x26c2f4402b8b66 0xc0c184830d0042) (w 0x171a015c5b30056 0x135c2da84df04d2 0x7e00f83870b9e 0x171a015c02b0b8a))))) (q (q (q (q (w 0x334062409b89ba 0x31607b83248187 0x5b2048c2b10121 0x12042c740cd837a) (w 0x41627289d681df 0xee2083c2d50665 0xfec180415988aa 0x5e621f806e82db)) (q (w 0x1ba0bfc1ef00dd 0x10f403741238246 0x69e21d806e8337 0x1ba0d9c43100dd) (w 0x7cc03741bd886a 0x7ae0f5806e83df 0x1ba036c06d00dd 0x49c037406b80d6))) (q (q (w 0x7ce11c806e824f 0x1ba0a5c14b00dd 0x494037414d829a 0x4ae095806e824b) (w 0x1ba0a8c15100dd 0x5f403742398b2e 0x1be0bd806e82fb 0x173a0aec15d047d)) (q (w 0x4a420c417b870e 0x207c2da423f834e 0xac618b802a855b 0x99c3e5417b82f6) (w 0x4144fa8986856b 0x176c0fe86030b6a 0x84410a81ab063a 0x99c15a858d1426)))) (q (q (q (w 0xac16e818f0556 0xa54152817b0b8a 0xac42e7417b8056 0x21bc076417b82f6) (w 0x8040e1836481db 0x16d20d5c22d0462 0x2642e241fd89aa 0xb740de809b003e)) (q (w 0x224447f409b83fa 0x14c41c2850d06ce 0x1ca416780bd0e5a 0x18642ef41fd87f6) (w 0xb3c47f834506ce 0x12cc043422d8c9a 0x11744ba85a905fe 0x7cc17888fb045a))) (q (q (w 0x57c0fe85c70306 0x63c15582cf10d6 0x26c2e583fb02f6 0x26e00f85c50056) (w 0x1b1c343856b0af1 0x35405b8161116e 0x17141558a150fba 0x1a401584e5003e)) (q (w 0x44a0c7c41f0136 0x2104326810712ea 0xde40c785cb07f6 0xac155825100d2) (w 0x16c404d801f0b8a 0x2f43e1809a8227 0x6aa04dc01f0b8a 0x1394143835f0d8e)))))))) (q (q (q (q (q (q (w 0x16c404d8112831f 0x1f7443e80d48137 0xc4c034810f142a 0x172c167850305e2) (w 0x1a41ff82ab09ba 0xec0bd809b047e 0x43e00f85c505ba 0xdd426a83a10559)) (q (w 0x172c04f80e9089a 0x43c2e3834105c2 0x7c2e2809b047e 0xac16e803b02f6) (w 0x9944ff8370803f 0xee35c802b814e 0xf341f684590aa9 0x8a04dc4e50752))) (q (q (w 0xd1c54140e98b2a 0x30414d85a10b2a 0x1e2a087c06300b6 0x131405e85310842) (w 0x10c02380d28227 0x11e12b82248087 0x4ae0d9812b0589 0x20aa0bdc1c30325)) (q (w 0x8820d5c479113e 0x97c31f41fd8252 0xe0c19a8380847f 0x23424584a484a3) (w 0x6e614481b8811b 0x1c8c40584b10805 0x13941fd88010a22 0x67c091818484bf)))) (q (q (q (w 0x12f2026c14d009a 0x5360d3846902fe 0x57c17881550459 0xfec167818310d6) (w 0x1bc41a0869882ff 0x136026817c852b 0x7400c8013003d 0xd9c23389128027)) (q (w 0x87200cc7090992 0x760f982790246 0x59a091ca2505fd 0xe4c34941678a0e) (w 0xa961cb88ea84f3 0x187a155c2a90546 0x4d4410403b8076 0x4c1ad8014855b))) (q (q (w 0x147c0d381290642 0xac60788322802b 0x34215bc1c31261 0x70611380050382) (w 0x1d2414081df0a51 0x26f40fd82a30552 0xa1402042b98396 0x2f42248117030e)) (q (w 0x15a40038534830f 0x17609f805c800f 0x158a09fc5571085 0x157409042c588de) (w 0x2d63e280b5019e 0x1dba046c4a90119 0xcaa030c0610ffa 0x59c06842c78142))))) (q (q (q (q (w 0x153a0b3c1fb11ee 0xac30d406780ce 0xac30942cd8d62 0xeec00942d58d42) (w 0xbae136832885bb 0x72c3a4825902cd 0x4400b801e82cf 0x1f4c34640118036)) (q (w 0x14015860a802f 0x74402a806e8037 0xc0e35f878a8603 0x182a14cc45f0531) (w 0x14c14c430985d6 0x1a40b787dc861b 0xc463e6869482df 0x6a40df86bb0d0d))) (q (q (w 0x26e415387fd0486 0x1f740f187db0fe2 0x22dc0fa80ec8487 0xf342418514862f) (w 0xc8626f8696863f 0x135c382826501d6 0x135c38242658c3a 0x9961c48264864b)) (q (w 0x7a194c1b3082d 0xe1c36c406b80d6 0xcbe13785c0865b 0x67a199c02f0581) (w 0x44238419f8022 0xd2e008848e868b 0x81a148c0110521 0x440d742078022)))) (q (q (q (w 0x7c600881f0835f 0x132149c0110525 0x3340b540118022 0xe1c369404d8272) (w 0x5f40ad818482d7 0x11e4156844082b7 0xcac2d04185859e 0x11fc1e8880a855b)) (q (w 0xd461d3861c8657 0xe441e885bb0761 0x13c1678a21073e 0x59437786cb0d6a) (w 0x1c1413286cb0e06 0xd6e18e877686b3 0xd6a1b2c58110fd 0xd441b2435b89ca))) (q (q (w 0x1c141ac86b506b6 0x1bf41ac832b0dfa 0xd4613286cb0e0a 0x131c385871d0c39) (w 0x1bbc1678479084a 0x1bf4382870302ca 0x1d441acc2650d96 0x1fc21a8c3510e0a)) (q (w 0xd620eac1d5026e 0x1a5a138c35104e2 0x136413286cb0662 0x66406b427184e2) (w 0x1f5405b80a70796 0x1a5c35a8a010333 0x99436587d5017a 0x2792198c6d90c3a)))))) (q (q (q (q (q (w 0x24a43fc815706ba 0x3dc1b180c503de 0xf6406b85ff00aa 0x1f5405e869709b2) (w 0x14941df861d014e 0x1c0c0b282710662 0x14602882650d96 0xa8c23a850700fd)) (q (w 0x1ad430e80a708c6 0xf4031805b04ce 0x14602882650d96 0x180c14b807b06f9) (w 0x34434b80b301ee 0x1b2c30e80a713c6 0x1c1401e8a5b04ca 0xf6198827100a2))) (q (q (w 0x67a028c05f08e9 0x5d4346407b81c2 0x1d7437640e18da6 0x5961c5803c82af) (w 0xfc201cc0390d99 0xea4187419f8982 0x994206803c84e3 0x1ae036806a84cb)) (q (w 0x1882036c1a504c9 0x133413280bd0faa 0x182a036c03d00da 0x99434680050332) (w 0x594036803d1256 0x3a201ec03d09a6 0x70c214406d8966 0xd0c3b2841c82cb)))) (q (q (q (w 0xb3c0a6812508d2 0x15d40c98302824b 0x14c0a6c227000a 0xa8c0d081bb0502) (w 0x6660e582a90ef2 0x14fc3a9885b060d 0x26f40a64265850e 0x964132870100a6)) (q (w 0x5360e5819904c6 0x89c00280a703c1 0xae407587008333 0x28c0298475132e) (w 0x7ec0b388f70152 0x5360a68227000a 0x59e23f83cd0a1d 0xf342cd83190221))) (q (q (w 0x1d7c3ae887f0a26 0xb343cf83530f02 0x4440bb86f28223 0xc742894111829a) (w 0x11e43c0875d012e 0x25e08d802b0c36 0x1af408dc02b0c41 0x25e0888097029b)) (q (w 0xb52088c2610c25 0x78c0584097812e 0x1bc204bc09702de 0xeac30f40b189a2) (w 0x13844b9809682df 0xd1c3c34097807a 0x136c1de41778596 0x9861c380968397))))) (q (q (q (q (w 0x98434e802b0c21 0x9961c3861084c3 0xcf41fc82df1015 0x1d442c981590942) (w 0x1ddc3c188b7020a 0x13943f6826713a2 0x16c031803282b3 0x3f4213403381ae)) (q (w 0x43c17840fd884a 0xee010803a821f 0x14d214bc03d04c2 0x1c1a15cc5691472) (w 0x127c17942d58042 0xecc17e88d10182 0x164c2d285750666 0x115c13389d1020a))) (q (q (w 0x1ba216fc455089e 0x16b416f86f30652 0x113422781ff0212 0x163415a8211042a) (w 0xb7e11f83eb04ce 0x21ec3f881bf134d 0x34c05b82b90aea 0x1a419782e1096a)) (q (w 0x34e11f82df110e 0x24341cc88550e11 0x11541bd84c70992 0x99c2c682b50422) (w 0xfac14b80d3059e 0x187a069c261012e 0x98406980a70042 0x33c07441bf807a)))) (q (q (w 0x16842fe82ee81d3 0xb7e2d182b98ae2 0xbc20acc93902b1 0xde44ae82cb068e) (w 0xd3422a808c8597 0x1a416f82b909d2 0x3042dc408d82ee 0x261427383b30596)) (w 0x2424227880d0576 0x56431042bb84ce 0x98406981bf014e 0x1a7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,558512881160347676),(2,1491011),(3,982955222011022847953982242820),(6,17047003262),(7,1117020816129425449),(8,574460400068223070638363279400),(9,14631420108),(10,631422266265797937140041416744),(11,1008906380478169141),(12,255044061059634071797093539881),(13,12214255669),(14,1139511322648936488),(15,9798992004),(16,16979533911),(17,1459221259547115524),(19,2089259044850959498295408773619730),(20,3390080793744088858916265813238012480088752133),(21,4429619229),(24,8892267504412428337297),(25,2435240462847448547348),(26,8560320669084906791044),(27,12684501033),(28,136903559970902),(29,68177841807413),(30,983093),(32,297271663958261782),(33,4764893191),(35,828752501322260532),(37,855785096552194183),(38,572013780679335944),(39,572019281996030039),(40,14942159947176888836102),(41,450567),(43,1476534279),(44,136354945024120),(46,56628070391815),(48,391843407372558341),(50,2751627281),(51,277318517883936931957121892361),(53,80274080735272),(54,30226355539122814172856324),(55,6789194543930004275240),(56,572019281996062765),(57,8214690364031415881905781967536172),(59,69823417999389),(60,1153060607929049209),(61,120408201592987),(62,69823015346224),(63,222109872152620),(64,1148541614803345562),(65,110621398517234025747955790),(66,5030433766649328198130347639971889),(67,180241),(68,828762947890700311),(69,4686036006804967432240),(70,171523084407751980103174195761498179125252),(72,3505268729207736336405),(73,1148557008300810281),(75,16107962421),(76,1044962115666501687),(77,21104030014089764776072785625663094828),(78,84672462872628),(85,5639193238710747512046143391571986),(86,10000425012),(87,10000310324),(88,1035945570361876582),(90,247607957162475754192420134933),(95,47832917008403),(96,218257487446025),(97,100615448461398),(98,1153045214430617745),(99,55010810702357346715615273),(101,69825297080375),(102,69825900978223),(105,139654083780661),(108,69827377520690),(109,567510184340676663),(110,55531847393350),(111,1135011021490184339),(112,69521499588911158178611287),(113,68727664943149),(114,140204713058509),(115,1035883996099551272),(116,15052993562594181816324),(117,8523317303),(118,314473646348316744244521140240),(119,314474553079813667132507963450),(120,139104396026081),(121,14429438019),(122,572017632728301606),(124,69822679760918),(125,1139538264442904628),(126,272377942098461814094416937000),(127,69827377602630),(128,69825498636367),(129,6308945939),(130,69827377463343),(131,572025879065714767),(134,463926289976598566),(135,279804675344760570880618676242),(136,67704531934426038616719426),(137,463925193283657781),(138,4058747614811174461495),(139,34154589622054274065416198),(140,486444291670253573),(141,139646432985141),(142,10773132750418941878276),(143,10773348923201055662084),(144,88255274414892394825711620),(145,34155475169369098711154737),(146,633898146455067151786696171560),(147,90718635196456),(148,125905154768936),(149,127008962027560),(150,563017030543646797),(151,125906430500916),(152,125351036887080),(153,572013234279079976),(159,255045269948506142985806823428),(160,572013781216280623),(161,2089251614792761488838055633764356),(162,10846928735012546469894),(163,10847144907794660253702),(164,10847144912193109417990),(165,100617059360808),(166,17046683701),(167,68726255132717),(168,100616522227752),(169,1116992771199787049),(170,56630687965263),(171,1080990361252012126),(173,574473698252265859756737200168),(174,136351858475049),(175,6778568709),(176,8523210793),(177,1134989028707237940),(178,499956190064197679),(179,572024230469443663),(180,2271845297125312637813121448296452),(181,126458266435680),(182,6913040391),(183,117656066662428),(184,11073888297),(185,69827377856572),(186,572019281995948087),(187,62128246087721),(188,136905372803112),(189,33551454891329966674599942),(190,8560118009300832780328),(191,311998672964313385240023810102),(192,8560118003803140194344),(193,3800470679780835377161),(194,55617339782629799469310039),(195,4169428079253163270173),(196,136904230830134),(197,4648863265240792809516),(198,16912982191),(199,38388006963242143821783062),(200,12684615735),(201,30829748429675369062522886),(202,69826370822199),(203,1144031958868131895),(204,572010482681421853),(205,136904835899432),(206,572019281995743291),(207,37480279499791652300013596),(210,69824827285557),(211,132506789388328),(213,21104009731681974697585706963317424172),(215,12819341489),(216,101166680801332),(217,128108608659496),(218,4685981958110806786071),(220,69827377815599),(222,132506789404712),(224,218256749535252),(226,30240126828564),(227,56629546967087),(228,68725651234869),(229,14429241398),(230,8191183131675536392342),(231,9335137992516650319958),(234,62126098341929),(237,15053106176229332672578),(238,8388976657),(240,4685909880173655990292),(242,180229),(244,572019281996062807),(245,132503030849576),(247,132503030603816),(248,132503634845841),(249,101717106917416),(250,4686035998007196401681),(251,1328598175904317446),(252,56628540153892),(254,1031425479670136872),(257,4685909880173656088605),(258,67),(259,1153060607593136180),(260,2435244962597644181510),(267,563012082607071261),(268,47283429613597),(269,8388976681),(270,103366442385460),(271,103366441467941),(272,101166076821556),(273,103365100077108),(274,846777896022474804),(277,33539064520742),(278,2555860939762476887834575279505412),(281,8560329651539981877303),(282,828762948495523990),(284,136901613223976),(285,69827377618952),(286,136351858475061),(287,68723436593172),(288,563009333156831302),(289,4169261427923330678790),(290,33539064520726),(291,314474552415622775944354701358),(292,572025878663061551),(293,2576168110887034289502884068704300),(294,255046175904965059464917041156),(295,68177841807427),(296,47834259382294),(297,12281757763),(298,572025879535558743),(303,2576175535807149991655368607350828),(304,16106831925),(306,15100198940),(308,69825498374173),(312,309514329703916438250955587628),(313,21104030014089462360082879540281950254),(314,37478951172067865758367772),(315,139100906020916),(316,53882311630898),(317,3006759),(318,572025879736582199),(325,67625804152854),(326,7895778489427089432662),(327,1769950940997263366),(328,12819292332),(329,1153061708514320556),(330,9298194941127789568041),(331,16107143221),(332,1823994136659992582),(333,1842008532686258180),(335,56631627317295),(336,68727664525357),(338,14905424128999980195889),(341,1819509781372043319),(342,222855504085979453023397847058),(344,1139543211977130039),(346,68725651185684),(347,33549831559837081724575750),(348,2028463815869253021847746982772740),(349,2535581005434256410916527530016786),(350,1783495275319754793),(352,1459221259950268420),(354,9408979014206778736845),(355,14647106643979600633877),(356,8560329651540653170743),(358,16107044917),(362,1143983582907146327),(363,21103786600412696970192212868498522151),(364,2555860942179922658157416654684178),(365,892973),(366,139103053660364),(369,123315045723610899588677698),(370,423386199232225349),(373,68725986836509),(374,2576175541549400078886666020175916),(378,4686036006804967317570),(379,38386604803505514734755869),(381,1026874047126208553),(383,1837518131225526338),(384,6789149506826500636681),(386,3691372566),(388,819723858168266806),(389,8523726907),(390,222655534260253),(392,1080963974516449334),(394,38388006963242141473030204),(395,21104030036377219028752594538399629352),(397,4686036000755170132021),(399,572013784035090494),(400,136353871233078),(401,1139536065151549495),(402,136353871282296),(403,9335137996365679403184),(404,1062976521021718568),(405,572025879736803407),(406,136353871233120),(411,21103786568223535681188226921339600900),(412,1031427681042202664),(415,69826572378191),(416,56630687752233),(418,139100905914420),(420,572025878662889525),(421,9408979020803647176756),(423,62128917159965),(426,123709420404822),(427,1135039063399170237),(431,69827176546359),(432,88859811125191751070040070),(438,1751949738842415122),(439,163423802734129352690551111686),(441,8560320677882342178868),(445,51133398310982),(454,4686036000755170074677),(455,53332153065494),(458,68725852823612),(459,55531914272813),(462,12281626691),(466,18777313049618029778230659852965822468),(469,139102583201820),(470,25994524856640257776566276),(490,69826370789398),(494,1148557009375502524),(495,1139528365683712054),(498,68727060545581),(499,1148557009375502556),(500,3556950021),(503,563017030140936269),(510,224307217989731),(519,563012082606833700),(520,139652406165600),(521,139652406165558),(522,138546787385430),(525,507949),(534,963839047318118486),(537,4685981960860659916841),(539,279807395833728110513388732462),(545,6913040431),(546,1787985682753929225),(547,9371765713852779126825),(548,56630687752199),(549,68726725271643),(552,8214690355266556165292224770646037),(553,36288044916758),(558,6789226047682825166935),(566,8389402701),(569,1134976933408022583),(570,1823994134176776196),(574,6510272591),(584,1080932088410931287),(585,213859239911468),(586,9445881516150320775343),(587,490925348289355796),(588,572025875709927444),(589,213858904293420),(597,572019281459019824),(601,1842020080779714564),(603,62128782958640),(605,319495),(625,6510190600),(632,1139532216121892960),(633,1139536064412590180),(637,136901412257846),(638,55531914666061),(641,56630687858729),(643,3557138452),(644,563009331076177940),(645,138555176222816),(652,224858516987950),(659,68727060373533),(662,6715186868708939849782),(663,1751936540138848260),(664,47834259308599),(665,216057927548972),(666,1787965337157812228),(667,117653515968553),(668,14646976032994075500562),(669,88859848212345678522023942),(670,138555176239228),(672,8855464076159572877366),(673,11602063208965356537582268313438129225460236009516),(675,3350799),(676,3252501),(677,8523595835),(678,68726724984883),(680,3252503),(681,53332421566486),(682,27203708975714514577506348),(684,88255274419400942389723140),(685,47832446869511),(687,3252517),(690,69827176439887),(694,68727060406313),(695,3350823),(698,217707194990636),(699,1805992933833932866),(700,222105241501740),(704,1824007332343414850),(705,1801492083522560018),(706,1837518131762454546),(707,19949194611137382822494212),(708,563017031214538822),(709,117656133484605),(710,68726724927508),(713,3318085),(716,103366442131508),(718,14647012062339306545173),(719,8389042221),(720,1783474935697080386),(723,1148557009375043636),(725,314463066550303664258165030916),(726,54979138486301),(735,103366442246196),(737,14647831753209508339741),(746,572019281995685910),(747,2751627269),(752,131398552559703),(769,1148550411231920273),(780,123616465476733269268643844),(794,1823994134915096582),(797,69825901289527),(806,6912925715),(808,56628540219439),(818,712711),(825,633902377325933420680353079318),(835,30829748465705265861550086),(851,1548336),(859,1116972980930379896),(861,255035597508832471487120293892),(863,1787965339640979460),(867,68727664844845),(892,4095641094161963606038),(893,12281954406),(902,69827377741886),(905,56631157776406),(916,60480052543575),(918,391851654649405462),(921,139095805009961),(922,16711139414),(927,69825498669118),(928,140204712927420),(930,30527812185732234109681670),(932,32989040254996),(933,7583809577),(934,69826572116009),(936,69827377725500),(937,8523276336),(938,69822679760934),(942,7584096350),(943,69826572460119),(945,277332120254960645426268094510),(947,8389001245),(952,1153061708514320559),(953,8523317307),(954,68725986951197),(955,68727664902197),(960,7584096348),(963,5369282601),(966,72542264363739312596639814),(967,563000534513369133),(968,3557007368),(973,88255311515560969450618884),(978,1143993478645817425),(991,8389492795),(992,47833453879334),(993,335894),(995,1564732),(996,7583793169),(1003,69825498677335),(1004,6510329873),(1005,7583793193),(1006,335892),(1008,55528894308390),(1012,76473745654672370307825840),(1014,563017031214342189),(1016,3221561382),(1019,495452589698629654),(1023,60480052568102),(1024,314470321470415540720478142508),(1026,572019281996062758),(1030,563017031214735420),(1033,140754468741308),(1036,1153060609002873020),(1039,69827377856604),(1040,60480052453414),(1048,69827377872958),(1049,138550679412790),(1050,138553900974141),(1051,4685972948162437439538),(1052,2751700997),(1054,8389361709),(1055,572018182081609791),(1057,25994340335139282386731012),(1061,69825498669085),(1063,4161200147),(1064,47833453936695),(1065,38084705520614419095715906),(1067,56630687973398),(1068,572019281996062790),(1069,69822679752751),(1074,138553766846531),(1075,441397847553171511),(1077,68726255534157),(1079,69827176046639),(1082,59380540940324),(1088,13429788193594314162225),(1090,131953677287536),(1091,548905),(1092,19042574141505591390339090),(1093,8389361723),(1096,56631426277455),(1098,222105040134173),(1101,55531578957860),(1107,33854018585804027250196524),(1109,572024229395554366),(1113,16644751457),(1114,117656133484592),(1115,8523849787),(1117,8523218991),(1119,14610393316863330844738),(1120,8389091383),(1121,4161232925),(1125,222105442828317),(1128,69826371084375),(1129,69827377741879),(1130,68725987065885),(1132,855785096552431751),(1133,14942434710190102773826),(1134,572017629976780822),(1135,6510329935),(1139,8389115933),(1145,56631426293839),(1150,7248584771),(1151,2555860939762476901350322098241602),(1153,572024229798355023),(1154,68725651431484),(1158,62129319985231),(1159,572025879736918108),(1160,314465485176778215952195371052),(1162,68725987041367),(1163,68727060832333),(1164,5839020087),(1165,6510329933),(1166,16710942774),(1167,252559716987521837668862312452),(1173,136901412503606),(1174,16711139382),(1175,123153825849411),(1176,17531416839961858464342022),(1177,5839020054),(1180,5839020053),(1181,572017631654699070),(1182,1153061708313141311),(1186,4161085457),(1187,16711139430),(1188,572025879736934455),(1189,1139543212447015076),(1190,47832917008437),(1191,5838921736),(1192,572025878663061559),(1198,29017651170515662687191068),(1203,14610258207774461231170),(1204,13503521126143398363185),(1206,572025879736934462),(1207,454892702644117512),(1209,17114792160),(1210,69825901322327),(1215,8389115963),(1217,88859848212345678522023959),(1219,33853944789819433645621292),(1224,69825498636343),(1227,222105442885678),(1230,10773132750418941878293),(1234,8523309085),(1239,118478530806414892184436742),(1241,55528357437448),(1244,3221561380),(1246,7583752239),(1249,8120967255),(1251,572024230469156911),(1258,6510190621),(1264,1116993323036344440),(1265,5838921748),(1268,1139543212245655772),(1270,572024230469533743),(1272,9408956494009484279928),(1280,136351723798648),(1282,69826572509201),(1288,19949526765134444174032900),(1289,163857),(1290,5838807047),(1296,572019281996005463),(1302,55528357437445),(1304,222109872128044),(1307,12281954332),(1309,222109872562236),(1310,123707272921142),(1312,16644833367),(1320,69825095983126),(1321,1139547611097530597),(1328,140199947190326),(1330,139650258681958),(1331,5838921769),(1333,222108932603959),(1335,508963389520404559),(1336,3020234781),(1339,10847149437785720930344),(1341,572019281995980887),(1343,34155475169369098711130141),(1344,1819516375556014109),(1345,1459221260218761286),(1348,1153061699252314167),(1350,1842008535035191302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x56634883290d1d 0x113407383290261 0x130c084880d09ea 0xa5c1338211042a) (w 0x4c626a861681cf 0x39e06980e7014e 0xe0426584b307f9 0x2342738367072a)) (q (w 0x26e44b7820d0416 0x28c0548069110e 0x141407387dd03c6 0x23614b826101a6) (w 0xdec263890d12b9 0x163415a821108aa 0x2572073c267059e 0xe54482847b0b12))) (q (q (w 0x1c4c42b87f70516 0x33c03641bf859e 0x142422785ac80db 0x2a407440cf814e) (w 0x2ec15d80e7151a 0x99c067860d037e 0x25c1f582cf0c9a 0x33e046829704c2)) (q (w 0x128c0e480271041 0x9041bd87ed093e 0xd3400c885309ce 0x221c28181770f0e) (w 0x234167864d019e 0x9840698505052e 0x9e166809707d6 0x20042aa81c71061)))) (q (q (q (w 0x41c4ba80ff0932 0x97a046c23f059e 0xae426481c90f1e 0x29c222861912ba) (w 0x2342d082ff0152 0xb3c083897501fe 0x66430b40978c9a 0x4cc2fb40cf8da6)) (q (w 0x5f409a875481a7 0x42450980d303de 0x34e0de81fb038a 0x34c05381330c25) (w 0x9c27080cf047a 0x185a067c01b007a 0xac436640d38432 0x6c01380cf070e))) (q (q (w 0x1bcc26b86c4819f 0x3a626b811a81cf 0x3a407fc02b02dd 0x135c34d40e9807a) (w 0x14074411b8d16 0xac30b40cf819e 0xeb417740e98d52 0x89c0e5417781aa)) (q (w 0x3fc01e40cf819e 0x1b32067c0cf0d3a 0x33a07fc70709ae 0x34a067c03d0076) (w 0x14dc26d80cf110e 0xee01e803b019e 0x33e01d80050719 0x20e2ec88bf0105))))) (q (q (q (q (w 0x5e01d80cf002d 0x1b02067c39d0691 0x5c06780d389be 0x137436940178076) (w 0x6c1c6803a819f 0x10c177401b800a 0x7fc20280c10e8a 0x84410a8575130e)) (q (w 0x1ddc18e81050932 0x10e133875109ca 0xe1c0ccc4dd0d89 0x1a3200bc0170036) (w 0x33a00dc0050692 0x24bc0d2801b0692 0x11442cf807e8037 0xc7418d82830086))) (q (q (w 0x13943bb82670ea2 0x10c12980048087 0x5c24e801b07d6 0x188200bc03b004e) (w 0x135c36e401b89ae 0x5c0a6403b8d82 0x15d200bc0e909aa 0x1d240d482590382)) (q (w 0x10e0fd8141038a 0xfec3ff8837054d 0x157c2bf855903ce 0x33e2ba85331262) (w 0x33a066c0cd1175 0x210c12c81ff012a 0x3440218a130066 0x35c031805b0a0e)))) (q (q (q (w 0x184a019c205019a 0x12740194043870e 0x2842019c017004e 0x28c05480eb00a6) (w 0x164c1604095819a 0x1fc2718177049a 0xaa415180670506 0x25406680a30152)) (q (w 0xb4c0b68022819f 0x15d42c984750182 0x33c12c89970183 0x33e06680a30152) (w 0x14ec21382e9107d 0x16c1478567028a 0x3a409f80d481d3 0xaa40d0820f098e))) (q (q (w 0x25406782630836 0x183406680a30152 0xb4c0114095814e 0x934067c59308ea) (w 0xa24141807f00ce 0x15e2074c2a30552 0x96406680c18182 0x29c0218610819b)) (q (w 0x127400b8033012a 0x6c3084033804e 0x256019802b0037 0xcc04a80f30d39) (w 0x25601086da8067 0xa079c3df0d31 0x23601e802b011a 0x215a066c0cd01d1)))))) (q (q (q (q (q (w 0x83c43a84c900da 0x98c16d82a90342 0xb3c054864d019a 0x8a046c49d011a) (w 0x1584297859300b6 0x11415b40238aba 0x1324394842910ae 0xb3c08f8213098e)) (q (w 0xfa40d48142808b 0x193405e81c50e92 0xadc21440cd847e 0x84c13784c70e52) (w 0x18c177802f042a 0x611f82cf0002 0x11413784970a11 0x3340bf80010046))) (q (q (w 0x632682cf047e 0x1274000802b0005 0xb62000c08d007a 0x1fdc0e383671122) (w 0x253408985310e26 0xae32682cf017a 0xd9c19d816505b1 0x1c4c42b87f7098a)) (q (w 0x26ba017c64d059e 0xbc05d806d051e 0x23400080a90056 0x1222000c2cf093a) (w 0x15bc49885df0932 0x10a44c1823f0386 0x93c49989390e52 0xbe400482b31232)))) (q (q (q (w 0x127401982cf0002 0x601e8017004e 0x1f8406740098fba 0x1a444386bb0af2) (w 0x1dca015c0a30152 0x7644dc403384b2 0x134019802b0216 0x29c00d402b80d2)) (q (w 0x400b80090056 0x25c3c880028013 0xc4c00c80690796 0x1e1c0aa88870a06) (w 0x1b200cc03d059e 0xbc3ee80a9045a 0x1e1c0aa83130032 0x221c00482cf0a06))) (q (q (w 0x9c24e80170002 0x236c46f85808003 0x150a004c9d51096 0xb7200bc4e51222) (w 0xc7400b40198782 0x5cc3a881050506 0xfc06b4017862a 0x135c361402781a2)) (q (w 0x135c380402b8dd2 0xa2407a402f8d92 0x142019c4850272 0x34406b8027016e) (w 0xf607886c8804f 0x1cfc077809b103d 0xb8a01fc8310e1a 0x5ac36240458752))))) (q (q (q (q (w 0x1460988620809b 0x1842031c2eb0035 0x1dc400c408d85d6 0x146c1ee83e7068a) (w 0x11cc07f40978d9e 0x26c26f86988137 0x67413a409b8d9a 0xa1c13480eb0266)) (q (w 0x154c16c40a38002 0x214414281150c9a 0x29e05e838f059e 0x105404dc9c30135) (w 0x18ec11980b08153 0x2a41438377034e 0x2c40d98098819b 0xddc06686ff0baa))) (q (q (w 0x2c2066c0a9017a 0x1b6c28f84d51512 0x1c1c05483770136 0x61c0b7409b819a) (w 0x2c2067c3770d72 0x26c37f80cf09aa 0x2a41bb80cd0e0e 0x91402483368137)) (q (w 0x2144427823108fe 0xa1c1ea807d14a2 0x1860f18061017a 0x2a405e87c30135) (w 0x3440a8808880fb 0x95c04f81630546 0x3cc0f9833903fa 0x4054837700fa)))) (q (q (q (w 0x354016806c8137 0x1a428187dd059e 0x1374058809b005b 0x2a41bb807d01e6) (w 0x252a036c6b907fe 0x403ec129034e 0x1944051861a8137 0xa1c09982a70836)) (q (w 0x89c00280770086 0x2a0c2c98a808087 0x29fc25b833503ae 0xe4400d80a9869e) (w 0x143c083530eba 0x1044010802f044e 0x26c26b83ff0086 0x232c51d404380da))) (q (q (w 0x12ac30581d70012 0x1a54002835307e6 0x3341c3868c819b 0x26c26f80210236) (w 0x1b2021c06d0086 0x184203ec00100fa 0x1e041f983910152 0x26e010869d06a6)) (q (w 0x8434e80770755 0x4c06285f48153 0xb1412b80790f92 0x2a436787410a3a) (w 0xffc04d86c109e2 0x1b403e80210d92 0x22406840798086 0xd1404f814b0546))))))) (q (q (q (q (q (q (w 0x7cc19c81fd04ae 0x1b4021807901e6 0x4f430b40438002 0x1f743e18203016a) (w 0x1e61ff8001110e 0x221c3ee80b50f85 0x1e4379813d0002 0x232c518407987fe)) (q (w 0x584443800914e2 0x1f426f860a80fb 0x10c26b84db00f2 0x135c26d80790826) (w 0x1dc30940798086 0x30204dc8870113 0x184c41c8a71134a 0x1a43ee80d5011e))) (q (q (w 0x1b4c26b86dd110e 0x1b4c019838709b6 0x1e41c384db0dba 0x1842019c4d70086) (w 0x1b4021802100fa 0x8401980970066 0x1b2203cc00100da 0x8402180790e66)) (q (w 0xf203cc03300da 0x1e436080430e9a 0x1f603680210066 0xf403e80930d9d) (w 0x1b401080790d82 0x90a03ec0430066 0x1a743ee80a100ba 0x1374058861103c6)))) (q (q (q (w 0x1b0401e807d01e6 0x84021803300f2 0x4111403380da 0xf404f81e0807b) (w 0xe2434b861d0322 0xcc09484df000a 0xe2401983250002 0xf60198389065a)) (q (w 0x644000821f03f1 0x135c382822702ba 0xf401984db0dde 0x1a5a01ec0330642) (w 0xdc11140438ea6 0x43ee809f02e2 0xf61c4803c806f 0x2b40f580110d6d))) (q (q (w 0x69c097834504ee 0x1bf40f9833903fa 0x4a44c8804f0d2e 0xb2434b40118002) (w 0x4437784dd0366 0xd144f081cc8023 0x7cc19c80f7025e 0x5d42ff83c30d2e)) (q (w 0x1bf43778a051442 0x13e00083bf13d2 0x64400081290445 0x21202ec4dd0d2e) (w 0xa9c01a86b700ea 0x4ac094805d015a 0x17fc07b81b301f6 0x137434b8287010e))))) (q (q (q (q (w 0x41df89e90dfa 0x13c26e8697017a 0xf436580110db2 0x22ca008c0330e06) (w 0xb3c3394035807a 0x1a5c26a80bd0dde 0x147416284d913e2 0x1c1401a86d9077e)) (q (w 0x1c0c01e86cb0022 0x3c436c40118066 0x13e0198703006a 0x129c0d581ad0fb5) (w 0x1bbc5108479079e 0x78c35a83ff09ba 0x824154405d867e 0x1fc430e813b01a2))) (q (q (w 0x17434b80bd03aa 0x78c01e86cb0d6a 0xcc008804f0dfa 0x174049870480bb) (w 0xd436c804f0dfa 0x4601987030022 0xbc409a80550301 0x264429e40338f82)) (q (w 0xe426986990a16 0x1a6201ac011007a 0x66c529404f89a6 0x2884167878c80ab) (w 0x1761e581570796 0x134c02e80e10dad 0xf401c84cf00aa 0x17601a80110716)))) (q (q (q (w 0x1b600082771031 0x17bc1a181f10979 0x1d61a087d907e6 0xf2c03a8a670d21) (w 0x1b4c1a0868c80eb 0x10e4269806d00ea 0xe2c26784650a42 0x1d6269869480db)) (q (w 0x55c1e58a210682 0x62203cc4cf0796 0x1b403c86d30682 0xf401c84cf00ba) (w 0x17601a80110716 0x133426984470de5 0xca02ac4cf00aa 0x66c266870106a6))) (q (q (w 0x1541a081290472 0x1744968001059e 0x4401e8039006a 0xcc26686dc8067) (w 0x251c008805d0716 0x18a008c01100ba 0xce0088227000a 0xa840fa897f01d9)) (q (w 0x89c0028287054e 0x88201ac01109ca 0x240c01a4039815a 0x22201ec01109ca) (w 0xf601e8227000a 0x4427285650069 0x15626d86d2806b 0xa3201ac03d006a)))))) (q (q (q (q (q (w 0x1b043628329089a 0x44094803d006a 0xc5c15340358002 0x1414382a11156) (w 0xea01ec4e5044e 0x185a019c0350066 0xd4c3ba894909b6 0x252402a40358022)) (q (w 0x1b0201ac011006a 0xcc0088035085a 0xd4c3ba801a806b 0x4401980350076) (w 0x18ec04c86d28067 0x444a886d7034e 0x16c00385a0806b 0x11b423e80d503ca))) (q (q (w 0x154c1138005014e 0xcc0088035017a 0x135406d86d2800f 0xcc01a80070dba) (w 0x160428c8a6a800f 0x161c1b4825103b6 0x245c06a81e50ab6 0x1417580d1137a)) (q (w 0x405e8553044e 0x1c0198011006b 0x14c31a8a6a8077 0x1430989e304da) (w 0xec0088033044e 0x180c2fa4007800e 0x20f41d083870d9e 0x1674509403383ba)))) (q (q (q (w 0x15d42be81e7010e 0xa1c14080330926 0x9b43b382a30376 0x44113800504ca) (w 0xbc03b861a8067 0x1c11380050066 0x804168817a8067 0x3e439682a10462)) (q (w 0x139431d828706be 0x15341b0403b817a 0x14c03381f705b6 0x1d9c05080d5060a) (w 0x1402889e304da 0xfac06d80bd044e 0x1c01980110076 0x113419488348067))) (q (q (w 0x11fc2e483d30896 0xd7c4b689c70a32 0x1394143827d11a6 0x4008812909de) (w 0x9b41868a6a80ab 0x1402a801b00b7 0x1561f58011044e 0x4401d80db00a1)) (q (w 0x1402d83eb00aa 0x1c0198011044e 0xce0008038800f 0xa8c01cc26d0c39) (w 0x25fc11d88a680ab 0x4dc11480e71062 0x1f7406a80b5027a 0x89c002821b00d2))))) (q (q (q (q (w 0x92c469405b8002 0x1762728161116e 0x1354151800d008d 0x35404f80b50452) (w 0x86c02e80690fba 0x141ff805b083e 0x11e0008011044e 0x78c3b387530035)) (q (w 0x89c0ae8011008e 0x1e0038a67000e 0x11e22a83af103d 0x35a02dc00106dd) (w 0x1409e8231016a 0x41438069044e 0x18e2b0812080bb 0xe8c2b78a770ec5))) (q (q (w 0xfc423e8249008a 0x13941e5825507de 0x141848010808b 0xf2c3ae804480db) (w 0x1c036868c808b 0xebc16d898680db 0x22dc03cc75102e6 0x1b41c3868a80fb)) (q (w 0x21bc03e4085800e 0x182c27787671066 0x441ff849d09ca 0x1d441d3827280fb) (w 0x1d9c41981d7116e 0x182c023800509de 0x4403e8695067e 0xedc03d80808127)))) (q (q (q (w 0x9fc1f08015092a 0x443b388e703a2 0x135434881250c16 0x24c34d851f034e) (w 0x43a00ac00107d6 0x1efc2c483a70946 0x19340c584e91116 0x77c4738005059e)) (q (w 0x62a03dc76703ae 0x1ec0ac844d0f7e 0x1d9c47381df03ae 0x24c00a86950c16) (w 0x4409483eb07fe 0x1b400380850002 0x1b62938694802b 0x1a6c26a802d0d21))) (q (q (w 0x1ee00283ff00fa 0x1b203ec2c70fb9 0x54003860b00f6 0x239a00ac011010a) (w 0x1b6064823704fe 0x5f40c081af0095 0x12e000815103e6 0x1ee4b6827f11b1)) (q (w 0x1ec040c4d90d9d 0x69c26e86c50d92 0x7c0a883390096 0x137c09781290066) (w 0x1ee000801103e6 0x28da042c06d0c35 0x40f98617030a 0x1d9c18080d68127)))))))) (q (q (q (q (q (q (q (w 0x24a04bc00103e6 0x54403d808500da 0x12c0d3801109ba 0x7cc0978033003e) (w 0x12e00081290672 0x23c2a485510155 0x58445b80d50aea 0x403487dd0436)) (q (w 0x8c090406d8036 0x13442184bb05a6 0x23c03682eb1072 0x221c03487dd01aa) (w 0x137400883ff0002 0x8e00380150096 0x18d40e9814900c5 0x185c15481f71072))) (q (q (w 0x35401680b7106a 0x1a427787dd142a 0x259a016c001110e 0x221c46a807d13aa) (w 0xffc0168022809b 0x5402584dd0022 0x561c48007800e 0x8e00384cd032d)) (q (w 0x10641618357082d 0x8a016c01109de 0x8e40cd837304ae 0x54003868b0252) (w 0x17439a40238002 0x5434586c50046 0x5600384cf07fe 0x56c0f787a50ee9)))) (q (q (q (w 0x133436e8621031a 0xdcc267801109de 0x8e40cd81290716 0xb4011c001000e) (w 0x4a41b9825701d6 0x400382390336 0x14b40118310805b 0x441c5802d0d1a)) (q (w 0x1f0c011c007002a 0x1fa016c015017a 0xbfc28c82a30436 0x245423684850b02) (w 0x13ec27282551206 0x24ac2678691000a 0xb401180150022 0x134c0034011800e))) (q (q (w 0x410e40078022 0x5600082208023 0x2b2011c0010449 0x4057402d8002) (w 0x176000811c8097 0xd12031c0010361 0x429c406d8002 0x1f600085a680f7)) (q (w 0x9d2042c0011111 0x417d408f8002 0x2a600085988127 0xd2a04ec0010139) (w 0x410340ab8002 0x2be00085be815b 0xe9205ac0010f35 0x411c40c18002))))) (q (q (q (q (w 0x3260008126818b 0x72067c00103e5 0x44ce401d8002 0x38628587028003) (w 0x3a615782b30851 0x23cc065809110cd 0x23c06b84e307f6 0x1b9c03b80670266)) (q (w 0x213c42d81a3007a 0xa1c04982a70546 0x15dc2c14077800e 0x13f418f80cb10ce) (w 0x9a430a808f07f6 0x213c42d873f0266 0x24c07587530836 0x35a048c007050e))) (q (q (w 0x15f410481e700be 0x15d424d80b90d7e 0x216c0d1825b0082 0x10614387530546) (w 0x17e03b84ef0121 0xa9c144807300fd 0x1b1c2b281f501da 0x1ce272846d116e)) (q (w 0x101c20482bf00b9 0x2204465886f097e 0x275415382a30836 0x72a03bc5d10ac2) (w 0x232c154839707f6 0x2403b828900fe 0x17c34780730c16 0x260038093000a)))) (q (q (q (w 0x151c14d80290aed 0xdb42c285830afa 0x25a2014c0070126 0x219c1fd814704f6) (w 0x65406585650052 0x68c04784ed0456 0x213c42d873f0172 0xa9c02084530546)) (q (w 0x1a2c3618287007a 0x1c00280930012 0x26c02086128013 0x2600280090d1a) (w 0xa605780a9003d 0xb6016804b003d 0xf602580c90029 0xa2020c4df0011))) (q (q (w 0x8dc0a5815100da 0x76067801d0522 0x30c00e808d0d99 0x1a7404980cf007a) (w 0x34c00380090082 0x1efc01f40098012 0x4ca014c44f07ca 0x75c06680a31292)) (q (w 0xd4c3ae84ab03be 0x1c004849d0126 0xfc044868c807f 0x10626f803f800a) (w 0x22dc0b3828904e1 0x1394014890f01c6 0xf4061801d0d9a 0x1b0c3608093019e)))))) (q (q (q (q (q (w 0x2401f80410d3a 0x3240114009800e 0x8e057801f0096 0x8d2014c9910011) (w 0x117201fc0cf0296 0x54446c4041819e 0x1374058404b819e 0x1061bb80f30082)) (q (w 0x7601e89e10039 0x1043818697019e 0x112020c0090052 0xa4022c009125e) (w 0x17843f440418082 0x1f641a185ef03de 0x134c48e868f07e6 0x241e58179009e))) (q (q (w 0x1040148075000e 0x212014c029008a 0x9e41bf8423021a 0xf2c1b3873f11a2) (w 0xab40cf404187f6 0x28b429a40459236 0x23440208083114e 0x1f5c48d804509d6)) (q (w 0x2854081854b0202 0xf2c37386b902c2 0xa0c2ba4041800e 0x230c15e40458512) (w 0x170c538804514e2 0x2402080210c3a 0x10601480091322 0xfbc124821b05d9)))) (q (q (q (w 0x2449783cb09ca 0x22020c0410052 0x14063404594ce 0xa4004804509a6) (w 0x3cc34b40298082 0x11624886fc8083 0x1c37284f30dcd 0x243af8028809f)) (q (w 0x133c31d86d28053 0xa400480950db2 0x2404a86d90312 0x1be40c7405f8052) (w 0x2f414383d50e5a 0x2401486d100e7 0x41c3694075800e 0xebc1d3855509ba))) (q (q (w 0x184c1368751020a 0x1b4427286c70d42 0x24014805f116e 0x2dc3e14009800e) (w 0x16e02d85d680ef 0x17c03a80090d19 0x1a8408840098052 0xa4368805f0012)) (q (w 0xa61c38009800e 0x13a02fc0070d86 0x2402f83770716 0x22dc136807880bf) (w 0x17c136810500be 0xc3202fc0070c2a 0x1b3203ac227000a 0x89c0148009039e))))) (q (q (q (q (w 0xa1c2c582a280f3 0x19a03cc02900f2 0x34406a83970142 0xfc36280b307f6) (w 0xaa40db861109ba 0x1a74409825700da 0x2436685250d16 0xfe02f802900f2)) (q (w 0x210c26e816d0d89 0x35430880a50142 0x17c01f80690fba 0xa403c868b0d3a) (w 0x162c1d38750807f 0x1b14096825f0c22 0x1b1c45b869d09ba 0x1a2c02f803f09ca))) (q (q (w 0x1b2201fc02900f2 0x2201fc03f0052 0x6f404c40678716 0x8c442884230162) (w 0x3cc05e828711ba 0x1cc01f406d86ee 0x2ec02b407380be 0x1fc07680270c6a)) (q (w 0x182c47387670506 0xfc27286c7000a 0x79a02bc07300be 0x15e42bf8635004e) (w 0xaa414183970a66 0x9e02f803f0546 0x9c104818301ad 0x110c0b683fb044e)))) (q (q (q (w 0xc03cc05f007e 0x93c03684dd0162 0x132a001c03f06ee 0x15d41b3810300f6) (w 0x1b630685551222 0x9b4013893101d1 0x6e4083816d00da 0x1b1c03983fb025a)) (q (w 0x17c01f88b709ca 0x20d43548016804f 0x13bc02b84dd004e 0x17c01f84e50d8e) (w 0xc8c34b40038006 0x9e00380cf002f 0x1c0c02ac28700a9 0xfc1bb802700af))) (q (q (w 0xc06786970012 0xc8c00e8696804f 0xddc00483eb01c2 0x9c02a801d800e) (w 0x27203dc03f0006 0xb400f806301be 0x12a00fc03d0046 0xe44f0801f0f8e)) (q (w 0x13bc03d8697007a 0xfc0018027003a 0x232c03b84748007 0xddc0b788390b56) (w 0xfc0b08a15049e 0x2c04280d8803b 0x9b447388390b56 0x1b2005c161142a))))))) (q (q (q (q (q (q (w 0x17c1fd812d020e 0x14d200fc03f09ca 0x15d4343807700b6 0x7c3068023942a) (w 0x1b1c0b088b70016 0x1cc01f805f09ca 0x76001801d0017 0x15c00fc0070645)) (q (w 0x7434b83770012 0x13740074027807e 0x3dc0f68031064e 0x192007c00706c6) (w 0xfc332807f0c6a 0x3c2ff89451366 0x14941df80ad0c3a 0x17c01380090d6a))) (q (q (w 0x3e001801d00d2 0x1b1c30e82f711cd 0x17c007870309ca 0x7435a8003007e) (w 0x1bb2001c0090716 0x1a5430d807909ba 0x114358800b00e6 0x241c58003007e)) (q (w 0x1c418580fc8007 0xc23c83fb0886 0x2400f86cc8017 0x406b400f8052) (w 0x226c2ae805d004a 0x97413585550936 0x5cc1c8848108fe 0x1a743868831103e)))) (q (q (q (w 0xc007844f050e 0x1d3400380290d86 0x601480030d16 0xa4361800b0331) (w 0x3e0038001044e 0x1fc04786350fb9 0x109403887ff0092 0xaa434e847907f6)) (q (w 0x1b0c153828302c2 0xc00781e30052 0xa40008199000e 0x78c01488b48003) (w 0x60008003001e 0x41ea82870369 0x10ca007c00308f2 0x29bc53d830b086e))) (q (q (w 0x13c12784430016 0x3c001847909c2 0x24ea005c00106ee 0x3e000800308fe) (w 0x64c48f84370231 0x12424084c70402 0x29441ea80f90462 0x2c12780bd10a2)) (q (w 0x13c001800f017e 0xa1c270800106ee 0xc000824f00c2 0x3c26e80f2801f) (w 0x41bb800b0162 0x2c01d80008017 0x3e00182870e96 0x3c2a0883302e5))))) (q (q (q (q (w 0x2c2778003093a 0xe9c091400f800e 0x9b43b380470ea2 0x1a9430a88b70656) (w 0x1c00580010006 0xa7417284ac803b 0x226c26282470e1a 0x13944f6840f0812)) (q (w 0xc000800b089e 0x7c0848010803f 0x207c47e817304ae 0xc067801d089e) (w 0x8a00ec00f0016 0x9740b0886505ea 0x78c2b682a904da 0xc0078227003a))) (q (q (w 0x1c00584ef0002 0x241c586e48017 0x5a007c0070016 0x41bb80090716) (w 0xa00bc0070016 0x15434b401d9292 0xfac005801701c2 0x20d4151401f8012)) (q (w 0x2c0708287003a 0x25b200ec00907d6 0x2014045885905ae 0x7c267801d0d22) (w 0x241f5801701c2 0x3c00580010006 0x2c1c58042801f 0xc00781e30012)))) (q (q (q (w 0xc0f486e48013 0x600380010016 0x437784dd0011 0x1852000c0670016) (w 0xac06d800705d6 0x135c0278001000e 0x1c002868f0dd2 0x232c15540038002)) (q (w 0x110c0b6801b0532 0x2aa004c00107f6 0xa4c00c801307c6 0x2e072851b00fa) (w 0x400280090235 0x29c06080d08013 0x36c326815f01ba 0x10422480bd059e))) (q (q (w 0xc002800906ee 0xa9447340098002 0x46c00d876700ea 0x4004800307f6) (w 0x401a80a6801f 0x4e000800501b6 0x62c274880d02fd 0x1d9c473829f072e)) (q (w 0x14009860b1066 0xc00484ef07f6 0x2352001c001001e 0x21ac47f40098792) (w 0x23540048217078a 0x202004c00107f6 0x1364383400f8002 0x137c00780210002)))))) (q (q (q (q (q (w 0x54404b400f8006 0x5404f802d0c42 0x136400080cf001a 0xc5008003001e) (w 0x136c36740038002 0x3e00080030de6 0x2840a7811702d1 0x14c460830503ca)) (q (w 0x2f413689e30ece 0x3c01087070c42 0x4002869b0dd2 0x1354073400f800e) (w 0x4e000800f0006 0x56000800300a1 0xb9c05a84d50dbd 0x8bc26384c90a62))) (q (q (w 0x156c31a891f0ac2 0x35418281e50142 0xc05e801501a2 0x1c0078013000a) (w 0x3e001800f14c2 0xc00780590ddd 0xc37d400f8002 0xe24001c001001e)) (q (w 0x7443538010801f 0x180409a806b00de 0x2f416780870f82 0x34019800f0d9e) (w 0x314267869b0de6 0xc26680010006 0x24a001c00309a6 0x1a6c36e800d94ce)))) (q (q (q (w 0x3e00380030002 0x84383804d0c41 0x1c00180010126 0x4426987048023) (w 0x436e800f0002 0x462708972801f 0x4e003800d0005 0x1c00181530125)) (q (w 0x182c0048690802b 0x133c14a80130d1e 0x1c0028093002a 0xd0436040098006) (w 0x1b6426783890da6 0x4400580090d1a 0x3a004c003001e 0x2904049400b8022))) (q (q (w 0x3e26980070006 0x2c00784d30db1 0x3436b40098012 0x2e00380030012) (w 0x2400588850d29 0x1d444a40098002 0x1a6c31080030017 0x5fc532400d8002)) (q (w 0x1af41c386cf05aa 0x1c00082270dd2 0x3c1c58704801f 0x360008009001a) (w 0xc345800b0035 0x299c001400b8002 0x123449e88e6801f 0x3cc0bf86910c16))))) (q (q (w 0x135c005800f0d1e 0x1c00080050a3e 0x1e1c38354800b 0x14003800f1479) (w 0x32002c009001a 0xba002c00509b2 0xc34a8069129e 0x1438084d90002)) (w 0x180370002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h53 h58 h59 h64 h78 h79 h96 h106 h108 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u137 := (R Z3401 u205 205)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739390 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1248 57),Z2547,Z3917⟩,⟨Z369,(R u32 Z1554 32),Z2815,Z4047⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R (R Z3209 u122 122) u125 125),Z4164⟩,⟨Z1039,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3555,Z1039⟩⟩,⟨⟨Z35,(R (R Z1338 u89 89) u122 122),Z2610,(R Z3960 u78 78)⟩,⟨(R u12 Z460 12),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2863,Z4085⟩,⟨Z908,(R u101 Z1932 101),Z3301,Z908⟩,⟨(R u21 Z1077 21),Z2329,Z3665,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1446 u76 76) u96 96),(R Z2694 u100 100),Z4004⟩,⟨Z532,(R Z1737 u42 42),(R u57 Z2924 57),Z4124⟩,⟨Z954,Z2009,Z3328,Z954⟩,⟨(R u21 Z1141 21),(R u106 Z2372 106),Z3753,(R u21 Z1141 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1510,(R Z2777 u53 53),Z4026⟩,⟨(R u79 Z660 79),(R Z1813 u100 100),Z3052,Z4143⟩,⟨Z992,Z2051,Z3495,Z992⟩,⟨(R u32 Z1199 32),(R u79 Z2418 79),Z3854,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1293,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3944 u78 78)⟩,⟨Z403,(R u32 Z1562 32),(R Z2830 u53 53),Z4052⟩,⟨Z883,(R u101 Z1894 101),Z3226,Z883⟩,⟨(R u21 Z1046 21),(R u108 (R u106 Z2252 106) 108),Z3608,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z40 1),Z1358,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3984⟩,⟨(R u12 Z473 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2882 u52 52) u184 184),Z4089⟩,⟨Z924,(R u101 Z1939 101),(R Z3314 u96 96),Z924⟩,⟨(R u21 Z1081 21),Z2343,Z3689,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1456 21),(R u101 (R u85 Z2736 85) 101),Z4010⟩,⟨(R u79 Z555 79),Z1765,(R u57 Z2928 57),Z4129⟩,⟨Z962,Z2019,Z3415,Z962⟩,⟨(R Z1154 u151 151),Z2387,Z3757,(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1514 32),Z2792,Z4031⟩,⟨(R (R Z692 u16 16) u142 142),(R u36 Z1825 36),(R u57 Z3112 57),Z4147⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z3501,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1214,(R u79 Z2428 79),Z3899,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2583,(R Z3951 u78 78)⟩,⟨(R u1 Z415 1),(R u79 Z1591 79),Z2839,Z4058⟩,⟨Z898,Z1905,(R (R (R Z3233 u59 59) u64 64) u191 191),Z898⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3635,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2677,Z3990⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1677 1) 37),Z2903,Z4095⟩,⟨Z930,(R u37 Z1960 37),Z3318,Z930⟩,⟨(R u85 Z1107 85),(R Z2350 u42 42),Z3697,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),Z2765,Z4015⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u36 Z1774 36),(R u123 (R u121 Z3028 121) 123),Z4133⟩,⟨Z970,Z2026,Z3425,Z970⟩,⟨Z1182,Z2399,Z3816,Z1182⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1519,Z2797,Z4036⟩,⟨(R u79 Z758 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3178,Z4152⟩,⟨Z1022,(R u108 (R u106 Z2156 106) 108),Z3517,Z1022⟩,⟨Z1224,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3904,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1326,(R (R Z2591 u113 113) u122 122),(R Z3956 u78 78)⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),Z2855,Z4063⟩,⟨Z902,(R u37 Z1910 37),Z3291,Z902⟩,⟨(R u85 Z1068 85),(R u37 Z2290 37),Z3645,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1422,Z2684,Z4000⟩,⟨(R u12 Z520 12),Z1712,Z2909,Z4099⟩,⟨Z943,(R u37 Z1971 37),Z3323,Z943⟩,⟨(R u21 Z1130 21),Z2358,Z3745,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z149 12),(R u32 Z1501 32),Z2769,Z4020⟩,⟨Z618,Z1791,(R u123 (R u121 Z3038 121) 123),Z4138⟩,⟨Z985,Z2035,Z3441,Z985⟩,⟨(R u32 Z1193 32),Z2411,Z3821,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1544,Z2811,Z4042⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u37 Z1878 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4159⟩,⟨Z1033,Z2181,Z3524,Z1033⟩,⟨(R Z1232 u96 96),Z2485,Z3910,(R Z1232 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1251 57),Z2551,(R Z3941 u78 78)⟩,⟨(R (R Z375 u16 16) u136 136),(R u32 Z1557 32),Z2823,Z4048⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R Z3210 u122 122),Z4165⟩,⟨Z1040,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3557,Z1040⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1339 u89 89) u122 122),Z2613,Z3981⟩,⟨(R u12 Z462 12),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2875,Z4086⟩,⟨Z920,(R u101 Z1934 101),Z3302,Z920⟩,⟨(R u21 Z1078 21),Z2332,Z3666,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1449 21),(R Z2697 u100 100),Z4006⟩,⟨(R Z538 u15 15),(R u106 Z1755 106),(R u57 Z2925 57),Z4125⟩,⟨Z956,Z2011,Z3372,Z956⟩,⟨(R u21 Z1142 21),Z2382,Z3754,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1511 32),(R Z2778 u53 53),Z4027⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1815 u100 100),(R u108 Z3095 108),Z4144⟩,⟨Z995,Z2057,Z3496,Z995⟩,⟨(R u32 Z1200 32),(R u79 Z2424 79),Z3866,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1296,(R (R Z2564 u52 52) u178 178),(R Z3945 u78 78)⟩,⟨Z404,Z1566,(R Z2832 u53 53),Z4055⟩,⟨Z894,(R u101 Z1896 101),Z3227,Z894⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u108 (R u106 Z2261 106) 108),Z3610,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3985⟩,⟨(R Z484 u42 42),Z1659,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4090⟩,⟨Z925,(R u101 Z1941 101),(R Z3315 u96 96),Z925⟩,⟨(R u21 Z1083 21),Z2344,Z3690,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1458 21),(R u101 (R u85 Z2742 85) 101),Z4012⟩,⟨(R u79 Z556 79),(R u36 Z1770 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4130⟩,⟨Z967,(R u36 Z2022 36),Z3417,Z967⟩,⟨(R u85 Z1157 85),Z2388,Z3774,(R u85 Z1157 85)⟩⟩,⟨⟨Z173,(R u32 Z1515 32),Z2793,Z4032⟩,⟨(R (R Z694 u16 16) u142 142),(R u36 Z1831 36),(R u57 Z3117 57),Z4149⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2083 57),Z3503,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1215,Z2435,Z3900,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2586,(R Z3952 u78 78)⟩,⟨(R u1 Z417 1),(R u79 Z1595 79),Z2840,Z4060⟩,⟨Z899,(R u37 Z1906 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z899⟩,⟨(R u85 Z1064 85),(R u37 Z2281 37),Z3639,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1372,Z2678,Z3991⟩,⟨Z512,(R u37 (R u1 Z1678 1) 37),Z2906,Z4096⟩,⟨Z932,(R u37 Z1961 37),Z3319,Z932⟩,⟨(R u85 Z1108 85),(R Z2351 u42 42),Z3703,(R u85 Z1108 85)⟩⟩,⟨⟨Z139,(R u85 Z1487 85),Z2766,Z4016⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u36 Z1775 36),(R u123 (R u121 Z3029 121) 123),Z4134⟩,⟨Z972,(R u36 Z2028 36),Z3427,Z972⟩,⟨(R u32 Z1187 32),(R Z2404 u15 15),Z3817,(R u32 Z1187 32)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1520,Z2802,Z4037⟩,⟨(R u79 Z772 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4153⟩,⟨Z1026,(R u108 (R u106 Z2158 106) 108),Z3519,Z1026⟩,⟨Z1227,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3905,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1331,(R (R Z2592 u113 113) u122 122),(R Z3957 u78 78)⟩,⟨(R u65 Z437 65),(R Z1601 u96 96),Z2858,Z4064⟩,⟨Z903,(R u37 Z1911 37),Z3292,Z903⟩,⟨(R u85 Z1069 85),(R u101 Z2311 101),Z3649,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1435,Z2686,Z4001⟩,⟨(R u12 Z521 12),(R u36 Z1724 36),Z2910,Z4100⟩,⟨Z944,(R u37 Z1972 37),Z3325,Z944⟩,⟨(R u21 Z1131 21),(R u106 Z2361 106),Z3746,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1503 32),Z2770,Z4021⟩,⟨(R (R Z642 u5 5) u15 15),Z1808,(R u123 (R u121 Z3039 121) 123),Z4139⟩,⟨Z988,Z2045,Z3447,Z988⟩,⟨Z1195,(R u79 Z2412 79),Z3823,Z1195⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1547 u78 78) u96 96),Z2812,Z4043⟩,⟨Z830,(R u37 Z1879 37),(R (R Z3205 u122 122) u125 125),Z4161⟩,⟨Z1036,Z2185,Z3525,Z1036⟩,⟨(R u57 Z1239 57),(R u57 Z2490 57),Z3911,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1256,Z2560,(R Z3942 u78 78)⟩,⟨Z400,(R u32 Z1558 32),Z2824,Z4049⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),Z3211,Z4166⟩,⟨Z1041,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3559,Z1041⟩⟩,⟨⟨(R u1 Z38 1),(R Z1340 u122 122),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3982⟩,⟨(R u12 Z470 12),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4087⟩,⟨Z922,(R u101 Z1937 101),Z3304,Z922⟩,⟨(R u21 Z1079 21),Z2333,Z3668,(R u21 Z1079 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1452 21),(R Z2698 u100 100),Z4008⟩,⟨(R u79 Z550 79),(R u106 Z1758 106),(R u57 Z2926 57),Z4126⟩,⟨Z957,(R u36 Z2016 36),Z3375,Z957⟩,⟨(R u21 Z1143 21),Z2383,Z3755,(R u21 Z1143 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1512 32),Z2790,Z4029⟩,⟨Z688,(R u36 Z1819 36),(R u57 Z3106 57),Z4145⟩,⟨Z1001,(R Z2059 u100 100),Z3498,Z1001⟩,⟨(R u32 Z1202 32),(R u79 Z2426 79),Z3868,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1305,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3947 u78 78)⟩,⟨Z405,Z1571,Z2837,Z4056⟩,⟨Z896,(R u101 Z1898 101),Z3231,Z896⟩,⟨(R u85 Z1060 85),(R u108 (R (R Z2274 u76 76) u100 100) 108),Z3613,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2643 u113 113),Z3986⟩,⟨(R u106 Z495 106),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4092⟩,⟨Z927,Z1958,(R Z3316 u96 96),Z927⟩,⟨(R u21 Z1085 21),Z2345,Z3691,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1461 21),Z2753,Z4013⟩,⟨(R u79 Z557 79),(R u36 Z1771 36),(R u123 (R u121 Z3026 121) 123),Z4131⟩,⟨Z968,(R u36 Z2023 36),Z3418,Z968⟩,⟨(R u85 Z1167 85),Z2390,Z3810,(R u85 Z1167 85)⟩⟩,⟨⟨Z179,(R u32 Z1516 32),Z2794,Z4033⟩,⟨(R (R Z695 u16 16) u142 142),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u57 Z3118 57),Z4150⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z2086 u42 42),Z3505,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1218,Z2437,Z3901,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2588 u113 113) u122 122),(R Z3953 u78 78)⟩,⟨(R u1 Z421 1),(R u79 Z1596 79),Z2841,Z4061⟩,⟨Z900,(R u37 Z1907 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z900⟩,⟨(R u85 Z1065 85),(R u37 Z2284 37),Z3641,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u123 Z1387 123),Z2680,Z3997⟩,⟨(R u12 Z515 12),(R u101 (R u65 Z1692 65) 101),Z2907,Z4097⟩,⟨Z936,(R u37 Z1969 37),Z3321,Z936⟩,⟨(R u85 Z1111 85),(R Z2354 u42 42),Z3706,(R u85 Z1111 85)⟩⟩,⟨⟨Z141,(R (R Z1496 u89 89) u125 125),Z2767,Z4017⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1782,(R u123 (R u121 Z3036 121) 123),Z4136⟩,⟨Z979,(R u36 Z2029 36),Z3428,Z979⟩,⟨Z1189,(R Z2406 u15 15),Z3818,Z1189⟩⟩,⟨⟨(R u79 Z331 79),Z1525,Z2803,Z4040⟩,⟨(R u79 Z775 79),(R u37 Z1873 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4155⟩,⟨Z1028,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3521,Z1028⟩,⟨(R Z1229 u96 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3908,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1336 u89 89) u122 122),(R Z2593 u122 122),(R Z3958 u78 78)⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 Z1608 32),Z2859,Z4083⟩,⟨Z904,(R u37 Z1913 37),Z3293,Z904⟩,⟨(R u85 Z1073 85),(R u101 Z2317 101),Z3661,(R u85 Z1073 85)⟩⟩,⟨⟨Z88,(R (R Z1443 u76 76) u96 96),Z2688,Z4002⟩,⟨(R u12 Z522 12),(R u36 Z1725 36),Z2911,Z4101⟩,⟨Z945,(R u37 Z1974 37),Z3326,Z945⟩,⟨(R u21 Z1133 21),(R u106 Z2366 106),Z3747,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1504 32),Z2771,Z4024⟩,⟨(R (R Z644 u5 5) u15 15),Z1809,(R u123 (R u121 Z3040 121) 123),Z4140⟩,⟨Z989,Z2046,Z3488,Z989⟩,⟨(R u32 Z1196 32),Z2416,Z3824,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1550 u78 78) u96 96),Z2813,Z4045⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1882 37),(R (R Z3206 u122 122) u125 125),Z4162⟩,⟨Z1037,Z2188,Z3545,Z1037⟩,⟨(R u57 Z1242 57),(R Z2511 u53 53),Z3913,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1288,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3943 u78 78)⟩,⟨Z402,(R u32 Z1560 32),(R Z2829 u53 53),Z4051⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),Z3225,Z4167⟩,⟨(R u21 Z1044 21),(R u108 (R u106 Z2250 106) 108),Z3602,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z39 1),Z1341,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3983⟩,⟨(R u12 Z471 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4088⟩,⟨Z923,(R u101 Z1938 101),(R Z3313 u96 96),Z923⟩,⟨(R u21 Z1080 21),Z2339,Z3670,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1455 21),(R Z2699 u100 100),Z4009⟩,⟨(R u79 Z551 79),(R Z1761 u100 100),(R u57 Z2927 57),Z4128⟩,⟨Z959,(R u36 Z2017 36),Z3390,Z959⟩,⟨(R u21 Z1144 21),Z2385,Z3756,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1513 32),Z2791,Z4030⟩,⟨Z690,(R u36 Z1822 36),(R u57 Z3111 57),Z4146⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z3500,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1205,(R u79 Z2427 79),(R Z3896 u78 78),Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3948 u78 78)⟩,⟨(R u1 Z408 1),(R Z1579 u15 15),Z2838,Z4057⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z897⟩,⟨(R u85 Z1061 85),Z2276,Z3632,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2674,Z3989⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1672 1) 37),Z2890,Z4094⟩,⟨Z929,(R u37 Z1959 37),Z3317,Z929⟩,⟨(R u85 Z1104 85),Z2349,Z3694,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1475 85),Z2764,Z4014⟩,⟨(R u12 Z567 12),(R u36 Z1773 36),(R u123 (R u121 Z3027 121) 123),Z4132⟩,⟨Z969,Z2025,Z3422,Z969⟩,⟨Z1180,Z2394,Z3811,Z1180⟩⟩,⟨⟨(R Z270 u5 5),Z1518,Z2796,Z4034⟩,⟨(R u79 Z751 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3158,Z4151⟩,⟨Z1016,(R u108 (R u106 Z2154 106) 108),Z3506,Z1016⟩,⟨Z1221,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1325,(R (R Z2589 u113 113) u122 122),(R Z3954 u78 78)⟩,⟨(R Z429 u137 137),(R u79 Z1598 79),Z2842,Z4062⟩,⟨Z901,(R u37 Z1908 37),(R Z3261 u125 125),Z901⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3642,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1388 u89 89),Z2682,Z3998⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1698 65) 101),Z2908,Z4098⟩,⟨Z941,(R u37 Z1970 37),Z3322,Z941⟩,⟨Z1129,(R u106 Z2356 106),Z3742,Z1129⟩⟩,⟨⟨(R u12 Z146 12),Z1500,Z2768,Z4018⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1785,(R u123 (R u121 Z3037 121) 123),Z4137⟩,⟨Z984,(R u36 Z2030 36),Z3430,Z984⟩,⟨(R u32 Z1191 32),(R Z2408 u15 15),Z3820,(R u32 Z1191 32)⟩⟩,⟨⟨Z333,Z1533,Z2806,Z4041⟩,⟨(R u79 Z812 79),(R u37 Z1874 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4157⟩,⟨Z1030,Z2170,Z3522,Z1030⟩,⟨(R Z1230 u96 96),(R u108 Z2478 108),Z3909,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1337 u89 89) u122 122),Z2594,(R Z3959 u78 78)⟩,⟨Z459,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2862,Z4084⟩,⟨Z906,(R Z1931 u166 166),Z3298,Z906⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2325 u105 105) u125 125),Z3663,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1445 u76 76) u96 96),Z2691,Z4003⟩,⟨Z528,(R u36 Z1728 36),(R u57 Z2923 57),Z4102⟩,⟨Z946,(R Z1983 u167 167),Z3327,Z946⟩,⟨(R u21 Z1140 21),(R u106 Z2367 106),Z3752,(R u21 Z1140 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1507,(R Z2776 u53 53),Z4025⟩,⟨(R u79 Z656 79),Z1811,(R u123 (R u121 Z3041 121) 123),Z4141⟩,⟨Z990,Z2047,Z3491,Z990⟩,⟨(R u32 Z1197 32),(R u79 Z2417 79),Z3825,(R u32 Z1197 32)⟩⟩,⟨⟨Z353,Z1553,Z2814,Z4046⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u37 (R Z1888 u5 5) 37) u53 53),(R (R Z3207 u122 122) u125 125),Z4163⟩,⟨Z1038,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3546,Z1038⟩,⟨(R u57 Z1245 57),Z2541,Z3915,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
