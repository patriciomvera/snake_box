import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125355600674856) (lf 57349) (lf 57349)) (lf 1035927981531660455) (lf 114362498449544) (lf 15906480301)) (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1712335) (lf 17181917420)) (node (lf 10256777044238822162438) (lf 34088551858198) (lf 6376104027) (lf 3260711)) (node (lf 2214830097) (lf 12819292335) (lf 1859683) (lf 3195245))) (node (node (node (lf 872488965) (lf 136351522422836) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 1794253) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 17047576702) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 5839167571) (lf 1153061709118423230)) (node (lf 1270064576834265106) (lf 101717040857256) (lf 51132995575837) (lf 3277107)) (node (lf 1351717) (lf 581699) (lf 125909249589412) (lf 92368640737296))) (node (node (node (lf 1543577607) (lf 14362894422) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 7315628109) (lf 811091)) (node (lf 7674638256168252850312) (lf 11879653521) (lf 5704925252) (lf 3227907)) (node (lf 86322065875085) (lf 12819325083) (lf 123710025195735) (lf 3227975)) (node (lf 99517145063557) (lf 14295801989) (lf 130857387704486) (lf 98966515908636))) (node (node (node (lf 2751537159) (lf 123159530176596) (lf 2751537159) (lf 2751537159)) (lf 3020201997) (lf 14027448519) (lf 16711876792)) (node (lf 117110136283283) (lf 32988906012708) (lf 999917878962176198) (lf 3211535)) (node (lf 10403111055) (lf 12685058221) (lf 9371954918371161194702) (lf 3342675)) (node (lf 56628540203047) (lf 15503777927) (lf 1925347) (lf 1597475)))) (node (node (node (node (lf 548871) (lf 136350717116456) (lf 548871) (lf 548871)) (lf 22542605918217) (lf 647245) (lf 69826438094895)) (node (node (lf 112711552966797) (lf 126459138850916) (lf 112711552966797) (lf 112711552966797)) (lf 3154436111) (lf 14027448465) (lf 17181802684)) (node (lf 12282159239) (lf 105015777091751) (lf 6376087579) (lf 3195179)) (node (lf 6509830161) (lf 1144019321196298414) (lf 1053968771944571074) (lf 3211631))) (node (node (node (lf 4630618117) (lf 116560447045686) (lf 4630618117) (lf 4630618117)) (lf 101716705222821) (lf 1925327) (lf 16040730801)) (node (lf 2951695242168969052168) (lf 1450033) (lf 5839151123) (lf 2105599)) (node (lf 120407060603027) (lf 1531963) (lf 12839366271999003951132) (lf 3309885)) (node (lf 55528894308389) (lf 1630403) (lf 61029942616135) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1532077) (lf 15906480325) (lf 2056419)) (node (lf 3422740499) (lf 3959857203) (lf 972894631594852500) (lf 3318163)) (node (lf 103914386137229) (lf 4094124085) (lf 140202833862871) (lf 3195211)) (node (lf 125906229502117) (lf 8412670172895966150788) (lf 66527500755045) (lf 116558702215196))) (node (node (node (lf 9740061023700435124228) (lf 15772319828) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3984766962290204639244) (lf 16040714439) (lf 8523833403)) (node (lf 117110136283269) (lf 103916265447589) (lf 999917328870719638) (lf 3277079)) (node (lf 14966841499) (lf 1564735) (lf 53332689952801) (lf 3277149)) (node (lf 88859811120682653817520134) (lf 8486466157489704943750) (lf 1639370194860933196) (lf 15301640227)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 57727649128457) (lf 647235) (lf 16040911055)) (node (node (lf 9731956871) (lf 139653278580836) (lf 9731956871) (lf 9731956871)) (lf 4058562945784431820814) (lf 15101206733) (lf 69827243532351)) (node (lf 2214780937) (lf 855785096552530070) (lf 14698569883) (lf 3326251)) (node (lf 15100813469) (lf 4094042145) (lf 486445941139456068) (lf 3342703))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 792726454291169416) (lf 1679437) (lf 140753462198448)) (node (lf 114908697043081) (lf 3288702993) (lf 14295916691) (lf 17249067233)) (node (lf 981886983818403986) (lf 8254890043) (lf 53332690001999) (lf 3326271)) (node (lf 55528357404677) (lf 55531042086981) (lf 495453140528414790) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 1925187) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 5436465223) (lf 1859763)) (node (lf 10403094675) (lf 92484965266054652776169490) (lf 52232641470487) (lf 3211529)) (node (lf 846764701413228684) (lf 4094074909) (lf 17114603743) (lf 3342667)) (node (lf 1026915284316102788) (lf 12027664488512300269574) (lf 1621361843598311464) (lf 126454307012636))) (node (node (node (lf 9731907717) (lf 125358687682646) (lf 9731907717) (lf 9731907717)) (lf 15906250925) (lf 8781650092566125265038) (lf 2056379)) (node (lf 1237015) (lf 846777897163571364) (lf 136904298930391) (lf 3326235)) (node (lf 999903581619568790) (lf 8523341879) (lf 53332488618016) (lf 3211615)) (node (lf 127005338443943) (lf 14564335815) (lf 1941733) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 468400752277372936) (lf 876635) (lf 16040714415)) (node (node (lf 11745222791) (lf 139653412798566) (lf 11745222791) (lf 11745222791)) (lf 16040468655) (lf 15101206673) (lf 69827176415294)) (node (lf 2147663880) (lf 101717107974313) (lf 51133398294557) (lf 3309873)) (node (lf 303139) (lf 4161142816) (lf 486445941139210276) (lf 3277179))) (node (node (node (lf 13221666949) (lf 139650191573046) (lf 13221666949) (lf 13221666949)) (lf 385069) (lf 5436448781) (lf 140753327751344)) (node (lf 6493974569610265067656) (lf 11879702697) (lf 1744981) (lf 17249018081)) (node (lf 270233571774644236) (lf 12819341499) (lf 69825364418639) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 14295867589) (lf 495452590436827174) (lf 136349106503696))) (node (node (node (lf 13356032135) (lf 16644595832) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 7449731143) (lf 141303956054201)) (node (lf 14161240211) (lf 12550856883) (lf 47834259308566) (lf 3178765)) (node (lf 10805797007) (lf 103916399665309) (lf 140202699579599) (lf 3260753)) (node (lf 30239724216359) (lf 15503843527) (lf 876643) (lf 11274616867))) (node (node (node (lf 9887797121270329483268) (lf 136353804124246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 1513254010252525584) (lf 17249034477)) (node (lf 5838659591) (lf 846777897163456660) (lf 16711885013) (lf 3309861)) (node (lf 1318945) (lf 11732696719070832541742) (lf 1153045214564909216) (lf 3342687)) (node (lf 100617059360903) (lf 14027366537) (lf 1941677) (lf 13087604776))))) (node (node (node (node (node (lf 155653) (lf 126455112319016) (lf 155653) (lf 155653)) (lf 1035923583082487942) (lf 118760544960648) (lf 1957999)) (node (node (lf 112711552868493) (lf 15772418144) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 14027448465) (lf 140754267504828)) (node (lf 12282159251) (lf 30239925518358) (lf 6241869907) (lf 3309863)) (node (lf 53328528777233) (lf 140200551833775) (lf 6913040483) (lf 3244397))) (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 1925325) (lf 17248936173)) (node (node (lf 26939175837705) (lf 139654620758136) (lf 26939175837705) (lf 26939175837705)) (lf 16040583343) (lf 6107603027) (lf 1153061708313116862)) (node (lf 10537361555) (lf 136351858475188) (lf 12839366271999406669852) (lf 3309875)) (node (lf 29140078370853) (lf 680003) (lf 1062975421309026468) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 876603) (lf 3984911095072614285324) (lf 811059)) (node (lf 7674638256168252833928) (lf 797232803100295312) (lf 6174711876) (lf 3252619)) (node (lf 103914386186381) (lf 16845889723) (lf 140202833862875) (lf 3293511)) (node (lf 125906229469349) (lf 15369543813) (lf 127008761233574) (lf 100066027552796))) (node (node (node (lf 1140924421) (lf 125358553464916) (lf 1140924421) (lf 1140924421)) (lf 7315234853) (lf 14966989007) (lf 140754200232120)) (node (lf 99516339626117) (lf 4026966066) (lf 999917878962176150) (lf 3293455)) (node (lf 12819062935) (lf 12685058205) (lf 1843297) (lf 3178845)) (node (lf 56628540137479) (lf 127008023109831) (lf 2056427) (lf 14227767331)))) (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 26940786663433) (lf 630851) (lf 13503516619794991923246)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468967) (lf 15101206733) (lf 2089087)) (node (lf 14429642887) (lf 101717107859607) (lf 14967070931) (lf 3244331)) (node (lf 794657) (lf 4228358193) (lf 1876069) (lf 3244399))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 101716168319113) (lf 1794243) (lf 17248919761)) (node (lf 2951695242168969035784) (lf 3288719401) (lf 102157552558725185994768402) (lf 17249067233)) (node (lf 12550627475) (lf 4228358203) (lf 1826911) (lf 3326269)) (node (lf 55528088969221) (lf 1728707) (lf 61029808365639) (lf 116557896908816))) (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 1925293) (lf 13758931085) (lf 2056403)) (node (lf 5570224147) (lf 3557187603) (lf 117112082825364) (lf 3326211)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 15101321431) (lf 3244363)) (node (lf 125906229436549) (lf 1630279) (lf 57731273498665) (lf 117658213859356))) (node (node (node (lf 92918464454791) (lf 136353669906516) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 13893165199) (lf 13946306040904549089338)) (node (lf 810733704834072708) (lf 103916265447573) (lf 123709622509781) (lf 3293463)) (node (lf 14966513807) (lf 4228341815) (lf 53332622934096) (lf 3293533)) (node (lf 88859811120685952352403462) (lf 14027382981) (lf 1639370194860933164) (lf 15435874339)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 216195324652584968) (lf 745551) (lf 16040911023)) (node (node (lf 96216999387271) (lf 15435915366) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 123709085556881) (lf 69826438225983)) (node (lf 2147663880) (lf 828762948696850582) (lf 1126021967331868826) (lf 3178801)) (node (lf 15100813457) (lf 34088887386144) (lf 486445941139456036) (lf 3252619))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 828755251310133384) (lf 5436448837) (lf 130857723101360)) (node (lf 97317584773261) (lf 3288670225) (lf 14698602707) (lf 2105593)) (node (lf 1286173) (lf 4228341811) (lf 69825498701911) (lf 3350935)) (node (lf 55528894275589) (lf 55531042021381) (lf 495453140528414758) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 1597547) (lf 11208351879) (lf 11208351879)) (lf 128655344124076) (lf 6376005711) (lf 1728691)) (node (lf 12013707411) (lf 12282405043) (lf 52232641372183) (lf 3227913)) (node (lf 846763051944411276) (lf 4094009373) (lf 140202699612375) (lf 3178833)) (node (lf 1026919682362613892) (lf 12027736546106338197510) (lf 1925227) (lf 10469859356))) (node (node (node (lf 11342520453) (lf 126458199326806) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 1712209) (lf 17114816731)) (node (lf 3691175955) (lf 846777897163571348) (lf 16711885015) (lf 3178789)) (node (lf 999903581619568782) (lf 8523341871) (lf 123710025113761) (lf 3244383)) (node (lf 100616656707719) (lf 14027382921) (lf 15906676941) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 468400752277356552) (lf 12175328519692063703106) (lf 140203773452495)) (node (node (lf 13892706439) (lf 16643981419) (lf 13892706439) (lf 13892706439)) (lf 12819226791) (lf 1712273) (lf 69826371108926)) (node (lf 262152) (lf 136901614297269) (lf 53332555767885) (lf 3162419)) (node (lf 319523) (lf 4026925088) (lf 130307497435301) (lf 3342715))) (node (node (node (lf 13221798021) (lf 14227767363) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 6241755205) (lf 1007715)) (node (lf 7674566190327676371080) (lf 11879702673) (lf 51132995625029) (lf 3162371)) (node (lf 414348759850500108) (lf 12685107379) (lf 12913153249393756520526) (lf 3293509)) (node (lf 99517413531813) (lf 15369609413) (lf 127008828350631) (lf 139647641436176))) (node (node (node (lf 7305658333200028598407) (lf 17046683715) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702989) (lf 7449862223) (lf 17181909208)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 51682885550102) (lf 3244301)) (node (lf 12819112091) (lf 12685107381) (lf 14967038159) (lf 3293521)) (node (lf 56628003282983) (lf 13893165191) (lf 1007723) (lf 12080021539))) (node (node (node (lf 9887797121271134789636) (lf 139652339056726) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906349229) (lf 1513262256791076880) (lf 17249034429)) (node (lf 5838921751) (lf 1499191) (lf 16711950553) (lf 3162407)) (node (lf 2214830097) (lf 12819325111) (lf 1153045214564843680) (lf 3342691)) (node (lf 127005875364007) (lf 14564237449) (lf 15906480301) (lf 116559507521576))))) (node (node (node (node (node (lf 548869) (lf 11275165736) (lf 548869) (lf 548869)) (lf 1384489) (lf 118761216065672) (lf 69826438291535)) (node (node (lf 95118293049477) (lf 136354475212896) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 15101206735) (lf 17181917372)) (node (lf 14429642899) (lf 34088551759894) (lf 8255152219) (lf 3326247)) (node (lf 6509830173) (lf 17114325175) (lf 106993846205060452603936802) (lf 3309933))) (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 1695939) (lf 17248936145)) (node (lf 44533509398537) (lf 16040452239) (lf 5704933395) (lf 1148555359906676926)) (node (lf 12550643867) (lf 136351858475176) (lf 12839366271999406604316) (lf 3178813)) (node (lf 55528357437477) (lf 811075) (lf 129757741613220) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 15033983072) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 14027432133) (lf 679987)) (node (lf 1204243) (lf 1466419) (lf 118761551708356) (lf 3260675)) (node (lf 88521223348365) (lf 9224227824150620029082) (lf 15101321435) (lf 3342663)) (node (lf 125905424130181) (lf 125908377247941) (lf 130857387475110) (lf 10469531676))) (node (node (node (lf 2751537157) (lf 126458065109076) (lf 2751537157) (lf 2751537157)) (lf 4094009357) (lf 16040730831) (lf 2056315)) (node (lf 117108525670533) (lf 3557179428) (lf 972895731106496662) (lf 3326223)) (node (lf 14966546583) (lf 12684992669) (lf 53332690051153) (lf 3195229)) (node (lf 88858040197222780681601030) (lf 118211393151111) (lf 1941613) (lf 14362001443)))) (node (node (node (node (lf 548883) (lf 100067638165556) (lf 548883) (lf 548883)) (lf 26940786647049) (lf 745549) (lf 13503584176538449985582)) (node (node (lf 1215997189231337478) (lf 15772450916) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 4228243471) (lf 1712333) (lf 69827243663455)) (node (lf 14429905047) (lf 105015642742935) (lf 16846151899) (lf 3260715)) (node (lf 6509830161) (lf 4228358177) (lf 55531981545509) (lf 3285391))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 6789194545579406164104) (lf 1925339) (lf 17248919729)) (node (lf 97316511015049) (lf 3288719377) (lf 14430150867) (lf 17249067257)) (node (lf 14698111123) (lf 4094124083) (lf 53332690034775) (lf 3211583)) (node (lf 29140078338053) (lf 1859779) (lf 61029808365607) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 1062963875027648652) (lf 2056371)) (node (lf 369322658980085779) (lf 3959873587) (lf 118761551593620) (lf 3350935)) (node (lf 720662262378037388) (lf 33539064504349) (lf 140202833862863) (lf 3260747)) (node (lf 810742502202318980) (lf 56630687948871) (lf 66527500754985) (lf 123155772080156))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 16040845519) (lf 2089211)) (node (lf 954848892909928580) (lf 101716973625493) (lf 14564384981) (lf 3244315)) (node (lf 855771900466610318) (lf 8523341883) (lf 53332622934048) (lf 3342685)) (node (lf 100617059377319) (lf 14564253893) (lf 1639370194860736556) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 876623) (lf 17114718415)) (node (node (lf 11745239183) (lf 15772467302) (lf 11745239183) (lf 11745239183)) (lf 12819243183) (lf 14027432081) (lf 69827176546398)) (node (lf 262166) (lf 855785096552431766) (lf 53332555817045) (lf 3211569)) (node (lf 123705863938193) (lf 4161241136) (lf 468429893160960036) (lf 3187075))) (node (node (node (lf 11074117765) (lf 15772074038) (lf 11074117765) (lf 11074117765)) (lf 828759099802173576) (lf 6241787981) (lf 1153052362329948336)) (node (lf 114910844559501) (lf 11215841098488869093392) (lf 14430134419) (lf 17249018081)) (node (lf 51131384569883) (lf 4228341787) (lf 69825498701903) (lf 3178821)) (node (lf 88253503491431971867082756) (lf 11953868503918561476612) (lf 468430992672604198) (lf 9664552976))) (node (node (node (lf 11208417415) (lf 1925315) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 7449747535) (lf 137454121795762)) (node (lf 14161191059) (lf 12550840499) (lf 51682885648454) (lf 3293449)) (node (lf 846764701413179532) (lf 33538661785629) (lf 14967070935) (lf 3211601)) (node (lf 1026919682631049348) (lf 12027736550504384708614) (lf 893035) (lf 136349911810076))) (node (node (node (lf 11342585993) (lf 14362173526) (lf 11342585993) (lf 11342585993)) (lf 11611185293) (lf 53331750412305) (lf 17114816699)) (node (lf 5838659603) (lf 828761849185206420) (lf 15101272277) (lf 3227941)) (node (lf 999903581619536014) (lf 69823216705591) (lf 1153045214564909264) (lf 3293535)) (node (lf 127005875314855) (lf 14564253833) (lf 15906676909) (lf 100066832859176)))) (node (node (node (node (lf 106662426886276) (lf 12080472116) (lf 106662426886276) (lf 106662426886276)) (lf 97318121824421) (lf 1695949) (lf 140203773452463)) (node (node (lf 13892968591) (lf 16644923512) (lf 13892968591) (lf 13892968591)) (lf 11745419407) (lf 15101206673) (lf 1153061709118554334)) (node (lf 50031738724379) (lf 136901614297257) (lf 53332555767837) (lf 3195187)) (node (lf 417827) (lf 1597507) (lf 129757741859012) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 14228676692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876589) (lf 7315497029) (lf 1007699)) (node (lf 7674638247921714299016) (lf 11879686313) (lf 50583239802948) (lf 3187075)) (node (lf 414364153214640154) (lf 12685107355) (lf 12913288357932669026382) (lf 3342661)) (node (lf 95119098552453) (lf 13758931077) (lf 131407143297191) (lf 10469269532))) (node (node (node (lf 1122313) (lf 17047249022) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 6375989263) (lf 17181909176)) (node (lf 99516339626131) (lf 1482805) (lf 119311441748167) (lf 3293453)) (node (lf 14966595739) (lf 12685107357) (lf 17114587351) (lf 3342673)) (node (lf 56628540153895) (lf 15503909063) (lf 1941739) (lf 12214255651))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488437388) (lf 1513262256791060496) (lf 16846266557)) (node (lf 47832446984211) (lf 34638307581975) (lf 1117015867454570708) (lf 3211559)) (node (lf 270365) (lf 140200551866551) (lf 9445746397715736690848) (lf 3342697)) (node (lf 127005875298439) (lf 118761216065732) (lf 15906676941) (lf 117659019165736))))) (node (node (node (node (node (lf 155655) (lf 15771959336) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 118761216049288) (lf 69826438291503)) (node (node (lf 112710479093893) (lf 139653010145376) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 123709085573265) (lf 16779149500)) (node (lf 118209782145171) (lf 101717107957927) (lf 6376087635) (lf 3162411)) (node (lf 270353) (lf 17114325167) (lf 15504023779) (lf 3342701))) (node (node (node (lf 2483134469) (lf 13087719478) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 1794255) (lf 17248936113)) (node (lf 2951695242168969052172) (lf 8781505959783715618958) (lf 6107619411) (lf 17249067257)) (node (lf 14698127515) (lf 136351858458792) (lf 12839352759550854397980) (lf 3277117)) (node (lf 29139809902597) (lf 1614019) (lf 1892455) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 15301640259) (lf 2617434119) (lf 2617434119)) (lf 1433773) (lf 15906513101) (lf 67076786634802)) (node (lf 1812127763) (lf 3691421747) (lf 118761551708308) (lf 3293443)) (node (lf 103914654638229) (lf 1548349) (lf 123710025162959) (lf 3162443)) (node (lf 99517413499013) (lf 125908377182341) (lf 1071983720075411622) (lf 13087506460))) (node (node (node (lf 2751602697) (lf 14227955796) (lf 2751602697) (lf 2751602697)) (lf 7315365933) (lf 14966972615) (lf 8523833435)) (node (lf 117110136348821) (lf 4026966052) (lf 999917878962077846) (lf 3162391)) (node (lf 12819062927) (lf 851282596235411612) (lf 53332690051105) (lf 3244381)) (node (lf 88859811084653856798556166) (lf 127008023044231) (lf 59930162339885) (lf 15033172003)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128485) (lf 876621) (lf 17114718439)) (node (node (lf 1216014783430647814) (lf 136354743648356) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 14027432081) (lf 69827243663423)) (node (lf 118209782145159) (lf 855785096552530086) (lf 14967070875) (lf 3309867)) (node (lf 10805813393) (lf 4228259873) (lf 57731139018789) (lf 3309935))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 828759099802173604) (lf 1053962173398220994) (lf 140753462198480)) (node (lf 97316510998665) (lf 3288703017) (lf 14698586323) (lf 141304358969569)) (node (lf 14698373275) (lf 4094124059) (lf 69825498701915) (lf 3277119)) (node (lf 55528894341157) (lf 1613893) (lf 61029808136231) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 876611) (lf 11208302727) (lf 11208302727)) (lf 1925295) (lf 1695823) (lf 1859795)) (node (lf 10134659219) (lf 3691405331) (lf 1761367) (lf 3178761)) (node (lf 846764701413228692) (lf 4094074925) (lf 15101321423) (lf 3293515)) (node (lf 1026919682631073957) (lf 56630687883271) (lf 66527500738601) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 123159664394326) (lf 11342520455) (lf 11342520455)) (lf 11879686285) (lf 16040714383) (lf 2056411)) (node (lf 954862087519248530) (lf 103915996881045) (lf 15101272279) (lf 3277083)) (node (lf 999887088542466190) (lf 4228309039) (lf 53332622835744) (lf 3162463)) (node (lf 96218610196615) (lf 13356277897) (lf 13429720636300764741676) (lf 16643981347)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 745539) (lf 17114718383)) (node (node (lf 13892722831) (lf 136354877866086) (lf 13892722831) (lf 13892722831)) (lf 11879702671) (lf 1843409) (lf 69827176546366)) (node (lf 180232) (lf 855784546461073558) (lf 53332555816989) (lf 3244337)) (node (lf 123156108116112) (lf 4161241120) (lf 486444291670442020) (lf 3219847))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (lf 828759099802157192) (lf 7315529805) (lf 140753461969072)) (node (lf 97317584773257) (lf 97318524493969) (lf 14698569875) (lf 2105569)) (node (lf 51131384569869) (lf 8254906427) (lf 69825364451415) (lf 3195205)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 495453140528185382) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 6375989319) (lf 2039929)) (node (lf 14161207443) (lf 12148170899) (lf 51682885648406) (lf 3326217)) (node (lf 10805797015) (lf 11658617006051033448476) (lf 17114587355) (lf 3244369)) (node (lf 1368103) (lf 14430101703) (lf 909419) (lf 139648446742556))) (node (node (node (lf 42333143965709) (lf 15772336214) (lf 42333143965709) (lf 42333143965709)) (lf 15906218149) (lf 53331750395921) (lf 16846119099)) (node (lf 3691175943) (lf 846776247694688404) (lf 136904298930389) (lf 3260709)) (node (lf 999903581216882830) (lf 69823216672815) (lf 1013431976446263456) (lf 3318163)) (node (lf 127004935774343) (lf 14564335813) (lf 1941709) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1679555) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 17046683755) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 1728595) (lf 1153061709118554302)) (node (lf 1270064576834273307) (lf 136901614280873) (lf 53332555702301) (lf 3227955)) (node (lf 811043) (lf 565315) (lf 129757741858980) (lf 9663963152))) (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 483375) (lf 5167947789) (lf 1007667)) (node (lf 7674638256168252850316) (lf 11879686289) (lf 6174711890) (lf 3195139)) (node (lf 414364153214640140) (lf 16845873339) (lf 12913288357382577635406) (lf 3211591)) (node (lf 125905692598437) (lf 15369674949) (lf 130857387704518) (lf 92369446043676))) (node (node (node (lf 1140924423) (lf 117661971955796) (lf 1140924423) (lf 1140924423)) (lf 4094009381) (lf 4058707078566841466894) (lf 140754200232120)) (node (lf 117108525670547) (lf 33538661834789) (lf 122610110881991) (lf 3326221)) (node (lf 14966595735) (lf 103915996946589) (lf 17114587343) (lf 3162451)) (node (lf 56627600613383) (lf 14430036103) (lf 1958123) (lf 548899))) (node (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 15101206735) (lf 17248919741)) (node (lf 47832446984199) (lf 34088551858214) (lf 1794139) (lf 3227943)) (node (lf 6509830173) (lf 17114325179) (lf 1153045214162190496) (lf 3178861)) (node (lf 819750800968704134) (lf 972891882010476680) (lf 15906676909) (lf 123156577386536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1352335c5db0cd5 0xbe2452c3cd0a62 0x229e07181c706be 0xbe2454c2d30621) (w 0x135a455c0e30382 0x18f434c48ad8942 0x5d402b8470915f 0x22c614a82990a9e)) (q (w 0x3a459c2c705c5 0x170245ac06100ca 0x3ec08a48b78ca2 0x22ee325869c9173) (w 0x1a6445ec63f0601 0x153c2a2842e917f 0x230e32284d69183 0x1a04462c64b098d))) (q (q (w 0x23261638300918f 0x12fa465c66d0d01 0x3740a548cd8942 0xf5c27348cf8246) (w 0xf0426448d18a8e 0xb8a46ac0e911a7 0x236632288d786a2 0x2062380c78d0e01)) (q (w 0x17c443148db8be2 0x237e2c185b091bb 0x238641084f91025 0x1d22471c4a109a9) (w 0x106c37088e58f2e 0x1b860028001011e 0x196a473c66d0d09 0x221c44288e98d4e)))) (q (q (q (w 0x23b61ef805a91d7 0xc42477c3850629 0x17c42ce48f1870a 0x170a47ac3bf11e7) (w 0xf7427248f783ea 0x23ee31e869491f3 0x1a0a47ec3b90989 0xb4c47848ff8cda)) (q (w 0x240e1ef84e69203 0x6ec0e1888d04a5 0x241e1b88698920b 0x21f2484c6ab11cd) (w 0x6ec129490b8b92 0xa3414482fe921b 0x243e1dc84cc8513 0xde2488c2c705c9))) (q (q (w 0x244e31f82c90d2a 0x1baa48ac5f10d11 0x1ddc3a746c98d92 0x1bae122841b0e1e) (w 0xbca48bc1f30625 0x246e070891985ae 0xc4248ec3df0039 0x147409d491f86d2)) (q (w 0x248e1a386849243 0x1b3438849258272 0x190c2ca4711848a 0x24a61b18684924f) (w 0xe62495c67104a5 0x1114202492d86d2 0x9ac129492f8806 0x216642c801c9263))))) (q (q (q (q (w 0xbca499c5f70d11 0x7b418a493586c6 0xdf61be8252926f 0x24e617b86530995) (w 0x197249dc1c3077e 0xc7c32e493d8d4e 0x24761d4891c927f 0x13024a0c5e50d11)) (q (w 0x199c34c49438942 0x251e2f8862e928b 0x144a4a4c6530625 0x1914260494b8cde) (w 0x1c3e3878244929b 0x144a4a7c4690c41 0x18e2094c4b70252 0x135a4a8c5f9057a))) (q (q (w 0xb4c49a4953915e 0x25560d482e6926b 0x15824abc37105fd 0x5b423389598a1e) (w 0xefc2d0495b82ea 0x257e32282e292bb 0x1e224b0c36905fd 0x258e305841b11ca)) (q (w 0x68410a496586e6 0x255c31f890692cf 0x1a724b5c53312d3 0x1e4c360496d8cda) (w 0x25c6007870b12df 0x25ce1ad836104a5 0x106c007896f0e95 0x243648682f492df)))) (q (q (q (w 0x1d2a4bac2c705c1 0xb4c17a49778f26 0x25ee29984d492f3 0x144a4bec3710731) (w 0x190c17f497f824e 0x260e16382fe9303 0x94a4c2c0810175 0x16521aec35d06ca)) (q (w 0xd041c449878352 0x1b2a4c4c17502de 0x19042c846cb8d9a 0x9cc12946cd897a) (w 0x22a417a82f306f6 0xb6432a498b85a6 0x12f41d7859c931b 0x246606e8918931f))) (q (q (w 0x1a624c8c0dd1269 0x6a410a49938cca 0x265e16c8252932b 0x260a4ccc0e31269) (w 0x19bc32a499b86e2 0x267e2b0850b133b 0x94a4d0c51d097d 0x19bc338842f0c02)) (q (w 0x18061ae86890d0a 0x18da4d1c3cb12f5 0x62c2b649a587e2 0x26a61498636934f) (w 0x94c1f885fb0c5d 0x19cc33a842f0cb6 0x1a8c34f84670bc6 0x18ba233c3a90612)))))) (q (q (q (q (q (w 0x196a4d5c63704e2 0x88c0ff49ad89f2 0x19d412949af8526 0x26c627c885e8ceb) (w 0x20a24d9c0fb09b5 0x14cc4d949b589f2 0x75c4b589b4936f 0x26e6154839a936b)) (q (w 0x26ee36186c1001d 0x26f61728645097d 0x5c24dfc18b0235 0x1c443c849c1824a) (w 0x271607881149387 0x265e0fd89970621 0x19524e3c2d305e1 0x265c16c89c98686))) (q (q (w 0x94a4e5c1fb04a6 0xda434b49cd83e2 0x27460928252939f 0x271a4b8c9710489) (w 0xc6c4bc49d38392 0x275e31f82e293ab 0x106a385c70b0489 0xd64129474b8e96)) (q (w 0xcfc48649d986be 0x2632486c5e30c9a 0x88c12981ff0ce2 0x263631b89ab0526) (w 0x276e339855712fd 0x30a4eec51d0985 0xdc17949df831e 0x278e13982f293c3)))) (q (q (q (w 0x271a4f2c18b0add 0x4941a249e78636 0x1b0c36088b493d3 0x1b0e18d88a88d83) (w 0x130245ac5ff0b3d 0x18fc34c49eb875e 0x3a4f7c95713db 0x136235dc6bd0d76)) (q (w 0x147446646bd81f6 0x27ce28e856c93e3 0x1a924fac0f109b5 0x27e629589f7870a) (w 0xb9233ac5e30ce9 0x1a924fdc199033a 0x4624fec6730aae 0x19b434f49ff81ee))) (q (q (w 0x1644d786369403 0x196c1f8865d0b7a 0x2cc0b84a038d66 0x12dc00e80ef007a) (w 0x263421781cf0a22 0x17742fb85f10c02 0x18dc4d5862f0586 0xc241838a01133e)) (q (w 0x280c0fa81fb0636 0x16f402c83a901e2 0xfd41f8865d0b76 0x1acc32d83d907da) (w 0x2ce2b184b907ba 0x1362077c18b0229 0x2cc08a41cf8942 0x14743e140b38316))))) (q (q (q (q (w 0x18061ee89b08a23 0x21b24cfc65b0166 0x28044cf84f9136a 0x2cc2de829b03f6) (w 0x9ec1b3499f8cb6 0xdb44e149b1867a 0x1a5434c828f0c16 0x26964d2865a936b)) (q (w 0x21b44c6849f12f5 0xf2c27c83f110d2 0x280432d80b30b76 0x1644cf81ff0612) (w 0x21b22ddc5bd0cba 0x26cc4b5852b12da 0x16ec0fa84f91052 0x2cc2de81d70796))) (q (q (w 0x196c05986010cb6 0x17408c40b38d66 0x18063ca86f28b77 0xc0a4c6c4f90cc1) (w 0x16824cfc4d90c8a 0x48c0a749b3878e 0x280e16282e29387 0xc42502c0fb133d)) (q (w 0xafc05f4a07858a 0x282e1e384cc9413 0x28363fe85331015 0x283e25882db0ca9) (w 0x37c508c12301b5 0x285625882db1427 0x53a50bc6b30c6d 0x1acc32d4a19824e)))) (q (q (q (w 0x2876068816e9437 0x1dc250fc4ad09c5 0x14fc472c41b11ca 0x288e14e809e9443) (w 0xe6a512c0f109b1 0x26bc4d24a278566 0x119a4d2c5bd00b2 0x19742de89a503f6)) (q (w 0x16f618d865c88cf 0x221c4d2c4fb0cb5 0x15da233c0b308ce 0x1ae44434a298a96) (w 0x22e2515c4670166 0x1ab45154a2d82fa 0x190c2c9446788ce 0x111c3184a2b85ca))) (q (q (w 0x19042d84a2f8c6e 0x9ac1784a3189b2 0x9c613886830c9a 0x1972519c0950181) (w 0x161c2e14a358d72 0x28e62a384e0946f 0x278616989e113cd 0x9140dc86010e0d)) (q (w 0x12cc2a084e08c03 0x41c25a84e49477 0x28fe0838858947b 0x1d5439bc7970e6d) (w 0xb540e882f09483 0x16418942498492 0xdc42c4a4380ae 0xb4c17989c7019e))))))) (q (q (q (q (q (q (w 0x181430386ea948b 0x29262c385c0948f 0x2302525c48b0afd 0x15f2460c811103e) (w 0x151c2be4a4d890a 0xf2c2e34a4f890a 0x2541534a518c06 0x2956078831094a7)) (q (w 0x113252bc1fb061d 0x13ac50f4a59875e 0x296e1d78594943f 0x2976017803105f1) (w 0xa6c186805503fd 0x29862f8868294bf 0x170a498c2951261 0x192434f4a6380a2))) (q (q (w 0x299e32882f094cb 0x3a534c4970c6d 0x152427346cb8d96 0x29b6027831294d7) (w 0x302537c09502e9 0xe0c1be4a718122 0x29ce24b863886fb 0xc3a53ac1cb05e9)) (q (w 0x19b41c1869f053e 0x22a414d831294ef 0x19c41298a7985a6 0x29f62c185b294f7) (w 0xc524f1c9e305e9 0x1a9253fc1d706d2 0xda41874a818c06 0x2a1601a81549507)))) (q (q (q (w 0x1a1a543c5830b69 0x29e44c54a898cca 0x2a2e15987b89317 0x25ca546c09708e1) (w 0x74253bc2d314ee 0xbd42648a8f877e 0x2a4e24b84049523 0x2a5602780530171)) (q (w 0x167254bc055061d 0x16fa54cc5f30776 0x13ec3314a9b8b0e 0x1a8430b86748cc7) (w 0x21342174a9d8d46 0x106c4bb8738953f 0x19242d14977876e 0xdfc35045a38d02))) (q (q (w 0x2a8e33a8aa184a6 0xd601a827503a1 0x1882511c0531445 0xea41f446218bbe) (w 0x16261d6858887d3 0x23421e4c3a70791 0x177c4a748d189de 0x17a62ea85e8929f)) (q (w 0x17b22f7c5d50bdd 0x17542f545ed8baa 0x7a60cd81e88bd7 0x7aa0f2c19b03c9) (w 0x66c0f341eb8336 0xb460ce82d083cf 0xeda255c3a30955 0xe841e843b7873e))))) (q (q (q (q (w 0xf561d083d487a3 0x6d21e9c3a107a5 0x175c30641b58332 0xed61cf83b48c1b) (w 0x1612305c5d70c15 0x6640db45858bb2 0x6e60cc81b8836f 0x9c24f0c31b13c1)) (q (w 0x175c523427186c2 0xa5e14b88b0948f 0x3a458c2c71225 0x1afc00746c78d8e) (w 0x3e362800e8d7f 0x912362c7070489 0x1c3412247078e12 0x1c2638f82d0848b))) (q (q (w 0xb42386c72105a1 0x1c8c168471d8e3a 0xb4638d82d08e3f 0x106a38dc7470835) (w 0x1d3420d47218e92 0x1d1e3a7841a8e47 0x12aa20dc7510835 0x1d7c25547498ec2)) (q (w 0x16163bd85848957 0x19aa3a6c7990cd5 0x1e54373466b8f36 0x1bee3ca86fa8dcf) (w 0x1b123a7c7950edd 0x1e5416846c58f2a 0x1c6e3ca871a85a3 0x1d92255c7950955)))) (q (q (q (w 0x1e5c3c047518f2e 0x1afe3cb86be8ebf 0x1c72383c7970e0d 0x1e5c390471d8f2e) (w 0x1b4e3c986d28e43 0x1bfa37ac7930de9 0x1e4c39c46ff8f26 0x1d063c987408e73)) (q (w 0x1bda384c7930e11 0x1e343ac46f78f1a 0x3e3c6800e8eb3 0x1c8a122c78d0489) (w 0x1ddc36a47238f1a 0x1b763bb86dc8dab 0x1cea371c7770dc5 0x1ddc3a1473b8eee))) (q (q (w 0x1d6e3bb875a8e87 0x1dd23b0c7770ed5 0x1ddc36347658eee 0x1d1e3bb87468d8f) (w 0x1b92398c7330e61 0x1ccc37846e58e66 0x1c1639987048de3 0x1caa36bc7330dad)) (q (w 0x1ccc36f472b8e66 0x1cce42a801c8dbf 0x72212c4250039 0xe9c00e43ab8756) (w 0x1dae3f0801c874f 0x723b7c8530039 0xea400e439d873a 0xeb61d6801c8753)))))) (q (q (q (q (q (w 0x7220fc41f0039 0x1fe400e442b8856 0x1dde424801c8eeb 0x723bdc83d0039) (w 0x210400e478190ba 0x1e4e413801c8f1b 0x723cac84d0039 0x204400e4797908a)) (q (w 0x1e6e3d4801c8f33 0x10ba00ec7c70039 0x54217401b8036 0x6600c842e802b) (w 0xc52217c19f0b09 0x190c1724585932e 0x1f1e0d48a2a8f53 0x1f8600c80150755))) (q (q (w 0x1fe625888bb0c2a 0x20460d4892705c1 0x17dc3fc854d0fc1 0x231c25884af0bba) (w 0xf041d547e1898e 0x1fe626384cd0962 0x209e16582c912e1 0x20f617382e3034e)) (q (w 0x5400c801b10b1 0xf0c2034841913a 0xaf41b34845892e 0x1a2434086390ce2) (w 0xdf418848498be2 0x214e1a8839a909b 0x175412e843d0dd5 0x18c242ac5930b2a)))) (q (q (q (w 0x70417a485d8c1e 0xeaa463c2d31177 0x15d2489c94903e6 0x25262a68927890a) (w 0x17024cbc60f116d 0xc4a515c60f03ea 0x1a5a552c10f152a 0x192433285c70c06)) (q (w 0x2aa63348906954f 0xbc2555c55d12d9 0x92416a8aad806e 0x2abe01a81548493) (w 0x2ac625284a312dd 0xb8a559c1a10b29 0x77c4b84ab5929a 0x19b4350497183b6))) (q (q (w 0xdc13b81d0956f 0x1a1432682f105e6 0x75c10a4ab98d12 0xbca55ec1a11577) (w 0x26ea124c2d50492 0x14bc4a24abf81e6 0x2b0606e877a928b 0x402561c1dd14f9)) (q (w 0x862374c00f0dd2 0x852562c11905fa 0xd12563c19b0332 0x94c09182d70cde) (w 0x25c04a88591082 0x1f4040807f0122 0x2b2644e80c30182 0x19bc2aa84b312fd))))) (q (q (q (q (w 0x120c24788409597 0x36a564c05d1592 0xb5c25a8acd820a 0x452567c0dd0246) (w 0x1843654ad181e6 0x2b4e568811b00ca 0x3cc56ac2cf0601 0x2b66297856c95af)) (q (w 0x157455b4adb8a2a 0x2b7e2c6864695bb 0x1302570c6450601 0x1a12571c3a3073e) (w 0x9143934ae58ce2 0x145c56c4ae786ae 0x164c0d583b495b3 0x2bae31d8ae98b22))) (q (q (w 0x39c576c4ed098d 0x1b043854aef895a 0xe641b5836f158a 0x2b44563839b06a6) (w 0x2bc61338ae68d83 0xe72579c1dd0b69 0x131a57ac0e101d2 0x15544204af781ce)) (q (w 0x4342718af98ab6 0x2bee25684ed11fa 0x1e0257ec63f05fd 0x2bfe45080150032) (w 0x2c0603e80710185 0x1fa2538c06d14e1 0x2c0e0cc819f0b26 0x240a55fc0f7157d)))) (q (q (q (w 0x2c1e42c8b058216 0x131426383c101c2 0xed2584c4ad09da 0x2c2e10d859900ca) (w 0x2162586c2cd0c8d 0x2162587cb0114e2 0x28fa588c1050216 0xa1434b4a3f821e)) (q (w 0xe7c25e4b138506 0xa1434d4b158746 0x128c25f4b178506 0x17b43bf871b1633) (w 0x15c42b6843708a6 0x9740c585d5162a 0x176c2eb86969637 0x2c7e106811a963b))) (q (q (w 0x90c12085d910aa 0x11e2590c7550e42 0xc92590cb210566 0x2c8e17c82f705a6) (w 0x18408c8047042d 0x2c5458c8b20964b 0x2c6c36683b11606 0x62c2b8856d08a6)) (q (w 0x2c6e1c28ab69633 0x1dfc2f64b218d52 0x97421b8b278e36 0x17545934b298baa) (w 0x2c4a595c25d164f 0x2bf6141828115fa 0x18ec2c1860b0d29 0x2cbe3628712965b)))))))) (q (q (q (q (q (q (q (w 0x2cc623c871b0ea5 0x2ba2599c37505fd 0x1d5439b8721074a 0xf742704b3588f2) (w 0x2ce612e85ec966f 0x1b1410382cd1665 0xe7c1d2877f0b2a 0x175459385ed0fbe)) (q (w 0x2cd42ec8ae89667 0x1d5439b875f1672 0x13b42714b3588f2 0xe045294b3b895a) (w 0x2cf658f859894a7 0xacc59a8433086e 0x25b259fc4530a5e 0x20e43078b418d52))) (q (q (w 0x2c844364b439062 0x160c5a1810d1676 0x1d7c59c8ae9168b 0x14ac23c87550e6e) (w 0x2d142c84b4788a6 0x14ac5a38433086e 0x4641058302968b 0x2d26032811a968f)) (q (w 0x2d1c07980f70d7e 0x2ce45818ae90c86 0x1d5420b87370ebe 0x14fa574c479166a) (w 0x3cc07b86bf0ee2 0x2c0c32181ab168e 0x10cc21b85910b32 0x2d14574840b081a)))) (q (q (q (w 0x2c6459f82b308a6 0x2ba60c5856d0ae2 0x164a58cc1fb12e5 0x1aa455b4b3f8bb2) (w 0x2d2e384870a968b 0x2c6444c4b4d8666 0xa7c4b94b199142 0x182c34b4b4f8bbe)) (q (w 0x2d4e32185b496a3 0x11e25aac75b08f1 0x1242da4a419482 0x2d66030810096af) (w 0x2d6e142828114f9 0x2ac25aec5830b25 0x2c5425f84c30762 0x2d8622d85b096bf))) (q (q (w 0x1cf41da4b6388ae 0x2d5e0238b5696cb 0xed238bc9bb0e2d 0xf742e14b678866) (w 0x18da5b5c89916d3 0x160c2c84b6d8c1e 0x104c206847896df 0x8ec2208b2696e3)) (q (w 0x16625b9c8550b26 0x2bb25bac43b0882 0x19343424aed895a 0x11045954b7785ee) (w 0x2dee0c58b1e96f3 0x1c841b6878916a1 0x2d7431d85d90dd6 0x2dec5a8cb750b26))))) (q (q (q (q (w 0x140429a8b791606 0x2df615782ab15d2 0x2ce45bfc7110f0d 0x175c34a4b818baa) (w 0xdb44a24b838bb6 0x26d25c2cb8116f2 0x2e142c98b5d0c76 0x2e042c94b859706)) (q (w 0x1a6c34a836d0c76 0x2e1621a8b8508aa 0x1b9c08a89570201 0x2c5818b390efe) (w 0x2c945c2819b033a 0x2df42b7843516f6 0xabc155818b15d2 0x2d4658f8b508017))) (q (q (w 0x2df61b686690d31 0x2e162b78b7b1709 0x4643bf86e70201 0x16441068b391666) (w 0xe9420584170b2a 0x1044004800d073e 0x62c15582af0016 0x1b9e2808a208017)) (q (w 0x16421eac3d508bd 0x126c319445f8882 0x16fa599c60f1443 0x2e263078b8787ba) (w 0x2d0a5c5c58316ad 0x2dca5c6c8390aba 0x2dd428086e70bb2 0x176428a87208dcf)))) (q (q (q (w 0x2ce42cc859316ce 0x11e43aa87370ebe 0x2d740f5473796ea 0x1b9c39b856e8eab) (w 0x1cde24d84008dcf 0x22643dd875f87ba 0x2e3e1d786a916e7 0xd2c09c4b918982)) (q (w 0x1d8403c8b910a4e 0x2e043c387850dbe 0x2e3c2cc4b919672 0x2daa5c7cb751722) (w 0x1a04324866d1632 0xd1c1cb4b198d12 0x2adc342836916d7 0x16641d78b730cda))) (q (q (w 0x2d0c5c78b190bca 0x1ba406580c7150e 0x2d0e209852b08ae 0xda45008b4f062d) (w 0x19b43428347072e 0x17942cc83af16e6 0x2e341698b8f1632 0x2a1c37480cb018e)) (q (w 0x104c5a1856f08a2 0x46c02e820b0dce 0x4540788b25055e 0x2d240c582b30556) (w 0x62c0058ae916f6 0x2c663548adc8dcf 0x82e17f820b0235 0x190c2ec870f06d6)))))) (q (q (q (q (q (w 0x1b1c3c38b390b26 0x2dd415782ab0d96 0x2c9408a80f31692 0x62c57486e7163e) (w 0x19b42f286808dcf 0x1fc45818ae98d52 0x216c5748590963f 0x2c7c373839f074a)) (q (w 0x115434a400b8016 0x2cfa373c5350ade 0x2bbc3e24ae98baa 0x11e42b74b1f9076) (w 0xec1d34b3f8a7e 0x2dee07087769687 0x139446a84c707be 0x45407884ad09da))) (q (q (w 0x3040488776971b 0x46c02e818f1602 0x18408d4b8f818a 0x1ba424d8b8e9723) (w 0x4545a488470fd2 0xaa415987b11722 0x82a5c7c51d0f9e 0xaac387836b059a)) (q (w 0x1844ff420b855e 0x27fc363820a93ff 0x218c5c78b4915a2 0x211c3f4888b171a) (w 0x218a105c00b0316 0x13b446a4b8f9676 0x12b408781070eee 0x2e3a5c9c8631676)))) (q (q (q (w 0x1943634b8f81e2 0x2e3c5a38119059e 0x211c3f4888b0e1e 0x2bbc3e74b4793fe) (w 0x2d1c1b583970696 0x62c4318b93105e 0x12fa577c2af0556 0x6e45924b478196)) (q (w 0x1c3c38586c70dea 0x2d1c5c886e8971f 0x62c5a488470fd2 0x14fa5c9c18b022a) (w 0x182c32386970946 0xbfc19881dd085e 0x1e441b582cd072e 0x2b445698b8f0ef2))) (q (q (w 0x114c5778b491726 0xabc2b685710a56 0x222c16e818b0556 0x1dda577c8470fd2) (w 0x2e3e00a801b0032 0x2e005820b15dd 0x1d52105c6e706f1 0x6941338215164a)) (q (w 0x1cb439787070e02 0x2bac3734755958e 0x145c28f87470bda 0x1c9439a877f06ae) (w 0xde456386c50e1e 0xe641cd832b0eaa 0x7ac382873c95d7 0x2dd45928b5d1616))))) (q (q (q (q (w 0x2bac0d28267042a 0x19410d4aeb8736 0x13b42624aef8356 0x164425683af1617) (w 0x2e4e2ea85d910ce 0x2e562808b710add 0x102421a853f0add 0x1d643b08b950a4e)) (q (w 0x1c9439387290e9e 0x1aa44924b9586ae 0x13b447c49258cda 0x21b444c8b97895a) (w 0x29f409a89c5124a 0x8640338b95026e 0x8e41478373050e 0xe6c1cc832b05ba))) (q (q (w 0xd4c5bf85ec826f 0xe942058b1f0b22 0x2e4c09b8aeb073e 0xe641958ac705ba) (w 0xbf408a41378736 0x2cfa17ec1a5042a 0x147c3a987790822 0x1b1438885170d82)) (q (w 0x19c5c982fd172a 0x4dc562836f06e2 0xe641958ac705ba 0x82c39041378736) (w 0x18ec59281eb0dfa 0x99c10a8b5d0b26 0x2b1c3aa8ae7034a 0x145428e851b0656)))) (q (q (q (w 0x45406486468417 0x1c9425d8b910d76 0x8f42ec83570b22 0xb7410585d50bb6) (w 0x1474577832b158e 0x19b435486848417 0x13041d78b730823 0x18403386bb094a)) (q (w 0x46c53e872500ba 0xa3c1b9828706ae 0xb74571820b0472 0xe641958347158e) (w 0x4dc28e8aef0736 0xbf41ab46c18016 0x27fc571800f0e4e 0x4dc28e86c115a2))) (q (q (w 0xe64563832b15de 0x4de00582dd0736 0xf2217ec60f0b89 0x4da225c4010896) (w 0x2abc59141378316 0x1d4e1b486988d83 0x2d7a3aac10d062d 0x10dc366477980c2)) (q (w 0x1d5c23c46cd8866 0x129403080671376 0x114c36684bf0236 0x2d2458a85710ada) (w 0x14d434c4925958e 0x2d9c2198a40955f 0x16641438af09483 0xcac563821515d2))))))) (q (q (q (q (q (q (w 0x103c1b98ae6958b 0x1d645b884790a7e 0xd5c39287270e9e 0x114c5638ac5034a) (w 0x1b7c3ae453f8656 0x1b7e21c807908f2 0x1d64007840b08f1 0x31c28481210dde)) (q (w 0xd4c08a86df0276 0x1840338a410a7e 0xe6c1cc832b0236 0x114c5778ac705ba) (w 0x2c09dc5710ada 0x19a434b440b826e 0x14fe30a896c8a13 0x1b7e1b085f911fd))) (q (q (w 0x102c09b800b1249 0x102e1248252826f 0x1c9e04b8489017d 0x11c23a7c603139d) (w 0x25c244861107c6 0x62c09b47598ab6 0x1d761a38410826f 0xea2520c18b0736)) (q (w 0x2c5204ac58036 0x85412f86009483 0x46c18b806503ae 0xdcc41782d3021a) (w 0xcac520889106e2 0x62c1cd839906d2 0x1fa4445800b05ba 0x1e44305400b826e)))) (q (q (q (w 0x2c045388776826f 0x297c27446018936 0x1924327855d0d4a 0x81417e860f0b7e) (w 0x846108811a9483 0x954129867113d1 0x222c44687cf15ce 0x1ba252fc3470fd2)) (q (w 0x46c08a8061168e 0xc5c0fd8a5f0a3a 0xe6c5a482d3021a 0xdc41b68373105e) (w 0x2904448839906d2 0xb745c688630422 0x22241ee88470fd2 0x2e00585cf0b9a))) (q (q (w 0x2a300c18f0c01 0x183c2e0400b8316 0xe5c1b48a009483 0x1aa44b983470c2e) (w 0x25ca52fc8770822 0x1aa44b68af18c2e 0x15b42958b1f8822 0xaac157870e964b)) (q (w 0xaac2e78b84967f 0x2cac5a84b7f855e 0x2d4615782ab0b9e 0x2e1607383631645) (w 0x147c5ba87cb0342 0x140429a8b50971b 0xdcc5754b5196fe 0x2e345a8839906e2))))) (q (q (q (q (w 0x20fc3f2820505ba 0x2bae25c85cf10ea 0x17025bfc3730731 0x2cf25c6c61303f6) (w 0xacc5948b350866 0x15c4229852f0276 0x297c43d8aeb0ada 0x21c42e7883f0972)) (q (w 0xd8c208413b8016 0x21dc592851d0f96 0x297e005813b10be 0xe641b883730415) (w 0x1f9428d8b510736 0x2cc2105c5cf107e 0x15c436682b308a6 0x2b6c10589250ada))) (q (q (w 0x4ec42f8a5f10f6 0x21c42e78875107e 0x1aa436f400b8016 0x5400c878c8277) (w 0x2a105c8770036 0x63c587400b8316 0x126c52fcacf124b 0x2bae15987b90552)) (q (w 0x2742397c72f06f1 0x63c5878171057e 0x19c10c49d1913a 0x2bae57587d4964b) (w 0x2a4251fca3f09c5 0x235416b80e113c6 0x14ac51f8325160e 0x139251fc4ad11aa)))) (q (q (q (w 0x131a548c3df021e 0x2a4442c8b0781c2 0x1a82594c4ad11aa 0x19b435486df06fa) (w 0x280457888e6966b 0x227435486df06fa 0x2cf61a5839695e3 0x102a5a8cb7d0dd5)) (q (w 0x17dc340440b92e6 0x154c2ac88411727 0x1b7c205861712da 0xc9444e866d0d52) (w 0xdec129440b95e2 0x2c3c15f82bb13a2 0x1b7e44e849b031e 0xdcc13286e100f5))) (q (q (w 0xe641cd80ab0152 0x1b7c3dc80670566 0x1c6c3ea86d9159e 0x226c2b2851b0a3a) (w 0x14bc29a852b10ae 0x1ee57d886b021a 0x2a60868acf0dbd 0x1fbc36fc0650ef1)) (q (w 0x1ec370c11b1136 0x21e429a8afb10d6 0x13b4594407b906e 0x27461548a5e8ef3) (w 0xaec495c92b0d0d 0x19c4e887b894bf 0x17dc15f8a5e93a3 0x2b2c0c78af91592)))))) (q (q (q (q (q (w 0x1ee444e83690152 0xe62054c36300ce 0x19c3dc849b13a2 0x21ac28e87d50152) (w 0x228c03d856d0ef2 0x21e441b82050816 0x84a054c00b111e 0xc5c57381d7034a)) (q (w 0xda41b6837301e2 0x27461cc839b0232 0x274252fc6710d0d 0x1fbc16e851d15d6) (w 0x1de443582d31136 0x20dc03d80a90ada 0x21e420588a3111e 0x28fa03dc00b040a))) (q (q (w 0x2b4c20d40a989da 0x226c3f7851b0ef3 0x1b7c08d49d190ae 0x21ac4e886e08dbf) (w 0x81429a852f0152 0x23f457c8b088153 0x2baa370c4ad09da 0xe64370886b0a3a)) (q (w 0x1ec054856d06e2 0x21e420588a3111e 0x139a005c00b040a 0x165203dcb1115f2) (w 0x1e3c30540a98b06 0x2b0c22c85b48817 0x1b860ee85830b96 0x2cda4e8c60f145d)))) (q (q (q (w 0x1a5251fc4ed095a 0xa7c1294ac98c06 0x192433885c30b7e 0x2b4e34486850bf2) (w 0x2102575c3dd0809 0x2102578c481091a 0x62c0054b099266 0x2c3e33886828017)) (q (w 0x1712594c4530ad9 0x17e43414b378c26 0x2d0a5cac25312e6 0xe1c54e4b998032) (w 0x14d429787469737 0x14d4297874a973b 0x18441ec85c4973f 0x228400d8afe9743))) (q (q (w 0x2e8e32784e895ff 0x1a6a5d2c55d10d9 0xd8c4994ba78c06 0x4344784ba98d66) (w 0x11dc2b84bab85a6 0x193c2e14bad8a36 0x3a400e4baf89d2 0xf7c5624bb181ce)) (q (w 0x3841d44ac587ae 0x2ed625688d49767 0x2ede49783c90805 0x2ec25dcc6b30015) (w 0xdc445f4bb181c2 0x16262f08588917f 0x2eee202803307f9 0x13225dec3c907f9))))) (q (q (q (q (w 0xd8c0764bbf81c2 0xbca5e0c9d5138e 0x24a43e14aad955a 0x2ee432d4bc38a3a) (w 0xeaa5dcc00b09e6 0xdfc34f4bc5896a 0xafc15d867504a6 0x2f262fb88ca978f)) (q (w 0x2f2e15d8095017d 0x2f3630b83870d3d 0xbca52bc38114ad 0x2e25e7c0e713b2) (w 0x1acc2de4bd18122 0x2c5dc882b17a7 0x2f1e5e3863697ab 0x19bc105844f0ef1))) (q (q (w 0x14543e58ba91252 0x26b442f851d0a36 0x62c43a883f0fca 0x1acc4d647798d66) (w 0x185c4b9841097af 0x1eb424d8a1717b3 0x2f6e43b82a90566 0x2f6c5ec892d1401)) (q (w 0x2dda496c6b310ee 0x29c43c64bd986c6 0x2c040e88bd901ba 0x2f662fc849b031e) (w 0x1f2c4f985350dbd 0x1eb424d863917b2 0x1f9410282a90566 0x217c43886b310ea)))) (q (q (q (w 0x1de4496887b17ae 0x2ee40c58bd50016 0x24b443d83710732 0x2f545dc818b0016) (w 0x200418c882e8017 0x1de65ad83988dbf 0x191a496cb151075 0x2d8c2b74b158a0e)) (q (w 0x2ee602583d096c7 0xad2594cb290ae1 0x1741184b2f965e 0xdbc0f082fe97ab) (w 0x2afc0f1830297b3 0x78e387870b0d8e 0x2f6e22a84510b61 0x1e243064b6396c6))) (q (q (w 0x30401680be97bb 0x2f86158839a97bf 0x1dda5f1c1ed061d 0xecc2614be5820a) (w 0x16fc23385c097cf 0xb404544678d16 0x27ca016c0bf0182 0x153c5264be9830a)) (q (w 0x5bc150809e949b 0x1adc340409f82e2 0x2fae29584d482e3 0x298a5f6c5f10d01) (w 0x17cc31c4a63809e 0x2fc600a877497df 0x2fce2c185e50b21 0x2fc600d801917e1))))))))) (q (q (q (q (q (q (q (q (w 0xeda547c3c1151d 0x1a1a39ac6bb0e6a 0x12bc2654bf58bfe 0x17d40e4859e97ef) (w 0x16fc05985c097f3 0x2fee2c3859e8167 0x2e25fec5870b39 0x1dd25ffc0950526)) (q (w 0x1392600c1030212 0x3743ba4c03895a 0x2a3e54784cc980b 0x301e07480e10ee9) (w 0x2a5e1698a970d85 0x2ca604c6b30cb9 0x98c5934c0b8b0e 0x12b42624c0d8b2a))) (q (q (w 0x19862798660981f 0x304627a83bf0989 0xbd4547c4f5151d 0x274e1af89d29827) (w 0x300a53ac0e314e9 0x38c6024c15821e 0x15f624b857c980b 0x141c25f4c1789de)) (q (w 0x67417f45078a02 0xe8435e4c198336 0xdc442d4c1b8746 0x307e0be8114983b) (w 0x131a610c4c11075 0xc0a611c4c50072 0x5fc08d4c2583ba 0x30a60bf8114984f)))) (q (q (q (w 0xbe417982d71685 0x306c41f4c2b8996 0x30be2998be8985b 0x15d2618c6170d45) (w 0x20fa619c49709de 0xf042664c358d7a 0x13b461a4c3781ca 0x131c61ac3a30742)) (q (w 0xb8c1a887c49873 0x203c0728c3b858e 0x30f60688af5073a 0x95c3a6c2450e99) (w 0xe6c1b7837106d6 0xd440c2839705c2 0xb1c20b884f0fbe 0x1aa460e8396987f))) (q (q (w 0x30763438681068e 0x15ea61ccc3d1871 0x310635b8c3d893a 0x16fa621cae31075) (w 0x173c2ca4c4587b2 0x3126307869c988f 0x312e1d183a112f5 0x191a586c3311619)) (q (w 0xe941d18c4d858e 0x18542a686a2989f 0x6c00a839c98a3 0x315616388d698a7) (w 0xe941cf81a9188d 0x315e13b81cc988f 0x2bce1d283a115e5 0x1a8a62cc59b0995))))) (q (q (q (q (w 0x157c3514c5b8aa2 0x2eec5de4c5d8c2a 0x125c27785f7177b 0x13bc41f4a7394e6) (w 0x3186336892898bf 0x30b2631c58712b9 0x2b8c41d8c39095a 0x3c40774c39904a)) (q (w 0x319e60d800a98cb 0xe52634c66d1799 0xf5c2724c6b86e2 0x31be3538ab698db) (w 0x18ca638c371072d 0x62c2b84c738c26 0x31de159839898eb 0x20fa63cc3710d2d))) (q (q (w 0x1abc4d24c7b87ba 0x138402b84e298fb 0x3206160823098ff 0x196a641c4f31435) (w 0x321e2788c858d72 0x15e2644c5f10b3d 0xdc41804c8b8322 0x167a647c2c7191b)) (q (w 0x324e3418c9185d2 0x15d264ac52b0ae9 0x3ec1804c978a9e 0x326e1df859c9933) (w 0x30b24b5c1dd12d5 0x18da64ec8251906 0xdc434d4c9f8582 0x328e60d88249943)))) (q (q (q (w 0x329625684ed11f9 0x2c14287855b0032 0x2b8c41d885109da 0x143e61c8ca3107e) (w 0x30c261cc481080d 0x12b45854ca786d2 0x302585cc1b107e 0x328c62f4297852e)) (q (w 0x328e35b884298bf 0x240a63fc64b18fd 0x5f41cb49038a96 0x152c2778b049953) (w 0x32b624885769957 0x18ba657c4970af5 0x19c08d4cb18532 0x5e40c987a71967))) (q (q (w 0x1fdc0e18c88996b 0x1adc2bf4cb5996a 0x317c65a8497196f 0x2b8c608883a996b) (w 0x94a65accb50c9e 0xaf415c86c50652 0xa2c0da86330de6 0x16d42f282630c06)) (q (w 0x1fdc2ca85910b62 0x2bac42585c915e6 0x21441d08c1b107e 0xe7c002884f0fbe) (w 0x32e624b82dd074a 0x2bd465dc4b1098d 0x1bc65ec39d1886 0x32d44238cb90066)))))) (q (q (q (q (q (w 0x23e2019c82518be 0x20ec078883f095a 0x212c57181190d7a 0xcc3fb85cf15e6) (w 0xe8c1d08cb900ba 0x32dc0bc8cb5108e 0xce4128c5f092e 0x212c1fe86bd18f5)) (q (w 0xe843fb85cf15e6 0x32f2579c4970746 0x2bcc203806f00e6 0x317c41284970066) (w 0x212a019ccb5108e 0x646294af3947e 0x2c3e2f88b0e98a7 0x18d2629c85118a5))) (q (q (w 0x161c2d04c7b852a 0x32de2a78576996b 0x15e265cc5411295 0x1af441f854b1946) (w 0x317c2b183a30742 0x144a62fc191104a 0x30ea651c5430ce6 0x2094019880f18be)) (q (w 0x131432586808067 0x1712223c445088e 0x3ec6474c3b87ba 0xcc32d885698bf) (w 0x13ec01988570d72 0x22e2019c03310ae 0x2040614cbd8316 0xd8c48a4cbf892a)))) (q (q (q (w 0x19b41b18a609983 0x331624086369987 0x331e4128c351769 0x2cba634c6a918d1) (w 0x20ea597c84f0fbe 0x2b32663cae3198e 0x2bd4663839d05ae 0x2b8c41d84ad0a1e)) (q (w 0x14ac63f851285af 0x11cc240856f18a6 0xf7c037892f080a 0xcc421850f186a) (w 0x2b8c41d84ad104a 0xb5c01988430316 0x319c1df8b0a85af 0x210c41282d70fee))) (q (q (w 0x30b4571883b0066 0x17c460e42d7904a 0x313c0c58665104a 0xb5c40780331086) (w 0x156c579450f904a 0x17dc2c88c530b92 0x1f145658c1d0bca 0xe7c2878847187e)) (q (w 0x62c571883b074a 0x306c41f8c4f0cca 0xb5c40780331086 0xce4128c9d10ae) (w 0xe5a16bc6190c61 0xf842df450f830a 0x24be1df8c0e904b 0x1672566c4b309c5))))) (q (q (q (q (w 0x193c579c5a118ae 0x303e1a883969617 0x161260ec385062d 0x30b6019885106fa) (w 0xc5a61ac6b71229 0xda43478647058a 0x30fe01983a50746 0x19b42f886a90d01)) (q (w 0x197e353865e989f 0xc4a629c385061d 0x19441894c5783ea 0x14fe2a6853e98cf) (w 0xc5c1f082db0739 0xc9c10f88f7038a 0x16842ce8277185a 0x1d32616c0330b0e))) (q (q (w 0x94c198834f04fe 0xb1416c864705c2 0x213c3ef83a310a2 0x105e0198417074a) (w 0xc4418b821f064d 0x16740d08277082e 0x105e01982dd0b42 0xc5c30181d70b71)) (q (w 0xe8432486510d4a 0x212c20b8033074a 0x216c1df8385185a 0x3c416e803312f6) (w 0xe8c26c84d50a56 0x210a20bc83f0742 0x195c20b86a589ea 0xc5a20bcae31076)))) (q (q (q (w 0x25ec42d8385132e 0xcc0fa84f51086 0x13640788ae31076 0x311c3fb83a10746) (w 0x265e16482e28e9b 0x1bf43838c2d8692 0x165414581af03ca 0x212c2e48a870b62)) (q (w 0x105c4238c470e9a 0x2442787df0742 0xcc17d83a5073e 0x27dc42d4417907e) (w 0x14ac01986650d1a 0xcb45a5468d8c06 0x213c3ef8b4d072e 0x1d3601982fb001a))) (q (q (w 0xabc1cc8c3f06f1 0x1c74380872d03ca 0x243a6823b0e1a 0x75c01982fb001a) (w 0x13d441d40098516 0x240c588430982 0x16c42da868d0c8e 0xe941cf83a30742)) (q (w 0x1a9441d400981e2 0x23c442d84c10a66 0x242e687f70632 0xe8426c84d501e2) (w 0xb4c41f839f0746 0x260198417101e 0x13d4006c9431075 0x20fc1cf8c4b1086))))))) (q (q (q (q (q (q (w 0x20fc1cf800c8477 0x1a362c388f4801b 0x19d41ce812b0689 0x7240e582e904a6) (w 0xb4c428858712ba 0x1e9a095c033070a 0xe6c15482b31666 0x6842f28b23068e)) (q (w 0x211c2e785950b22 0x2bd4421818b0256 0x7f43fb800d09ea 0xc4460e831903f6) (w 0x3c411d885b070a 0xb4c32b83a5073e 0x212c0198417101e 0xe8c1d084d90012))) (q (q (w 0xc641794009907e 0x262768008801b 0x4ae18c81c312f1 0xe7c1d180091841) (w 0x8ee46183028013 0x6400a801b0ef5 0xf9c5e2441790d2 0x18c2352c4e709c6)) (q (w 0x1a241ae86130572 0x7c415c82348e3b 0x11a402883e88e9b 0x1baa234c3fd080e) (w 0x196a3d3c37506ee 0xec0e647df89ee 0x25e62ce827311eb 0x245434086490b3e)))) (q (q (q (w 0x7924fbc6b30be2 0x2bd62d885b50516 0x2a32599c58711ed 0x4442b74a8d8906) (w 0x94c1ae8a5e8223 0x28760678a1c9697 0x94a5e2c4b31971 0xe041bd897317ea)) (q (w 0x30861a0813097eb 0x30fe23f848b0031 0xc0263fc37d1401 0x32e607d8c9d9186) (w 0x1a0413d833904a5 0xbc1164cc78d0a 0x209c1714cc9806e 0xc0c02584d8904f))) (q (q (w 0x11441e940ff81fe 0xdc429989529997 0x333e35687f0999b 0x22b2668c0fb0605) (w 0x4ac3f44cd38a66 0x33562e685c90fb2 0x1a1a66bc6610fc9 0x2f0413b89939326)) (q (w 0x1ef44cc899106c6 0xdec129818b13e6 0x3c43618a7906d2 0xc6c3f687e319a6) (w 0xc6c66b898d0a66 0x2f06084876a9323 0x28d2664c26d1991 0x26446674cd78636))))) (q (q (q (q (w 0x264666b87e70b7a 0x51606081450179 0x245a45dc0e91175 0x13b45da4917821e) (w 0x94c2c489c8976b 0x27263f681bb0386 0x5f4667c05d0235 0x94c178826d046e)) (q (w 0x3743de89c906f6 0x22a453c87ed01aa 0xc64169831303ea 0x94c1368aac9393) (w 0x704017823706f6 0x22a40f989c90ed6 0xb4c3f6831314f2 0xbc11949c98632))) (q (q (w 0xc345e08cd78382 0x1ef266cc0cf0632 0x1543b580e3183e 0x3c40678cd9061e) (w 0x272618c82d31392 0x25ca66cc3810629 0x40c5e04cdb8fda 0x336c0f68381062a)) (q (w 0xb4c17982f50382 0x101a4e4c9c90632 0x7ec5244bc18936 0x1741e5805a9493) (w 0x1cdc3cf4cdb8b6a 0x46a39bc3af0796 0x454078809919b6 0x5f40fc819f0336)))) (q (q (q (w 0x39c07087bd0ed6 0x26443f785cd01d2 0x1cda3b5c9c90fb2 0x13042da82b300ba) (w 0x1f8c2508ac7042e 0x6640cd85cd0ed6 0x1fbc4e487d9033e 0x17942c947379322)) (q (w 0x292431987e90ed7 0xacc3cf86130936 0x67c0cc8ac70552 0x1fa43098a488f7b) (w 0x1f8e3f587bd0b9e 0x1f644c887ef0e6e 0xf7451b47379392 0x1ef42e787e91493))) (q (q (w 0x1f644c887ef03f6 0xf223dec7e51392 0x13b401c84490be2 0x126c31984050802) (w 0x1741e586030f3e 0x16d42d982a90566 0x6640cd8ac7042e 0x26443f785cd033e)) (q (w 0x1fac3f289c90fb2 0x1fa239bc7370f7a 0x18cc2f28b5d0be2 0xacc301879f0936) (w 0x66c56385b30552 0x33543dec19f0332 0x1fbc39b89c90fb2 0x26443f787e31322)))))) (q (q (q (q (q (w 0x6a39bc9c90fb2 0x2d0c1dd84b5133a 0x1f8e2f8859f0b3a 0x17c42cf81c91255) (w 0x161c39b87ed12e6 0x17343f585cf0fd2 0x26443f789c90fb2 0x23ee47d84d68fdf)) (q (w 0x25cc495ca890d29 0x1cdc3f687e70a66 0x18cc30787f10c06 0x85c033879f0936) (w 0x2b1c15481990336 0x1f643f787bd0fd6 0x126c31c86b71392 0x19c3cf8ac70552))) (q (q (w 0x1fbc0cc819b042e 0x2c0a39bc9c90fb2 0x1e3a3dec5e50be2 0x1b9c30584790eb6) (w 0x15bc2b684350d2a 0x1cda4c8c5330316 0x2e2239bc7ef0f7a 0x1fbc3de499d8b0e)) (q (w 0x28dc0fe87e28f7b 0x1f8e1ee85870c22 0x180c3f185b30fd5 0x1fb40cd849b0c66) (w 0x1fbc16982a9033e 0x126427784068fc7 0x2c2ca87e7075e 0x1f943de87e30fd2)))) (q (q (q (w 0x174033879f0e6e 0x6640cd8ac7042e 0x1fbc4e487d9033e 0x6740cd89568333) (w 0x22b20cfc1990fba 0x814192473781f6 0x30641b48adc8f3f 0x1f743f2819f0fe2)) (q (w 0x6643ee8cd10332 0x28020ccc19d0336 0xd1c343419b8c1e 0x1ef62c38b86833b) (w 0x664354819f0fe1 0x67e32584e88333 0x139a3ecc4ef09c5 0x7c459b47dd89de))) (q (q (w 0x1f960bd811a8fc7 0x33123f3c3bf0995 0x13e447447e98c2a 0x119e30784668fd7) (w 0x6660cc89fb0fb5 0x19723edc3471281 0x192c26547ed863a 0x1fc621a85268fdf)) (q (w 0x5d24e4c533134d 0x13d42bf49fb8702 0x18f44bd4a89892e 0x27a2563c6e708a2) (w 0x11cc2b74b0385b2 0xe6a60cc52b1687 0x17e43444cc58316 0x17dc248863899a3))))) (q (q (q (q (w 0x10be1d2842e99ab 0x66a54bc31b152d 0x13b4497419b8d52 0x336e18c88c6925f) (w 0x2a1a4a4c6b11291 0x172453e4cdd8b92 0x33862e48b8a99bf 0x1fe2661c6a91985)) (q (w 0x17245ae47f989ea 0x1f8635887e099c7 0x2b0a672c18718ed 0x278c6094ac38b96) (w 0x29ce35b8a729827 0x2eda366c4350d99 0x22225dbc4030072 0x1ee2673c5cd0b9e))) (q (q (w 0x1e82674c80900ea 0x1eca675cc0500da 0x2162676c7b10b92 0x2442677c80900de) (w 0x146c20d4cf18352 0x160c4c34cf38a2a 0x2ddc3258c58930f 0x39c1b186850d12)) (q (w 0x2e6600d8b9898b3 0x8a41fb86370c32 0x94c01d844903a2 0x9dc26384cb05e6) (w 0x192c32686710cde 0x24a45bb86890bc6 0xb92114c0e706c6 0x18410b4cf58366)))) (q (q (q (w 0x66439a4cf783be 0x33e6355896c8e6b 0x33ee2fc82bf0c71 0x195267ec66f1251) (w 0x11243444cff8b12 0x340e24c857e9a03 0x341625480f509b1 0x66415a8b2f0e2d)) (q (w 0xcac19682fe8e2f 0x26064c085b2965f 0x45a683c2850506 0x22345c74d0981f6) (w 0x342e3368654971f 0x34362fc83610d11 0x25b430b827b1541 0x1a042fb8b8f0a86))) (q (q (w 0x19b4446853f1212 0x125c27a85748a7f 0x343e07a84d69543 0x25ba688c5cf1015) (w 0x22b426a80f5079a 0x1dc429e496f8332 0x3a45d9453d8e42 0x3f416783028ee3)) (q (w 0x344e12b81b89767 0x8ea68ac6f30371 0x180c1534d1781f6 0x164413185ec9a33) (w 0x346e32082638b2a 0x6400a801b0f35 0x1a9c4b64d1d8f6e 0x348627584c49a3f)))))))) (q (q (q (q (q (q (q (w 0x2f82006c2d30019 0x4143524be1830e 0x28ea009c0130a96 0x14dc34a46a587ba) (w 0x22f434b4a3b8cce 0x348e3a283d2917b 0x66429b85390dd5 0x124c24380149a4b)) (q (w 0x34a63558b1a9a4f 0x15b2695c64f0995 0x26d221ac56f086a 0x66452349b58332) (w 0x20f60cc883c948f 0x21524b8c19912e1 0x66435d48558332 0x3e0cc800e8d77))) (q (q (w 0x2ac235fc1990d7d 0x6643654ab18332 0x26ee0cc89ba8d97 0x1c3a363c1990d8d) (w 0x664388470f8332 0x1c2e0cc870a8e23 0x1c1a362c1990d89 0x66412247078332)) (q (w 0x2d7e0cc8b5e848b 0x2d42374c1990dd1 0x6643754b518332 0x2d360cc8b4c8dd7) (w 0x2b9a59fc199167d 0x6645c04ae78332 0x2afe0cc8abe9703 0x1e9a0f1c19903c5)))) (q (q (q (w 0x66441347a78332 0x209e00c87748333 0x79a696c6b30fd9 0x20c2697c6c70e06) (w 0x1da2698c82f0b92 0x34d63f88d338e46 0x1baa69bc6c70e1d 0xc4a69ccb310562)) (q (w 0x6a43fe4d3b916e 0x11bc05e4d3d90e2 0x2f62fc82750c66 0x17b213ac6210c65) (w 0x160c4c38593087a 0x7b41894d3f8352 0x35063438b4b0c9a 0x19c418981ed04a5))) (q (q (w 0x9ac3194d438c9a 0x1aec3674d4584ee 0x1b1c37c46cf80d2 0x1bfc0f24d47836e) (w 0x14542b64d498e16 0x643cb4d4b8a5a 0x3536441801b002a 0x353e2fb848d0c5d)) (q (w 0x2cfa6a8c6cb0835 0x354e1cb839b06d6 0x355618186430b65 0x355e25a810709c5) (w 0x5526acc5f10c71 0xb920aec15302ba 0xc41174d5b8352 0x19343404d5d846a))))) (q (q (q (q (w 0x27364e685c49abf 0x3586123824d06cd 0x271a122c2450e5d 0x14b43a5472f8632) (w 0xa143054d638a62 0x133401783fe9acb 0xc6445d4d678782 0x35a607484ca9177)) (q (w 0x326a64cc2c71931 0x209264dc5e10bba 0xf4a412c5e10bbe 0x2e3a6b5c74b0e82) (w 0x7744c14d6d8352 0x26f60d489bc9adf 0xc126b8c1dd0431 0xf2c2e24d738d26))) (q (q (w 0x348e3658d229aeb 0x27d618b83cb13e9 0x7d41e58a051069 0x21dc2e085bf03ae) (w 0x35de2ef85e1170e 0x23d62cf88f50b39 0x35e62f085dd0496 0x220c35c849d0c5d)) (q (w 0x17842ee85df0166 0x178c24f86549af7 0xf7443b4d7d8bc2 0x127435b862e9aff) (w 0xb0c2ee85df1b03 0x26426c1c24f0496 0x25ec31e88af06e6 0xf741e588770a66)))) (q (q (q (w 0x220c05085a71142 0x93c12582c31b06 0x177c2f189f89b07 0x207c1698d7c93f3) (w 0x5dc0c78130903f 0x177c2df413182ea 0x3441d44d7d8bc2 0x62c4be40398072)) (q (w 0x360e6c18d7c9b0b 0x173c10a81a9103d 0x12844348c9b111a 0x35ec44e89f909aa) (w 0x17842e081d70796 0x20940ff8d7f0bbe 0x177c6be8d830b82 0xb0c40382a90bc2))) (q (q (w 0x354240fc24f0496 0x24142cf482588a6 0x1774128824f111a 0x62c1cc49058bc2) (w 0x3ec57086bc93f3 0x34862568d2095c3 0x1eda40fcd77103d 0x1eda6bbc18d0582)) (q (w 0x35ee1cd82c1030e 0xd1c2ee85e30d0d 0x296e52d84ca9afb 0x1f626bfc6b70d11) (w 0x35f46bd47d98ca6 0x35f46624d7b8552 0x361e26983049b07 0x362612f82670b25)))))) (q (q (q (q (q (w 0x362e2e48c9b1119 0x36361a4834f0e21 0x18ba6c7c2a90731 0x17742ef849b0d66) (w 0x35ec127824b0586 0x7745a989569b23 0x108c2cf83c896a7 0x220a6c9c5e10bba)) (q (w 0xb0c2ee85df1b02 0x36066bd824f0496 0x25ec66e84a912e1 0x20d26cac8510ba6) (w 0x16c0788109199a 0x1c2a6cbc06d0122 0x25c44dd8a7d0c0e 0x365c1e78733018a))) (q (q (w 0x6940d58d950796 0xf0444685830b2a 0xb0c42885d31936 0x14cc5be824f0496) (w 0x207c44a88070b9a 0x36046c8889d1af6 0x250c4344d95875e 0x132a6cac3af1b2a)) (q (w 0x13f439984b1143a 0xff405680b700e2 0xb0c24d84011b2e 0x1a2c2b0824f0496) (w 0x35ec2b1842d0852 0x21dc6ca8d811b22 0x4c61b48130815b 0x25ec00b8091115e)))) (q (q (q (w 0x2b41e583e900ae 0x94443b85610a66 0x92c161842d0852 0x207c6bd868b049e) (w 0xc9a056cd810ac6 0x1cce18b831505a6 0xda41b88835021a 0xaa4056818b0732)) (q (w 0x2b66c08d911af6 0xda441ac0f1062d 0x126c354862e943b 0x2b445085dd0bbe) (w 0x93c1258d7b0586 0x35ee37a870a815b 0xc126c0c3711b1d 0x361c4f74d8f83ba))) (q (q (w 0x361e0ee837116a6 0x89602782250405 0x80c10080591829 0x177410e859e982b) (w 0x30526cac0ad0bc2 0x8942024c1589da 0x16412582c30936 0x207c056824f0406)) (q (w 0x62c09883989b2f 0x365c27a88830ac2 0x10b421482510d16 0x5c12582c30552) (w 0x3054101805300aa 0x14e40f824f015a 0x178c1c286a90d3d 0x80402988a10bbe))))) (q (q (q (q (w 0x14e127881f015a 0x2a4a098c2a91b05 0xf2c098888309ea 0x14c6ca888d19ba) (w 0x93c056822503ae 0x1692029c81f112a 0xf0c6c94131843a 0x201c446821d0262)) (q (w 0x22542ee85cd0b92 0x4c602980ad103e 0x17741cd83471afd 0xb043db81870552) (w 0x8761e484008403 0x127402c80530b16 0x92c21182c3044a 0x93c10082030022))) (q (q (w 0x1692125c81f015a 0x1774125888d1b26 0x93c101801100a6 0x201c10a81a1103e) (w 0x80415480ad03ae 0x167a098c8830262 0x1774482880712ce 0x2b40eb82a90bc2)) (q (w 0x36546bc42018b16 0x365440342018402 0x207c44a82010b9a 0x35f46bb839a8403) (w 0x15b2125c1310552 0x1e44679860d0d26 0xe64147832b0e22 0x8540d2818b0736)))) (q (q (q (w 0x21442e9824b100e 0x116402988690552 0x4c42e48cdd14fa 0x207c44a8201111a) (w 0x2272029c0ad03ae 0x18c4029c0531b22 0x3282056c5dd0bbe 0x1acc05641318a66)) (q (w 0x2bd436387028403 0x6a4170424b81ea 0x9460d082e6849f 0xbfa161c1d719bd) (w 0x181434a4423859a 0x13ac2bb44298a6a 0x1b1c59f442d8a96 0x694157821a8ac3))) (q (q (w 0x134c07d8af48bc7 0x284a40fc58319c2 0x241625882db0206 0x16524b3c0f5022d) (w 0x33720d5c1ab0766 0x106a509c1df079e 0x177c3194c158a72 0x1eda6bbc0530bba)) (q (w 0x201c6bb849b1966 0x2b435b88830316 0x2cec2608868815b 0x3c457a8583076e) (w 0x4541e880cb01e6 0x1bfc39c87411376 0x14ac42885d3173e 0x201e29988770a6a))))))) (q (q (q (q (q (q (w 0x21a464d8b6f1119 0x201c28d843b0882 0x225408d806300be 0x1edc2998877170e) (w 0x11cc24d85710ade 0x17842ee85df0c66 0x1aa4450820500a6 0x201e35b88830316)) (q (w 0x223655889770981 0x17246c588690a36 0x1edc031805f112a 0x174c24d811b170e) (w 0x80444e88510bc2 0x17742ef80530c66 0x140429a853310ee 0x18cc23985710ade))) (q (q (w 0x2284441818b100e 0x17742ef86a90d6e 0x177c056863100a6 0x1422029c0530bba) (w 0x13bc51440ad86da 0x46c03286c68403 0x3d407c86ca8ba7 0x177e1a386888bbb)) (q (w 0x267a2f0c4f50aed 0x1ede07d80450086 0x1bf208fc335023d 0x2f8403448078e0e) (w 0x201e40381e690a3 0x21a61b9836d0e1d 0x282a43bc4590835 0x75c182488381ca)))) (q (q (q (w 0x227631d85b2912b 0x2286143828f0b65 0xe544c1820705c1 0xb6c508499f858e) (w 0xffe23983fe9417 0x2682508c18d18ed 0x260a514c8d70c8a 0x45a63bc36903ae)) (q (w 0x86264dc06101f2 0x35de1e980450096 0xe6c6bcc35310d1 0x19dc1bd83449afb) (w 0x2764129801b0246 0x24404a80970eea 0x34a26c1c05305a6 0x1aac55b4d298aa2))) (q (q (w 0x1b2c1e784d89b17 0xcb41ca4d918bba 0x24a2196c71f0666 0x318444c4d938d6e) (w 0x117c25e4c618fa2 0x30743eb445f8762 0x1c3432344bd8f86 0x2242386c5db0486)) (q (w 0x18326cac87d0a7e 0x81c53e8cdd08b2 0x1e1c3c88b3919c6 0x14dc5be4d9796b6) (w 0x175c302870f0836 0x2ce4671820714fa 0x364436387871b2e 0x2ce650982ab055e))))) (q (q (q (q (w 0x14946cbc5050c8d 0x3644363876d065a 0x2ba41048a7c865b 0x1d8c38d8d918bae) (w 0x136428384570a4a 0xcb407a8967115a 0x12fc21d839f05ba 0x160c25084c10766)) (q (w 0xf345b0432d9426 0x1c3420d8b6192de 0x45407a85dd001e 0x284c196817d0a32) (w 0x10ec1cf82dd0b06 0x128426083b3097e 0x24cc2a78a9e865b 0x1adc1b18cfd195e))) (q (q (w 0x2fc254fc0530322 0x33f465789330a9e 0x14c0c886b706c6 0x36660c3806897e3) (w 0x141c22b8b2b19c5 0x259c45684d9041a 0x10ec1cf8b3901ea 0x128426083b3097e)) (q (w 0x1c345b0874a92cf 0x2ce6250800f1376 0x1c8e39187690a49 0xf2c0c98beb1881) (w 0x17403384010f66 0x2a7c3e8817d0236 0x128426083af092e 0x1582196c32d10fe)))) (q (q (q (w 0x226407a80f916fa 0x224c2958551115a 0x11ac04883e88ac3 0x31021f4c4010182) (w 0x1ecc43f81930ac2 0xe7c19682b312ce 0xcb625084c10766 0x1774283876d0a49)) (q (w 0x10ec1cf84d909aa 0x11ae25084bf0982 0x100c200849709f9 0x1eec307896c8ac3) (w 0x32bc0c987b510d2 0xe641cd83530d6e 0x13f45e087ae8ed3 0x1b1c08d80670ed2))) (q (q (w 0x3d407c852b02fa 0xf2c26c84d508d6 0x133c25c86570ac2 0x1284260839f075e) (w 0x2a7e20985248ed3 0x1d143b6846b1aee 0x45c08d85dd02fa 0x10ec1cf876900ba)) (q (w 0x169c25084bf0982 0x1da625084c10766 0x2d86292841307a5 0x17740be87450eda) (w 0x17408b811b01f2 0x158626783cb0ac2 0xd2c1cb83350271 0x83403c8ae90e1e)))))) (q (q (q (q (q (w 0x1b1c35d811b0db2 0x11ac07a80f902fa 0x12e432b856109b2 0x12fc21d839f075e) (w 0x169c25084c10766 0x1b6615582af0566 0x1d143b68b6108d5 0x46c07c85dd02fa)) (q (w 0x130421d839f022e 0x1da25b0c4a1097e 0x15fa196c32d0db2 0x160c4c846d98326) (w 0x8e46c483790c76 0x27e41cd832b06ae 0x332c26a43798316 0x2ba46b187698ade))) (q (q (w 0x10ec1bc8967041a 0x46c03384bf0a3a 0x1cb42ee87451376 0x3d436387290d7e) (w 0x62c08a80f9073e 0xde625084c10766 0x2ce2196c2dd065a 0x146408a80f501f2)) (q (w 0x130421d839f02fa 0x1a2396c4a1097e 0x1efa4b3c41b0dae 0xecc2c1872d17e2) (w 0xcb416e84a10982 0x202a4c8c32d0ffe 0x141c20d8b350a72 0x136426a85dd0a56)))) (q (q (q (w 0xe7c1d784b90ac2 0x128425f84c10876 0x264432b8053100a 0x1fd425084c10766) (w 0x22943b44991865a 0x26ec3a2841b1ac6 0x45407a80f90bba 0x20144c8818b0a2a)) (q (w 0xe7c21d83b3065a 0xcb625084bf0982 0x1c323b4c3850335 0x14543a5470d8bb2) (w 0x135421a856d08a2 0x15c2452c4a10ade 0x358c67989918d9a 0x3c38688a50a62))) (q (q (w 0x128407c85dd1376 0x175c6a84bc18316 0x2fae0ee8ac31766 0x1cfc1048ae90e41) (w 0x2fac69183d31766 0x141c21d83b30f6e 0x306c25f84c11a12 0x22b425086bd08ae)) (q (w 0x1edc4b34bb381f6 0x141c21d83b3030e 0x12fc26088b91a12 0x128435e84571836) (w 0x2ecc40280fb115a 0x7ec59b432d865a 0x86c14081ea92cf 0x19c10d4b37842e))))) (q (q (q (q (w 0x1d8c22b871a97d7 0x10ec283852508d6 0x11ae25084bf0982 0x4545f8c5dd19e5) (w 0x128425f85670a62 0x1b2c03081169ac7 0x1c1e94d778bba 0x17746bb873f09b2)) (q (w 0x3326cdc41b0e42 0x2b5c167817b023e 0x1bc436b86cb00d2 0x10ec1d987b70836) (w 0x130445c8d090a0e 0x128435e8457097e 0x1cd20bdc0fb115a 0xe8407c82cf81ea))) (q (q (w 0x367e21d84d51b3b 0x221c660c6b71981 0xb4c25e8c1d1122 0x1f0c6618838897b) (w 0x12f625e8da1905e 0x75c2d7838f0d36 0x85c10d818b02fa 0x1cd4012802b1692)) (q (w 0xabc3854da38742 0x2cdc10d82810dfe 0x367c012802b042e 0x3e407d8b8316fa) (w 0x369e0be85249b4b 0x1d443a183d30826 0x2cdc0c586fd0e06 0x367c012802b1692)))) (q (q (q (w 0x3c425084d51b46 0x10ec07c80f501f6 0x22b425084bf0982 0xe7c39a4751865a) (w 0x1c6a6d4c0f51b47 0xe3c25e8539163a 0x3c42b385250ec6 0x3ec1cf817d03ae)) (q (w 0x94015821b042e 0x326c21d8da91692 0x12fc19684c10a0e 0x100225ec7510942) (w 0x25dc44087b50932 0x17403280670ace 0x45c08a83cb08ae 0xe7c21d84bd09b2))) (q (q (w 0x12fc2608507075e 0x12f63a8832d0942 0x1d4610b8d130431 0x3d43dac43b0e69) (w 0x261400c4b1d81f2 0x1e846028ceb0122 0x204413498580a6 0x26140a781550246)) (w 0x12640c885450a9e 0x413c0530f42 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14563614787),(5,1026920227353051177),(6,846777347407683732),(7,1805979735667294212),(9,1040455223477985427),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(22,515044718053547161499015979150),(25,1491011),(26,125355601207437),(28,896324638145159302),(41,235),(61,74961370777932934717407352),(79,67102983767830900373586054),(84,468430992873914404),(86,8523726907),(89,1121527164602957921),(94,62871780364735886086250632),(119,794646),(127,391858251249369095),(136,436900846270341129),(143,1270064577169817627),(148,1126021967331434643),(149,1031424932129874068),(152,572017632325853239),(155,1837529677708247086),(157,17114243245),(162,62870636581021727692275848),(174,1004406081533935756),(184,16779149537),(189,32040260853950463714189352),(204,262463237818372264577114095620),(205,17114652862),(206,16779149373),(207,1130525566690705558),(213,3837377684775725506565),(218,10773132750418941878276),(219,10773348923201055662084),(220,10773348927599370608644),(231,47834460635158),(241,17614360195764928077450771906454241284),(242,10846928735012546469894),(243,10847144907794660253702),(244,10847144912192706764806),(245,10847144912193109417990),(256,123709488234656),(261,981902380337037398),(264,57727649128480),(270,68916594074382001775902852),(274,1035925232752582793),(276,1153046863228084381),(285,423386197419933718),(290,38085074311363111413989420),(292,8412562077158187901096),(293,141574580437447695475963887612291631333380),(295,454896551270432809),(296,11073454133),(305,13429698115553714602052),(312,1153022671824756909),(314,76775497444674020832575662),(324,30239925592079),(331,4564057206446336809721012212007047),(353,752167665607172197),(359,247614304797868557027942383620),(360,14351828127814722674706),(363,1153051260871901359),(382,140203236311206),(406,54710091988563472859979861),(430,128655545450653),(444,2454429084098979485874383187509289),(446,1148546560659218604),(462,80273342496835),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(474,1459212463857246212),(475,1459221259950268420),(484,1026937276964839556),(488,1468220762757849094),(489,1468229558850871302),(490,6612337908430164117279736797970438),(500,569517103277352646072343863432),(511,972886384317628497),(517,1819515279198765102),(520,2089148),(523,981901280825409620),(525,15053020595190753755202),(527,112709740839044),(529,34088820334630),(530,113809252466820),(532,572024229798355023),(533,120406322233476),(534,1013428127954239648),(535,224307217989731),(538,53332622811168),(547,1153040266158547149),(549,68916594074378699415814276),(559,3837377684775725842509),(563,140204444541154),(564,8818579613909079687364),(565,262472306053444603284876918788),(597,14351972260597132320786),(606,54710091988563471920439337),(643,6376087637),(644,69826370846779),(647,53330475188253),(648,6715317457704702353462),(670,311992929976338370547801489474),(671,1153061707642052708),(688,337595336503064107127692339132916126203908),(702,1153045214564909216),(706,70730683699002957085638806),(708,15436906723),(721,1153051262348460196),(733,9194176534),(734,140754199961781),(745,14942159959822279262214),(750,1842020080779714564),(751,17181802557),(752,1013431976244936864),(753,468429889603969032),(756,200118431940684),(757,200118431940652),(758,200118431744044),(759,1639370194458083372),(768,8412508017467434606692),(773,1648378493358686254),(774,1648386740299874350),(784,1144045712428351662),(815,140204444418232),(816,16711868600),(817,140754200305848),(821,1837537925454839866),(826,140204578291884),(838,15504023765),(850,1040455223679320279),(861,1751936540138848260),(862,47834259308599),(863,1769950938648330244),(864,614087175194057665829984772244),(865,1121500773102297238),(866,1751958533056086060),(867,1823994134176776196),(868,3318039),(869,1842008532686258180),(870,468429892288651341),(871,19948751844240868136501252),(873,3252489),(874,3318025),(875,3350793),(876,1153045214162190481),(878,3318029),(879,8412548563055132721192),(880,463926292258414633),(881,3318031),(882,3350799),(883,572024229395554336),(884,25994340335139282386731012),(885,262470492037476332793191841836),(888,3350811),(890,3252517),(891,3285285),(893,3186983),(895,3252519),(896,3285287),(898,3350823),(899,1769972931565568044),(900,14646976032994075500562),(901,1783483730447679532),(902,14757877189211370979346),(903,1819512527466643500),(904,1842030525603495980),(907,1176501089039917271056484411686916),(909,14352044320389790793794),(910,9445795943909713846429),(911,14905230450026009223186),(912,14499618272979467206722),(913,262472305979671133941301526556),(915,932341890627543180),(917,3350845),(918,2109625644049759209290042225958916),(919,846777347407683748),(920,3350847),(921,9150440845105727586454),(922,30225949706249592599789572),(923,51682885673015),(924,3252549),(925,3318085),(928,3252551),(929,3318087),(931,14942340130748496445506),(932,15052948535398095282194),(933,14610298737421724516418),(934,1040432680737775752),(935,131404458352762),(936,722988418703555085364703068164),(937,105011884277854),(938,968378385771675814),(940,127008023109777),(941,3318097),(942,2089021),(943,1040449724577095816),(944,3318109),(946,3318111),(948,17114652855),(949,1067410293070250020),(951,80273342496875),(952,959376134184804486),(954,756685010740740136),(955,1026900988382969956),(956,3837386693622704234528),(957,954843394345042004),(960,1143994578694602878),(966,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,1008886589873487968),(972,810728206269186100),(973,657604719426961424),(975,136351858475049),(979,2576128490155799620174094440783916),(980,6644211748),(986,30226576895548098724544516),(987,47832446869511),(990,130857387729111),(995,486445941139087401),(1004,1013431976378917014),(1005,17180762173),(1006,1013431976379072662),(1007,140754200305877),(1008,1148541614534860948),(1009,127006881996969),(1010,1946296328),(1011,125908377288852),(1012,140754602811568),(1013,17114800341),(1014,140754199961769),(1015,138003005079700),(1016,12839352759550854438940),(1020,123709353525382),(1027,262474118076930293647676858374),(1032,3837377668281373466665),(1039,5963328036398969960842355181682711),(1042,2150170653798360943369593620054020),(1043,4564094338905339124924048537354256),(1050,855784546461073431),(1054,262463237818372264577114382342),(1056,1117012568181407864),(1058,1031448024222597253),(1060,9445764404415248539804),(1062,77077654905422054654574742),(1064,79791317906538344745058308),(1065,29140279623709),(1066,17282012711237326575327518455906025508),(1068,1116972980930379896),(1070,1153061708178972848),(1076,1819524075560099884),(1083,123314529255307582965866562),(1089,1031443076219117701),(1094,2150183033198901380137632321814532),(1098,91813382119446),(1102,554003234286264358),(1104,468430992672546863),(1106,980480551227332701892322541600),(1107,828761848849604741),(1108,855785096552554646),(1109,6936804533563372576901),(1110,51682885672982),(1111,69825297276990),(1112,96113661366432238636785710),(1113,4026982453),(1114,125909249400996),(1115,130857387319462),(1116,5838921760),(1117,7859137233649826865285),(1118,572017629976780822),(1119,69825297047574),(1120,1013432525396541492),(1121,51682885394454),(1122,138003206545556),(1123,6789226077374068719749),(1124,34088551882774),(1125,17181958380),(1126,6174728277),(1127,6936791011218812985484),(1128,123709488226454),(1129,972894631594459269),(1130,972894631594729605),(1131,3557179421),(1132,5570469917),(1133,130304208306228),(1134,130306355789908),(1135,495453140528439366),(1136,977380083239649332),(1137,51682885673030),(1138,12950091770787864870978),(1139,17181958332),(1140,17114800344),(1141,1008925072243490912),(1142,7932847631706153353351),(1143,1148519072331514006),(1144,1148519072331612310),(1145,15369781444),(1146,8707894651362471149736),(1147,1040455772025577641),(1148,1040450275608510614),(1149,572017632124526614),(1150,118761551708365),(1151,140754603049148),(1152,1148519072331636886),(1153,1013428677843796103),(1154,117110270566547),(1155,69827176415287),(1156,17114603708),(1157,8412724170455587283040),(1158,75867068878839691840135316),(1159,118761551667348),(1160,3691421732),(1161,63777626210742464689619076),(1162,17181745340),(1163,7932928714643804070023),(1164,846777897163399315),(1165,959370087072440467),(1166,118210855846020),(1167,828762948696719423),(1168,3579051173862111920140),(1169,17181917245),(1170,74961075454361527884324984),(1171,1153045214564909263),(1172,140754267054237),(1173,1062952874676174942),(1174,14227832899),(1175,15369691349),(1176,1053947328648847525),(1177,17181548732),(1178,828762948898103444),(1179,7010591510958125162646),(1180,7859195784293474664596),(1181,8449568155845845655700),(1182,17114800312),(1183,140754199945385),(1184,17181409389),(1185,5839167556),(1186,69825498669118),(1187,140753462141136),(1188,140202833805519),(1189,122060489244826),(1190,5704810547),(1191,1144045712428294318),(1192,140751448416425),(1193,572008835561537558),(1194,55529364168745),(1195,69822679760934),(1196,9371954918370892693659),(1197,628941247698974383220416757902),(1198,125909249728676),(1199,5570527285),(1200,105007051849766),(1201,274854729019115366590001463342),(1202,2576140874392781259207890914787391),(1203,127006882062511),(1204,69825297047590),(1205,4685936918815998140457),(1206,140754603065566),(1207,144296839291692997547935750815164783443972),(1208,2150190453584585897409895756611588),(1209,128655545508014),(1210,32989040255012),(1211,262473514794756239832709087236),(1212,71335072983966311997833381),(1213,572010484829143110),(1214,69822679744544),(1215,1126021967331868829),(1216,4058752127206357917734),(1217,34088551882790),(1219,3837386693623106936873),(1220,76774980719648480066453646),(1221,8633904989444968202388),(1222,16711852216),(1223,8707894651356564856914),(1224,31435797989182994966487072),(1225,1062952874676043838),(1226,3837377660034230853670),(1227,4027015221),(1228,828762948898103429),(1229,69822679785510),(1230,140203236565207),(1231,279256165937225769),(1232,53332018872349),(1233,896286151345365074),(1234,17181909217),(1235,6510329948),(1236,1153052360450629799),(1237,140753461969069),(1238,17181909205),(1239,833265998501306502),(1240,1067457027616506011),(1241,1031448573777313925),(1242,38387896255756103330676780),(1243,572010484829044791),(1244,11878760480),(1245,1787965337157812228),(1246,454914145603985449),(1247,794632),(1248,8191210155471317213334),(1249,846764701413179539),(1250,1237024),(1251,846777897297813668),(1252,69825498677335),(1253,4746655843864697994391114873102486),(1254,71939720383737310022566057),(1255,105011884277870),(1256,1153061707843215536),(1257,8449437548707872874653),(1258,1121496924677243028),(1259,8254881845),(1260,1053946228801650845),(1261,140202431103133),(1262,53332018757661),(1263,7674638254518985392264),(1264,1121499673590669445),(1265,828761849185280148),(1266,6510329936),(1267,1121499673590669476),(1268,9224227824150620029085),(1269,13221142610),(1270,69825297104947),(1271,572008833883758630),(1272,53332153114653),(1273,436900846605959197),(1274,60151070112832410555760727),(1275,136904567062696),(1276,6510067760),(1277,8191178623676855795854),(1278,140203706245310),(1279,30239321489415),(1280,140754603065534),(1281,12012978229),(1282,47833453879334),(1283,855785096552300595),(1284,7674624745369370738828),(1285,7748456756011550802067),(1286,9371909852130196578344),(1287,1126024165952250003),(1288,53330475032593),(1289,4464575992130506661895),(1290,959367336481177747),(1291,136905171271856),(1292,986391683225854100),(1293,2040024),(1294,824256599484260375),(1295,1013431976379195542),(1296,130857722839185),(1297,113260906021007),(1298,83018967040070),(1299,32988100558865),(1300,53332018634781),(1301,1148544913740587177),(1302,5838921757),(1303,140753461944496),(1304,4058752127208035762198),(1305,7674638264415596716168),(1306,16711950520),(1307,127008962560166),(1308,8302007728900404797638),(1309,69826371084375),(1310,972895730301067411),(1311,127008492937429),(1312,140203236540582),(1313,896317493198864519),(1314,614075085788296581294037450872),(1315,314470321470415540720478142508),(1316,127008962699430),(1317,1153045214162165920),(1318,1153045214162182304),(1319,9445746394417134690464),(1320,1040455769877504071),(1321,8781474434586324025489),(1322,855785096552529943),(1323,1040432681274720431),(1324,1062963875027189829),(1325,64383048193579887799058468),(1326,846777897163235461),(1327,15839232187),(1328,140754267447484),(1329,127008760733831),(1330,1153061708313157822),(1331,1022420481855627428),(1332,140753462108336),(1333,9408852906269715513494),(1334,6789226075723526119559),(1335,8191210148874247389329),(1336,936845490254913671),(1337,8412728725739442585776),(1338,8449437547608159789189),(1339,77380661348760088055570613),(1340,828762948898250902),(1341,75868729085807425681195158),(1342,495453140528439334),(1343,828762946816958503),(1344,1148555358832672879),(1345,828762948696850495),(1346,6936718953624775065733),(1347,468430992873930790),(1348,140752589594784),(1349,1116971880478548009),(1350,1071978770998018193),(1351,8301994194459203772564),(1352,972895731106373767),(1353,123709555261576),(1354,6494006103054195196039),(1355,1121500773102297223),(1356,15369781453),(1357,130857387729094),(1358,1153061707239112876),(1359,12839366271998668406812),(1360,140752589668565),(1361,9445881512302029947052),(1362,4361173682034490242070852326752391),(1363,9261305965378909757502),(1364,69825297080375),(1365,140754603065559),(1366,846777897163571333),(1367,572024229395554366),(1368,262468981064678267941168398340),(1369,743151119899574340),(1370,46733808074805),(1371,140754602934462),(1372,9445759889820773425320),(1373,752158315597078564),(1374,752191854459879465),(1375,1787965339640979460),(1376,64079746868077093224218708),(1377,495452590638030889),(1378,8634058129426028748932),(1379,4685909891720273322016),(1380,131400163344478),(1381,14698602653),(1382,999919528296767638),(1383,118209647976595),(1384,3691249683),(1385,1153050162971066556),(1386,34088551628819),(1387,4161200147),(1388,572010485097168925),(1389,572010485097603104),(1390,140754602877118),(1391,4501460462632102674469),(1392,47833453936695),(1393,696387),(1394,17181409467),(1395,32038784983802034472189980),(1396,58830852235300),(1397,1040450275608494216),(1398,14430150804),(1399,468429889805295621),(1400,136354073288824),(1401,8449626707038980866180),(1402,727940178971584252433408524294),(1403,972894631594729629),(1404,1117015317564457080),(1405,1117010919383556216),(1406,69822679752751),(1407,1144034165945630846),(1408,7674638256169058181253),(1409,9224227824150620070045),(1410,122060287959175),(1411,972894631594729619),(1412,9445849978307471704184),(1413,8449559153044570308740),(1414,441397847553171511),(1415,140752857825467),(1416,1117010915222388856),(1417,69827176046639),(1418,549493036985049138),(1419,69825296998447),(1420,17114521790),(1421,140754602934455),(1422,30226576976614544506019844),(1423,140203437834421),(1424,17114579127),(1425,9150431836806961201300),(1426,468400752277372945),(1427,4021795574921199894572),(1428,53332488609824),(1429,4021795574921199894577),(1430,110621398422651286210592814),(1431,33539064520742),(1432,32039854998555396720312336),(1433,1040457421293019305),(1434,1148546562739593397),(1435,727940178934492589958258294790),(1436,9500909264434236708156306779759522609858493857796),(1437,122060220833942),(1438,34088820146205),(1439,1819512527466668073),(1440,17114710238),(1441,114905475432480),(1442,17114579134),(1443,50583239319571),(1444,2751725573),(1445,1062978166598238365),(1446,262462330902642123870004674578),(1447,131404324577447),(1448,2576128491365168170659189658861612),(1449,4685941425713019543593),(1450,1824002384541089808),(1451,468430992672219143),(1452,84023517546414327094984713),(1453,468430992873758767),(1454,486445941273698340),(1455,32040260876468462655946756),(1456,3763568184435436224516),(1457,3837386691975785865248),(1458,1837514832556367876),(1459,1459212464192790532),(1460,127008761372838),(1461,12684083232),(1462,1153061707843240112),(1463,486445941273698372),(1464,184724061036560),(1465,76774722528260949912895504),(1466,468429892825489444),(1467,1153024870847905940),(1468,4021809092317285990449),(1469,68916630846242718391238756),(1470,8523595835),(1471,69822209974304),(1472,4021732513529488326700),(1473,8523702366),(1474,9150544426797645463709),(1475,130857387704535),(1476,140203236540631),(1477,468430992873545735),(1478,127008761110703),(1479,1026940575633997924),(1480,2751725575),(1481,17181917389),(1482,9445858994301477232814),(1483,127008023158934),(1484,8634058124478226407589),(1485,1153061707238989996),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,15503843494),(1489,1022439175633813654),(1490,1004420928631717972),(1491,131400163115070),(1492,136902956458141),(1493,1148536114828992693),(1494,436895898266763281),(1495,8523395679381877997718),(1496,959366236432547868),(1497,3837377678728411668521),(1498,118211795656837),(1499,8412688191692588884104),(1500,1468220762757849127),(1501,118761216065669),(1502,8412688191693260423366),(1503,7969952822025031950483),(1504,141574248110166344176815814798035784974340),(1505,633900864693270662767157354550),(1506,123709756727450),(1507,9445881514501858787473),(1508,17181958349),(1509,936844940499099788),(1510,140754603163823),(1511,70730019589193056174588061),(1512,6493974569610130817159),(1513,16711606453),(1514,792726454291169289),(1515,2040021),(1516,56628540227631),(1517,468430992672694351),(1518,1765480330611507246),(1519,7674638256168252850309),(1520,4026900497),(1521,7010591510958326538409),(1522,8412683654553561759844),(1523,55531511914501),(1524,53332622876701),(1525,468400752277356561),(1526,17181917413),(1527,1153047412648550576),(1528,2150175606465433851069546549665796),(1529,1067410293204492356),(1530,9224426005074481176757),(1531,120410819035284),(1532,125909249466541),(1533,129757876101284),(1534,129757876101316),(1535,6457112614906776092808),(1536,824251100920053800),(1537,972895731307823254),(1538,6678478045741919027240),(1539,7859128219301800099880),(1540,2039992),(1541,1121527164602982497),(1542,2211040168855196347782115659120706),(1543,34088417493021),(1544,125909182619858),(1545,68009936495060140531450004),(1546,1010197459362780703868869771330),(1547,1153045214564901024),(1548,122609573044256),(1549,5839020087),(1550,1148518522240155798),(1551,237590),(1552,981889732597473426),(1553,118761551708293),(1554,463901001544704022),(1555,6509797384),(1556,6509797398),(1557,64383048373767858728108166),(1558,483381),(1559,572010484829167645),(1560,1153061707239112879),(1561,140752589668567),(1562,15369773244),(1563,118761551274117),(1564,118761148940424),(1565,130857387614374),(1566,1153045214564450449),(1567,1053966022494265479),(1568,123709957603473),(1569,1736771),(1570,130857387704527),(1571,544991084745760809),(1572,1153061709118496990),(1573,69825498636355),(1574,549493036112338997),(1575,2089189),(1576,1153061707440578750),(1577,1148519072331612326),(1578,3691421725),(1579,8523224525002509721750),(1580,1153047412983898269),(1581,1153061708313141438),(1582,140754602811582),(1583,69824827285557),(1584,9445768893167844507676),(1585,127008962683044),(1586,1237089),(1587,1022418282765140118),(1588,2089135),(1589,69823015346224),(1590,972895731106570390),(1591,140204444467390),(1592,69823015346208),(1593,1062976519612530863),(1594,6510313552),(1595,105014568083509),(1596,69827176546359),(1597,9445804952206936891567),(1598,17114800353),(1599,9445881514501858582700),(1600,761199607497760904),(1601,2040023),(1602,16711950552),(1603,16711950551),(1604,15369781412),(1605,1153045214564909213),(1606,69822679760918),(1607,69822679785494),(1608,8707894651363075236021),(1609,77380476890348543265939637),(1610,1153045214162190431),(1611,1153045214162190543),(1612,47832917008437),(1613,5838807047),(1614,423386197889835030),(1615,1153052360450580625),(1616,69826371108919),(1617,1148541614736162970),(1618,14430150861),(1619,1153061707238989887),(1620,4161241117),(1621,15101255815),(1622,1013431976446238880),(1623,140752589668512),(1624,1153051260939018415),(1625,2751725585),(1626,127008962543780),(1627,1013428677374501024),(1628,51682885484599),(1629,118761551200403),(1630,6510272567),(1631,7563957791726800871560),(1632,125909182357661),(1633,140203101954205),(1634,6510051376),(1635,1153058959265357998),(1636,57128534157826009028796549),(1637,1468229559052197894),(1638,572010484828921878),(1639,1122336),(1640,17181409453),(1641,572010484829167638),(1642,140752589529264),(1643,6789217063577542893701),(1644,828762948495523990),(1645,824258248953725061),(1646,544992186539229222),(1647,544996034964398118),(1648,544992186538844167),(1649,544994935452770340),(1650,4161085457),(1651,1035953266741813289),(1652,1116968032187777040),(1653,54710092150717800872476688),(1654,8486529173794392449040),(1655,9150242661430939549736),(1656,55529028624425),(1657,123314344747336099095494722),(1658,55528894382085),(1659,468430988847120391),(1660,140203706294494),(1661,140751448416401),(1662,140752186679453),(1663,1126026365982359730),(1664,140751247286460),(1665,1153045214161797265),(1666,5839044627),(1667,3837386668333064380454),(1668,5838921736),(1669,140202900865202),(1670,17181352109),(1671,51682885648403),(1672,9371702663459204046949),(1673,10773348927599706152964),(1674,14315123789751604518916),(1675,51682885427238),(1676,7010555477762455486575),(1677,13429698115552707969092),(1678,981897982155816976),(1679,140204444598494),(1680,123709488275652),(1681,30830486412040401280090116),(1682,2576128491667288936085707345477676),(1683,8634089656273022886021),(1684,17114603703),(1685,124808865546388),(1686,16711606441),(1687,252559716987521837668862312452),(1688,8486529194685113376822),(1689,12876304794493026664514),(1690,2150165702038314504837535380291612),(1691,262463237744553761983627837444),(1692,2150158271677774314969489413120046),(1693,8781690611767021191318),(1694,8412679160296561352741),(1695,110016086971624876998492201),(1696,4787228079226482525980201571295382),(1697,75868729085807425077190806),(1698,130855843766437),(1699,247607956756593339174915981316),(1700,262460819745340580137078677510),(1701,436899197473169440),(1702,1008926177124515936),(1703,17181819085),(1704,262470492037476332790507159556),(1705,14905446626106859135008),(1706,4058752127205888016406),(1707,999917878961954963),(1708,140752857989296),(1709,55528894382121),(1710,828759099802173573),(1711,17181802675),(1712,103915929854108),(1713,32040113316027771843526660),(1714,1648378493358686257),(1715,972894631460651141),(1716,959382182505652357),(1717,262474119257666047147430658054),(1718,68916815426303677304217637),(1719,463904850171043881),(1720,3837386668332997222408),(1721,4685972946511357853718),(1722,130857387212871),(1723,15089828501748629782532),(1724,14905541226988338389021),(1725,1319612968828518444),(1726,122106193731488467210469405),(1727,15839535292),(1728,97315302334496),(1729,33899026021659107245098904584226635816),(1730,69825498374192),(1731,4685941425714160394281),(1732,468429893160902701),(1733,140202833854654),(1734,1842030525804879918),(1735,463904850170945558),(1736,3948071662766717739017),(1737,137454054449309),(1738,1153046857388949600),(1739,441403896880578610),(1740,9740061033046283960324),(1741,17614339972785212019921104479910699012),(1742,30226355566147163803279364),(1743,247616421045323254727595712516),(1744,6715430063638774726684),(1745,3689691126247949647876),(1746,172880724428835339339257756564469122932759),(1747,12839366271999406604321),(1748,30226355566146061204504580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2440b781410175 0x26163d08c0519d6 0x2041298d8313f5 0x53c0aa81c9024a) (w 0x209c4c289fb85ee 0x46c0c387a10932 0xd8c58e801f004a 0xb4c07888010fee)) (q (w 0x1efc0c880fb0fea 0x130419680530ffe 0x12f445684a1097e 0x2c760128734904f) (w 0x46c0c5817d104d 0x22b407a80f9163a 0x130421d87f7065a 0x209e25e84a1097e))) (q (q (w 0x10ec3fb832d0e69 0x3d425084bf0982 0x27ea675c4bd01f2 0x29ba4fdc05305a6) (w 0x26144fd89d90702 0x46c0c387a10932 0x1fd4675801f004a 0xcb440080f101f6)) (q (w 0x209c29584a10982 0x261602984bd0322 0x45c22b802512ed 0x9408d49fb89b2) (w 0x12fc6b1856719d7 0x202a6b1c4a10982 0x9469485dd182a 0x26143df817d0236)))) (q (q (q (w 0x3ec3fa8d630ffe 0xcb4413850713f6 0x130421d88050fee 0xcb625e84a1097e) (w 0x10ec456850713f5 0x12f625084bf0982 0xc12413cd291015 0x15c24c2c8bd0b5e)) (q (w 0x16bc4ca4d838866 0x2cfc38f8a3b1b57 0x34fa6d6c41916fa 0x36be0d482e7069e) (w 0x20346d8c8f11045 0x191c1628dad1b5e 0x104c2828d230b06 0x36b61d086c70a4a))) (q (q (w 0xe846918d910835 0x2cfc6be83989b23 0x208a6d7cb7d1afb 0x36ce40688171a52) (w 0x6a46dac35105cd 0x10546d78db31b6f 0x14640be811b1b22 0x10ec07d80f11b5a)) (q (w 0x1db407c86c7097e 0x13541d08d770f0e 0x128426088ad01ea 0x12fc26088ad1b3e) (w 0x16bc34d4d778942 0xe441738db31b4a 0x22b407d84d5071e 0x86c25084c1097e))))) (q (q (q (q (w 0x940158b49042e 0x12842608d770766 0x35de32b832d064e 0x1cb220cc4190a49) (w 0x11ac29c8d9b0b06 0xe7c283881d1b66 0x128426084bf0876 0xd44235472d9766)) (q (w 0x1f1c0d482e70baa 0x1cb425084c1073e 0x20746d489fa8e5b 0xb3a4fdc39f1936) (w 0x130421d839f1936 0x191a167c4a1097e 0x2c742ed85d90596 0x27ec1678117097a))) (q (q (w 0xe7c2838c9b0e5a 0x128425f84c10876 0x36ca167c32d1aee 0x1cb640e85dd182a) (w 0x1c8a38fc6c70e3d 0x23bc0be88230a72 0x14406881d064e 0x35dc5a48d090a0e)) (q (w 0x45c07884bf0876 0x1304015821703ae 0x19432b832d0942 0xe441734005859e) (w 0x1304015821b000a 0x128416780651692 0x3ec1bc8d9e800b 0x128425f84c1115a)))) (q (q (q (w 0x85c0c58b48842f 0x11440888b36842f 0x175467986fd12de 0x1f1c0d485dd0d7e) (w 0x3e407a80fb0766 0x130426a83a1115a 0x128425f851b0a2a 0xb3e58e89be8223)) (q (w 0x12fc260851b0222 0x3d407c83a1042e 0x44625088ad09aa 0x3c4162832711e1) (w 0x22e408a86471066 0x159c2ed85d9113e 0x14cc57184bf1ac6 0xcb425080050222))) (q (q (w 0x6bc17340058cae 0x141443b4111869e 0x1b1c43486990d36 0xecc08885dd042f) (w 0xde607c80f50876 0x27b243bc43b1b39 0xac17282e7071a 0xde458e811b10ee)) (q (w 0x20143fb8d291016 0x1fcc25f84c10876 0x3e407a84a109aa 0xcb445680fb0fea) (w 0xcb600287ff000a 0x45c08a80451b31 0x1b5e36b85dd09b2 0x1b5c20d8539104d)))))) (q (q (q (q (q (w 0x1fdc1d9817b0fea 0x12fc260843b100a 0xcb428387ff0942 0x369c08d4827800a) (w 0x1c6c2ee8763004a 0x34a440585390836 0x209c25e80fb0fea 0x130421d88050fee)) (q (w 0x141c3ff84a1097e 0x2292196c005065a 0x13041d989bb0316 0x22b407c80f50942) (w 0x1fdc402832d1ac6 0x3d407c82cf000a 0x10ec1968d63115a 0x1fdc40284bf0982))) (q (q (w 0x2802167c4a1000a 0x32ba196c61d070e 0x125c1fe48278d62 0x183c2a8896c90ef) (w 0xf4c2d58646914b 0x104e20985051476 0x85a4fdcba70b89 0x14c53d42178d96)) (q (w 0x2ece0fe85c294f7 0x1d4e33287530621 0x20b43e186ab1251 0x17643234d778cda) (w 0xd3c1734d918bb6 0x11643914d998346 0x366e34c869b0cce 0x15ba6cec09100b5)))) (q (q (q (w 0x183c54d4d9f88a2 0x21f469488909b4b 0x103c20c4da7905e 0x36a62f885a48833) (w 0x1302204c409153d 0x19aa3dac4bf0f6a 0x23a54fc5050662 0xcdc323428d851a)) (q (w 0x313c40c42ff85fe 0x9442d143379046 0x30d435b8dad868e 0x36b448a4daf8be2) (w 0x2c6c4164dad8be2 0x36ee0c88cae9b73 0x221a3c1c9bb0f05 0xd541734db99b72))) (q (q (w 0x3f40664dbd8346 0x36fe307869e819b 0x290260ac5371829 0x7742db4a418b0e) (w 0x370e59a889e9b83 0x371635486b7110d 0x1be26e3c6b7102d 0x20ca6e4c3b70e76)) (q (w 0x16726e1c0531b86 0x1adc4164dcb8c92 0x208c590880c9b9b 0x187630e8cf89b9f) (w 0x1a8a07ec0fd15a9 0x16d4301864312c2 0x2ff24b0c1dd1b82 0x2b5640c881b11b6))))) (q (q (q (q (w 0x1612129c05304a5 0x14c4e5458580a6 0x262e029898a9397 0x27621aec05306b9) (w 0x14c49849d980a6 0xdf6029837c9263 0x2a8a4b9c05312e5 0x14c53b4aa380a6)) (q (w 0x2136029884c94ef 0x6200ac0530029 0x14c00d401980a6 0x2cd60298b348037) (w 0x2b4a58fc053163d 0x14c5ca4ad380a6 0x2f3e0298bce972b 0x2b125e3c053178d))) (q (q (w 0x14c5fa4ac580a6 0x331e0298cc697eb 0x1c7263fc05318fd 0x14c61f471d80a6) (w 0x2d2e0298b4a987f 0x2e62693c0531a4d 0x14c6a04b9980a6 0x273602989cc9a83)) (q (w 0xbfa029c0531a85 0x543cc42ff859a 0x370608483149a87 0xe6a6e8c36f0e1d) (w 0x125c2ba4dd3833a 0x5400d87929bab 0x294e3098a529baf 0x1a1a6ecc1fb0576)))) (q (q (q (w 0x11fc57f4ddb8bf2 0x643ca4ddd8916 0x126efc0150036 0xb1c07f4005840a) (w 0x6c00c8d4281ff 0x6fc2fa85a49a87 0x5400d87748beb 0x378e5e68aa29bc3)) (q (w 0x94a618c3871861 0x2d5c57a4de5870e 0x37a618c82ce9bcf 0x1c3a6f5c0750801) (w 0x1dda6f6c349069e 0x25ca6f7c1090206 0x185c4b94df184fe 0x37d635b857a9be7))) (q (q (w 0x15ea6fbc1870f39 0xd746684df98322 0xe0c35487cd06fa 0x37f61a786ea9bf7) (w 0x1284260839f1ac5 0x38062958b1e9bff 0x1c8c701c43b0981 0x381e16082349c0b)) (q (w 0x2f8a704c0f1039d 0x5e445c4e0b86fa 0x358c40b88271c1b 0x209e700880f0a56) (w 0x5841ae82b70171 0x383e03e814d02aa 0x14f2708c0950171 0x14ac5904e138a02))))))) (q (q (q (q (q (q (w 0x209e7008827101a 0x94a709ce131199 0x8c470ac2b9057a 0x3f408f80cc9c2f) (w 0xb94260802b1376 0x1bc425080ff058e 0x5ec07d84bc81fb 0x14ac3548db8823f)) (q (w 0x146ff8843023e 0x1fc092825282f7 0x1bc61ae8155029e 0x36e62808e030a79) (w 0x10243b680fd0ecd 0x3f625085011b72 0x1bec36281e90521 0x16c41c8838d069e))) (q (q (w 0x117422d87630592 0xb943d482e708ae 0x439185250236 0x11ac21d80250056) (w 0x142508ae30982 0x158c41388cd0a02 0xab442941e982f6 0x9840cc80790723)) (q (w 0x1b6c37681210272 0x265c173802b1376 0x3e407a835102fa 0x130429e845709b2) (w 0x158c28084a115c6 0x7a4290882702f6 0x3f446641e9919a 0xbec019817b0ac6)))) (q (q (q (w 0x6da07ec82703d2 0x19ac37986470b1a 0xd5406686cb0d76 0x1304015834d026a) (w 0xcc07e891105c6 0x7a417d80ff058e 0x140400284a1104e 0x70c39740fd919a)) (q (w 0xe041bd825282f7 0x224418a89d303d3 0x22642db88df03ae 0x116c26c80f118ae) (w 0x4cc70282d308ae 0x202c46685010942 0x37a407e885b000a 0x7946f8817a86ab))) (q (q (w 0x1bf440f85b71122 0x9462b86bf1132 0x116c07880f901ea 0x130408a811b08ae) (w 0x1f5c290817d1c26 0x12841698de906aa 0x358c41c80051016 0xd5646680fd10b6)) (q (w 0x11ac1d98daf1121 0x3f442d8d63110e 0x117625084c1075e 0xe4c13080a300f1) (w 0xc5c09083690272 0x26ec0fa86db0dda 0xb9c2d880251132 0xb1432182c90236))))) (q (q (q (q (w 0x117446b817d06a2 0x136407880f901ea 0x10ec709845708b6 0x358c1aa88230982) (w 0x202c46685010942 0x3f441c885b000a 0x216c002811e8147 0x1302051c0a301fa)) (q (w 0x3f625085dd19d6 0x3f42b7845119e5 0x22b426a83a10316 0x98605184a1119a) (w 0xffa1aac02b12dd 0xe4e08d856f00ba 0x191a1ffc5f91195 0x116e365858d153e))) (q (q (w 0x25ca22ec60311bd 0x353c34186390532 0x116a235c5f7091a 0x130417282e319ea) (w 0x140635483fe88b7 0x7229ec1bb0e5d 0x19ae00a801b0032 0x2f2458f85570abe)) (q (w 0x31dc0cd46db8d52 0x25cc342481f85fa 0x3c4480882c904f 0x15446dd4997915a) (w 0x2a7e35887c313a7 0x9430e896f1061 0x1544260811b12e6 0x148428c817d0d0a)))) (q (q (q (w 0xe843368d770d56 0x31de25084d50092 0x265c45680f11202 0x36cc13080a3119a) (w 0x12646f5490184c2 0x128463b84be932f 0x36cc4568de9105a 0x1cdc13080a31202)) (q (w 0x48c3cc49018146 0x155c2af8d4c98ef 0x35de2a88b1e9ac7 0x116c6d7c02b0f69) (w 0x61c3d7445b85ca 0x36e602e80750236 0xf2c26083af0806 0x133c25c84fd09aa))) (q (q (w 0x1ffc05186570942 0x12fa130c261000a 0xb8222dc4c108b6 0x1a26ddc34f035e) (w 0x444368870f0722 0xac58e86bf0d8e 0x5f416482e70236 0x1454f88d706a2)) (q (w 0x10ec26a804915c6 0x3d425084c1097e 0x24041308d29115a 0x98605187370146) (w 0xe4630782bd0c61 0x375a480c0191bc1 0xd3c6a34a9f8032 0x14743eb4d478056)))))) (q (q (q (q (q (w 0x15b407e8cf29baf 0x944b740fd8316 0x338c2f28d409bc3 0xbc444881a10376) (w 0x315c44c836302f6 0x378408d4df185a6 0x37c43eb817d0a32 0x226426084bf0876)) (q (w 0x208c6f482d318ae 0x216c002880b0942 0x3c413087371072 0x378605188ad01f2) (w 0x221c27e818b0725 0xf2c32b84cf0972 0x128426083af09aa 0xb7c2f68ce29be3))) (q (q (w 0x1c3c5ad88a1072a 0x1ed436387870222 0x12fc260843b0bba 0x3d422d82c90c86) (w 0x378442d88ad01f2 0x116e05184a104c2 0x46c0c38deb0f75 0x377422d83af004a)) (q (w 0x10ec1e5872309fe 0x1440584c10ac6 0x216c6f884d5079a 0x28c13084a1097e) (w 0x14641aa82e688b7 0x3e442d845b06a2 0x12fc21d80a3115a 0x9842508de10982)))) (q (q (q (w 0x22441d9856086ab 0x158c1aa88991666 0x130421d83af1be2 0x20e426a83cb097e) (w 0x195c25084b90e6e 0x216c002880b0146 0xb4c62b40a384c2 0xd560d0876a84c3)) (q (w 0x94a22dc8f70f29 0x7cc6e045ed83da 0x315e1a282528ed7 0x37864b981e9126d) (w 0x19c41294deb86c2 0x1c0c3a183d29be3 0xa2c0258dff83ce 0x136445e83050b5e))) (q (q (w 0x28c1b885390942 0xa2c6ff4e05800a 0x1a6c4f784590b5e 0x1354024800506e2) (w 0x37fe05188ad0942 0x384e08181090f2d 0x1425083b30dad 0x116e1d6845a9c33)) (q (w 0x12f421d8e190835 0x14e429b88cd0982 0x128405184d90742 0x386e0be8cea9c33) (w 0x10ec20d87230dae 0x128446684c1073e 0x14e429b8533000a 0x3ec7024e1d8146))))) (q (q (q (q (w 0x25cc0f68e169c0b 0x7040178aad06b6 0x22244b9817a9c2f 0x1cbc0dd81e89c3f) (w 0x25cc14a822c9c43 0x38864b98e209c47 0x24da22fc58308bd 0x9844448e1f17ea)) (q (w 0x1dfc2f4826897eb 0x16ac32382d1169a 0xe341c786671476 0x5f46cd872306e6) (w 0xa45fa83cd0236 0x128401283b30056 0x1d4c21d83a116fa 0x21445b0402985a6))) (q (q (w 0x104c292896f06a6 0x85c3a2876d0da2 0x2df436586bf0e3e 0x128426a80490742) (w 0x299c1b187c2842f 0x70c08d85a102fa 0x13541678029105e 0x941d780f10942)) (q (w 0x233421d82170766 0x140518e1d115a 0x70c6d440299286 0x85c1d980290dbe) (w 0xebc45682cf000a 0x28c466843b1c3a 0x387445680f51286 0x12845e087b48053)))) (q (q (q (w 0x9a401289be84d3 0xe844a1802901ea 0x22b425084d50092 0xa670e8dff1c3a) (w 0x1cb2134c9970f45 0x386421d87231c36 0x14dc29c8943119a 0xa440780a30a66)) (q (w 0xb4631d8698859f 0x9408d818704d1 0xebc1e58817042e 0x3d43f984a109aa) (w 0x62c6cf42178876 0x3f625084d501fa 0x250c07e8217097d 0x28c25082cf115a))) (q (q (w 0xa60028029101e 0xa60148e051bfd 0x85e35b84850af5 0x9a60f489c104a5) (w 0xb3e5f685f11b95 0x46c015838d05cd 0xde407a8b1d0f6a 0x12421d839f0942)) (q (w 0x10ec1cf8d9b06f3 0x235c1bc89ec871f 0x335414c8d4e86f3 0x3f41c7441386ba) (w 0x128426a839f06f2 0x38744a18029115a 0x6da014c8cd0146 0x28e17282e304be)))))))) (q (q (q (q (q (q (q (w 0xa42eb85db18f1 0x40c130889281fb 0x7c0f2876f0b66 0x90c386871f0e02) (w 0x213c2ec85d70482 0x90e419881d100a 0x5f43e980e3118d 0x31407a876f022a)) (q (w 0x222c599889286f3 0x136457483cb079e 0x1bdc00080f9036a 0x201411e870d0486) (w 0xda43b583791066 0x176c25086470d2e 0x1440285d90bae 0x207407e88331bd2))) (q (q (w 0x16cc44940fd8052 0x17642eb81d703ea 0x144028c53036b 0x37a416980fd113e) (w 0x90e014881d1066 0x3f42958b1f113d 0x90c39b8029103a 0x1b5c3b6841881fb)) (q (w 0x45c08a802502fa 0x1a5c1b48835109e 0x175c4408d29113e 0x130425f81b5058a) (w 0x128432382c71066 0x3f400288050bb2 0x3072121c0290bb6 0x159c44f811501e2)))) (q (q (q (w 0x6d416282430a66 0x144028833097e 0x12842ed8647058e 0x90e01480fd0bb2) (w 0x1a540788c1d113d 0x20cc0da8243115a 0x128432382c5058e 0x20142ec85d70bb6)) (q (w 0x1607e80050052 0x278c4ec81e917c5 0x2162014c2d305e6 0x208207ec1090206) (w 0x2082121c005146a 0x35c1d543799a5a 0x14f206bc5890caa 0xe3e1c081e913b2))) (q (q (w 0x21640f980fd062a 0x1449a80dd01c6 0xbcc4f18de08833 0x1466d82d301fa) (w 0x17a61778e228a7b 0x1de2908077027d 0x141698e1701f9 0x29ec49b8c568daf)) (q (w 0x3b40dd80d103d2 0x1b5c6f58aad0e5e 0x106429e82d30972 0x7b41c7830e8833) (w 0x37c229ec2d313b2 0xeac187865503da 0x6ec08481e9075a 0x374071853d13ce))))) (q (q (q (q (w 0xa620c82d30052 0x1064014838f0d85 0xb4c4f181e88053 0x7d448680d6871f) (w 0xe3c54b830f03da 0x4ac4ea82f30382 0x7a206bc41905a6 0x25ca1c7c30d1992)) (q (w 0x27841c7830f03da 0x12e406b80cf01da 0x35e014841905a6 0x162406a8a7b0ca9) (w 0x279c0bd80ed0376 0x29e44c5897313c2 0xb4c25c80d704c2 0xde2014c0290832))) (q (q (w 0xc52014c029000a 0x8cc14a8cef019e 0x4ac1028cd7045e 0x5ec4b981ed0386) (w 0x6fc45a40d7911e 0xc7418c88208257 0x381a014c0050052 0x61c08c423380ea)) (q (w 0xe3e30985c086f3 0x1af220cc0fb19a5 0x7bc11a453d8796 0x153c58446bd8572) (w 0x310435b86d78cde 0x61c3dc83631b26 0x1f5236fc179000a 0x221436f86f782fa)))) (q (q (q (w 0x153c42046df800a 0x1adc36b8cae8e03 0x1b5e0c883631b26 0x22e2386c54f042d) (w 0x1b7e00288370dbe 0x1f52391c5571081 0x1aa425f851d1252 0x334c451866d0942)) (q (w 0x20dc36f80fb0e5b 0x2fb236fc029000a 0x28b43ea47d38d6e 0x22d62ff825290a3) (w 0x231e1b18c1f0fa9 0x1d363a683f50fc5 0xbe416a81bb04a5 0xecc260490d85e6))) (q (q (w 0x14cc28d896f92de 0x265e0c584a11a96 0x1f0a36fcc090dbd 0x90a4e0c79301ba) (w 0x106440642438dbe 0x208449e882313ab 0x1b7c1218817000a 0x186453442438052)) (q (w 0x17dc70a82531082 0x1a1434486710cde 0x231c35b849712a2 0x14014883701f6) (w 0xc7c4428243063e 0xf236fc0050486 0x1cb436f403d810a 0x90c18f883701f6)))))) (q (q (q (q (q (w 0x3202042c029000a 0x1b7e10287b919d2 0x3752396c1871171 0x203439b852b09f6) (w 0x208440b86b50052 0x196a463c005010a 0x23a441146af8d5e 0x203407d88c719a6)) (q (w 0x1404288210052 0x19b45b5868493c3 0x208c0c589e10cb2 0x3ec41088c719a6) (w 0xa440680050486 0x2e6c5514243810a 0x1a14634835c8cb3 0x1f0435389e18cda))) (q (q (w 0x14ac6374a678a3a 0x90c1b48a670ada 0x231c669818b1046 0x214410880d01f6) (w 0x1352014c0050052 0x2142042c3cd0a72 0x33e2121c8850dae 0xeec2d2461b8c36)) (q (w 0x157c39148518be6 0x231e1bf8e148e47 0x1712533c9a10f81 0x177420d4a978c06) (w 0x7141e185a49547 0x290e52183a8838b 0x62c08a80f9132d 0x1302574c56d132f)))) (q (q (q (w 0xe0418b458d8b1a 0x2cce1e584009613 0x22b25b0c1790229 0x14cc5744b9b8a56) (w 0x6bc3754ae98316 0xfd61fa82349783 0x3542331c6631059 0x2a5a5f1c3cf079a)) (q (w 0xac2604a978796 0x25da5fac2e50f6a 0x12fc0018c1d8a36 0x228a62bcbf50982) (w 0x1adc4424c6f8d52 0x460e4c81800a 0x32042998c6e983b 0x1b1c4344c6f800a))) (q (q (w 0xb8c6a382e49993 0x12fc1d98bf099af 0xe625f8c4a10982 0x1c3c36f8d47855a) (w 0xb9443483490342 0xe4a36fc11105c6 0x7d436f43938796 0xecc3638997112e)) (q (w 0x20dc25084c1097e 0x3e407a88a31172 0x32040c586a9022a 0x1b7e014800510ae) (w 0x7d418b836913d9 0x1b7c1628ae9112e 0x1aa4451811501e2 0x62c45c883710ae))))) (q (q (q (q (w 0x1b7e0028c6f1902 0x46c07c80f51639 0x130425f843b10ae 0x31be07784a10316) (w 0x1b7e0028c810dbe 0x3222640c36b1ba1 0x24ca6a8c7d30c92 0x32bc2a288410826)) (q (w 0x1b7c209c1910e1a 0x17726cdc005110a 0x4546cfc11b00c6 0x5f41a880770836) (w 0x30f26e8c5370a72 0x14ac6e887b90326 0xc5a6e8c7d510ae 0x18840f48de183ea))) (q (q (w 0x357c6b08d4f12a2 0x210424885f70d12 0x34a4657870d0a8a 0x37a64a881e89ac3) (w 0x106a6ffc0630235 0x5f41a880771b3e 0x5dc511831680ef 0x1a141b382d9067a)) (q (w 0x1882511c1e90cde 0x33546af82b91bc2 0x288a6cfc5f71a9e 0x34a46cf88410a8a) (w 0x288e24b895103d2 0x1464511844f00ed 0x35840c987b9097e 0xb74250811501e2)))) (q (q (q (w 0xa444286df10ae 0x146cd87d502fa 0xb641c782529447 0x367e0f483170ca2) (w 0x7d46cf85f90e39 0x4540788ae9112e 0x288c0c586df10ae 0x1c8a38ec005106e)) (q (w 0x1c744518b1b1792 0x1c7600288370dbe 0x128438e89a10fa9 0x1c7600288371446) (w 0x19bc24284911731 0x1f4c6a88849059e 0x2ad46d782e6890b 0x1b7c16e84849093))) (q (q (w 0x1c746cd8885111e 0x1a02242c0050052 0x288e2fe83bb1b96 0x12126cdc02305cd) (w 0x1216002871d18de 0x14ac61e872d0f71 0x1f5439b88850322 0x3ec077871d98aa)) (q (w 0xa436f8005090a 0x121609181508053 0x1b7e3f1835d15a5 0x20b2396c7ed1061) (w 0x1b7a6d7cd2d134a 0x2a7a36fc4a11346 0x2ada6f0c5570abe 0x38163368bcd198e))))))) (q (q (q (q (q (q (w 0x322a703c92305c5 0x1f5c39b852b09f6 0x385e65e888718aa 0x386655b83691931) (w 0x35ba564cac90165 0x6a42c94e1b86e2 0x387e0c48cb29c3b 0x2a7a711c34705cd)) (q (w 0x36f441e4e258a8a 0xb9c3ed87c6907b 0x44027821c8fb7 0x27a64f48252843b) (w 0xd746dec1fb1b3d 0x38a62c784c09c4f 0x205a715c4fb1059 0x184431b4e2d946a))) (q (q (w 0xf0c0e585a09c5f 0x1ffc2e7887c8b43 0x344668888909c63 0x38ce40c85cf0fe5) (w 0x2fd417181350199 0x33616384a1097e 0x1f1a09ac5f1105d 0x7ec4f449419282)) (q (w 0x125c6ac49e9862e 0x2b8c16587b497eb 0x238e1d088e28f6b 0x1cd64a18ceb0e69) (w 0x128439a8521097d 0x24442c789429c6b 0x313440e4e37800a 0x306c08f85db0bb2)))) (q (q (q (w 0x3d471a4c1b8942 0x250c1cf811501f2 0x20c43098a68989b 0x17e41c84e35905a) (w 0x38be2408e2e8723 0x197271cc2b90c65 0xf645694e3b8642 0x94a71ec66f1082)) (q (w 0x19c40598e3f8c26 0x1a2434285f90c92 0x19bc1ec8d4c9c83 0x1a242fb868515a6) (w 0x1a12569c9a51c82 0x2b4e56989331c7a 0x38f6307861115fd 0x31fa4f4c1e913d1))) (q (q (w 0x94a720c8230c1e 0x2e343448e438bf2 0x391634286490ce2 0x3902723c37f04a5) (w 0x19bc3404e4192aa 0x18e4318848d1c7a 0xd1c72085f904da 0x1f040788e269c83)) (q (w 0x389e0c58c2f022a 0x30bc71383650f81 0x205a713c34712aa 0xd1c7208e2712aa) (w 0xfc417e4e27934a 0x66c63f89ab0612 0x268c2e243098c1e 0x39061ae861303f6))))) (q (q (q (q (w 0x28ca713ce271c75 0x25544104a338576 0x36f2713c3471c4e 0x1f3c078835d06ca) (w 0x62c4488c2f022a 0x196c71d887d0612 0x389c447865d134a 0x21a41cc430995a6)) (q (w 0xecc3638ad3967e 0xd2407c80f50982 0x25540c58115069e 0x389e42b889b0942) (w 0x1a1c5a586491719 0x221471388a29c93 0x1adc3548821111e 0x3112184c3090d66))) (q (q (w 0xa4c3184c458c22 0x389e1a389548c63 0x22644a0c5cb1281 0x2c0c1294e4b9122) (w 0x19b41c28c691607 0x1acc4738e4a9c9b 0x24f6190893c9c97 0x392a727c4fb110d)) (q (w 0x239c4114e4b8612 0x26a2725c6b31c96 0x94c0f48317053e 0x4540788b431353) (w 0x2d72728c5330316 0x12044d44b5d8b96 0x19343388e509353 0x394634486850bf2)))) (q (q (q (w 0x250443f4e538d66 0x394c27d86b310fa 0x392c18486b30cb6 0x39563598e3a9ca7) (w 0x38ee3598e531c75 0x196c27d8e51102d 0x12046a14e518d66 0x39444b5880c9ca7)) (q (w 0x38b61908e2c92d7 0x38ec40d8e5112d6 0x31fa4b5c3091c96 0x3d44244e3b8c2e) (w 0x454728c0f91c97 0x128471388470316 0xd9471d4e57868e 0x14fc43e4e3b86ba))) (q (q (w 0x196c3598e4f12aa 0x25ac1a386b31cae 0x18c614f86308a7f 0x389c4238e5119a5) (w 0x21f2728c3470942 0x394432d8e2709f6 0x14fe4b586b30a7e 0x299e2508e3b14cd)) (q (w 0x3d428d81ab1671 0x4546a5856d01f2 0x14cc59cc5830b96 0x205c0c58a671046) (w 0x1acc17d865b09f6 0x27547164a67901e 0x206c533893d1046 0xc244b5853f1032)))))) (q (q (q (q (q (w 0x1c8e3918b1a8a7f 0x265249ec2cb05c9 0x3d44b886c7167e 0x4541a7834901f2) (w 0x16541d9818b12aa 0x22142e585830352 0x25ae42b889b0d6e 0x225c4b58e271281)) (q (w 0x14fc410888f0612 0xfdc13586388613 0xfde2ce88f50b3e 0xc2229fc17d0f99) (w 0x2f341ae494193ee 0x25ae2f8866d11fe 0xc3a4b8c5f11195 0x18c432881e9064e))) (q (q (w 0x24541b2835d11ea 0x25c44518c2f0faa 0x9ac2cf46318be2 0x19245f6426b91ea) (w 0x22145fa826b12e3 0xc244a086310be2 0xd944b888f48c63 0x1f524b8c5f1122a)) (q (w 0x18c441b897118aa 0x18c64a088210612 0x16724b8c66f0d0d 0x1a1c32489d593d6) (w 0xc9c52a4a678be2 0x19440f4818b022a 0x1284533836511ea 0x228c61787d50be2)))) (q (q (q (w 0x295635b88850d52 0x2a5a533c2930c65 0x32f441b4a9783ae 0x18c435b888514aa) (w 0x2402184c3091282 0x2c6c2ab855f1726 0x250635986318cda 0x19bc33889a91201)) (q (w 0x26a62fb85f90c9a 0x200a4cbc997134d 0x1a141ae89971b7a 0x1fdc40285f91352) (w 0x4540788c2f0f7e 0x265c40149a78316 0x1a24324835d171a 0x30bc3df89a70d02))) (q (q (w 0x133c4a0880b141a 0x250635987f7100a 0x20044a08cbd0fe9 0x265e35989a49283) (w 0x265c3ff89f71281 0x3792184c3091012 0x75c2e2494186fe 0x19c45c68252934b)) (q (w 0x25ac3e149a78c92 0x7a40ba49a99072 0x19243328ac894ab 0x2cce59984d49593) (w 0x2f3643e89a10f9d 0x24026a5c1910afd 0x322c5258a4d0a8a 0x11fc64b4dbd8322))))) (q (q (q (q (w 0x37960f48584992f 0x46a713c4750add 0x37b2716c067030e 0x17f43404e518d8e) (w 0x22d633888b49caf 0x2c0a6b1cd631635 0x2c0e34385ff03d2 0x315c25f8c1d0981)) (q (w 0x22b607c88ac983b 0x462170c8b105c1 0x292c46048b180c2 0x3d43634c578af2) (w 0x396e2ab8dde9cb3 0x1a2272ec2c90dd5 0x22d61ae8685116a 0x113272fc1fb1611))) (q (q (w 0x17f41dd848f0102 0x34a438e88368bfb 0x892730c8850d56 0x13bc35242258526) (w 0x22ee16988ba8d4b 0x261a130c31904c1 0x1adc66a49878b96 0x10b60c8842c99ab)) (q (w 0x2ac25fac6b717e9 0x157458f4ab18746 0x2e0612e8b809cc7 0x348a6b8c5cd1ae1) (w 0xe8458e4d238742 0x39963548bc8963b 0x358a71dc6a91c75 0xe7c4bb4d639a52)))) (q (q (q (w 0x25de1d08d6a873f 0x2f8a06bc31901ad 0x1aa44b54be38742 0x29ce5fa8a7292d7) (w 0x34fa683c1e11a0d 0xafc05e4d3f8b96 0x1d4e3268752817b 0x26d22f4c2eb0bd1)) (q (w 0xd8c48c49b59706 0x131c1fd86bc9ad7 0x9dc0e882d504a6 0x132c2cd8c2b0022) (w 0xbcc32686870ca6 0x9de1b180e705f2 0x2c72114cc590451 0x122405e459b808a))) (q (q (w 0x2c0e1ae8b02817b 0x26ba58ec18f1c1d 0x1874663421d843a 0x2f4c184461d956e) (w 0x3774706857e935f 0x28b43eb4bd399fa 0x221c72786b517a6 0x378a5e9c839197a)) (q (w 0x19b409d846b1bc2 0x28b43e6446b8d4e 0x1a9c65e866d1252 0x26bc5e9846b18fa) (w 0xdfc5ca446b8612 0x30ae336838717a7 0x2b242b686b31785 0x265c41685330316))))))))) (q (q (q (q (q (q (q (q (w 0xd8c35989149593 0xcc0c58b39105e 0x1f0a5e1c2dd0a66 0x20c40c58bc313e6) (w 0x15d2564c5331592 0x324a5e1cc971c4a 0x38ac6424c598be2 0x38ba564cac9105a)) (q (w 0x12041ec8ba1043a 0x265c67e8ba91a9a 0x28b43e68c090d66 0x3ec66989970972) (w 0x19bc1dd8b98843b 0x31646228bfd17f6 0x161c3598c090be2 0x21fa10ecac9043a))) (q (q (w 0x3ec66983711b1e 0x2ea651687d09733 0x2e6e07d8b9b1915 0x1ad45cd8d8f1751) (w 0x3ec1b88b9909f6 0x15d210ecac9043a 0x26bc10e4ac98a8a 0x1efa10ec30908d6)) (q (w 0x1ffc27d8dbd145a 0x16f43fa80fb19a6 0x11ac184821d0d66 0x38145c98de0843b) (w 0x20e418e86a70cda 0x11ae10e8c09063a 0x221a4d7ce171045 0x38625ccc6a7197a)))) (q (q (q (w 0x205c44387370a56 0x2e662358b99197a 0x2e6435a8c7d135d 0x19c4721446b88d6) (w 0x26be1ae86850d12 0x2e6624086190c6d 0x2fb4511866f153d 0xae45cc8ae9105e)) (q (w 0x1acc36f872d135e 0x20cc0198c2f0f86 0x20b435a8dae8dbf 0x1b7a396c31d0dbe) (w 0x4ac12946df9a5a 0x2c0e58186490ce2 0x1b7e36f8d2d1059 0x158c35a87ed0cc5))) (q (q (w 0x11ac10e872d0dbe 0x13ec7068c568cc7 0x334c62f88170d6a 0x11ae235866301f6) (w 0x11ac331c31f1811 0x11a4317421d843a 0x1aa45c9872288d3 0x32f441b846b8cda)) (q (w 0x2ba42e846df843a 0x31bc1d985dd0efa 0x1b7c45181150982 0xa410288570942) (w 0x22140c5821d1136 0x3c460f4029843a 0x25442098d9f0faa 0x1c7441b81f5092e))))) (q (q (q (q (w 0x87401485630d6e 0x12fc28c80768ba3 0xf346b081930f72 0x374408a84d501e2) (w 0x1c7441b88570942 0x5f444b85631136 0xc2435b84130faa 0xc24014821d1042)) (q (w 0x1dc73088a280ef 0xc2401485630ba2 0xc5a014c21d1042 0x151438040778c9a) (w 0x1fa446386a28613 0x192434344138c2a 0x2bc431589708ba3 0x1b7c66784068dbf))) (q (q (w 0xd8c4d784c1075e 0x30bc44b87d51cbe 0xb7442b84a11672 0x14cc014883705a6) (w 0x1a1a36fc21d0316 0x1c761d787019b96 0x94c03b829f14cd 0x19243388bf903d2)) (q (w 0xd8c4b88af10d0e 0x1c8e2f88029043a 0x223c3918c2f0fa9 0x3c410e88370dbe) (w 0x133c27e818b022a 0x87445188850972 0x8d431689ae8dbf 0x7cc35e80571a82)))) (q (q (q (w 0x33bc42c81bb176e 0x24d445589190e5e 0x162c61787d506c6 0xa418c84b901ae) (w 0x13f436f821d1012 0x228c25c84cf110a 0x391206bc21d106e 0x1adc1698e5f12e6)) (q (w 0x148428c896e8d7b 0x128435e8897119a 0x22b441b88571136 0x1b5c3ea811501e2) (w 0x1af610e802901ae 0x1b7e0c98cb30f71 0x1c8e0be86d70fa9 0x1adc40486df0af5))) (q (q (w 0x1c8c35e852b092e 0x1af610e802901ae 0x7b415c8d5d01f9 0x1b7e18c89731bd6) (w 0x24dc06883451729 0x2ab452280ed14f6 0x7a43b586df001a 0x1b5c35e831912a2)) (q (w 0x87441b82d30972 0x35c24b86b70052 0x94c3248bf881db 0xa644b98b0f14c2) (w 0x2fd42f883458c5e 0x87424b80ed111e 0x35e06b86b70052 0x3b60f48a6f04d1)))))) (q (q (q (q (q (w 0x3ec66982430051 0x35e10e88a301ae 0x90e245847f0029 0x1af62088df318fd) (w 0x20da36bc13b0d52 0xa406b86d70e6e 0xa406b8e01043a 0xcb45e9819a8053)) (q (w 0x2fd206bc6a90cda 0x16ec200421d868a 0xd160c28c70865b 0x9221bcc06706f1) (w 0xc242bd424986b6 0x7b411a46d78322 0x341ad89731c2a 0x1c8e4b9890c8dbf))) (q (q (w 0x2752396c35d1265 0x226444885f10b0e 0x128440585cd0b9e 0x1dda397c029000a) (w 0x94c0e387750b9e 0x55c18b8e5f03fa 0x5540ad8123024a 0x1401a82d302a6)) (q (w 0xd8c59183630052 0x392239bc0290cae 0x2c8c39b85f10392 0x1cde014865706c6) (w 0x339c40085c91005 0x1c7638e89428efb 0x22ae3ff85cd10fd 0x1df4456c5f10e39)))) (q (q (q (w 0xa400283630e6e 0x25ec0c583928e6f 0x173c3e743938a66 0x147188c2f0f7e) (w 0xba44d38686918f 0x17c42c38bfb17f2 0x1efc2e687d0921b 0x231c48688ab185e)) (q (w 0x195c19283270e6e 0x1df239bc029000a 0x4ec1be819b189e 0x24d61c98e30921b) (w 0xbac4a183af115a 0x1284486872f0e6e 0x13f41938325000a 0x12e40148657099e))) (q (q (w 0xa5441a81ce85d7 0x184c2e286370796 0x25cc24b872f83f6 0x14169877d1c8a) (w 0x226239bc6b70052 0x87241ac80b0b9a 0x1adc39b85f1092e 0xa432b8325064e)) (q (w 0xe344eb421d85d6 0x11642b786950d36 0x1284299897b08a2 0x146c28a897685d7) (w 0x128426b8049119a 0x14cc4bd82eb0e6f 0x2a5c34d48ad8942 0x2436299897b13de))))) (q (q (q (q (w 0x250a4b7cac9171d 0x161c2ce89d5875e 0x17c434349d78be2 0x1a5431f8c1c948b) (w 0x25ec17585a91476 0xbae00284a10a66 0x17c43e883630e39 0x2e0c4564a6f985e)) (q (w 0x11fc65b4ae98a66 0xbf414d8cc69673 0x66c25084d50796 0x19b43548c490a56) (w 0xa4002877d05fb 0x1fd42e7882e9727 0x24361b8890c972b 0xc4c0fe83a71269))) (q (q (w 0x35ac169899909fa 0x24344568b951c66 0x14cc5c184d701e2 0x12e42678e31118e) (w 0x169c10e86570942 0x231e01480050efa 0x37940c38cfb0f61 0x3d4078843b0e6a)) (q (w 0x326c25e8943097e 0x87425085cf1116 0x231c24b86b70efa 0x145c98d1115c6) (w 0x64413449358052 0x1cbc078852b0bf2 0x73c26a86890f7e 0x15841a38351058a)))) (q (q (q (w 0x163c1d882e705ca 0x250c25f83af0766 0x128425c89351002 0x158c3be85a70cae) (w 0x2b8c46384970d6e 0x145c98d111c66 0x9c431c42698052 0xb4c39782530bf2)) (q (w 0x1df410e82690492 0x344446384970d6e 0x9a601480051726 0x34441348c5f1729) (w 0x1cbe01480051726 0xc141e586131349 0x343407d8ae104a6 0xdc446386b70efa))) (q (q (w 0x2e4c6888269172a 0x143978e330492 0x275c124c21d0052 0x25cc4d38a4484d3) (w 0x1cbe2c38b8d17f2 0x141348c4f1069 0x1cda463c2490052 0x1cde00284590b52)) (q (w 0x291249ac6510621 0x24d42cf88f504e6 0x1fd2139c5f10ea6 0x9cc1b888310b9a) (w 0x87439b869b06d2 0x3c45c1897b0492 0x9a4455853309ae 0xa425088c7000a))))))) (q (q (q (q (q (q (w 0x262c177871c84e7 0x9242f8821d1b52 0x22ac29984d701e2 0x1284463800504d2) (w 0x8764ea82730052 0x17342d48ca10fe9 0x25ec139821d14de 0x231c13488ab0a66)) (q (w 0x92401480050942 0x161c4bc8bfa843b 0x5e419e817284d3 0xe6c129846d06d2) (w 0xa64310846f072a 0x2fd431782a904da 0x1adc2f88269092e 0x2fd2134c3470d16))) (q (q (w 0x9a44b984971962 0x87435b88c7122a 0x113210ec2490be2 0x17e4246808913d6) (w 0x9244b88e3c8493 0x3c41ae8d9f0bf2 0xf2c4f881cf0fae 0x23dc5c685c1110e)) (q (w 0x8740fa84a11456 0x7d46328d9e8493 0x17e41b2868684d3 0x27c43eb426984d2) (w 0x221c3b4821d04d2 0xe441be42698ed2 0x9a2139c6a90336 0x20e2124c2490c92)))) (q (q (q (w 0x2172134c887197a 0xdfc70a82530bf2 0xdfe354819b18d2 0x926124821d04d2) (w 0xb9c134c3471c89 0x38dc2c788390723 0x1444888231286 0x229412486b70052)) (q (w 0x2262124c2490d6e 0x177a39bc8910b92 0x163c6ef82e70bee 0x38ec726458f8b92) (w 0x163c5e6885d8a02 0xe1462e80051286 0x12843548b1b0aae 0x172440d458f8052))) (q (q (w 0x38dc41848a59032 0x1445288c78b92 0x32f441748f58052 0x1cdc2c788f510fa) (w 0xa40028249114a 0x23d6485887e8b1f 0x231e01488c70009 0x33424b8df90f9d)) (q (w 0x15444638da701fe 0x1cdc35484a11a52 0x2294571858f0ac6 0x33601480050492) (w 0x73c26a85dd1829 0xebc21d83b30ac2 0x128425c8943097e 0x220407fcae30cae))))) (q (q (q (q (w 0x1a6a124c5a715d2 0x1944301831706d2 0xf2c07885c30b8a 0x163e299897b09ae) (w 0x231e0fa84a1102e 0x231c124858f10f9 0x20b2124c4a103ea 0x231e2d38ae91c6e)) (q (w 0x242e406890d102d 0x231c43e890d105d 0x87412484a11216 0x3822124c029019a) (w 0xebc1d98d9f0ac2 0x3fc4a184bf081e 0x169c32b84a10972 0x158c24b895115c6))) (q (q (w 0xa410e81f50d6e 0x3fa2b0c249019a 0x158c0148c5f1066 0x3342b082490b4e) (w 0x231c60d880c918f 0x158610e82050ac2 0x25446cf80f10979 0x211c12486b7092e)) (q (w 0x8740fa85611116 0x92462f882e8493 0x92606685611032 0x172444988ad10fd) (w 0x3340028249114a 0xbac43e45618052 0x158457188891116 0x3340028249114a)))) (q (q (q (w 0x224c07f42eb8052 0x1412480cd0b92 0x3fe17585630052 0xe34657852b13d9) (w 0x1cd466b884902f2 0x12f421d80f901ea 0x3fc4458943097e 0x2b8c10e82050942)) (q (w 0x3340028249114a 0x33617586b70052 0x4541a380411c95 0x12840c5871d0236) (w 0x17c407fcae30b16 0x1aa472b8d628493 0x33412488870cda 0xbae48888388493))) (q (q (w 0x23fc1a389751351 0x36a40d082eb0d52 0x17c44f88943075e 0x235c3e642eb819a) (w 0x221c41682c712d6 0x926066824905d6 0xcda175cc4d0f81 0x926066858b0492)) (q (w 0x3e407a83471091 0x162c25084bd0e3a 0x6846d444bd95c6 0x13041a383af05ce) (w 0x15862f884a10e3a 0x12f238ec5a909a9 0x3342f880ff1102 0x3d421a873481ff)))))) (q (q (q (q (q (w 0x135c4bd80490316 0x205c40784a10a66 0x33407f82490b16 0x226471d87d081ff) (w 0x12f608487808493 0xbaa2b0c5610199 0x1e8c45a87c10302 0x15845fa82c10572)) (q (w 0x3342c580ff0d6e 0x63408a40cd843a 0x3c444382330f76 0xc6413081f504e6) (w 0x11b42858dde81ff 0x1aa459a8e6518fe 0x142c5c742eb8276 0x2cd47328c7f08da))) (q (q (w 0x1aa409d82eb0b92 0x3fc2c487371a16 0x47c41c40ff85a6 0xbf40198205113e) (w 0x1410e80cd01fe 0x24a436d40ff8052 0x2334354866d0a3a 0x1407f873711ea)) (q (w 0x163a07fc0cd0052 0xbf610e81f50942 0x8cc3d781870229 0x7d418c80ff05fa) (w 0x33410e826101e2 0x250c1d783928467 0x128425c84cf09fa 0x47c41642fd8cae)))) (q (q (q (w 0x87410282fd1102 0x8cc019802901fe 0x166c2288bf08467 0x46c4bd8b830ade) (w 0x4542b680f50a36 0x238c250818b1286 0x17243e742fd8a66 0x1417e88f48727)) (q (w 0x3fe11980ff0052 0x3340e189d51b51 0x37a207fc21d01fe 0x1adc0fa830f092e) (w 0xb4c10e831901fe 0xbac6854233819a 0x8cc16985890e6e 0x158c35b8d950b92))) (q (q (w 0xa400280cd01fe 0x1f8c5538cc68467 0x3fc35b81cf0796 0xc3c1b4826101e2) (w 0x33418c81f505a6 0x94a0e7c233043a 0xb2119c97315ca 0x14c24e82a11252)) (q (w 0x61c0788ced062a 0x17408d811702f2 0x7b415c8cd5046a 0x1adc68683190466) (w 0x33407f8005039e 0x38d2016c029043a 0xae430989cd0a7a 0x87411985a7049a))))) (q (q (q (q (w 0x1284686802d0ac6 0x14e07f86b7019a 0x24a4516839318c1 0x1adc06687370cda) (w 0x14c0168d3101fe 0x22f20e7c029000a 0x73c1b8811f0bae 0x3ec019821d040a)) (q (w 0x14029802d1a62 0x541d640298052 0x3542016c0190036 0x33407f80290386) (w 0x19243424029843a 0x33629c8d2280a7 0x228c07fcbd710d9 0x21ac3f78686823f))) (q (q (w 0xd744d786b30c46 0x25c41dc8840839f 0x31142df81cf0c46 0x268c359886b06ba) (w 0xa45c6835d1c8a 0x1a0c2fc89e8839f 0x1a1c2fc8de4843b 0x87610e86b3064e)) (q (w 0xf2c10e896706b9 0x14cc26b897b01e2 0x73e0e786490ca2 0x8763ea8bd70f91) (w 0xa864428bd710c1 0x20844048db7111d 0x218c4aa87fa85d7 0x196c47084f906a2)))) (q (q (q (w 0x20246ad888e8943 0x356c3fd450b9042 0x196c47084f910c6 0x47c7208e448a7b) (w 0x1a1a2b0c0290ed2 0x188c324859b86ba 0xf842e285c30c26 0x37c072885903fa)) (q (w 0x6a41c846838d66 0x265c4108809111e 0x87425082ea8723 0x142a175c0290ac2) (w 0xa417586450a7a 0xbac1c882a085d7 0x1a0c0e742eb8052 0xa844358769023e))) (q (q (w 0xbac35980290d6e 0x73c6da821c839f 0x208444788090352 0x73e01482eb0d66) (w 0x1acc0e786450a15 0xd245c041cf85d6 0x1a543738964843b 0x37644d742a1915e)) (q (w 0x1f6a175c7af0f9a 0x395441b43918352 0x1b9c4da41cf839e 0x3d408a44a18c7e) (w 0x14f607c81148a17 0x44417381b30331 0x332c28184d48ac3 0x135a341c7430e8e)))))))) (q (q (q (q (q (q (w 0x1d1c341850301f2 0x1f6e43483968e6b 0x212608481030f31 0xfda0f5c04303d5) (w 0x161c50d86b30be2 0x21aa456c1cf07ef 0x1332463c0290d1a 0x13d457988cd806e)) (q (w 0x238e2c383bf12ba 0x73e0e788ad118d 0x3672456c0df1975 0xf8408488c780da) (w 0x184c31b490b83fa 0x2bcc01b8a84921b 0x250e2c383bf12ba 0x25761e388cd1365))) (q (q (w 0xb9a4b2c76910d9 0x1d4a4b3c39b041a 0x9a44b3496b8a66 0x33ec6f242698236) (w 0x4543d180f10936 0x20e2134c2691c3e 0x37b41cc837311ce 0x1b1c1a38349167e)) (q (w 0x454032896701ea 0x20344198c9b0236 0x1a02134c2690066 0x202c4b5868504f6) (w 0x4540788de507fe 0x195c19382690fea 0x376a134c18b039e 0x161418883650c9a)))) (q (q (q (w 0x2cfa340c657064e 0x27e436389798692 0x36c444f885b072e 0xe141b4864d12d6) (w 0x37941ae8dda9347 0x208c36387da934b 0x1aa4171881d101e 0x19342fc8687068e)) (q (w 0x1f6e12a8311058a 0x268c2fc8b6b0d0d 0x9a46f287db06d2 0x3d408d80651936) (w 0x195c193811501e2 0x19344d24269839e 0x26923edcde5048e 0x1f6c478880b12d6))) (q (q (w 0x281a3edcde5048e 0x23c61cb82e306d2 0x3c43ed87bf06a2 0xc9c13487f3022a) (w 0x20ba134c1cf0cae 0x250c1438b95132a 0x1f0c59f818f0732 0xd1c1a883491bda)) (q (w 0x203441987f512ce 0x19407a87db8d8e 0x326c08d81150f4a 0xcc3fa88291c3e) (w 0x9a60e7802904d2 0x231e0fe83e1118d 0x2dfa134c18b04d1 0x126436c49438556))))) (q (q (q (q (w 0x1b6644387bb09ea 0x193418985f91395 0x14c34286890c96 0xe5c6af891e92d7) (w 0x3794668834704f6 0x268e32b832701e2 0x2b4a4d4c6a9110d 0x36644b386c70692)) (q (w 0x371435b88811086 0x46c07c80f500ca 0x1adc3ff49679346 0x73c13489a312ce) (w 0x64c6e38c5692cf 0x13d408d80670f46 0x259c40987f3102e 0x1e924b3c2690052))) (q (q (w 0x20a403380650fb6 0x3d44b380330fea 0x73c08d81150082 0x173c3e347db8052) (w 0x1a2443185e50f8f 0x1f241238365116a 0x37924b3c17d1bca 0x1b624d1c88707fe)) (q (w 0x22d43eb49b39212 0xc4c6d381fb1a52 0xb8c17382c50352 0x268e4d189b3068e) (w 0x175c15587c50331 0x7ec34b839506ba 0x69c188831306d2 0xb8c17382c50c7e)))) (q (q (q (w 0x5f44d1896b068e 0xc9c4b38d99030e 0x1adc43047c58cae 0x2e43248a6292cf) (w 0x59c4d282bf0f2e 0x91c0aa815101ca 0x1a0450a807f06ca 0xc9c3d787cd1bca)) (q (w 0x1a060be86b70cae 0x1f144b38179030e 0x1f6c0148c9b04d2 0x1e624b5c1cf01e2) (w 0x1fc0aa80e5118e 0x1e8c3e08a1506ca 0x204c0c3817d1bca 0xc9c01480f112d6))) (q (q (w 0x1f6c0bc81cf0cae 0x1f40b580ba92d7 0x424081877b187a 0x5f424c87c50f92) (w 0x5e413488610f56 0x19c02e8c9b0fb6 0x73c014896b022e 0x269627a8d029347)) (q (w 0x5543298a5706b9 0xf0403e80e50996 0x26ce3d787cd1c26 0x19343388a571c85) (w 0x13624dac6890d0a 0x191416588c3019a 0x1b644da834705c6 0x5f44d985a71a52)))))) (q (q (q (q (q (w 0xc9c13489a30f8a 0x19c64d87db02f2 0xa44b5811700ca 0x259a066c1cf0cae) (w 0x5e434047c58052 0x2046b6468180ce 0x594461815105ca 0x12642bb852b0a8a)) (q (w 0x3943fc49679672 0x13d447189670f36 0x115c69147f980ce 0x191416588c309b2) (w 0x238e47187ce92cf 0x238c08481030ff1 0xb9417181a9068e 0x5f434089b312ce))) (q (q (w 0xc9c13480cd0f8a 0x19c64d87db02f2 0x169c4b5811700ca 0x23f2066c1cf0cae) (w 0x14ac46084d7093e 0x1e8c27a84990aee 0x19c0668813102e 0xa4134896b022e)) (q (w 0x1dd2066c7db02f2 0x1fc0aa80e5118e 0x1a066f28a1506ca 0x49c0b08d270175) (w 0x39402e814d02c3 0x3c4600811700fa 0x5f43d087bf0d02 0x3343fd87ff030e)))) (q (q (q (w 0x195c193802904d2 0x3363ed8179039e 0x61c3d28dcd1349 0x5e40668829105a) (w 0x33601482690fb6 0x25c0ba84630181 0x9a614a8252839f 0x7d46cf849712a1)) (q (w 0x19bc47e88408d03 0x57c55047c58c96 0xdcc6fe415f9512 0x129c45782e30dce) (w 0x2df421a86450c7a 0xe5a3edc5330b1e 0x1fe60be8c1f143a 0xe6c08d82a917a9))) (q (q (w 0x62c0c382ea91c7 0xb140d087f911c6 0xbae0fa82e305ce 0x25444b3c9c51b3d) (w 0x62c299856f08e6 0x7d417588171046 0x9ce722834704e6 0x1f6a175c5571a85)) (q (w 0x219c43089650316 0x164a4b2c0291076 0xf8447b496b9702 0x1a1c0de86490f02) (w 0x285415e85f90462 0x268e0fa87d71b3e 0x2e0c2c783a30fb5 0xd444d147db8a66))))) (q (q (q (w 0x17408a80f112ca 0x7d40c587db0236 0x94612888e28fb7 0x1f6e0fa818b0fb6) (w 0x199403b874f0b81 0x367c2fc86870c92 0x17458e87ae8e9f 0x45408b80e5030e)) (q (w 0x1f343a780f11c26 0x1d3e3ed81f512ca 0x1fe61a88a030ff1 0x1aa43ed874f1b89) (w 0x294a3a7c1f50ff2 0x1f343d7835d0582 0x684471818b030e 0x1fe43a7834705ce))) (q (q (w 0x129c150474f83ea 0x14cc21a858f0c7a 0x203c40b88230316 0x169c354874f103a) (w 0x9ce066827303ea 0x180c2e288b713e9 0x18f4457869506d2 0x3912150c5330b1e)) (q (w 0x7d412883470d6e 0x163e3248cc684a3 0x180c34b8a8910d9 0x397c1b4858f0b82) (w 0x2c7c1f5062e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(4,14563614787),(5,1026920227353051177),(6,846777347407683732),(7,1805979735667294212),(9,1040455223477985427),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(20,712789),(22,124809201172684),(25,1491011),(26,125355601207437),(28,896324638145159302),(30,59243748473242993550229637),(41,17181728956),(59,1130507972356915350),(61,74961370777932934717407352),(66,572013783364026447),(79,67102983767830900373586054),(81,10773348928149529100292),(84,468430992873914404),(86,8523726907),(89,1121527164602957921),(94,932340241695645832),(102,1040430481244086326),(107,17114652853),(118,67102135271650004267352209),(119,794646),(126,1116993323036344440),(127,139654687866964),(136,6778429485),(143,139646433427540),(148,1126021967331434643),(149,125909249401001),(152,572017632325853239),(154,130304342523958),(155,1837529677708247086),(157,17114243245),(162,62870636581021727692275848),(174,1004406081533935756),(175,140752589594775),(176,4563938349090254757736412049637509),(184,16779149537),(189,1031427681043259561),(204,262463237818372264577114095620),(205,17114652862),(206,16779149373),(207,1130525566690705558),(213,3837377684775725506565),(218,824251651749404776),(219,10773348923201055662084),(220,10773348927599370608644),(226,129757741392005),(231,62568921720526574835605640),(241,17614360195764928077450771906454241284),(242,10846928735012546469894),(243,10847144907794660253702),(244,12819292332),(245,10847144912193109417993),(256,123709488234656),(261,981902380337037398),(264,57727649128480),(267,123709957988512),(270,4021732515179024228398),(274,126455716831369),(276,140751784026269),(281,140749636485292),(285,423386197419933718),(289,123709689569413),(290,38085074311363111413989420),(292,8486353554849737261084),(293,141574580437447695475963887612291631333380),(295,454896551270432809),(296,8523409172586626981920),(297,12483674284),(304,1040432131384615062),(305,13429698115553714602052),(308,105015844151468),(309,8707894651362471190696),(312,1153022671824756909),(313,8523404668987738087478),(314,76775497444674020832575662),(315,117110337872029),(324,30239925592079),(326,1216014784571498502),(331,4564057206446336809721012212007047),(336,8523220012053610373207),(353,752167665607172197),(359,17181745348),(360,69825632911422),(363,1153051260871901359),(368,787363113913812902760973451300),(373,9408843893572164288564),(382,69825498636373),(383,441397847418920998),(388,1117016417612955768),(406,936857587297812502),(411,98964503035956),(418,572010483016982557),(426,1067443828376248418),(430,12685000861),(444,2751643665),(446,140200551833772),(447,17114652841),(455,127008761045158),(456,1152978685989920809),(457,8412417925680926089244),(462,80273342496835),(463,32040223973969267557703684),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(474,1459212463857246212),(475,1459221259950268420),(484,1026937276964839556),(488,1468220762757849094),(489,1468229558850871302),(490,6612337908430164117279736797970438),(500,569517103277352646072343863432),(506,8006783245482674430118),(507,1121523316177666216),(511,17181958317),(516,1567305453124837404),(517,1819515279198765102),(520,2089148),(521,1153061707239252137),(523,981901280825409620),(524,572010484829167671),(525,15053020595190753755202),(527,112709740839044),(529,34088820334630),(530,113809252466820),(532,572024229798355023),(533,120406322233476),(534,1013428127954239645),(535,224307217989731),(538,53332622811168),(547,1153040266158547149),(549,68916594074378699415814276),(557,59848580340443732211957862),(558,1076417492459233350),(559,3837386693624248025165),(563,140204444541154),(564,77379960354485734003572932),(565,140204377038968),(578,846764701413171340),(592,38387158345456357369806880),(597,14351972260597132320786),(606,9371770231199187894398),(640,2089133),(643,6376087637),(644,69826370846779),(645,5838733331),(647,53330475188253),(648,6715317457704702353462),(670,5838733319),(671,123155772080161),(688,32040260759361126771572742),(702,1153045214564909216),(706,8523251547150365327510),(708,15436906723),(710,454917993894920229),(711,348491351401700904441598632395647568789588),(717,137454792589469),(720,125909249466501),(721,1153051262348460196),(733,9194176534),(734,140754199961781),(744,15839551676),(745,14942159959822279262214),(750,1842020080779714564),(751,17181802557),(752,1013431976244936864),(753,468429889603969032),(756,57733181571102857730629768),(757,200118431940652),(758,837770147548962983),(759,1639370194458083372),(762,125907236135081),(766,125907839983761),(768,8412508017467434606692),(773,1648378493358686254),(774,1648386740299874350),(781,1148544913673797839),(782,9445881521098727366878),(784,1144045712428351662),(792,1153061704621686824),(812,140754602934444),(815,140204444418232),(816,16711868600),(817,16711590057),(821,981897982155915292),(826,140204578291884),(832,9445773420960553443478),(833,551275048751903001356574278560723528859654),(838,15504023765),(850,127008694296791),(855,140204444491992),(861,1751936540138848260),(862,1153061704621793452),(863,1769950938648330244),(864,614087175194057665829984772244),(865,1121500773102297238),(866,1751958533056086060),(867,1823994134176776196),(868,3318039),(869,1842008532686258180),(870,468429892288651341),(871,19948751844240868136501252),(873,3252489),(874,3318025),(875,77380403053821106177941624),(876,9445876997151087394832),(877,140199880523804),(878,3318029),(879,6789226077374068719752),(880,463926292258414633),(881,3318031),(882,3350799),(883,572024229395554336),(884,25994340335139282386731012),(885,262470492037476332793191841836),(888,783714306629992593),(890,3252517),(891,136349911810081),(893,3186983),(895,3252519),(896,129757741613244),(898,3350823),(899,1769972931565568044),(900,14646976032994075500562),(901,1783483730447679532),(902,15101190304),(903,1819512527466643500),(904,1842030525603495980),(907,1176501089039917271056484411686916),(909,14352044320389790793794),(910,4095650118955552137298),(911,163425616602537183589726994436),(912,14499618272979467206722),(913,828761848916811924),(915,932341890627543180),(917,3350845),(918,140751247098013),(919,127008962437301),(920,3350847),(921,9150440845105727586454),(922,67294317474597534345284946113369571394),(923,9371981942711529709673),(924,3252549),(925,3318085),(928,3252551),(929,3318087),(931,14942340130748496445506),(932,15052948535398095282194),(933,14610298737421724516418),(934,1040450823283663017),(936,722988418703555085364703068164),(937,9261094287949012394078),(938,968378385771675814),(940,127008023109777),(941,3318097),(942,2089021),(943,1040449724577095816),(944,3318109),(946,3318111),(948,17114652855),(949,855785096552456327),(951,80273342496875),(952,959376134184804486),(954,756685010740740136),(955,1026900988382969956),(956,3837386693622704234528),(957,954843394345042004),(958,1035953269896061033),(960,1143994578694602878),(961,1643850149081956356),(966,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,1008886589873487968),(972,810728206269186100),(973,657604719426961424),(975,136351858475049),(979,2576128490155799620174094440783916),(980,6644211748),(986,30226281806182569916547076),(987,47832446869511),(990,130857387729111),(994,9261382536471334469752),(995,544994935318159401),(1001,16779092193),(1004,1013431976378917014),(1006,1013431976379072662),(1007,140754200305877),(1008,1148541614534860948),(1009,127006881996969),(1010,1946296328),(1011,125908377288852),(1012,140754602811568),(1013,17114800341),(1014,140754199961769),(1015,138003005079700),(1016,12839352759550854438940),(1020,100616454447133),(1027,262474118076930293647676858374),(1032,3837377668281373466665),(1039,1148544911860490293),(1042,2150170653798360943369593620054020),(1043,140754267054254),(1050,9371981909726180876393),(1054,262463237818372264576912957446),(1056,1117012568181407864),(1058,1031448024222597253),(1060,824257697989820468),(1062,9408668240540568223894),(1064,15369609380),(1065,29140279623709),(1066,17282012711237326575327518455906025508),(1068,1116972980930379896),(1070,17114259613),(1076,1819524075560099884),(1083,123709555261636),(1089,1031443076219117701),(1094,2150183033198901380137632321814532),(1098,91813382119446),(1102,554003234286264358),(1104,468430992672546863),(1106,8486529193585601749044),(1107,828761848849604741),(1108,855785096552554646),(1109,8486511172590022500448),(1110,118761551274131),(1111,69825297276990),(1112,22542136033287),(1113,4026982453),(1114,140752857710749),(1115,130857387319462),(1116,5838921760),(1117,959367338091946117),(1118,572017629976780822),(1119,69825297047574),(1120,1013432525396541492),(1121,51682885394454),(1122,138003206545556),(1123,1040432129304043655),(1124,34088551882774),(1125,17181958380),(1126,972894630655074437),(1127,6936791011218812985484),(1128,123709488226454),(1129,972894631594459269),(1130,972894631594729605),(1131,3557179421),(1132,5570469917),(1133,130304208306228),(1134,130306355789908),(1135,495453140528439366),(1136,977380083239649332),(1138,12950091770787864870978),(1139,17181958332),(1140,17114800344),(1141,1008925072243490912),(1142,7932847631706153353351),(1143,1148519072331514006),(1144,6789226060324322844704),(1145,15369781444),(1146,8486529217774857560160),(1147,1040455772025577641),(1148,1040450275608510614),(1149,572017632124526614),(1150,118761551708365),(1151,140754603049148),(1152,981897982156013608),(1153,1013428677843796103),(1154,117110270566547),(1155,69827176415287),(1156,17114603708),(1157,127005875118215),(1158,1153048512159940783),(1159,118761551667348),(1160,3691421732),(1161,63777626210742464689619076),(1162,17181745340),(1163,7932928714643804070023),(1164,846777897163399315),(1165,959370087072440467),(1166,118210855846020),(1167,828762948696719423),(1168,3579051173862111920140),(1169,17181917245),(1170,74961075454361527884324984),(1171,1153045214564909263),(1172,140754267054237),(1173,1062952874676174942),(1174,14227832899),(1175,15369691349),(1176,105015844151461),(1177,17181548732),(1178,1022421581367271574),(1179,7010591510958125162646),(1180,7859195784293474664596),(1181,8449568155845845655700),(1182,3557064723),(1183,140754199945385),(1184,17114325164),(1185,69822142816288),(1186,69825498669118),(1187,140753462141136),(1188,140202833805519),(1189,122060489244826),(1190,5704810547),(1191,1144045712428294318),(1192,140751448416425),(1193,572008835561537558),(1194,55529364168745),(1195,69822679760934),(1196,9371954918370892693659),(1197,628941247698974383220416757902),(1198,1031448573979041925),(1199,5570527285),(1200,633902377325937933076073472041),(1201,274854729019115366590001463342),(1203,1040432130780610592),(1204,69825297047590),(1205,257522057164208510473557360676),(1206,140754603065566),(1207,633894217187840459663155495012),(1208,15839486140),(1209,12685058222),(1210,32989040255012),(1211,32040297760945562395926534),(1212,14905446626656480796713),(1213,572010484829143110),(1214,69822679744544),(1215,1126021967331868829),(1216,4058752127206357917734),(1217,34088551882790),(1218,4685936904520669257750),(1219,463926291520200745),(1220,76774980719648480066453646),(1221,828762948898046100),(1222,16711852216),(1223,8707894651356564856914),(1224,31435797989182994966487072),(1225,1062952874676043838),(1226,3837377660034230853670),(1227,2040033),(1228,828762948898103429),(1229,69822679785510),(1230,140203236565207),(1231,279256165937225769),(1232,53332018872349),(1235,138004212932780),(1236,141302277587040),(1237,140753461969069),(1238,17181909205),(1239,17181294749),(1240,1067457027616506011),(1243,572010484829044791),(1244,11878760480),(1245,1787965337157812228),(1246,454914145603985449),(1247,794632),(1248,55012803184930330922893340),(1249,846764701413179539),(1250,1237024),(1251,846777897297813668),(1252,69825498677335),(1255,105011884277870),(1256,1153061707843215536),(1257,140754602959005),(1260,103915996954781),(1261,140202431103133),(1262,53332018757661),(1263,7674638254518985392264),(1264,17181958301),(1265,828761849185280148),(1266,6510329936),(1267,1121499673590669476),(1270,69825297104947),(1271,572008833883758630),(1273,436900846605959197),(1275,136904567062696),(1276,6510067760),(1277,8523287566048020906046),(1278,140203706245310),(1279,30239321489415),(1280,140754603065534),(1282,47833453879334),(1284,7674624745369370738828),(1285,7748456756011550802067),(1286,9371909852130196578344),(1287,1126024165952250003),(1288,53330475032593),(1289,4464575992130506661895),(1290,959367336481177747),(1291,136905171271856),(1292,986391683225854100),(1293,2040024),(1295,1013431976379195542),(1296,130857722839185),(1297,17181745357),(1298,83018967040070),(1299,32988100558865),(1300,53332018634781),(1302,5838921757),(1303,140753461944496),(1304,4058752127208035762198),(1305,936844940499099784),(1306,16711950520),(1307,127008962560166),(1308,8302007728900404797638),(1309,69826371084375),(1310,972895730301067411),(1311,127008492937429),(1312,140203236565158),(1313,7342632904285098229892),(1315,314470321470415540720478142508),(1316,127008962699430),(1317,1153045214162165920),(1318,1153045214162182304),(1319,9445746394417134690464),(1320,1040455769877504071),(1322,8191178622027588354190),(1324,1062963875027189829),(1325,64383048193579887799058468),(1326,846777897163235461),(1327,15839232187),(1328,140754267447484),(1330,1153061708313157822),(1331,1071986467646333095),(1332,140753462108336),(1333,9408852906269715513494),(1334,6789226075723526119559),(1336,936845490254913671),(1337,1013428127887048880),(1338,8449437547608159789189),(1339,9445881487560468258997),(1340,828762948898250902),(1341,9261094287951093137558),(1342,495453140528439334),(1343,828762946816958503),(1344,1148555358832672879),(1345,828762948696850495),(1346,6936718953624775065733),(1347,468430992873930790),(1348,140752589594784),(1349,1116971880478548009),(1350,1071978770998018193),(1351,8301994194459203772564),(1352,972895731106373767),(1353,123709555261576),(1354,6494006103054195196039),(1355,127001042673703),(1356,15369781453),(1357,130857387729094),(1358,1153061707239112876),(1359,981897982156128310),(1360,140752589668565),(1361,262470492369526738817313333252),(1362,4361173682034490242070852326752391),(1364,69825297080375),(1365,140754603065559),(1366,846777897163571333),(1367,572024229395554366),(1368,32039670540121858879045636),(1369,743151119899574340),(1370,46733808074805),(1371,140754602934462),(1372,9445759889820773425320),(1373,752158315597078564),(1374,752191854459879465),(1375,1787965339640979460),(1376,64079746868077093224218708),(1377,495452590638030889),(1378,981902929958592644),(1379,4685909891720273322016),(1380,1153045214363582672),(1381,14698602653),(1382,999919528296767638),(1383,118209647976595),(1384,3691249683),(1386,882804489857040436),(1387,4161200147),(1388,572010485097168925),(1389,572010485097603104),(1390,140754602877118),(1391,4501460462632102674469),(1392,47833453936695),(1393,696387),(1395,32038784983802034472189980),(1397,1040450275608494216),(1398,14430150804),(1399,468429889805295621),(1400,136354073288824),(1402,727940178971584252433408524294),(1403,972894631594729629),(1404,1117015317564457080),(1405,1117010919383556216),(1406,69822679752751),(1407,1144034165945630846),(1408,7674638256169058181253),(1409,1031424931660112029),(1410,122060287959175),(1411,972894631594729619),(1412,824256600089084054),(1413,8449559153044570308740),(1414,441397847553171511),(1415,140752857825467),(1416,1117010915222388856),(1417,69827176046639),(1418,549493036985049138),(1419,69825296998447),(1420,17114521790),(1421,140754602934455),(1423,17114579125),(1424,17114579127),(1425,9150431836806961201300),(1426,468400752277372945),(1427,4021795574921199894572),(1428,53332488609824),(1429,4021795574921199894577),(1430,110621398422651286210592814),(1431,33539064520742),(1432,32039854998555396720312336),(1433,7674728314963237724242),(1434,140202632208565),(1435,727940178934492589958258294790),(1436,123709555335328),(1437,122060220833942),(1438,34088820146205),(1439,1819512527466668073),(1440,17114710238),(1441,114905475432480),(1442,17114579134),(1443,50583239319571),(1444,2751725573),(1445,129754050429085),(1446,262462330902642123870004674578),(1447,131404324577447),(1448,2576128491365168170659189658861612),(1449,4685941425713019543593),(1450,1824002384541089808),(1451,468430992672219143),(1452,84023517546414327094984713),(1453,468430992873758767),(1454,486445391383175204),(1455,32040260876468462655946756),(1456,1318934),(1457,3837386691975785865248),(1458,1837514832556367876),(1459,1459212464192790532),(1460,127008761372838),(1461,12684083232),(1462,1153061707843240112),(1463,486445941273698372),(1464,184724061036560),(1465,76774722528260949912895504),(1466,468429892825489444),(1467,1153024870847905940),(1468,4021809092317285990449),(1469,68916630846242718391238756),(1470,8523595835),(1472,490934144717955118),(1473,8523702366),(1474,9150544426797645463709),(1475,130857387704535),(1476,140203236540631),(1477,468430992873545735),(1478,127008761110703),(1479,1026940575633997924),(1480,2751725575),(1483,127008023158934),(1484,140751381332143),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,15503843494),(1489,1022439175633813654),(1490,1004420928631717972),(1491,131400163115070),(1493,1148536114828992693),(1494,436895898266763281),(1495,8523395679381877997718),(1496,959366236432547868),(1497,1040455772025577607),(1498,118211795656837),(1500,1468220762757849127),(1501,118761216065669),(1502,8412688191693260423366),(1503,7969952822025031950483),(1504,17614319690372888063741565640496234533),(1505,77379554463061318892437558),(1506,123709756727450),(1507,1153061708313002129),(1508,17181958349),(1509,936844940499099788),(1511,7859141737249454276765),(1512,6493974569610130817159),(1513,9445881521096042651822),(1515,2040021),(1516,56628540227631),(1517,468430992672694351),(1518,1765480330611507246),(1519,7674638256168252850309),(1520,4026900497),(1521,262474421489161483201370275844),(1522,8412683654553561759844),(1523,55531511914501),(1524,53332622876701),(1525,468400752277356561),(1526,17181917413),(1527,1153047412648550576),(1529,1067410293204492356),(1530,15369773232),(1531,120410819035284),(1532,125909249466541),(1533,129757876101284),(1534,129757876101316),(1535,6457112614906776092808),(1537,972895731307823254),(1538,6678478045741919027240),(1539,7859128219301800099880),(1540,2039992),(1541,1121527164602982497),(1542,2211040168855196347782115659120706),(1543,34088417493021),(1544,125909182619858),(1545,68009936495060140531450004),(1547,1153045214564901024),(1548,122609573044256),(1551,237590),(1552,981889732597473426),(1553,118761551708293),(1554,463901001544704022),(1555,6509797384),(1556,6509797398),(1557,140754602680501),(1558,483381),(1560,140754602934447),(1561,140752589668567),(1562,15369773244),(1563,118761551274117),(1564,118761148940424),(1565,130857387614374),(1567,123709689569415),(1568,123709957603473),(1569,1736771),(1570,15503999183),(1571,544991084745760809),(1572,1153061709118496990),(1573,69825498636355),(1575,2089189),(1576,1153061707440578750),(1577,1148519072331612326),(1578,3691421725),(1580,9445858991555382550709),(1581,1153061708313141438),(1582,140754602811582),(1583,69824827285557),(1585,127008962683044),(1586,1237089),(1587,1022418282765140118),(1588,2089135),(1589,69823015346224),(1590,972895731106570390),(1592,69823015346208),(1593,1062976519612530863),(1594,6510313552),(1595,6641535016898080571444),(1596,69827176546359),(1597,9445804952206936891567),(1598,17114800353),(1599,1153061708312797356),(1600,1819512527802261548),(1601,2040023),(1603,16711950551),(1604,15369781412),(1606,69822679760918),(1607,69822679785494),(1608,8707894651363075236021),(1610,1153045214162190431),(1611,140752589619407),(1612,47832917008437),(1613,5838807047),(1614,423386197889835030),(1615,1153052360450580625),(1616,69826371108919),(1617,1148541614736162970),(1618,14430150861),(1619,1153061707238989887),(1620,4161241117),(1621,15101255815),(1622,1013431976446238880),(1623,140752589668512),(1625,2751725585),(1626,127008962543780),(1628,51682885484599),(1630,6510272567),(1631,7563957791726800871560),(1632,125909182357661),(1633,140203101954205),(1634,6510051376),(1635,140754267136174),(1636,314468808947960346194156240900),(1638,572010484828921878),(1639,1122336),(1640,17181409453),(1641,572010484829167638),(1642,15101173936),(1644,828762948495523990),(1645,824258248953725061),(1646,544992186539229222),(1647,544996034964398118),(1648,544992186538844167),(1649,544994935452770340),(1650,4161085457),(1651,1035953266741813289),(1652,1116968032187777040),(1653,4630773765),(1655,9150242661430939549736),(1656,55529028624425),(1657,123314344747336099095494722),(1658,55528894382085),(1659,468430988847120391),(1660,140203706294494),(1661,140751448416401),(1662,140752186679453),(1663,1126026365982359730),(1664,140751247286460),(1666,5839044627),(1667,468430989786751023),(1668,5838921736),(1669,140202900865202),(1670,17181352109),(1671,51682885648403),(1672,9371972902526926135401),(1673,10773348927599706152964),(1674,14315123789751604518916),(1675,51682885427238),(1676,7010555477762455486575),(1677,13429698115552707969092),(1678,981897982155816976),(1679,140204444598494),(1680,123709488275652),(1681,3763487110841554223108),(1682,2576128491667288936085707345477676),(1684,17114603703),(1685,124808865546388),(1686,16711606441),(1687,252559716987521837668862312452),(1688,8486529194685113376822),(1689,12876304794493026664514),(1690,2150165702038314504837535380291612),(1691,262463237744553761983627837444),(1692,2150158271677774314969489413120046),(1693,8781690611767021191318),(1694,8412679160296561352741),(1695,13429693611951067070505),(1697,981897982156111924),(1698,130855843766437),(1699,34088014839825),(1700,262460819745340580137078677510),(1701,1153045214162190493),(1702,1008926177124515936),(1703,17181819085),(1704,15369773220),(1705,14905446626106859135008),(1706,4058752127205888016406),(1707,999917878961954963),(1708,140752857989296),(1709,55528894382121),(1711,17181802675),(1713,1153061706031095904),(1714,1648378493358686257),(1715,972894631460651141),(1716,959382182505652357),(1717,101167217746067),(1719,463904850171043881),(1720,4464575966839121977352),(1721,4685972946511357853718),(1722,130857387212871),(1723,17114603701),(1724,14905541226988338389021),(1725,1319612968828518444),(1726,122106193731485717961637917),(1727,15839535292),(1728,97315302334496),(1729,436899746557763616),(1730,69825498374192),(1731,4685941425714160394281),(1732,468429893160902701),(1733,140202833854654),(1734,1842030525804879918),(1736,7181320242),(1737,137454054449309),(1739,441403896880578610),(1740,3557138473),(1741,32988905676805),(1742,7305658333200229924999),(1743,1040432130780610710),(1744,6715430063638774726684),(1745,3689691126247949647876),(1746,140203236565190),(1747,1026889990984695862),(1748,15369535652),(1749,274854124593148583168899940393),(1750,140752857890869),(1753,810717208602132532),(1754,3557064733),(1755,55528894308381),(1756,123156644831328),(1757,55528894382125),(1759,1153061709118496958),(1760,855785096552431751),(1761,999898631535157302),(1762,17248010336),(1763,141299324551220),(1764,1319609671501783044),(1766,141299458768950),(1767,999898081778909236),(1769,137454791557152),(1770,140752589668568),(1771,9371648620262064889941),(1775,1035947774888738918),(1776,1148540514217672758),(1777,1153061709118423212),(1778,1040432681274671254),(1779,727940178971584252433408524311),(1782,1819512527668027438),(1783,1026921330488934500),(1784,16845750444),(1786,123709957996704),(1787,85771570913308),(1788,1153045214564843677),(1789,9408848388924044476444),(1791,2147622917),(1793,51132995616845),(1794,17181958366),(1795,140754266005554),(1797,77075810226508335091646633),(1800,6494042131851214160008),(1801,1008906931979452512),(1802,12483698857),(1805,572013781216305193),(1806,3984965149814423986217),(1807,6509895697),(1808,860288146289836201),(1809,12684009508),(1811,436900846203306001),(1812,472933491916029989),(1814,335889),(1815,140752992198832),(1816,8412724196295184293984),(1817,8412526037911579992116),(1820,1071986467646333097),(1821,140200417616029),(1823,131407143190700),(1826,140752992043191),(1827,140200551760044),(1832,262463237855265752722788368388),(1833,981899631423553588),(1836,14942254549157745311748),(1837,9408875428115539132518),(1838,2150158270771006118239079124811820),(1839,1040432131183337622),(1841,17114521781),(1842,2089165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c42bd86290b89 0x136402e852b0796 0x18a632281171186 0x68431480f10b1d) (w 0xb8c17382c50c7e 0xa40fa8e45068e 0x18a621e8d248b1f 0x1d3e1d683a911ed)) (q (w 0x9440bc86b70b1d 0x1adc34042519a52 0x94440986b702be 0x57e13980cd0052) (w 0x58603e819102c1 0x1c3a128cded0ac1 0x1652139c34b06a6 0x192c0b8458f804a))) (q (q (w 0x2f0c340c5f711fa 0x20a427a86b7092e 0x154430e47db8052 0x27e22a8c66d0d56) (w 0x21a4034861d855a 0x1afc36386d104a2 0x128467a46d18222 0x12860c581110da2)) (q (w 0x14cc250868d105d 0x20a441980330b4e 0x3e407a811b0052 0x20e2250c18b022a) (w 0x1f6c41684a106fe 0x3340af880d040a 0x171c328830e819b 0x22bc1e5860306d2)))) (q (q (q (w 0x57e26b84db11f6 0x22f43018d7515c1 0xdfe07d889501f6 0xc0408a838d1165) (w 0x205a180c0fb058e 0x208c07d80ef0aa2 0xdc41bf43018602 0x336066830106ff)) (q (w 0x1bf42548d910e0d 0x97c19581e71a5e 0x22cc14380230f6e 0x244464c83031a12) (w 0x3ec17d8033058e 0x8ec54b88fa8603 0x37c4e1423b936e 0x154606f88588943))) (q (q (w 0xd3c17382570735 0x14cc07d823a8b8f 0x1b460ca8c408477 0xf1400c801b074d) (w 0x7ec4d743c5878e 0x1ede0c58396878f 0xe8c26a47db868e 0x18469148958742)) (q (w 0x136c47d84590232 0x238e0788a7e88b3 0x25fa458c0f91161 0x259633788fb895e) (w 0x2cfa4d1c0fb1999 0x26961cd839706da 0x238632b88e11435 0x132a4d9ce3b1265))))) (q (q (q (q (w 0x157c68f49b58772 0x14dc25384d6936f 0x1bc60c786f09387 0x7661bb81d91305) (w 0x22bc34d8a5109a9 0x273604880ba9397 0x119622284650031 0x17942f88e1d10f9)) (q (w 0x4de388813693ab 0x13124ebc1a118c5 0xb1c61249e9895e 0x27c607d8c2893d7) (w 0x27d608a80f91079 0x73c0b6895902e9 0x9b431a41cf812a 0x26da4acc4630bf2))) (q (q (w 0xe1c66349b78c2a 0x19bc1e243878cda 0x2fb2167cbed059e 0x35c4184a038cde) (w 0x5400d80ea940f 0x28ae32584c4943b 0x25b2522cbc91ac5 0x256630a8c7f12b2)) (q (w 0x328c19e896506cd 0xcf6257880b0a86 0xe4444885431541 0x150c624433d867a) (w 0xcf4688877d06cf 0xe4219ec5f90cfa 0x2e3c480867d8b9e 0x252627a894894a3)))) (q (q (q (w 0x224468883911015 0xcf4528894914a7 0x232c529433d8bee 0x31a44b9433d867a) (w 0xda42958cb89293 0x25264a4841094a7 0x2a2252bc55f1861 0x307c3eb4a6396c2)) (q (w 0x8a407d8d7714df 0x1af668686bc94ff 0x2a5e0788e5f1131 0x5f408d80670db1) (w 0x8a46bb880b0fae 0x131c3298c128db3 0xb1c3368e06954f 0x2914416881715a7))) (q (q (w 0x31fc45c882c95cb 0x8cc3e6861702fa 0x2b961ff8ae50452 0x4ac70a82d704a5) (w 0xb5e2f886490ce2 0x1f842a181471439 0x2bfa0a3cbc91212 0x335430b87e19592)) (q (w 0xae427a849714d2 0x325a484cd0d0466 0x26c43424a1d89ea 0x19bc257851302e2) (w 0xb3e16b82ce9363 0x3aa502c1dd1409 0x19246484ae9819e 0x2fb4604891513ee)))))) (q (q (q (q (q (w 0x153430d49f78be2 0x2bce68682328c37 0xdf258ec09b08e1 0x252440b4b619356) (w 0x317452b8e469293 0x179471188fe94af 0x2e3a47fc1a919c6 0x93a5bfc55f0aae)) (q (w 0x66a491c8031246 0xe1e3368923070e 0xe1c4448b7f1891 0xe1e5e4866d058e) (w 0x1a8e3518c3117a5 0x206c58f855f1cb5 0x155c58f49239792 0x2c7e6158c5d171e))) (q (q (w 0x37843514b7f9032 0x4ee09d866d18fe 0x3522351ccf11015 0x2e563228b939b76) (w 0x15c25cdc2731aa5 0xaac1cc4ba98a3e 0x2e6e5cd836f176f 0x2f3656c87471af9)) (q (w 0x1b2a5e9c2730735 0x14f420d8b3100c6 0x10d456c811b0a16 0x22ca29ec5330ade) (w 0x2b4c3514bd5868e 0x202c31887f48d47 0x1a8e351867d0c63 0x1e2456186e10c19)))) (q (q (q (w 0x25641758b1a95a7 0x180c09d42eb901a 0x248c5ae820714fa 0xe5c1cd83690336) (w 0xd1c46585e50b9e 0x2f24336868505d6 0x2a5c26d413b8316 0xbae22a845111be)) (q (w 0x1d1c5988273144d 0x15b421a851705d6 0x216c44f85cf0ade 0x337a175c27f030a) (w 0x248e5ae8207840e 0x126c491890d1131 0xaa41598b2b0f76 0x1e24139860d0736))) (q (q (w 0x216c44f87210e8e 0x2e3444c492384fe 0x10dc2c885810b06 0x248c28f85710866) (w 0x173c17585310a5a 0x228413942eb830a 0x2cc41598a110736 0x1642491c1850e8e)) (q (w 0x160c4918433086e 0xbac57949598b9e 0x208c16982290fae 0x32f4318813b1072) (w 0x2d8c5e0413b8d46 0x1df4401858319c6 0xe6c1b98b81019a 0x312c1a88ad9072e))))) (q (q (q (q (w 0x10d416e8b7d1706 0x179467142eb8a66 0x15841a382df0d12 0x25ec26b86470092) (w 0x2d8c69a84a70cce 0x2e0c62580290b06 0x14cc21a856d0ade 0xa861e382a08c63)) (q (w 0xa843be86311005 0xbac3df89af04fe 0x19f40c589a30fea 0x18c61a98be085d7) (w 0x19f65638b310dd6 0x15bc21a8af304fe 0x8a43df818515b2 0x2df45c18c4b0fe6))) (q (q (w 0x1942f146a38a66 0x2cae5a6871f152f 0x1f4407a85830c8e 0x1f0c57982d31cbe) (w 0x178a5e0c0f10f82 0x2d3438f81a50b1e 0x206c2c186470192 0x2f04114880d0542)) (q (w 0x25ec26b83730092 0x34d42538667128a 0x15b421a8ac7179a 0x2e0c62580290ade) (w 0x1a8c2e7853316fa 0x4ec0c589a305d6 0xe6c15589f48277 0x2004423888b06a2)))) (q (q (q (w 0x22cc41742a18276 0x1f3c34283471c76 0x2dfc336813b0542 0xa8609d818b1792) (w 0x2b641cd82b31661 0xacc3d842eb86a2 0xa4c1a386010736 0xc9c3a983150d0a)) (q (w 0x135c1b480f1142a 0x34d44d784a7128a 0x20bc56382eb0f9e 0x268c2b6856f086a) (w 0x222c32b802905ba 0x14cc0c58801108e 0x10d456c867c85d7 0x19f62998b7d0ade))) (q (q (w 0x211c4458af304fe 0x20640c582290f9e 0x4ec150889105d6 0xe1c522882c8277) (w 0x21f43ff894911fe 0x19bc6a642a18276 0x184c3428e2f145e 0xe6443f83470552)) (q (w 0xbae1b88d87072e 0x2f4a1c3c50b0ba5 0x3e422c45d3967e 0xe1c00380011426) (w 0x2152003cb7d0ba6 0xe5c1b68693040e 0x3372103c5830736 0x46c67184d30412))))))) (q (q (q (q (q (q (w 0xd1c34485e5022a 0x1c29b8539040e 0xe1e1e08d68840f 0x397c5c68e130c9e) (w 0x20b4169820710fe 0x2bcc3e6827f05d6 0x210c1c888170452 0x21f471887ff1102)) (q (w 0x81e09d82a1110e 0x14fa150c4d30229 0x81c1c888170452 0x4ec3ff887d1c62) (w 0x81e1df8dac8277 0xefc2d182ef0995 0x313c2f8882305d7 0x116648a8bed0c96))) (q (q (w 0xe6c1548b430c69 0x17c434a86030316 0x24541a38bed0cca 0x4ec10384590a66) (w 0x168e15d825288b3 0x205a103c2070275 0x2fb4325820705d6 0x81e22c813b0be2)) (q (w 0xdc44168e13062d 0x81c48a42eb86d2 0x7ac10a413b8276 0x11665158684840f) (w 0x10d44348ac716a9 0xabc15983970ade 0x27e2351c5330736 0x1c7e0c2839b1af2)))) (q (q (q (w 0x19f41b98b1713f1 0x133c354880b141a 0x23fe0c288050fee 0x2dc24a4c5630276) (w 0x37b43ad86c71bfe 0x3d44a283730316 0x348a4fac4a709ae 0x99c0e88ce3003e)) (q (w 0x39c591825504be 0xd1c4fa87f315ce 0x1efc40287f70cae 0x62c2b78ac716fa) (w 0x25ec024894506e6 0x200425384d701ea 0x20143fb85609457 0x46c0128d22945f))) (q (q (w 0x2c8c0d0859919c6 0x28bc3f9836301ce 0x195c515839b1702 0x25141b98b7d0f7e) (w 0x135c07a897b0092 0x15bc5638d35094e 0x2524402818b086a 0xa43fb880b1392)) (q (w 0x158c09d86a9141a 0x102a515c801099e 0x12451585c90d06 0x28ec4bd84d706e6) (w 0x2b1c69a84a7128a 0x62c4e484350ade 0x133c354880b141a 0x1fdc2b1813b0052))))) (q (q (q (q (w 0x25264a48801100a 0x63c5808a710ee9 0x149e6998526941b 0x177408a4a2b96ea) (w 0x2916563856e945f 0x2cc2538cb7d179a 0x149c2b6856b031a 0x36ac3414ad98052)) (q (w 0x173c3518ded0716 0x2d0e2b7856d06e6 0x106a5aacb83113d 0x2d9c68d4b75945e) (w 0x136c2ee873d0f0e 0x2d245ba845109aa 0x15b42b78b550a2e 0x6142e78895086a))) (q (q (w 0x20e407888c696ff 0x3a44f88c1f0f02 0xaec63948c781c2 0x231c591867f12e6) (w 0x22643dd85990342 0x11cc23b84370866 0x2dd428f857112b2 0x227c5a48db71046)) (q (w 0x14cc298852d10b6 0x195c01486a916fe 0x25242e785630276 0x225456c867f830a) (w 0x158c09d86a916aa 0x46c0128782918f 0x33444c89871a7e 0x1e0e16e8955069e)))) (q (q (q (w 0x1eec4acc2b317d5 0x68401a8155031e 0x208c1b180e71646 0x102a3c1c7d70f06) (w 0x191c2c1840b8e6a 0x28ec4a18b431656 0x3d43c18b7d128a 0x195c2b6850501f6)) (q (w 0x2d5444a867f0b9e 0x129c26a84d70092 0x4ec35488c713ca 0x231e0c589490ac6) (w 0x136c07c80f50f05 0x195c2b78ac708a2 0x1aa433f89490b9e 0x231c44a85630276))) (q (q (w 0x39c1b186c08f07 0x1e0e0c587828d83 0x1e0c463c18b0869 0x27965a48b748f07) (w 0x6840d48b851045 0x10dc2198598958f 0x27945638a2b0ae2 0x216c44f87d70316)) (q (w 0x1e0c29985310a5a 0x4ec32b80290d52 0x19fc4a485cf0ac6 0x1e0e2998a708cff) (w 0x14cc5224a2b830a 0x62c4fa86a294e3 0x14cc25384d701f2 0x6844ac87b08d47)))))) (q (q (q (q (q (w 0xd8c3608b23031e 0x149c351881901ce 0x195c014856d0ade 0x1f3c0c58a710a66) (w 0x4ec35488911456 0x252444588470ac6 0x71c3bb46a38cfe 0xc5c72f825303fa)) (q (w 0x56c0ab81250246 0x2c8c169803502a6 0x39c1b186c1105e 0x1a8c3be80cd1346) (w 0x252432b8a2b0f9e 0x1aa444888471116 0x55e33f85630276 0x56e1a982af0735))) (q (q (w 0x71e29981850869 0x224429988c702ad 0x19fc2b1813b0d52 0x1a54147860a82af) (w 0x1a8e31e88af0cff 0x135426b804912ed 0x231e5a48a2e908f 0x120e24784831201)) (q (w 0x15b24a4c1db0c19 0x248a28bc52d0a2e 0x16042c3889916c6 0x23fc5aa859d1456) (w 0x22541df86a90be2 0x158c09d856f086a 0x2792491c51702ae 0x134c19649778a62)))) (q (q (q (w 0x25242da432d8796 0x231c3c8832d0b62 0x25dc28f857108e6 0x16742c085871132) (w 0x17c447f885b113e 0x14c429985170d52 0x158c09d8923077e 0x89418b432d82ae)) (q (w 0x18cc20086510b0e 0x3c41e583bf0b3a 0x135c26a83690c06 0x1fd425389451476) (w 0x202c53889a31a6a 0xa440286a90be2 0x22540ab85630276 0x19459b422588e6))) (q (q (w 0x3ec2ee81a116c6 0xefc6d4864101f2 0x114437d84d509b6 0x1fc429387630eda) (w 0x225421a856f0052 0x333c20046fb96aa 0x129c26a83cb077e 0x11cc2b686a90df6)) (q (w 0x158c09d82250ade 0x15b421a832d02ae 0xb9c19b42258ade 0x34ac34380e7068e) (w 0x36a42ce81a10c92 0x1aa42f887d7077e 0xcb411285330b16 0x62c0ab85630276))))) (q (q (q (q (w 0x4ec47f87be844b 0x71c3c1432d8ac6 0x212c3e88893038f 0xefc2ce8587106a) (w 0x894196818b0b9a 0x17c42b1813b0d52 0xd940e6422582ae 0x34ac34380e501ce)) (q (w 0xefc6d4859d0c92 0x55e0ab85f1044a 0x241a112c0190755 0x66c449432d8cce) (w 0xffc1294337913e 0x2a7c2578513025e 0x2f2458d8c310826 0x2ea2097c66d0d52))) (q (q (w 0x36245f0441388ee 0x1d8e1df84008df7 0xc641b08e0b12e5 0xc6413b476d85a6) (w 0x2f246f0812e84ef 0x1e0e65e81570d52 0x1954112c0150449 0x185c129833b0aae)) (q (w 0xda455b869f18ba 0xd1c2c487b7141e 0x2f242088c4f07fe 0xffe33680cd0d52) (w 0x46c598806317c5 0x34d241ac3cd0a2e 0x190425388d916c6 0xffe1ff8782918f)))) (q (q (q (w 0xaa42b081350c65 0x27d41b986030736 0x14f469a89451476 0x10d444a883914e2) (w 0x15b408a80f908e6 0x4d65aa80290ade 0x6ce08d81b30b1d 0x1cf43c38b6704c5)) (q (w 0x98e2c181b30d96 0x18043d880a50235 0x27d450a839b0552 0x15bc44a88910f9e) (w 0x884633458f96aa 0x1d8c2d2859d0456 0x11cc2c785f1077e 0x3e4131813501e2))) (q (q (w 0x3d441a8d350796 0x22540ab8cbd022a 0x15b42b7843516aa 0x231c26a8029079a) (w 0x15bc21a88950052 0x1c7a09acb550ada 0x145c33e8747162e 0x8865388435112a)) (q (w 0x1d5c6c48be116e1 0x98e3238709169a 0x206446d8e391605 0x129c2c18262879b) (w 0x28ec1b98603079a 0x1f0469a8505128a 0x15b42b784730442 0x3d45be8a71101a)))))))) (q (q (q (q (q (q (q (w 0x225421a8029022a 0xffc5aa81351046 0x182a09accbd02ae 0xf364a28a3b06e6) (w 0x1cd429e878f1a6a 0xffc44c8a710b1f 0x15b421a81351126 0x33401488950ade)) (q (w 0x8c3d48de6826b 0x45408d84d30bba 0x4bc0ab43ff8e0a 0x4d4097c52b197a) (w 0x29401187168bbb 0xa0c19982cb01f2 0xb8c08a811b0b8e 0x214c1a887b705ce))) (q (q (w 0x19f61ff841a8667 0xe0430c809d054d 0x224458181ed0572 0x1f5c4b28aff16de) (w 0x15c428f843b0882 0x32f441c852b02ae 0x186621881350a66 0x63c44883bf07d1)) (q (w 0x1eec5b782c100ea 0x11dc21b84330fae 0x19f430c84730666 0x133c2ee889f10b6) (w 0x33465e8157040a 0x4d429685310a66 0x16c43368a808667 0xcc1d2885b070a)))) (q (q (q (w 0xccc6e743e98742 0x4d4299852b197a 0x20c459088988667 0x4d429585330666) (w 0x2a8a09accbd019a 0x338c2c88b630056 0x1aa428b8b1f0b06 0x8a446585e50db6)) (q (w 0x4d43548bc9189e 0x1042199c435022a 0xccc41984378eda 0xcce09a8cbd02ae) (w 0xdcc2d58263105d 0x251451d893b09aa 0x39c1b184a70a0a 0x2df411087c31a6a))) (q (q (w 0x15bc65e883914e2 0x45407a856d086a 0x4d416e833316aa 0x25ca131c02902ae) (w 0xd1c3db8369126e 0x5ec3bb43338632 0x18b4671823503e6 0x1a14343805d0bca)) (q (w 0x6840dd8a7b0236 0xccc00689c701c2 0x98c006c3191176 0x4d40ab811501e2) (w 0x6841d7893884c7 0x1a1c2f28ce30b22 0x4bc13143338b06 0x6ec4e2884c825f))))) (q (q (q (q (w 0xc64169876d138e 0x12f608184bc88ef 0x4bc41c88bb001a 0x32f40ab82630a66) (w 0x14ac1f4400d826a 0x3600688951896 0x4be65e8135140e 0x3441980290b1d)) (q (w 0x10d42b6856f14e2 0x4be65e812f1072 0x4bc29980d71071 0x3409a8cbd1062) (w 0x1f441108898825f 0x2d5408a80f104c2 0x4bc13b800d086e 0x982110c157026a))) (q (q (w 0x14cc23b8899097a 0x55c09788bb0442 0x982097c00d026a 0xcc1d1884b144a) (w 0x4d4006812f0742 0x20ba006c18b02ae 0x342e48c4f1172 0x4d6695859c825f)) (q (w 0x129c51d85a912f5 0x10d429e85270443 0x20e42998a711392 0xcc0148cbd1066) (w 0x206a097c12f001a 0x33409788310602 0x36a2131c157040a 0x294c6244301877e)))) (q (q (q (w 0x22e450343a38336 0x211a131c12f04c6 0x1a0c3c786a3079a 0x4542b7843501f2) (w 0xf3653885331392 0x22e441982631072 0x4be0c58033025e 0x98e253871d1475)) (q (w 0x15b421a853d0a4d 0x24321f4c533148a 0xeaa23bcaf30572 0x1fa425784bd802a) (w 0x7cc18382231a16 0x1aa45e4866d141e 0x38ec1c98248860f 0x3409786850d16))) (q (q (w 0x23c2124c6a90cda 0x1fe408a830701e2 0x4bc0ab824906a2 0x34452818b0b12) (w 0x98c1b9840a8493 0x10d41f489451476 0x2e0c62589c90ade 0x92439b853314e2)) (q (w 0x926006818b0052 0x7b40f98b7b0e45 0xc4a131c8bb0632 0x22ec18c82631bde) (w 0x224c1e6426385a6 0x1cdc13185c91096 0x55c0c58249086e 0xb82006c12f001a)))))) (q (q (q (q (q (w 0x1cc431982570c06 0x11cc1548b1710d2 0xe6c1cb841b0e8e 0x145c538856f086a) (w 0x2e0c625818506a2 0x36d441142498a66 0x24d410f831684c7 0x7a442482e18ca2)) (q (w 0x9260d082630492 0x98e3248e230d0d 0x37c17081090759 0x98c3e08d2b03d2) (w 0x16740d08c4f0492 0xefc0e285f51b52 0x55c00685f1025e 0x38540f6822e8493))) (q (q (w 0x70c0bd835b12e6 0x55c00682490632 0x926066800d825e 0x98613081090e9d) (w 0x1d343f183ef0991 0x12c407086df0e46 0x98645d831904c2 0x55c097800d0492)) (q (w 0x1aec42786c4801b 0xb2c07c81b70de6 0x171c17382830592 0xe6c1cb82e3022a) (w 0x366c08d412f86a2 0x4be1a8812f02af 0x20b443e8cf1102d 0xe4440641b78ffe)))) (q (q (q (w 0x92635b87f5105e 0x92435b80fb14c5 0x6de3be800d036e 0x9264168d871b89) (w 0x3443f813b0ffe 0x31c453f43078efa 0x1c36c43938d6e 0x1fd4419882f0f86)) (q (w 0xc9455c83470726 0xcc0068af304fe 0x2a842958a8902f2 0x1adc32b81b70452) (w 0x22ac12441b7860e 0x3443f813b0ffe 0x5c43258c108493 0x6de0db85f10492))) (q (q (w 0x1b141b986070d2d 0x34fc343877f0cca 0x25541a38349069e 0x34440858313aa) (w 0x16740d082628493 0x21f42f883bf1b52 0x37143ff88170492 0x46a124c00d0276)) (q (w 0xefc09a430782fa 0x5e408d41358be2 0x39c09a86c10727 0x3432b83070f9a) (w 0xfa628586c6879b 0xe5c1cd836d167e 0x4d436043ef82fa 0xfbc3e680e7031e))))) (q (q (q (q (w 0xf3403280670f5e 0x1ffc44088430cae 0x4d6006813b1b8a 0x195c36083070f99) (w 0x17c41df8700860f 0x2df40038ae6879b 0x5e44a1811909a6 0x220442183070bc6)) (q (w 0x3443e82dd0ffe 0x250c15080068817 0x63c36042a182fa 0x19c3d782a10f9a) (w 0xd1c1e6887d0816 0x210c32b83cf026a 0x4ec6e287ff1102 0x68418042a1801a))) (q (q (w 0x345098cf710fa 0xd2c31480068603 0x1f342ca8b5d02fa 0x195c18386c10412) (w 0x36243ff88811086 0x826006887d0b06 0xccc0d0864b14b5 0xc1e2c186571646)) (q (w 0x3d403286c704e5 0x39c08a811b0f9a 0x181c1048179060e 0xf3443e88df19ba) (w 0x210c1508135068e 0x4ec1808dc51102 0x9ca09ac00d0ffe 0x922104c3ef07d2)))) (q (q (q (w 0x3443f88ab026a 0x202c19e8410826b 0x1e8c1c887b08493 0xefc23442a18d6e) (w 0x1adc12443018be2 0x17dc52842498fe6 0x1d4c64b8ac902e2 0x9241938a6301e2)) (q (w 0x125c27a86570fe6 0x5c635b8aa10a56 0x1adc6d983911b4d 0xacc0c982a08493) (w 0x1d4c34283470736 0xc9c53180f10492 0xbec006865702e2 0x2a842958a8902f2))) (q (q (w 0x13d434041718d6e 0x325c56489008493 0x1c33542a18d6e 0x2d5464b8ac9171e) (w 0xa8436c8943112a 0x5c435e82290492 0x5e429583010efa 0x13d424b8a891542)) (q (w 0x133c0db81350d6e 0x12bc4ed4007801a 0x101c02883fc826b 0x6de084831682e3) (w 0x191c37e82cb0d7d 0xa86450869103ca 0xc0635b8a1d1211 0xc1e35b89651361))))))) (q (q (q (q (q (q (w 0x346e28ae5110d 0xdc44c28ae08667 0x2f843d7433d81f6 0x10044348ded0936) (w 0x338407a83cb0d8e 0x220442184d709aa 0xf3c15043cd86e6 0xf343498a7d11be)) (q (w 0xa8619e85831086 0x236426580e50f99 0x1cc1e082a1093e 0x2e4a150c205003e) (w 0x237c34a83cf0c7e 0xf361b9836d14fa 0x136c26a8ce11729 0x5f40d9440b8b5e))) (q (q (w 0x31450a86c70f9a 0x6cc1f444379086 0x7cc6ce87af030e 0x384c42184370f2e) (w 0xf2c416884304a2 0xf3420585b5079e 0x220419e836d06e6 0x352221bc583040a)) (q (w 0x29f446f83cf0222 0x11a61b9836d0d26 0xa842348db9086d 0xa86102833d1102) (w 0x1e5c49b80e10e45 0xc6445d876b1c26 0x10dc1508816886f 0x3419e882d06d2)))) (q (q (q (w 0x338407a8d368543 0x27b44a986071b76 0x52234c69b16fa 0x92a269c481091a) (w 0x10041e584d919c2 0x160c24f84af09a6 0x303a00fc3c1003e 0x7c265424b82fa)) (q (w 0x81403983c101ca 0x27b467a8468803f 0xffc218841a88d3 0x1ebc04d81870032) (w 0x210c1e58d9d00b6 0x120458e409b9102 0x1c842188d4d07b6 0x237c57a86030dfa))) (q (q (w 0x14e429b89650136 0x1bc0f984690a56 0x384c50a8797007e 0x81412587cd003e) (w 0x20b42c188811086 0x7e150800d067a 0x26e21b83811c41 0x20b404d801f102d)) (q (w 0x3443e8333067a 0x2a240a387e0803f 0x13d412484971542 0x92e35b8a1d05ba) (w 0x13d455081471511 0x287412583011046 0x51e003801f0d6e 0x230c2548dbb1991))))) (q (q (q (q (w 0x1b1c128424b89ae 0x16d41e7824b01ea 0xcf45c183cd0816 0x92e1b9836d0b06) (w 0x125c0048c951129 0x22540d9824a84a3 0x2a84544852b02f2 0x2e0c23441b38b06)) (q (w 0x191c26881148497 0x1a1442a866505be 0xe5c5ad83470692 0x3472150c5830732) (w 0x85c2bd8491060e 0xa840bc81871882 0x92c29585390a6e 0x9440d982dd0d6e))) (q (q (w 0x24dc11941b38d6e 0x25444608bc30632 0x92424b8aa101e2 0xda435b84f514c6) (w 0x180c1548a68842f 0x14ac0bc869b0732 0x6cc10b8aa11512 0x1c00f86b7040a)) (q (w 0x25ba0a3c147067a 0x13d41248497192e 0x7c0a381b38d6e 0x17240d9401f800e) (w 0x7e006801f11ea 0x4ba0a3c4a91a1d 0xb3c3e9412f82fa 0x384c17041b38d6e)))) (q (q (q (w 0x85e0e2859d0b4a 0x3419e8c4f110d 0xe042f882168497 0x92c41683bf1606) (w 0x162c102812f0f9a 0x26c4164217801a 0x313c443833d0137 0x85e0068217102e)) (q (w 0x2b84518869309b5 0x6cc10b424b81f6 0x31aa003c007003e 0x3e42b0401f8552) (w 0x15146ef41b386e6 0x2a841248c97042f 0x3443f86b709ea 0x36245734251800e))) (q (q (w 0x344d4813a8543 0xb3e1b68b3c8277 0x174c60f8c9b1cb1 0x5f44a18b49059e) (w 0x4ec3ff88811086 0x25643d7413b801a 0x1b045c2818f0342 0x1ffc066813b0f9a)) (q (w 0x4ee00682510cae 0x26a16fc0cd04a1 0xb7c006813b145a 0x20b41bf83328137) (w 0xb7c04d87cd04ee 0x26e09d800d04a2 0x221c6e2866d0745 0x334130882d06fe)))))) (q (q (q (q (q (w 0x944006809b1c62 0x2ddc5c68972801b 0x2a9c547864f064a 0x1adc68684f5098e) (w 0x4ee0fe81b68137 0x11da0dbc9430e15 0x1dc20fec6b7092e 0x18dc14985c507c2)) (q (w 0x125c57986130136 0xb7c0fe86570d6e 0x942006c251001a 0x1c4a006c00d0d1a) (w 0x1fd204dc2b50d8a 0x13820fec80b06e2 0xcda128c54909de 0x986419889f070a))) (q (q (w 0x20ca13bc31b0cc1 0x227a16fc875021a 0x6d447742e1989e 0x175467181a9100a) (w 0xc4a180c5c91066 0xc0440e82d30586 0x175c16f82e11116 0xb0e44f82611066)) (q (w 0x226c44f84f30cbd 0x23a2161c8750586 0x370c19342df89e6 0x387c23c856f0a56) (w 0x1c143ab81e5040a 0x12c1e887450e82 0x90420a85b10b66 0xb7c2ec85d7081e)))) (q (q (q (w 0xb0c1308875113e 0x1724627888a8587 0x227c16f889b0586 0x9860c5826110ea) (w 0x152455b866d198d 0x15243558ab70706 0xb7e2e685b08587 0xb0e41982c31101)) (q (w 0xb8625684eb09c1 0x227c43a82610585 0xb0e0c68a2684c3 0x17642eb85cd0b65) (w 0xc1e08688d08603 0xc5a192c6111535 0xf744494333939e 0xcf62778d56866f))) (q (q (w 0xbc0f685e9061d 0x1dbc5568cdb12e6 0xb4c18c8917067a 0x7ec35b8af2805f) (w 0x176c34b8369062e 0xcca1c1c2d30bae 0xe0c449830103ae 0x43416985d70bb6)) (q (w 0xc42017c02f100a 0xc9c35b85f11abe 0x175410287c71116 0x1f62199c81d0cae) (w 0xe0e4198875021a 0x16e41e584ef1525 0x89c0eb81f51126 0x20141c18311062e))))) (q (q (q (q (w 0x43434b83690666 0x17642eb85db005e 0xbe419887504c2 0x21d40178c871135) (w 0xc42017c8750a96 0x176c34b8369021a 0x1cbc44942278bae 0x43418b81d70602)) (q (w 0xc641b488050016 0x175c2ed82270d2e 0x21d2199c2d310ea 0xccc44d427784ee) (w 0xcda13bc88104ee 0x194c0eb84e90602 0x1a5c1b48227062a 0x43429585d70bb6))) (q (q (w 0x2014193868b16aa 0x2e8c64443018cae 0x17242dc888b0796 0x7d40da821f1126) (w 0x6d62ec85d703ae 0x191c01184a50dd1 0x6d418b82c505ca 0x62c08a811b0082)) (q (w 0x1a5c1b4884f0bb2 0x2cec43385d70bb6 0x1a2c5aa810d0a56 0x220413b8301103a) (w 0x20cc43a8261005e 0x224c1e585b8836b 0x194c0eb81f509d2 0xc040da8227062a)))) (q (q (q (w 0x176c34b83690bb2 0x2d54086852b0bae 0xbc130868b04ee 0x12fa017c8751066) (w 0x320c44d41b592be 0x3512017c875005e 0x91c20e848d0c42 0x114c32084d4844f)) (q (w 0x1640ff426197b6 0x1f9213bc5c10b7e 0xa8c1c4430180ce 0x204c01488148667) (w 0xe0e2a38926866f 0x293a1c4c89d0d2d 0x2b1443b43a389de 0x6400d8015074e))) (q (q (w 0x173c43843cd89de 0x105a1e7c7fd10f2 0x37521ffc20b0052 0x41c1d3440b8a82) (w 0x6c42c9440f821e 0x126c15f80c28363 0xc5c11183108187 0x362a111c1e9021a)) (q (w 0x1045af44378a92 0x11a65f381150236 0x1666d280591481 0x2ac223bc3d90649) (w 0x130c25f8041004a 0x16d223cc1150236 0x338408c8043008a 0x13461568b308997))))))))) (q (q (q (q (q (q (q (q (w 0x134e41580291051 0x136e38887870bdd 0x7ec2c282a31a75 0x61c51341fb848e) (w 0x1074222827489c3 0xa4006886084eb 0x141600587fc888b 0x14b62ac85531a85)) (q (w 0x14de40a800d066d 0x2ac439f82ff0e0d 0x97410a42ff87a2 0x1c1a29cc1a516ba) (w 0x2d5c3c48303059a 0xbfe00282ff0c1a 0x14ea29ec5f117f5 0x152467c457b91ca))) (q (q (w 0x163e1b888bc8b0b 0x165633686a914c1 0x14222d4c4a5097d 0x2ee42d8437586ea) (w 0x10c08b45ab8b66 0x174e24c82008b73 0x342a2ecc10d01d9 0x115c1e845dd85a6)) (q (w 0x17be24784008bd3 0x17d62c188a10ef1 0xbca308c06d1399 0x1f7a30cc64d0cf6) (w 0x18b644386298d72 0x1e0232fc03b1199 0x21b233dc1050216 0xf8c51c467d925e)))) (q (q (q (w 0xec01b84c88d03 0xde25684eb0cf6 0x74a264c4ed0cbd 0x221c264865f8016) (w 0xde40584cf006e 0x19f440584cf0cbd 0x1e02264c86d0992 0x74c27580e11206)) (q (w 0x13244438d210076 0x131c436867d006e 0x12b4264888709d6 0x1cdc054403790da) (w 0x12b40d088f91132 0xec33d83af1122 0x47c436867d09da 0x221c0c4811a8993))) (q (q (w 0x351232fc3fd092e 0x75233dc247129e 0xf741f9867b177e 0x1bc3dd87810cbe) (w 0x12b402e803100ea 0x12344f48afe83ab 0x754201840707ae 0x21b433e80370992)) (q (w 0x2efa01bc86d09da 0x18ec2cb41d58962 0xdc006887a87e7 0x2b3201bc11f10da) (w 0xf7443b411f8a82 0x73c1498d9c8993 0x2c1a0e7c09112b6 0x10fc6d145978962))))) (q (q (q (q (w 0x4fc2618b4700c2 0x10fe08a8b490236 0x197e12c825705cd 0x205233dc6b116d9) (w 0x5233ec3dd019a 0xcda341cac507ae 0xa8c12943379906 0xcde25c83368d1b)) (q (w 0x2cec2aa868309c9 0x139608684ad194a 0xe5a19bc33711c1 0x9ec34646a384b2) (w 0x9ee19c86390c6e 0x2fba059ca650165 0x4940a5468d891a 0x1a941dc8d428d73))) (q (q (w 0x1a0625686810992 0x13ac340892f1149 0x1436286865489d7 0x34e06780d309c6) (w 0x462340c5f317f9 0x17403a87a30312 0x12b447c80f115d6 0x118c2aa8d428d7b)) (q (w 0x38cc51f86bd091a 0x118e276892f114a 0x118e23184eb102d 0x13a2275c1050f31) (w 0xfe426646bd821a 0x204c690881687f3 0x10ec21983b10ad6 0xebc19b88210a6e)))) (q (q (q (w 0x20740be84788ad7 0x288c6a146c18f82 0xff420588a507ae 0x125c27786b70992) (w 0x1b6619b88210a6e 0x147436dcacb0f81 0xcdc41085370ae2 0x144c09387c08dbf)) (q (w 0x15bc2b8852b0a3a 0x14b62968c488e03 0x27743e0835d12e1 0x1ef456a8613075e) (w 0x204c2d3858b0be2 0x14dc352881708c6 0x11a2384c3371042 0x14744f987178a6a))) (q (q (w 0xe6c1548a73102e 0x204c1a38819103a 0xd743e0817d08c6 0x22941ee8e330fc6) (w 0x1c7619b88210a6e 0x1aa43078d4f0a59 0xcdc41085370cda 0x14b438e88228a5b)) (q (w 0x1c7619b8821114a 0x163c1b88d6513f1 0x13a435e80f1101a 0x1c7e19b88210a6e) (w 0x1c8e34386230d09 0x1cc63278b870c96 0x14d45ce878f0e3e 0x15c42b7851b0a56)))))) (q (q (q (q (q (w 0x20642e4881d101e 0x14dc231881307ba 0x229429688230316 0x15b239ac3371042) (w 0x1c5e0c5881d0e2e 0x75c39ec9691019 0x1cf23a6c5c311ee 0x171239ec1d703ea)) (q (w 0x1d3439e86490e46 0x38cc39a87170aca 0x204c38e83dd1032 0x14b4411853708c6) (w 0x14b619b8821114a 0x13bc36c8d011779 0x14b440b8dc7092e 0x22941ee84630e3a))) (q (q (w 0x14b619b88210a6e 0x18e42408a031a85 0x1a3629685f10d1a 0x350c3d1818d0dbd) (w 0x11cc24684810936 0x204c2968bf5102e 0xcdc410853708c6 0x1af4096891c8db3)) (q (w 0x12cc2aa810d02ee 0x268431e8c78825b 0x2b2c09687c1101a 0xa9415187f3038a) (w 0x1c2440d86210b9a 0x205c2318813084e 0x1a34354882317ea 0x17c436c86330c06)))) (q (q (q (w 0xcdc41085370a5a 0xe5c332819c825b 0xa960c5837118f2 0x1e6410f822b11d9) (w 0x193c25a89131912 0x17c40e2810d0d7a 0x14b419b88210a6e 0x18cc30182a4838b)) (q (w 0x208c40685f10db2 0x2fd440b868d0d52 0x17343f981c50a5a 0x11b423b846f1036) (w 0x18cc09686831a86 0x14dc29685f10db2 0xfd2096c3371042 0x14ac27184e90646))) (q (q (w 0x163c1b880f10d36 0xa8c3f98755101a 0x2b5431085cd053e 0xeec328864f0b0e) (w 0x180c096841d1532 0x1aa441186d90c66 0x14b42f8858b0d1a 0x4b619b88210a6e)) (q (w 0x7162aa855b1a85 0x9ac2e685871035 0x6341cc422b8fe6 0xdc46278822854b) (w 0x205a152c80d054a 0x8ac70a86710fa6 0xcdc410852d0be2 0xb6411143f5825a))))) (q (q (q (q (w 0x38543d183f5054a 0xaa411582bd0582 0x14dc29685f1025a 0x14da096c3371042) (w 0x88e19b8821125e 0x1a1c40b83471989 0x17c413586490fa6 0x17c46e9422b8552)) (q (w 0x1e8c338818704d7 0xaa411582c11c2a 0x1dc09585ec8457 0x17c434386490ce2) (w 0x167a095c80d06d2 0x9ac3248077157a 0x2034086812b0fe6 0xd1c411836906e2))) (q (q (w 0x14dc1cd8c4f0732 0xcdc410812d0be2 0x2fd40c5881680ef 0x2b2c6a1412b8456) (w 0x113c23a87a30bfa 0x15bc58b87c11a72 0x203c4f98b7d086a 0x2b6c03b8537103a)) (q (w 0x205c0958c4f1046 0x88c409822b17ea 0x203203bc3371042 0x18f424f8c790d7a) (w 0x18cc30184bf04d7 0xa9629584730aca 0x13021facceb073d 0xcdc410853704d6)))) (q (q (q (w 0x18cc2468e5284d7 0x2b2c1fa826b0c06 0x15c428d851d0f82 0x2b6c29b881d054a) (w 0x14d429583371042 0x160430185aa84d7 0x1a0c2468a990c66 0x2e7c3e087411596)) (q (w 0x2074407851b0a3a 0x206c29a8537099e 0x208c03b826b0cfa 0x205c095812d189e) (w 0xcdc410822b17ea 0x162c2f882231026 0x19042c0898e854b 0x11cc31986030b62))) (q (q (w 0x19f440d82a50ae2 0x208c03b826b0796 0x162c096812b189e 0x8ac5fa88170be2) (w 0x1b0203bc2231026 0x277a095c7c10a3a 0x1132111c0750102 0xe6a115c3bd010e)) (q (w 0x2df45a88d391b12 0x15b42b788230a2a 0xa2c04f852b0aba 0x63446f8b630b6a) (w 0x20744078201102e 0x160c1eb83cb025a 0x1dc40c83dd1036 0x329440984310f46))))))) (q (q (q (q (q (q (w 0x8ac3cc8123020a 0x2b2c341848d0bee 0xcdc410853707be 0x1c845a88bdc813f) (w 0x2dba0c6c56d0a2a 0x2e7c59389bb0766 0x14ac5a0882315b6 0x17d430186fb031a)) (q (w 0x205c26588df16c6 0x31404f81790322 0x3294409822b0f32 0x1a0c218848d0bee) (w 0x4b440e880f1596 0x206c2c183df0796 0xcdc410853707ba 0x27e3d180771032))) (q (q (w 0x207440784131739 0x371c61941818302 0xcdc4108537102e 0xe5c0c08272831b) (w 0x14ac0c68183103a 0xf7440d86070d26 0x60619b88210a6e 0x131434180391295)) (q (w 0xf7c40984ad194a 0x9ae19b88210a6e 0x208a0c0c1810f81 0x14ac30181811682) (w 0x1dc40c812d11be 0x14dc1ee881b0796 0x2bb20c0c3371042 0x27cc40984ed04d6)))) (q (q (q (w 0x208429b818d0306 0x60c4f9426b866e 0x152c65288171026 0x1f040c0826b038a) (w 0xcdc4108537013e 0x434566409f8f46 0x208429b85f70d06 0xb643aa4181866e)) (q (w 0xaec15f825306f6 0x27c24d86370307 0x180c2c185b503ae 0xf2c03b881911be) (w 0x14dc1ee881b025a 0x327a0e2c3371042 0x2d4c406426b8936 0x27c13587f3038a))) (q (q (w 0x237c3018b411046 0x4b41e580771032 0x208429b83dd1036 0x2cc438041c5866e) (w 0x13fc40983b10316 0x2dbc34184ed09ba 0x17942fb86790302 0x27c050881d101e)) (q (w 0x2d4c40681c50c0a 0x180c5a088230fe6 0x1dc40c818d11be 0xf7440d812d0796) (w 0x18cc19b88210a6e 0x1fcc5a9880d0306 0x16d40eb809f0936 0x180c5a088230b06))))) (q (q (q (q (w 0xf2c03b881911be 0x14dc1ee881b025a 0x8c2050c3371042 0xb0403a863306aa) (w 0x16d430181d70142 0x160c1e5812d11be 0x208429b83dd1036 0x126c03b8819066e)) (q (w 0x2acc11840a1813e 0x2a1a0c0c0750582 0xebc2c1818103ae 0x20640968075080e) (w 0xf7440d83cb00ee 0x28426f809f0936 0x60619b88210a6e 0x16d40ee81831019))) (q (q (w 0xf2c09682bb0406 0xf7440d858307be 0x206419b88210a6e 0x6043f9809f00ee) (w 0x4b422e86368307 0x206c1e580771032 0xcdc410853707ba 0x7160c1809f0936)) (q (w 0x6942b584ff148d 0x17dc6718b6f0d06 0x2df430186330bca 0x714354882305be) (w 0xf2c096880f0306 0x14dc1ee881b0b06 0x1dc40c83371042 0x284295809f0936)))) (q (q (q (w 0x63204fc1810fe6 0x208429b88170a96 0x177c1cb40a1866e 0x1f046f185f9030a) (w 0x2d041b482a3135e 0x1aa433680a1168a 0x14dc411855d1046 0x27e20c0c3371042)) (q (w 0x26bc09541838552 0x329440984310a6a 0x20840c080a10a6e 0x1cb43e0418d866e) (w 0x353c14c818d17d2 0x204c2fb848d0c72 0x20840508537194a 0xa84161418d866e))) (q (q (w 0x18ec2cd82bb0f46 0x1a6c34a83730cca 0x1fcc2fb8819103a 0x204c5f487c116fa) (w 0x1dc0968537194a 0x71619b88210142 0x182439289450e35 0x3624573835706e6)) (q (w 0xa9666280a084d7 0x16042c18b871035 0x189c0e282a504d6 0x206440e880f0552) (w 0x4b45f48b7d0862 0x14dc652881300ee 0x71619b88210142 0x2e040408a590b21)))))) (q (q (q (q (q (w 0xa8416182a50f46 0x1a6c34a83730c76 0x206440e86330c06 0x1fcc2fb848d0862) (w 0x4b45f487c116fa 0x14dc652881300ee 0x71419b88210142 0x178c2c18206838b)) (q (w 0xdc443482a104be 0xacc508836d06e6 0x31dc0a842078e06 0x1e8c040818f0c22) (w 0x1f0440e8347040e 0x1e641ae8484840f 0x2040c786111796 0x8ac10382c30f46))) (q (q (w 0x17dc24688190f82 0x81e03b812d0142 0x81c0c282cf1799 0x6340e28b9d0a6a) (w 0x10c440e880f0fe6 0x4aa0c6c1810142 0x10c40998be90a6a 0x28429b8ca51026)) (q (w 0x13aa0e2c3371042 0x1302103c4e7160a 0x1bc20083af1a36 0xa961b88b6a84d7) (w 0x1e6425a810509d1 0x14ac5ce878504d6 0x206429b881d101e 0x1dc09680a1013e)))) (q (q (q (w 0x3622167c3371042 0xd561ab8239165a 0xd541cd82ad1a71 0x1c8459887250f12) (w 0xd562b78b7d0e36 0x11d43d182c10445 0x62c56d856f06aa 0x1234218881d101e)) (q (w 0x1f0411582cf0f82 0x3294409818d038a 0x14dc218848d0bee 0x208403b8819025a) (w 0x6360c080a1066e 0x14dc0e2cbe90db5 0x88e19b88210142 0x14d44a581270255))) (q (q (w 0x284111812b8a56 0xcdc41085370966 0xb3e29582068447 0x204c2768555040d) (w 0xcdc4108537013e 0x146c3668c7487eb 0x4b41fa82230827 0x88e05080771032)) (q (w 0x4b405084131031 0x12cc09543f580ee 0xcdc41080a10a6e 0x28429b81c507ea) (w 0x308a095c3371042 0x88c095881309da 0xcdc41085370966 0x4ae0c0818d1a86))))) (q (q (q (q (w 0x11a20c0cbbb059d 0x20743e0817f0a3a 0x7160c580a0831b 0x180c40d85830b55) (w 0x113c2678a8d0eb2 0x2b5c6ff89ba8447 0x160c2d584cb0d26 0x88c3d1871f0e82)) (q (w 0x2e745cf878f0e82 0x204c0e284690a36 0x2074407818109da 0x27c40c8537099e) (w 0x4b40958481089e 0xcdc41080770142 0x71630a8b408303 0x27c35e81811019))) (q (q (w 0x14dc09581c51046 0xd520c0c3371042 0x20744078133065a 0x10d4095844f1032) (w 0xb3e0508077025a 0x204c2768d67040d 0x1e8c0c482cf031a 0x113c04f8819151a)) (q (w 0x71441180770902 0xcdc41085370256 0x180c65041898142 0x4ac0e288230312) (w 0x208429b86bd101a 0x6060c0809f066e 0x2084095855b0a6d 0x156c0c04189866e)))) (q (q (q (w 0x4ac19b88210a6e 0xebc6068b6e8303 0x9ac3cc80730802 0x2074407871b0efe) (w 0x145425f418d8b06 0x88c70f87a2838b 0x1d2c0c687410fe6 0x203c0c4845f038a)) (q (w 0x113c04f812d103a 0x204c25a849f0902 0x20840508537095a 0x193c622881b066e) (w 0x1dc40c81810256 0x18542ac8b4080ef 0x28633f8698813f 0xc4a095c18f0bb1))) (q (q (w 0x1662096c2db020e 0xe4289418184be 0xdc43db4039898a 0x63603f87268313) (w 0x38120e2c2590731 0x103c5cb42078d52 0x132c69b42238782 0x982135c58316b6)) (q (w 0x9b4134426188a2 0x8c48842698672 0x123c30842cf8236 0xce601283b4865b) (w 0xd56362877f0bd5 0x148a1dac2b30431 0x20ea1fac529081a 0xf845d9440d801a)))))))) (q (q (q (q (q (q (w 0x10762c38bf88827 0x1ff2213c10d172d 0x11463fd84318052 0x21e21e2c3c50b39) (w 0x26ea22ec86b0052 0x5ca22fcb491162 0x169c0034463824a 0x11be27a88fc800f)) (q (w 0x1322242c1930ba5 0x175426d448f89de 0x9ee134827a8967 0x4da1aac5d506a9) (w 0x63c07641378bae 0x9d6224827481db 0x1342224c5cb0a71 0x132a120cd390482))) (q (q (w 0x172413544c98b92 0x132e24b867a84d7 0x9da268c3bb0d01 0x9de31985c10526) (w 0xd9e358867306cd 0x2a7226dc5451bf1 0xa4c2e044dd86fa 0xf3226fc6490cea)) (q (w 0x123c23b86a50776 0x21f44c3887e891f 0x13ae014886289cf 0x17ec22644ff90e2) (w 0x95c2c940898112 0xcb6040832c8a47 0x16fc0e183eb04ed 0x9de5fe8bfb0b0e)))) (q (q (q (w 0xfae014800d10c9 0x15e2294c5070af5 0x1ad427b8a4d042e 0xa443283eb112e) (w 0x11fc6ef421790e6 0x85c2b98dd48a5b 0x225c27b86b5088e 0x21cc014886507d6)) (q (w 0x225c27b86b51a96 0x21cc014886507d6 0x15da223c54b042f 0x85c0c88acb0a5a) (w 0x151c2a08dde89ef 0x32b227bc21709ee 0x111e27b84470322 0x85e22384ef042d))) (q (q (w 0x1fea003c0070f91 0x12bc6084447801a 0x27e412c87b689ef 0x30e03f80c28a5b) (w 0xcda29bc3bb0bdd 0x183c05943378b7a 0x155c35040b38d5a 0xb4c18945398ce6)) (q (w 0x2e6c56886c68a83 0xad22a3c17d1692 0x1c4c2acc11b00c6 0x2bf413986c50d8e) (w 0xd4c07b80f312fa 0x62c0c480ef0696 0xcc1678e508ad7 0x151c2b5457785f6))))) (q (q (q (q (w 0xbec01980ef01ee 0x1c143c88d648a8f 0x2b455781e783ce 0x9645738331165e) (w 0x2bf407780f70aee 0x6241b88ad712fa 0x2dba0c4c5470316 0x1ac4550456b8b92)) (q (w 0x15e615f85a28aef 0xc5a0c6c2bf0319 0x1fc5044591916e 0x168e1b786c48b33) (w 0x345a2dfc5f30c65 0x1f2a2e9c0fb1ae6 0x251a2eac86f17d2 0x9a431a45d98d6e))) (q (q (w 0x17ae33687d28bc7 0x178e2fb85e30d11 0x16c22f6c19b10e5 0x15cc2f145ef88ae) (w 0x183c30d8c490416 0xd9e336819b06ce 0x15ce2a1854d0415 0x15d22f1c0f303c5)) (q (w 0x3427545f38d6e 0x12bc19d80da8bf7 0x2445c782530eee 0x36e0b68097012a) (w 0x2e3c47d833f04a5 0x1fc04b816b012a 0x4243bb416b8102 0x157c5c7433b920a)))) (q (q (q (w 0x3c46664135826a 0x4d4448833b105e 0x52406d816b02e6 0x50c0c7807f00fa) (w 0x153c5c7433f8102 0x42c5f2455f8a8a 0x157c43e833f10e2 0x63c06d816b02e6)) (q (w 0x52403e808100fe 0x15545c740db8286 0x268c43841438ab6 0x5262af887d0286) (w 0x1edc43e84990bc1 0x20bc4488149068e 0x36c1b481e91282 0x36e040807f031e))) (q (q (w 0x16c058c0b108e1 0x5d41f2829b0546 0x1ddc093810b0032 0x1f40c784a1029e) (w 0x2040a1809501b6 0x4c41548d188293 0x121c14b41319b0a 0xa9c05a847082d7)) (q (w 0x4c405ac8910c3e 0x154417816b10fa 0x58c19d804d00ae 0x25425087770032) (w 0x20403e80db031e 0x1440584131824e 0x16c23080c080a3 0xa6c151829500a2)))))) (q (q (q (w 0x49c00c813102ea 0x63c250814f0eee 0x25406d807d0102 0xa9a058c14910e2) (w 0x5940e780af009e 0x5240a7809502d2 0x2e3c236855f026a 0x2040c780db1432)) (q (w 0x12843bb40af8162 0x36c03e818f015e 0x94c092814e815f 0x63c06d807f015e) (w 0x2244647882e815f 0x5b409a80f10676 0x504040818f02e6 0x1ddc04880e700ee))) (q (w 0x2c603e80af01be 0x63c0b780f11191 0x24407380770282 0x1f405780df0eee) (w 0x2c40f4882f06d2 0xdb80fe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,66527433515093),(3,5755929143182979923996),(4,14563614787),(5,1026920227353051177),(6,14295179351),(7,1805979735667294212),(9,1040455223477985427),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,702641815212294172),(15,97315302375479),(20,712789),(22,124809201172684),(23,7181353014),(25,1491011),(26,125355601207437),(27,139649050722388),(28,5071152112487018891551840580837510),(30,59243748473242993550229637),(40,589326561720434769307691458695),(41,17181728956),(44,140203236565127),(59,1474612),(61,74961370777932934717407352),(66,572013783364026447),(68,936861435589664925),(77,32038674262801896899411984),(79,17114521807),(80,13503588686185123004494),(81,10773348928149529100292),(84,468430992873914404),(86,8523726907),(87,68916630738155778316804196),(88,68916630886779513822355556),(89,1148554809680838753),(90,2542587157772107609996960159888038842751500388),(94,932340241695645832),(97,779210707002597512),(102,15503622231),(105,68312389455026564260602003),(107,17114652853),(109,68916963031755632023806052),(118,8191178622027387027601),(119,794646),(126,1116993323036344440),(127,139654687866964),(136,6778429485),(143,1013430327178879126),(148,1126021967331434643),(149,8191322743263783526545),(150,968375087236694163),(151,450407795049955357),(155,4095636594410358423596),(157,1040435979809603719),(161,1026943325017047140),(162,62870636581021727692275848),(163,6308945939),(171,32988905865221),(173,24741763350557),(174,1004406081533935756),(175,571983915489803958286568579094),(176,68007870329103000978653317),(181,557135586046667262227242877063),(184,118761216049287),(189,1031427681043259561),(192,3984965149812410785837),(193,11879063614),(196,4685950432364330410024),(198,932340241360199825),(204,262463237818372264577114095620),(205,17114652862),(206,16779149373),(207,1130525566690705558),(213,3837377684775725506565),(216,3984965149814423920645),(217,2576128493480677620470005700665367),(218,50583239622709),(219,119688342092256459813625888),(220,10773348927599370608644),(226,34088954470432),(227,314468810091766577251376955421),(234,972894630655205523),(236,571987392802971689),(241,17614360195764928077450771906454241284),(242,10846928735012546469894),(243,274853519207667371243443904518),(244,12819292332),(245,10847144912193109417993),(253,1040432681274695830),(254,1144014372185038888),(256,123709488234656),(259,2089182),(260,21103644583925042368377804664550244356),(261,981902380337037398),(264,57727649128480),(267,126458937974886),(270,4021732515179024228398),(272,4685945929314459148375),(273,1040449725718372535),(274,981900731069595794),(275,1144040762948034725),(276,140751784026269),(277,1062963875027329157),(281,140749636485292),(285,1040401339421220919),(288,262470492148165809932799000625),(289,123709689569413),(290,38085074311363111413989420),(292,15101239501),(293,4685941425714160517175),(295,454896551270432809),(296,1148541614467727558),(297,12483674284),(304,468430991934496847),(305,129757606223908),(308,12819341489),(309,164714279950016639465063052577125869699076),(312,1153022671824756909),(313,1819512527667970077),(314,9371981930071911170222),(315,8781713155606768435381),(317,140751448563901),(324,30239925592079),(326,1216014784571498502),(336,2150192940044241205894887984447516),(338,103912372101152),(353,53330340814865),(359,30240126795781),(360,69825632911422),(363,1153059508685758633),(367,4464607518428148318249),(368,1013431976379195590),(373,67706413686979588818468927),(382,69825498636373),(383,6328060360181297961070076001270360651977022056877330660638724),(384,2751701009),(387,123709488226487),(388,1117016417612955768),(402,127008962633926),(406,923325895078453383),(409,1144045709810942134),(411,140754199961652),(412,1459212463857246217),(414,1013431976378949779),(418,572010483016982557),(426,490947338857463852),(430,12685000861),(435,77380661335269082395844694),(442,69826370822199),(444,2751643665),(446,140200551833772),(447,127002116546615),(449,1153045214162247887),(451,117112082702469),(452,4685968447862754230310),(455,127008761045158),(456,1152978685989920809),(457,1318920),(462,80273342496835),(463,32040223973969267557703684),(465,1153045214095073440),(467,108311694327940),(468,109411205955716),(469,116008275722372),(470,124804368744580),(474,468396903785177096),(475,1459221259950268420),(482,8707894651365021622478),(483,1153048510482145437),(484,1026937276964839556),(486,1013429777355882700),(487,9150611998933997396054),(488,1468220762757849094),(489,1468229558850871302),(490,6612337908430164117279736797970438),(500,14942254549158349291524),(501,126451958202455),(503,2576128489248662461534013315137540),(505,554002134573023268),(506,1567305453124878364),(507,1121523316177666216),(508,972894631527350409),(511,981902380739707084),(516,1567305453124837404),(517,1153045214363582679),(518,66526292639811),(519,968382234062151812),(520,2089148),(521,127008761110663),(523,981901280825409620),(524,572010484829167671),(525,15053020595190753755202),(526,127008962420909),(527,112709740839044),(529,34088820334630),(530,113809252466820),(531,127008023158967),(532,572024229798355023),(533,120406322233476),(534,1013428127954239645),(535,224307217989731),(536,117659019157544),(538,53332622811168),(539,140202833797310),(543,30226540074114248352202781),(546,123153423269975),(547,756671263690883112),(548,463926289976598566),(549,68916594074378699415814276),(552,117661972627496),(556,1153040266158440636),(557,59848580340443732211957862),(558,136353804877944),(559,14647106643979600658450),(561,8191210155471317213326),(562,1076480171736342663),(563,140204444541154),(564,3911164657772029132832),(565,140204377038968),(567,123709354033357),(571,15504023759),(572,3911124121526622322720),(577,981899629007347752),(578,15101255825),(583,127008962781399),(597,14351972260597132320786),(601,4021840609816753848364),(606,8043730788922128744582),(612,4464575992131244785671),(613,140203236532400),(616,15504023757),(617,117661972742198),(621,1153045214363517085),(622,1153061707239055532),(623,9408970011955728621740),(624,4026867729),(626,118761685950647),(627,69521647351997886754103337),(629,125358553464919),(635,125909182669013),(639,125358688600164),(640,2089133),(642,8412679167448890220630),(643,6376087637),(644,69826370846779),(645,5838733331),(646,1017936126030790834),(647,53330475188253),(648,6715317457704702353462),(651,436899197472735261),(657,3984965149814423953453),(659,262471399174598936929398964252),(660,262472306053440099686055247938),(662,6510067757),(667,1031437027898433672),(668,140754602909886),(670,15504023716),(671,123155772080161),(672,828762948898177174),(675,572015433302335517),(680,74961259836229473207877752),(684,91880170278820815613198341),(687,1026944425065545828),(688,32040260759361126771572742),(693,544994935452770372),(697,9408852910117939150934),(699,140202833854677),(700,12483698833),(701,262472306053458114634320543810),(702,1153045214564909216),(706,140203706294487),(708,15436906723),(710,454917993894920229),(711,69826370789398),(712,8781690615065556074646),(714,17114636476),(715,118761551470739),(716,7674624745370176069774),(717,137454792589469),(720,125909249466501),(721,14352044305545041469484),(724,6174711827),(725,98531513050719486512644174),(732,2617425927),(733,9194176534),(734,140754199961781),(735,1071982619355881648),(739,3557138464),(744,15839551676),(745,572018181410316326),(746,8265105201110352314453),(748,130857253478608),(750,1148542163887775925),(751,17181802557),(753,17614360195764928077450771906454282244),(756,1468225711097044998),(757,17114636513),(758,1148535565475168342),(759,4058752127208774164559),(761,123709958062288),(762,468430992873742368),(765,125352446558295),(766,125907839983761),(768,8412508017467434606692),(773,1648378493358686254),(774,1648386740299874350),(780,1157563105293017236),(782,53330475081745),(788,16711950549),(790,1144051208844984416),(792,3020136465),(812,140754602934444),(815,3557171245),(816,16711868600),(817,16711590057),(821,981897982155915292),(829,1148544913673683120),(833,119861197504711),(849,34088149164064),(850,127008694296791),(855,140204444491992),(860,6936818032816577216652),(861,1751936540138848260),(862,999917328870719671),(863,1769950938648330244),(865,1121500773102297238),(866,1751958533056086060),(867,1823994134176776196),(868,3318039),(869,1842008532686258180),(871,19948751844240868136501252),(872,123709957578897),(873,3252489),(874,3318025),(875,77380403053821106177941624),(878,3318029),(880,463926292258414633),(881,3318031),(882,3350799),(883,572024229395554336),(884,25994340335139282386731012),(885,262470492037476332793191841836),(888,95668048920721),(890,3252517),(891,136349911810081),(895,3252519),(898,3350823),(899,1769972931565568044),(901,1783483730447679532),(902,15101190304),(903,1819512527466643500),(904,1842030525603495980),(912,14499618272979467206722),(913,16779174076),(917,3350845),(919,127008962437301),(920,127008023142588),(921,9150440845105727586454),(923,9371981942711529709673),(924,3252549),(925,3318085),(928,3252551),(929,3318087),(931,14942340130748496445506),(932,15052948535398095282194),(933,14610298737421724516418),(936,722988418703555085364703068164),(937,9261094287949012394078),(938,968378385771675814),(940,127008023109777),(941,3318097),(942,2089021),(943,1040449724577095816),(944,3318109),(946,3318111),(948,17114652855),(951,80273342496875),(954,756685010740740136),(955,1026900988382969956),(957,954843394345042004),(960,1143994578694602878),(966,963850593599782998),(969,819735405523927094),(970,1035908187637710950),(971,1008886589873487968),(973,657604719426961424),(975,136351858475049),(979,2576128490155799620174094440783916),(986,30226281806182569916547076),(987,6510067772),(990,130857387729111),(994,9261382536471334469752),(995,544994935318159401),(1005,12684369982),(1006,1013431976379072662),(1007,140754200305877),(1009,127006881996969),(1011,125908377288852),(1013,17114800341),(1014,140754199961769),(1015,138003005079700),(1016,12839352759550854438940),(1020,100616454447133),(1027,262474118076930293647676858374),(1032,3837377668281373466665),(1039,1148544911860490293),(1042,2150170653798360943369593620054020),(1043,140754267054254),(1054,262463237818372264576912957446),(1056,1117012568181407864),(1058,1031448024222597253),(1064,15369609380),(1065,29140279623709),(1068,1116972980930379896),(1070,17114259613),(1076,1819524075560099884),(1089,1031443076219117701),(1094,2150183033198901380137632321814532),(1102,554003234286264358),(1107,828761848849604741),(1108,855785096552554646),(1109,8486511172590022500448),(1110,118761551274131),(1111,69825297276990),(1112,47831507533831),(1113,4026982453),(1114,140752857710749),(1116,5838921760),(1118,572017629976780822),(1119,69825297047574),(1122,138003206545556),(1124,34088551882774),(1127,6936791011218812985484),(1128,123709488226454),(1129,972894631594459269),(1130,972894631594729605),(1131,3557179421),(1134,130306355789908),(1135,495453140528439366),(1137,828762940978290711),(1139,17181958332),(1140,17114800344),(1141,1008925072243490912),(1142,7932847631706153353351),(1145,15369781444),(1146,8486529217774857560160),(1150,118761551708365),(1152,981897982156013608),(1154,117110270566547),(1155,69827176415287),(1157,127005875118215),(1159,118761551667348),(1160,3691421732),(1162,17181745340),(1164,846777897163399315),(1165,959370087072440467),(1166,118210855846020),(1167,828762948696719423),(1168,3579051173862111920140),(1170,74961075454361527884324984),(1172,140754267054237),(1173,1062952874676174942),(1174,14227832899),(1175,15369691349),(1176,105015844151461),(1177,17181548732),(1178,1022421581367271574),(1182,3557064723),(1183,140754199945385),(1184,17114325164),(1185,69822142816288),(1186,69825498669118),(1190,5704810547),(1194,55529364168745),(1195,69822679760934),(1198,1031448573979041925),(1200,633902377325937933076073472041),(1201,274854729019115366590001463342),(1203,1040432130780610592),(1205,257522057164208510473557360676),(1206,140754603065566),(1208,15839486140),(1209,12685058222),(1210,32989040255012),(1212,14905446626656480796713),(1213,572010484829143110),(1214,69822679744544),(1215,1126021967331868829),(1216,4058752127206357917734),(1217,34088551882790),(1219,463926291520200745),(1220,76774980719648480066453646),(1221,828762948898046100),(1222,16711852216),(1224,31435797989182994966487072),(1225,1062952874676043838),(1226,3837377660034230853670),(1227,2040033),(1228,828762948898103429),(1229,69822679785510),(1230,140203236565207),(1231,279256165937225769),(1232,53332018872349),(1233,69825498636343),(1234,14905541226988136898592),(1235,138004212932780),(1237,140753461969069),(1238,17181909205),(1239,17181294749),(1241,1153061706098204829),(1242,117112082899092),(1243,17114800335),(1244,11878760480),(1245,1787965337157812228),(1246,454914145603985449),(1247,794632),(1248,55012803184930330922893340),(1249,69825095983126),(1250,1237024),(1251,846777897297813668),(1252,69825498677335),(1253,69823804758733514997424190),(1254,7674566190327542120583),(1256,1153061707843215536),(1257,140754602959005),(1259,127008962682917),(1260,103915996954781),(1262,53332018757661),(1264,17181958301),(1265,828761849185280148),(1267,1121499673590669476),(1268,120411020501188),(1269,463901001746030614),(1270,69825297104947),(1271,572008833883758630),(1272,53332152868893),(1273,436900846605959197),(1275,140754200338600),(1276,6510067760),(1277,8523287566048020906046),(1278,140203706245310),(1279,30239321489415),(1280,140754603065534),(1282,463918595073040425),(1285,7748456756011550802067),(1286,62870636630565721706995752),(1287,1126024165952250003),(1288,53330475032593),(1291,136905171271856),(1293,2040024),(1295,1013431976379195542),(1296,130857722839185),(1300,53332018634781),(1305,936844940499099784),(1306,16711950520),(1307,127008962560166),(1309,69826371084375),(1310,972895730301067411),(1311,127008492937429),(1312,140203236565158),(1313,7342632904285098229892),(1315,314470321470415540720478142508),(1316,127008962699430),(1317,1153045214162165920),(1322,8191178622027588354190),(1323,140754602811564),(1326,846777897163235461),(1327,15839232187),(1330,1153061708313157822),(1331,1071986467646333095),(1333,9408852906269715513494),(1334,6789226075723526119559),(1335,139648446742550),(1336,572010484829118496),(1337,1013428127887048880),(1338,8449437547608159789189),(1339,9445881487560468258997),(1340,828762948898250902),(1341,9261094287951093137558),(1345,828762948696850495),(1346,6936718953624775065733),(1348,140752589594784),(1349,1116971880478548009),(1352,972895731106373767),(1353,123709555261576),(1354,6494006103054195196039),(1355,468429889603969029),(1356,15369781453),(1360,140752589668565),(1362,4361173682034490242070852326752391),(1364,69825297080375),(1365,140754603065559),(1366,846777897163571333),(1367,572024229395554366),(1370,46733808074805),(1371,140754602934462),(1373,752158315597078564),(1375,1787965339640979460),(1376,64079746868077093224218708),(1377,495452590638030889),(1381,14698602653),(1383,118209647976595),(1384,3691249683),(1385,118479379365666524575940649),(1387,4161200147),(1389,572010485097603104),(1390,140754602877118),(1391,4501460462632102674469),(1392,47833453936695),(1393,696387),(1395,32038784983802034472189980),(1396,810733704968315012),(1397,1040450275608494216),(1398,14430150804),(1399,468429889805295621),(1400,136354073288824),(1401,17181352110),(1402,727940178971584252433408524294),(1403,972894631594729629),(1404,1117015317564457080),(1405,1117010919383556216),(1406,69822679752751),(1407,1144034165945630846),(1408,7674638256169058181253),(1410,122060287959175),(1412,824256600089084054),(1413,8449559153044570308740),(1414,441397847553171511),(1415,140752857825467),(1416,1117010915222388856),(1417,69827176046639),(1418,549493036985049138),(1420,17114521790),(1424,17114579127),(1425,9150431836806961201300),(1426,468400752277372945),(1428,53332488609824),(1431,33539064520742),(1432,32039854998555396720312336),(1433,7674728314963237724242),(1434,140202632208565),(1436,123709555335328),(1438,34088820146205),(1439,1819512527466668073),(1440,17114710238),(1442,17114579134),(1443,50583239319571),(1444,2751725573),(1445,129754050429085),(1446,262462330902642123870004674578),(1447,131404324577447),(1448,2576128491365168170659189658861612),(1449,4685941425713019543593),(1451,468430992672219143),(1452,84023517546414327094984713),(1454,486445391383175204),(1456,9445881514500113817783),(1457,3837386691975785865248),(1458,1837514832556367876),(1460,127008761372838),(1465,76774722528260949912895504),(1468,4021809092317285990449),(1470,8523595835),(1472,490934144717955118),(1475,130857387704535),(1476,140203236540631),(1477,468430992873545735),(1479,1026940575633997924),(1480,2751725575),(1483,127008023158934),(1484,140751381332143),(1485,14905446623357140467741),(1486,122408425186410819356295234),(1487,119688342092277903713206338),(1488,15503843494),(1490,1004420928631717972),(1491,131400163115070),(1493,1148536114828992693),(1494,436895898266763281),(1495,8523395679381877997718),(1496,959366236432547868),(1498,118211795656837),(1499,34088014913568),(1501,118761216065669),(1506,123709756727450),(1507,1153061708313002129),(1509,936844940499099788),(1511,7859141737249454276765),(1512,6493974569610130817159),(1514,12684025909),(1515,2040021),(1516,56628540227631),(1519,7674638256168252850309),(1520,4026900497),(1524,53332622876701),(1526,17181917413),(1529,1067410293204492356),(1530,15369773232),(1531,120410819035284),(1534,129757876101316),(1535,6457112614906776092808),(1537,972895731307823254),(1538,6678478045741919027240),(1539,7859128219301800099880),(1540,2039992),(1541,1121527164602982497),(1544,125909182619858),(1545,68009936495060140531450004),(1547,1153045214564901024),(1548,122609573044256),(1551,237590),(1552,981889732597473426),(1553,118761551708293),(1555,6509797384),(1556,6509797398),(1558,483381),(1560,140754602934447),(1561,140752589668567),(1562,15369773244),(1563,118761551274117),(1564,118761148940424),(1565,130857387614374),(1567,123709689569415),(1569,1736771),(1570,15503999183),(1571,544991084745760809),(1572,1153061709118496990),(1575,2089189),(1576,1153061707440578750),(1577,1148519072331612326),(1578,3691421725),(1580,9445858991555382550709),(1581,1153061708313141438),(1583,69824827285557),(1586,1237089),(1588,2089135),(1589,69823015346224),(1590,972895731106570390),(1596,69827176546359),(1597,9445804952206936891567),(1598,17114800353),(1600,1819512527802261548),(1601,2040023),(1603,16711950551),(1604,15369781412),(1606,69822679760918),(1607,69822679785494),(1614,423386197889835030),(1618,14430150861),(1619,1153061707238989887),(1620,4161241117),(1621,15101255815),(1623,140752589668512),(1625,2751725585),(1626,127008962543780),(1630,6510272567),(1631,7563957791726800871560),(1632,125909182357661),(1633,140203101954205),(1634,6510051376),(1635,140754267136174),(1639,1122336),(1640,17181409453),(1641,572010484829167638),(1642,15101173936),(1644,828762948495523990),(1646,544992186539229222),(1647,544996034964398118),(1648,544992186538844167),(1649,544994935452770340),(1650,4161085457),(1651,1035953266741813289),(1652,1116968032187777040),(1655,9150242661430939549736),(1656,55529028624425),(1657,123314344747336099095494722),(1658,55528894382085),(1659,468430988847120391),(1661,140751448416401),(1662,140752186679453),(1663,1126026365982359730),(1666,5839044627),(1667,468430989786751023),(1673,10773348927599706152964),(1674,14315123789751604518916),(1675,51682885427238),(1684,17114603703),(1685,124808865546388),(1686,16711606441),(1687,252559716987521837668862312452),(1688,8486529194685113376822),(1694,8412679160296561352741),(1699,34088014839825),(1700,262460819745340580137078677510),(1702,1008926177124515936),(1703,17181819085),(1704,15369773220),(1705,14905446626106859135008),(1706,4058752127205888016406),(1707,999917878961954963),(1708,140752857989296),(1709,55528894382121),(1713,1153061706031095904),(1714,1648378493358686257),(1717,101167217746067),(1719,463904850171043881),(1720,4464575966839121977352),(1723,17114603701),(1725,1319612968828518444),(1727,15839535292),(1728,97315302334496),(1729,436899746557763616),(1732,468429893160902701),(1734,1842030525804879918),(1737,137454054449309),(1739,441403896880578610),(1740,3557138473),(1742,7305658333200229924999),(1743,1040432130780610710),(1744,6715430063638774726684),(1746,140203236565190),(1748,15369535652),(1750,140752857890869),(1755,55528894308381),(1759,1153061709118496958),(1760,855785096552431751),(1762,17248010336),(1764,1319609671501783044),(1766,141299458768950),(1771,9371648620262064889941),(1775,1035947774888738918),(1778,1040432681274671254),(1782,1819512527668027438),(1784,16845750444),(1786,123709957996704),(1787,85771570913308),(1789,9408848388924044476444),(1793,51132995616845),(1794,17181958366),(1800,6494042131851214160008),(1801,1008906931979452512),(1802,12483698857),(1805,572013781216305193),(1807,6509895697),(1811,436900846203306001),(1812,472933491916029989),(1814,335889),(1816,8412724196295184293984),(1821,140200417616029),(1823,131407143190700),(1832,262463237855265752722788368388),(1838,2150158270771006118239079124811820),(1839,1040432131183337622),(1841,17114521781),(1842,2089165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c0a18c5f10e1 0x7a44a0882f1122 0x2bc07380770162 0x21c2057c08100fe) (w 0x2040a180b18052 0x4a206dc0af10c6 0x2e3c12987770cee 0x1fc04b80950122)) (q (w 0x4a606d807d0102 0x5ac43e8cd30169 0x13402b805510e2 0x3c45c787770216) (w 0x5d4093812304a6 0x63c094817308c6 0x218c03e808100fe 0x21c202bc0db015e))) (q (q (w 0x16c43e810b0832 0x1440608461090e 0x94c199829b052a 0x250444881e9105e) (w 0x262408580b080a3 0x25040f48051049a 0x21c405784ea80a3 0x2e3c093816f0216)) (q (w 0x218c040818f00a2 0x1fc02b80db015e 0x5bc08280b080a3 0x63c02887770246) (w 0x36c03e80af10c6 0x12dc1a1851280a3 0x59c5c782530eee 0x14404b80950122)))) (q (q (q (w 0x20403e80db00ae 0xd740a8405180fe 0x2540918051031e 0x21f4249855e80af) (w 0x2e405f805d137e 0x15c0b7815104d2 0x15e0918051031e 0x15c02dc0cf0299)) (q (w 0x15e0918051031e 0x48c028818f00b5 0x5b404a835c80b7 0x15c091818f00b6) (w 0x1440c7812302a2 0x15e0c7832c80a3 0x113202dc5c70331 0x215a057c4950bee))) (q (q (w 0x88c20140098012 0x2d63a183d08163 0x25fa05cc0e511a5 0x341c14840db8a8a) (w 0xddc144860703c2 0x49e1678abe820b 0x2092094c3db07f9 0x128c012843301ee)) (q (w 0x4542b8811b094a 0x14744d089dd13e6 0x114c2b8413182fe 0x5065948468826b) (w 0x1af20a1c4ed09c9 0x32cc3d641498ab6 0xa4436414d8ffa 0xa43e4414f90f6))))) (q (q (q (q (w 0x13418a41638f96 0xea41fe4165809e 0x59e0878107081e 0x6400d83a707f9) (w 0xc1c0b3811f0d06 0x13d4487416789de 0x21cc014886482d3 0x5b634184e882d7)) (q (w 0x21ca0b9c4350a4d 0x111443741cf87d6 0x9362fd887083c3 0x338c054843d0671) (w 0x13e427984d28513 0x37b44d242919436 0x34b41fb42959286 0x21ba14bc2910e5e))) (q (q (w 0xb7419042a389f6 0xf8c2ad84e8854f 0x2e0058076865b 0xcce32b84f311d5) (w 0x21bc19cc02910c1 0xcfe5eb8c830677 0xd0e233860f14c9 0xa4219fc997067d)) (q (w 0x184c2c843db8fda 0x58c1ae827b078e 0x3c40a0851d0d0a 0x126c67d89a7022a) (w 0x62c4df80670f5a 0x1144017887110be 0xa5c4d684f3019a 0x196c1ed85bd067e)))) (q (q (q (w 0x38c56042918522 0x1acc14842978f92 0xf1e66784048523 0xf6e641802910f5) (w 0xf8e038806d0f01 0x10121edc3db01fd 0xf9620185c508ca 0xfae5b481d712ad)) (q (w 0x266c07881d7175d 0x12bc2634419991e 0x11861f68a36889b 0x12f2121c2431775) (w 0x118e245847f187e 0xf92232c37119c9 0x22a02ac04d00aa 0x22e06080bb04de))) (q (q (w 0xda41b8834307b5 0x198c03b40bb8522 0x183c0c18a1684df 0x8ec1ed4183867e) (w 0xde43d5849b0306 0x217c07d86b30176 0xcfc14887fb09e6 0x286c27c8a1b04de)) (q (w 0x1dc27985048177 0x37c20c1c33f1436 0x302c20e8c590c26 0x1acc18f81830b0e) (w 0xcfc03b80291812 0x3cc07740bb8176 0x13e4279885e8307 0x9ec1f887e28477)))))) (q (q (q (q (q (w 0xc843368411198e 0xa4417d8c090166 0xf6c35380bb05ba 0xb7406682a28167) (w 0x13c4199426f8176 0x502059c0b304de 0x1182151c17f0a3a 0x17c429e8bfd043e)) (q (w 0x2ec16e8c0907ee 0x34bc140897c8643 0x323c4ab8ad701ee 0x356c67a818b06e2) (w 0xb1c17d80330b4e 0xb7406688710522 0x13cc13783210176 0x3532059ca1b0166))) (q (q (w 0x3441d340bb8aaa 0x3462628c230a26 0x9be3d38abf1191 0x21c2148c31f00ed) (w 0x5f46fb431f8a96 0x101c25884628643 0xcce1df84f71822 0x131a19fc36b0b45)) (q (w 0x1da01cc66f0072 0x2ab403b43439cc6 0x14746c1847886f3 0xf6e40287bf13ba) (w 0x19bc2aa8b0501a1 0x13b46528aed1202 0x1fec22387fd095a 0x19042c682e481a3)))) (q (q (q (w 0x31543df43e58c86 0x1fd460380df00ee 0x39c03b43f1947a 0xfde24885f281cf) (w 0x101e30b8c7b0d3d 0x2832230c55d0cb1 0x26ec03187a10906 0x1b0c03b44638fee)) (q (w 0x11b62ad890088cf 0xa0c2e38e5d05c5 0x14e223fc3970736 0x344334483870a) (w 0x163c2d785d2890f 0xa443280fb0496 0x18bc301858e8497 0x268c0f086b7092e))) (q (q (w 0x172446e80fb099e 0xdfc01488650496 0x122e0be85c68497 0x24cc0408bcb06b9) (w 0x1adc38684db082e 0x1da20bc193093a 0x6ec03b435f86be 0xbc617880768377)) (q (w 0x1da17ac2f500ed 0x22a403b4491914e 0xbce17980768927 0x1da18dc31b00ed) (w 0xbe403b42f785ee 0x1256467807685f3 0x1da075c2dd01d5 0x37403b40e381c6))))) (q (q (q (q (w 0x386070807681bb 0x1da074c0e900ed 0x70403b42ed85da 0xc6618c80768383) (w 0x1da169c2d300ed 0xd6403b42d585aa 0xd6e1ad807686b3 0x1da0e1c1c300ed)) (q (w 0x72c03b41c98392 0xc9e16e83268397 0x732191c2dd0645 0xb740e941cd85ba) (w 0xba6174807683a7 0x1da177c2ef00ed 0xd8403b436386c6 0x128649f807686c3))) (q (q (w 0x1da25bc9c700ed 0x262c03b44bd93ce 0x13ae4cc807689cb 0x1da278c9d900ed) (w 0x9c403b44f794ba 0x14164f1807684e3 0x1da289c97300ed 0x29e403b452794ee)) (q (w 0x157e57b80768a73 0x1da2c6cacf00ed 0x2c8c03b4591966a 0x16f646a80768b47) (w 0x1da2f0cb4f00ed 0x2ec403b45fb979e 0x185649480768c23 0x1da30dcbab00ed)))) (q (q (q (w 0x304c03b461f980a 0x189e53a80768c43 0x2c2a317ccc300ed 0x2ed403b463585ba) (w 0x18f666080768c6f 0x1da320ccfd00ed 0x368403b42298452 0x198e53d80768cb3)) (q (w 0x1da33acd9300ed 0x5ec03b46779232 0x19e64e0807682f7 0x1da33ecd7700ed) (w 0x35c03b467f9ad6 0x16862d0807681af 0x1da066c2dd0199 0x2bcc03b42338466))) (q (q (w 0x1a3641380768d03 0x1da16ec2dd15d1 0x186403b45978b2e 0x7560ea80768c33) (w 0x1da349c91b00ed 0x1cbc03b45dd8bba 0x9de13b80768d33 0x1da2a0c54100ed)) (q (w 0xa5c03b4387870e 0x1de20e8076852f 0xece1d9894d19e9 0x1076260864505c9) (w 0x2192012c0250046 0x1e3234fc86b0166 0x21ca353c1090206 0x2baa35ac69f0052))))))) (q (q (q (q (q (q (w 0xd6417b46c189de 0x152460b46c385aa 0x154661b85508d9b 0x1c2c458850b1375) (w 0x56c4a18b4906da 0x2d4236cc1850a1e 0x215c22f46db886a 0x37c20f445f8a16)) (q (w 0x12b423740df986e 0x1b7e61182dc88df 0x1bee25684ef143e 0x33c468811f0035) (w 0xea2067c46f09de 0x152c1708cab0c6e 0x33e067854b0df6 0x131c06784970859))) (q (q (w 0x52067c4ad09de 0x21140188851023e 0x174c6aa411f89de 0x97429142e183ba) (w 0x19cc2a9869c84bb 0xa2c1478982885b 0xb42f883c4851f 0x12c44ae80ea805b)) (q (w 0xefc26284cd0c9e 0x1bc61c8018878b 0x12bc31a83ab1532 0x131444188ad0c9e) (w 0x4a21e2c3c5077e 0xb2094c0190902 0xf140ea841f084a 0x12340b8402d877e)))) (q (q (q (w 0x193c2de41298252 0x4a401641718b42 0x27a41e28171077e 0x12bc112402d877e) (w 0x13b40f041298962 0x9ba016c02d09ea 0x14d45cf8567059e 0xb820b8c2fb0066)) (q (w 0x1a1a137c0fb0b9a 0x192432787e705de 0xefc2f88da90b3a 0x17c4131859c85c3) (w 0x36a40d082e1077e 0x2742384263877e 0xb860148446813b 0x11b2177c6b118a1))) (q (q (w 0xfc43ba43bf8aaa 0xefc0688b0507ae 0x13b447e8aed1846 0x12e417087fd095a) (w 0x3445eb880881a3 0xb860258d4881a3 0x11421dfc6b313ed 0x152c61943c581a2)) (q (w 0x9545338b4a87af 0x2df42f88603148e 0x2fa43df843515b6 0x1ccc0c5856f08e6) (w 0x1fdc06887fb021a 0xf1434581fd06d2 0xb8c1b143f1877e 0x1a54495863f068e))))) (q (q (q (q (w 0xfc435189f8888f 0x10d43df8447148e 0x1fdc0c58be915b6 0x3443fd8b7d0be2) (w 0xf5e35b83d687e3 0xf141f884518ffe 0x11b6627880a87e3 0x38c0aa43f187e2)) (q (w 0x95c4ba446f80fa 0x188c4b8890084af 0x1efc45a835d08ee 0x3443fd87ff17d2) (w 0xf1452487bd053e 0xfc440185871532 0xfc440183c5091e 0xebc0d0841c878b))) (q (q (w 0xe5a1f8c59d0b3e 0x31940b641c5838a 0x1924325866f1532 0x17c461a86870ffe) (w 0x16aa20ec3c50a56 0x1a5c383863b0e7e 0xa0444e44718a12 0xd1c20e42819626)) (q (w 0x12be35b8c32891f 0x10cc3998ab50bc1 0xdb4319810d0482 0xe5c154836903fa) (w 0x11cc22985690736 0x195c34587f7100a 0x114e06887fb0a5e 0x954158812b0f41)))) (q (q (q (w 0xdcc1b687108963 0x14740fe87bf0962 0x15c41cd839719e6 0x1ffc22985350316) (w 0x123c2f8841d095e 0xf1429587f7100a 0xf1606887fb0d16 0x192c3378a9902d9)) (q (w 0xefc404441d8c92 0x147409a43c5878a 0x3443fd87bf07b6 0x10c41e2846c826b) (w 0x23221e2c0d10ff6 0x27ca023c983008e 0x1fec0c587bf026a 0x10cc23c413581a2))) (q (q (w 0x15c42b685350986 0x34401487fa87b7 0x24cc203835c8867 0x16aa203c48d0bee) (w 0x1cfc3c484538c1a 0x2004402814088db 0x3443fd818b078a 0x21a412089f888f3)) (q (w 0x94c72f8802891f 0xf4412a82d319ba 0xd5c1b981fd03ca 0x25f4382872b0e7e) (w 0x33cc3908cc513f2 0x4943d08475014a 0xd40aa8153031e 0x20043fb88050b46)))))) (q (q (q (q (q (w 0x2b6c3458133078a 0x15945be851b0316 0x3443fd83631012 0x4ec6718802806b) (w 0xda4169825f04ce 0x33144fc87f506ae 0x1d2c120872b157e 0x20043fb880519e6)) (q (w 0x3443fd851b078a 0x24042fb8446814b 0x29209dc44f08aa 0x187c09d8b3100c6) (w 0x46c0788041006a 0x4cc3fb8805022a 0x2df428d818b15b6 0x3443fd88090aca))) (q (q (w 0x2963a3848e806b 0x1a6c03486d510d1 0x104052845508ea 0x45408d81110766) (w 0x20142b28b7d006a 0x2b6c1e288010fee 0x3443fd851b0316 0x21a430e8d8c806b)) (q (w 0xecc23f804100d2 0x2b6c08a811b0222 0x33746b240a58316 0x8fc0568ad703ca) (w 0xe5c154835708c6 0x2004402886913f2 0x1c0c0c58133078a 0x29a09dc78f0e52)))) (q (q (q (w 0x12c43d08cc504ca 0x23c29681fd01da 0xf4409d82550472 0x45408d80f10082) (w 0x1b943a0852b0d16 0x2e7c36980a50b1a 0x15bc29a8b9d19e6 0x62c2678acb006a)) (q (w 0x320c40484790a36 0x3443fd83c51002 0x240201ac8050fee 0x27c354835d1266) (w 0xd44058acb18d2 0x99c0c0403588a2 0x1adc1b18688811f 0x1fec01a8430814b))) (q (q (w 0x152c2f9403581a2 0x125c21987fd09de 0x1ffc01a813481a3 0x292c57f403581a2) (w 0x346277840b0746 0x2d9209ac047100d 0x1b1c14a413b8d96 0x7e458441819692)) (q (w 0x5ec01a41e5821e 0x3cc07b86ba82f7 0x7f6288882883f3 0x1eb211cc3dd04a1) (w 0x1ad211fc7ab0052 0x172c2e783cf0166 0x1f6a120c4ff040a 0x2e64105435786e2))))) (q (q (q (q (w 0x1a144d7866f0576 0x1acc71687ad1266 0xb9c1a383510f96 0xf1667b81808747) (w 0x8141d183bf1a79 0x21bc1df800a8747 0xe8e1d18205132e 0x38541058b9904a5)) (q (w 0x19bc33885f70bf2 0xd435986850d12 0x82a1dfc3470746 0x22cc25043cf9532) (w 0xd4696882b0d66 0x1a21d1c3bf0746 0x15da034c1010006 0x73a1dfce650ae6))) (q (q (w 0xebc105856b188a 0x1a1422c85e50cde 0x5e41528d7f00a6 0x21c454484f50492) (w 0x20ac1df887b0d6e 0xf3a016c563005a 0x2fb4324866f0e1a 0x335410540538d6e)) (q (w 0x64c0a682d71c2a 0x5e45f6866f0ce2 0xd2029c6b700a6 0x70c01a414d846e) (w 0x82e19585088387 0x2ea11bc6131875 0xe434140bb8ab6 0xe61ef84ad194a)))) (q (q (q (w 0xe6c1b682af0e21 0xa964a18d8d072e 0x86a16bc7c50d09 0x1bfc0d4899503d6) (w 0x6620f5c70b0966 0x1041cb848b0506 0xd4408d81150736 0xc3c0f684f08333)) (q (w 0x30da141c31905a6 0x62c29f43bf89ea 0x42453689cc879f 0xd7c03f84950ef6) (w 0x52a1afc2d30922 0x52e03e84f702c2 0x5860a58bcb09e1 0x40c14b877b00fa))) (q (q (w 0xd7c0f484930212 0x584249435f8266 0x38c248807d03d2 0x1e3402789cc82c3) (w 0x7a4278807f0cee 0x1a9c24983130a72 0xb4c1af802902c2 0x61c0bc823f0932)) (q (w 0xe041418620809f 0x13c07385fb05e6 0x290c3ee404f85a6 0x163424981e90922) (w 0xb4c027810d0a96 0x5860c587ae809f 0x62c3cb82bf1549 0x124c0f4849100fe)))))))) (q (q (q (q (q (q (q (w 0x5e4169810d0b1a 0xa0e027818702c2 0x13c141818b03c1 0x12f44988a94809f) (w 0x374278807f0f2e 0x14e40f4837b01c6 0x221423384e50626 0x13c0bc818b05a6)) (q (w 0xc3a03fc18702c2 0x7a4278803117fe 0x141417982f500fa 0x1fc0c58e1301c6) (w 0x5e4169818702c2 0x25424c8bde80ff 0x37451a80fc81bb 0xb4c1c0830f0526))) (q (q (w 0x52e071814a81bb 0x10ac20f842507fd 0xb4c2fd84f10296 0x3740818109021a) (w 0x37603f804f02f2 0x52e0c38a350f71 0x37603f804f01ba 0x52e03f804f0295)) (q (w 0x2732141ca3500fd 0x3b40b283090102 0x1274048859903d2 0x124433b885881db) (w 0x124c1c081e909e2 0x3740a5828301da 0x13e0bc804f00fe 0x20c05f8931096d)))) (q (q (q (w 0x30840b7854f0cd6 0xdec0f48109002e 0x29b404540178122 0x4416980170842) (w 0x2fa008c0910212 0x1264008826d04f2 0x5e40be83210122 0x124c02781e9079e)) (q (w 0x340b140118212 0x43424940178f96 0x1fe0be804f002e 0x144c1bc833d0039) (w 0x5c1c0854b05a6 0x13c1e7817d00fe 0x265c37b40118022 0x4602783cf0022))) (q (q (w 0x5f41908485002d 0x4418d86f7079e 0x13e15f827c802f 0x641d4854b0d79) (w 0x8a400a83ff0036 0x1c34325866f0bee 0x5e433a80a50d6e 0xea435e407f802e)) (q (w 0x15e40368bd08107 0x1a1c23786710f2e 0x22e1b185f70102 0x2ec6a6818d0255) (w 0x21bc2c68acb0116 0x58400b8179000a 0xc6c03f8885030e 0x78200bc18b0022))))) (q (q (q (q (w 0x221400b88610286 0x62c03f80110636 0x38c434c88aa802f 0x62c03f8885002e) (w 0x46008831b0632 0x24ca00bc4970bb1 0x34269407f8d6e 0x33c4005408b9056)) (q (w 0x76368801c814b 0x107c0068bd71081 0x131205fc4250856 0x1e0206ec3a70756) (w 0x13b406e40ed8686 0x50205fc0bf0f1a 0x23cc3bb876f0316 0x2fc3bd83ad074e))) (q (q (w 0x163a084c79701bb 0x2aa40f18a4701e6 0x37428d851502e2 0x52e24b81668257) (w 0x5963a38ded08fd 0x2b6c5b185f50a36 0x52c3cb818b01ba 0xf941ce876f0b92)) (q (w 0xeb41d388f30eee 0xffc64188590ef6 0x109420f842b017e 0x11045c081ea81bb) (w 0x173c4a180ad0282 0xd4301818b0f8e 0xf3422d8b870f2e 0xbec08880dd1bbe)))) (q (q (q (w 0x23cc3bb83a90ede 0x21643bd83ad074e 0x10ac05f83ff1906 0x377a06ec425083e) (w 0x1e4c16383ad07d6 0x109405f83ff01ba 0x4aa0a5c42b083e 0x6bc67a839d0ede)) (q (w 0x172416381051222 0xeb41d388f30eee 0xffc64188590ef6 0x109420f842b017e) (w 0x4ac1eb87968257 0xffc06e87930296 0x109420f842b017e 0xeac128810881bb))) (q (q (w 0xffc06e87810752 0x2fc212841f0856 0x2d8c2fa81648213 0x42428d85150316) (w 0x1e543cb85830b92 0x3743c08b8904a2 0x23cc641877710b2 0xe9c1ce83ad0ede)) (q (w 0x10ac1ff83ab0752 0x2fc3bd8425083e 0x426014840c81bb 0x892095c029090d) (w 0x184414b414b8036 0x59e2a4857282cb 0x2ea0b7c10d0d4d 0x61c0b040bb8a96)))))) (q (q (q (q (q (w 0x1e014800682c3 0x292a081c1031415 0x144300417189ea 0x6360678a7280a3) (w 0x258a069c0d501a5 0x1aac1b340d58bae 0x7ae1428280835f 0xd2112c5830991)) (q (w 0x6f401a4229857a 0x6ee0dd8034837b 0xd2128c31d0069 0xae401a426d8582) (w 0xa0615b803484f3 0xd203ac0750069 0x1bc01a406b80d6 0x7060e0803480df))) (q (q (w 0xd2141c3190069 0x7bc01a41ed83da 0x7c60f8803483df 0xd20fbc1f70069) (w 0x6fc01a41f583ea 0x1ce0398034837f 0xd210fc21f0069 0xa4401a41f383e6)) (q (w 0x8be1178034850b 0xd2116c22d0069 0x8c401a4235846a 0x7fe10281fe806b) (w 0x742101c2050405 0x8140e641d1840a 0x74e10281d2839b 0xa9a118c205064d)))) (q (q (q (w 0x62c22f4205840a 0x2df429584e88523 0x2bf408a8ae701e2 0xdc44be83970a5a) (w 0xffc1d583a90316 0x37420f84250856 0x1dec3b7839d0262 0xffc06e80ed017e)) (q (w 0x107c05f84250856 0xea407887dc81db 0xffc07687970a96 0x107c05f84250856) (w 0x5f400e879a852f 0x152c14b8115030e 0x10ac1ff80ed0f2e 0x7605f841f084a))) (q (q (w 0x1094215808307fd 0x1e4c1d5841f017e 0xa0c3a94083803a 0x14ac05d816f0016) (w 0x19543bd80290106 0x2fc212842b07fe 0x17743c082d3083e 0xeac1d6801d0f26)) (q (w 0xe9c1d688f301ba 0x20e0fa85c2803b 0x7fa05fc18f1465 0x22c40c040dd8536) (w 0x26e589809a81db 0xa5e08b802305c9 0x1ed2153c1f50069 0x10ec1db42b78c8a))))) (q (q (q (q (w 0x1cec25285a90982 0x28c37986f90d76 0x4540128041056e 0x125c36042b98236) (w 0xafe67085b8857b 0x55e1a881570331 0x16a4363419982fa 0x13a41f684e28583)) (q (w 0x16941dd8af90633 0xc762d283c31622 0x46c020802300b5 0xd8c13f811505ce) (w 0x16e44d834706ba 0x9fc387825b0735 0x47437488b30a26 0x8436380291136))) (q (q (w 0xd1c09e80c7027e 0x46c02087d50a3a 0xe5a08ec05b022a 0x3c3778121066a) (w 0x4f4063813f0042 0x1043ea851d068e 0x47402d81150236 0x8630288de801f)) (q (w 0x16e114827904a5 0x154208ecb570225 0x12b427684c71522 0x4fe35489b2827b) (w 0x80a12dc54b10bd 0x340b540918122 0x272a13fc4cf019a 0xc5418983690ca2)))) (q (q (q (w 0x57e0fa815f01e2 0x4ee2e78aef0275 0x1160228049022d 0x12631b81d50f2d) (w 0x162416d850d0d05 0x88c18c87971806 0x2a441e083b9081e 0x7dc2e241d5895a)) (q (w 0xf74058432187c2 0x98c0ea80488163 0x80a024c4ad1522 0x41c09683110536) (w 0x8a40a641d585b6 0xb6e0fa82348537 0x2442193c5cf1329 0x115c26b43358056))) (q (q (w 0x3204211433d89b2 0x28da1afc2af167e 0x98c47a436783ea 0xe061a181e086f7) (w 0x37ec6278db710f9 0xda443f8d6f105a 0x7842a98ab71892 0x39946a6439d8cda)) (q (w 0xe040f0809f073a 0x2b2c2038d4c8703 0x78404f866d0f9a 0x1a2413d8adc873b) (w 0x20b46b185f7091a 0x9ee0f0839d18aa 0xe3a0dec1bd0069 0x7744c0438f83e2))))))) (q (q (q (q (q (q (w 0xe9e66884dc873b 0x36b41a383af1569 0x26ac26f43a9922a 0x6400e43ad8cf6) (w 0x24200ac0150036 0x13d42be4019812a 0x15342a180148037 0x167a00dc1710036)) (q (w 0x12da048c5ff037e 0x43c2a040958376 0x252087c28303e6 0x20aa04ac28306c2) (w 0x10420b8c829000a 0xd9423043c18a4e 0xa0c1e043c39266 0x171c2f143c18d52))) (q (q (w 0xf862818d96879b 0x334213dc6a904f5 0xd045e243eb8d62 0xfac30b801504a6) (w 0x10dc2c2809f00fe 0xfae04b80148683 0xfb62a486b11c09 0x27c56584070029)) (q (w 0x28a203c66d0d52 0x2c843e1440d9b92 0x103e514855d080e 0xac206441f84f6) (w 0x103625f84c10a36 0x38ec00a8553074d 0x4fe354809f027e 0x10542eb85ab1125)))) (q (q (q (w 0x1d141f283991902 0x1b2c36380a30552 0x10407986f3029a 0x171c0fc81a100ba) (w 0xb3c488811b022a 0xcc16384cf0316 0xe9e32b82fb0646 0x17241cc88931901)) (q (w 0x1b1c0a680a30552 0x3dc079805d0de6 0x171c08d81f90342 0x62c1678911022a) (w 0xc8c01982c7074e 0x4520fcc65705f6 0x49e17d8033024e 0x7e462a84070f99))) (q (q (w 0x125c10041f9883e 0x7e61f681f88403 0x62c0ab84070f91 0x7e4430883b10ce) (w 0x1e4422941f987da 0x2d8c6f68d8d0e86 0x15821d3c5830bea 0x313c43883a70bea)) (q (w 0x62c08a811b0082 0x14437887310ea 0x16521d3cae30d16 0x21c43e5882b1c76) (w 0xa42ca887087cb 0x22cc1f24415868e 0x172420a8a290052 0x7e41d381e102d6))))) (q (q (q (q (w 0xf966948170874f 0x17e426d8a5707fd 0xd1c2ef81631266 0x34a40b888b318aa) (w 0x21c21ffc4970d62 0xa41ff85c90bd6 0xe9e0fc83a702d6 0x55c3e4885d1051)) (q (w 0x22e4433883b0316 0xe9c430818b10be 0x274c3e4415783f2 0x1aac694882918aa) (w 0x2bd20abc157074e 0x7e62c1822507a2 0x8965bc84bb0ad5 0xa6a1d3c1570685))) (q (q (w 0x8940a0429b8376 0xdac58689f90946 0xbec01981310542 0x160c0c58b630bea) (w 0xad40318abe844b 0x1b14389811b022a 0xdac12e82a18e16 0xbec01983970736)) (q (w 0x21c411285830bea 0x21d41e08c4f02e2 0x21cc437818b000a 0x8960028157074e) (w 0x8921ffc66d0c29 0x532112c1570cfa 0xe6c08d82a900ba 0x313c2e48870829b)))) (q (q (q (w 0xe9c1128029039e 0x107e0c28516844b 0x8b618682690459 0x1f22134c6b107fd) (w 0x32f44308269183e 0xf0442f882901f6 0x55e0ab8225074e 0x1c2a112ce290819)) (q (w 0x1541d54127824e 0x8e45358243096a 0x8e627786a507ba 0x183c121c6a91555) (w 0x52186c15704d3 0x20ac40f83d90aae 0x1aa44b68d4f0ed2 0xc340ab860f0052))) (q (q (w 0xbcc1bc8678874f 0xeae16a82f085e7 0x35a1e0c1f518a5 0x36721ffc157074e) (w 0xf9c0fb806b0216 0x217c066815680d7 0x55c06b83ff061a 0xe644bc83968217)) (q (w 0xf2c0cf86a082af 0x27ac4b0836901e2 0x115c16f430d9ade 0x38c54282f685bf) (w 0x356c28d83b687cf 0x16a416583ff8982 0x1302210c003094a 0x2c6420a4423876e)))))) (q (q (q (q (q (w 0x171c1228287064e 0x9ec616818b198a 0xa401783690d16 0xd1c2ca42878216) (w 0x42c014800b198a 0xc9c1a1886e864f 0x20ba143c029050e 0x52193c831133a)) (q (w 0x1a6443e44159532 0x10962e685cf10fe 0x3452215c3691631 0x6ac17f433f867e) (w 0x1b842c18cdd0892 0x178a17fc1dd1586 0xcc16389eb0346 0x8c1b7836b05f6))) (q (q (w 0x35c42e681dd042a 0x1c1c569833e8347 0x1f2a19fc36f06d6 0xe6c43881850c5e) (w 0x68c19f825f0892 0x35c40ee82150046 0xa42f688750b9a 0xa1c08583690d16)) (q (w 0x2c6443740238856 0x8e1b480230052 0x68e0118369086d 0xa40d18d291055) (w 0xeb46df41a38046 0xa1e24b86b10c1e 0x2b0c19fc05310e1 0x316c301860f02d6)))) (q (q (q (w 0x42c3588369086e 0x8e01180290346 0x339c32486730829 0x42c2a482390d42) (w 0x5aa0d1c2ef0d62 0x42c2e681a3050e 0xa1e01189f88347 0x376520805901b9)) (q (w 0x42c177c6a90701 0x5e43664287850e 0x59c657436b8732 0xd1c0bc86b100fe) (w 0xa1c00283950732 0x37441743818046 0x17341c28830875b 0xa1c1c081a30216))) (q (q (w 0xeb424b8b60882b 0x42c2e784150c1e 0xa1c1c081a30d62 0x8c1b5816a875b) (w 0xe0408586b10b9a 0x3744384023850e 0xbec011823906d7 0xa1c01481a3075a)) (q (w 0x8e08583810b9e 0xbc3458c2d0489 0x46a0d1c2af0556 0x1cec210811516b2) (w 0x68c0c581570d92 0x8c002802f05de 0xd1c28741578216 0x162c34585950cb2))))) (q (q (q (q (w 0xbbc58c8369070a 0x1f0a0abc1570216 0xec44b541a3880e 0x93c40886430592) (w 0x103c00542398352 0x55c002810b05de 0x2fa4295859082af 0x21743e542459452)) (q (w 0x5c44378005048a 0x35620abc00502ae 0xacc3d9849b0d52 0x42c0ab85cd19ce) (w 0x144a0b8c0230552 0x90e2ca82430c2e 0xbec01981830d8d 0x9162ae830c8307))) (q (q (w 0x42c1228cf11111 0x42c627800b0d52 0x14ac6534245800a 0x144c3e585d50a1e) (w 0x16541a38bd50c5e 0x21c2127c6a9000a 0xbbc122824f014a 0x296002810b02e2)) (q (w 0x1654121834712e9 0x83c673802910e6 0x42c0b880a50b9a 0x274400a40a58046) (w 0xaa4354809f085a 0x5c6052860f0046 0x37427f8cf101ad 0x2942d381710bda)))) (q (q (q (w 0x42c0ab82fb000a 0x169c3b4832682af 0x20aa0b8c10b0b9e 0x5c60b8820f8ed2) (w 0x9a42d3836b0bd9 0x294014817105f6 0x29608581570b9e 0xa419f815787da)) (q (w 0x36dc0d14245814a 0xd1c1a041a38686 0x68c2c882ab0472 0x152412280230216) (w 0x68e05283e5014a 0x173c0b88c4f1111 0xa408581a30b9a 0x18e41d88bf282e3))) (q (q (w 0x1274265816b05fe 0x8fc029824109fe 0xacc155815710ea 0xa401182a90d16) (w 0x5c408580a50d62 0x8c59088288047 0x296011868b174a 0x2d1430183690739)) (q (w 0x1a2c5d2810b1682 0x8c43280a50046 0x313c1c88862814b 0x55e01186a90216) (w 0x28040ab86170d01 0x8c41486a9070a 0x33c4627886282d7 0x239a0b8c0230216))))))))) (q (q (q (q (q (q (q (q (w 0x1aa461881710a26 0x14ac68b417182d6 0x217c0b581dd02e2 0x8c0858865014a) (w 0x2940ab80d6814b 0x17343b48864814b 0x35e011810b014a 0x27f400a848d0b7d)) (q (w 0x35c06e81ff0526 0xf6402c8a410c1e 0x21942e788631b4a 0x8c08580a50b9a) (w 0x16611581cc8047 0xb1c5ec83cd01dd 0xb3c45983490316 0x70c01a40a58316))) (q (q (w 0x376227801481af 0xb72077c55d040d 0x15403983f901be 0xf745cb840307fa) (w 0x21b202ac3b909da 0xfac06040df9bae 0x9b4060c18f197e 0x175c63c802e8217)) (q (w 0x122400a41578bb6 0x5ae1368cbf0182 0x5c61bb828f0d35 0x25c2cc855b14a9) (w 0x25e0c7810d0912 0x33ca0d1c1d50f01 0x11c72841cd854a 0x7660ec8371133e)))) (q (q (q (w 0x4020ffc02b073d 0x63c0b5423996ae 0x21042fb899282d7 0x37b43758b9d089e) (w 0xd1c1b888571136 0x134457c4241869e 0x1cc467a84e9111e 0x1b2c5ec889707ba)) (q (w 0xb1c42b889b19e6 0x14d4304869a848b 0x2b2c120824506e2 0x3c407980f7068e) (w 0x62c08a82e3185a 0xb1c28a851b1906 0x2b2c1e188408483 0x90445186a9013e))) (q (q (w 0x1a1a04fcc83106e 0x4440ff42418c9a 0x1ee20ffcab505ce 0x7fa122cce90182) (w 0x145467986eb1b1a 0x215c44d81ff8a36 0x7cc062801c849f 0x1043aa86c90202)) (q (w 0x46c08a824110d2 0x17dc115800f0b8e 0x2bc4127844f1082 0xda41b683731596) (w 0xbec42b889b099e 0x320c0c5813f1146 0x30b40ff400f813e 0xaa45d38632818b))))) (q (q (q (q (w 0x2bc442085f70732 0x14d4227818b1596 0x226c062813f1146 0x27c641800f10ae) (w 0xaa41568244813f 0x2b2c062c9f915e2 0x7fe3018c3a827f 0x320c007813f013d)) (q (w 0x33a408587b8801f 0x18ac16b409f95e2 0xd1c578848112e2 0x247441b88b3080a) (w 0x30dc09e88ad19de 0x42e007886b09da 0x133c359823b0cb5 0x1ea007c10b001e))) (q (q (w 0x32946118af90072 0x21ac01cc4ad09da 0x320c00787d50a3a 0x542c480d2801f) (w 0x3ac6368ca5125e 0xc4203dc4ad05ba 0x34e0f4825305b2 0x162075c5550029)) (q (w 0x74c02740598112 0x20da027c35d1696 0x98c09e888f19e2 0x2e5a044c00f0faa) (w 0x12b457684ed0dbe 0xebc4c3410b8266 0x98c276888f098a 0x12b4044810b112e)))) (q (q (q (w 0x17c41f84089801e 0x2f2c027410b8b0e 0x21042fb80810456 0x38b43dc818f0eb2) (w 0x13e5658af10b16 0x223c26883250029 0x13e1ee8acb009e 0x8ac0a881230039)) (q (w 0x21042fb808100ae 0x15e24d8acb031e 0x17c426889710029 0x1f5402788968247) (w 0x3c044886b0a3a 0xd1c04b8056809f 0x387c17388370f72 0x101c45181a91c36))) (q (q (w 0xeec02c885080af 0x210422781cc80b3 0x15c44785f100b2 0x228c5658af10316) (w 0x1f5444d8857080e 0x224435804f0a3a 0x17f406e400f801e 0x3e641800e809f)) (q (w 0x21fa02bc94d1ab5 0x13cc32d4059842e 0x2440f680d28113 0x802048c935062a) (w 0x13bc44240dd8322 0x5209ecc83001e 0x1adc1fb840b0706 0x22142a5813d027f)))))) (q (q (q (q (q (w 0x3842007cc83001e 0x88c03d413d8502 0x13b457684c51846 0x1cc0de407b895a) (w 0x315457d883682a3 0x6f40da886a837b 0x1c2a0dec351001e 0x46c0318abf018a)) (q (w 0x30b41a78acb013e 0x226c1b888b3022a 0x1ba2062c18b10ae 0x17c03181cd968e) (w 0x2b2c04f81150236 0x62c42b800f099e 0x21ac20388a3018a 0x22140de87d50072))) (q (q (w 0x2a4461b801c813f 0x31627684ad120a 0x127c17281a10639 0x17c400784bf0c8a) (w 0x21ac00789bd111e 0x52007c09f0072 0x1a0c0c6403981b6 0x13bc35b840b19aa)) (q (w 0x3e1eb800e813f 0x36e162891f13d9 0x4f41ae86b904a5 0x4340f48090827b) (w 0x2b5c61681e28123 0x320c00741bd858e 0xc2c00c8174801f 0x161c0fa85c08033)))) (q (q (q (w 0x78e23588a283a7 0x85e22e86b71541 0x1582115c1f51b3d 0x78c1a8839706e6) (w 0x215c22e8263111e 0x20dc07c86f71136 0x21e43ea8c2913e2 0x92418441e3801e)) (q (w 0x3c10bc45d042e 0xe5a0f1c1e3110a 0x226c42b81150366 0x62c22e8263111e) (w 0x24920d9c00f10f2 0x18c363424584da 0x1c2c4348d46849f 0x9a603189bb0d8e))) (q (q (w 0x9a43dc849b0489 0x142c4df811501f2 0x6cc1a4834f0316 0x78c42b889b120a) (w 0x21e44d1883708ba 0x172c1e240f9801e 0x226c42b80f90352 0x1174131888f112e)) (q (w 0x21e4066818b0a16 0x3ec41b40f9801e 0x228c2088e3b022a 0x3c43c818b01f2) (w 0x92436b40f983c6 0x3e444284970d6e 0x3e60f1800f08ba 0x6ce1cb8be110d1))))) (q (q (q (q (w 0x1ee20f1c05f04d1 0x7cc18a42458586 0x5ce0b9856c8493 0x1be039806f0039) (w 0x9a627d86af10d9 0xe8a140c26310e1 0x3e2007c0f9001e 0x32f40074287935a)) (q (w 0x20a2147c28710c2 0x3e2143c28f050e 0x317c436428f8fbe 0x3e414784fb11d2) (w 0x20a2161c00f050e 0xa1e14382c3051e 0x3e414382510cb9 0xa1e014800e84a3))) (q (q (w 0x1acc007802904a1 0x24f41e2425181f2 0x3e41028c08851f 0x2f5c07c420584a2) (w 0x98c314887c8587 0x20ec433818085af 0xb0c01488b10a16 0x94600782510316)) (q (w 0x218216ec4db0029 0x94416180f9132e 0x3fc007c00f0052 0x3e43f580ff81f2) (w 0xd444dc863884a3 0x543e4848d0bee 0x81424189e1136e 0x94407f86ad0316)))) (q (q (q (w 0x31f443040ff81f2 0x3e407f825110da 0x52007c287001e 0x2afc37640f98a8a) (w 0x81600687ca81ff 0x9463e484170f55 0x3ce64780f303b1 0x7662d882e10b65)) (q (w 0xa1e267800d029d 0xb0e44c80ef10e5 0xb8641580ef1071 0x68415382290455) (w 0x3c4374893d054f 0xbbe456801c85cb 0x2863c58b9f0141 0xbfe43780ef110d))) (q (q (w 0xc260f5837313f1 0x178a185c70d0029 0x221a186c2c717b2 0x227a13dc00f04f6) (w 0x216a192c87501de 0x942193c83f01de 0x95c635433f801a 0x1ef44174257869e)) (q (w 0x1ec21a0c8311056 0xd0e3d687b30f7a 0xb8a02cc0590fa1 0x46a164c2c9069a) (w 0x1a41a6c1150082 0x266a034c1150236 0x21f21b5c371026a 0xd040e98871057a))))))) (q (q (q (q (q (q (w 0x74c03a834283a7 0xd06128886083a7 0x260a093cc2d024d 0x22cc093838d026a) (w 0x3bc4384135985a 0x1d40b543439122 0x28fc65280ba86ef 0x1bac5ce8e268177)) (q (w 0x18721c1cded0703 0xb8c28d838306e6 0x1ba43d982cb0b52 0xd3402e802502d6) (w 0x30b408d811515b6 0x1f440628acb10ca 0x62c0cc81cf1062 0x2e5a0b5c00f0312))) (q (q (w 0xd943914383938a 0x4341158c3b0c92 0x20a43e481f50106 0x3064274438587ba) (w 0xd1c1d787310802 0xb2c06582e30982 0x17401280f10dd2 0xe1408d8115069a)) (q (w 0x104a1c6c3dd0706 0x5442cd801d0c92 0x7d412382290bf2 0xe460fa890512ce) (w 0xd3402e802505c9 0xe4442f811b022a 0x5ac1c687cb1056 0x5ae0cc818b0312)))) (q (q (q (w 0x125c360801300dd 0x1adc60b401389de 0x8bc13687ad0f5e 0x5e40c389110342) (w 0x5c457e852b0732 0xb8c0eb834906d6 0xb1c1b8899b0646 0x5c6007865705f6)) (q (w 0xaf449e82a71059 0x3c402e80250dd2 0x62608a811b069a 0x20b46e6854b182d) (w 0x152c175869a845f 0x8a40a886030a56 0x8ac61d8baf0ca2 0x8bc0fa8083021a))) (q (q (w 0xe141ee818902f2 0xd7205dc1990176 0x1adc03f8d4f0c26 0x1adc5d082dd02a3) (w 0x20ac43781f5092e 0x1640b880bb0f96 0x1b3a05dc19902d6 0xd34568836f0c3a)) (q (w 0x62c167811b026a 0x1f5c1ae8722826b 0x1fe411b8c3b0c92 0x4d417081f50106) (w 0x4d616180ef07ba 0x66c1b4875d0f6d 0x4d6161813510f6 0xaf4068805d0725))))) (q (q (q (q (w 0x3466e2827b01de 0x21ec01181af0035 0x4d413d8dc501a2 0x6e00780bb0586) (w 0x175c0178c790649 0x20ea00dc01b0bb6 0x28f4571806f0162 0x212c004883f07ba)) (q (w 0x2c600786570066 0xb2c49e80cb0449 0x2ee02080250dd2 0x20a200dc0b10035) (w 0x15400a40d186ce 0x15651f855b0aaa 0x46a068c0d110c5 0x2ee0c581150176))) (q (q (w 0x10640eb852b13f5 0x5209ac3711336 0x1f3c352830702a2 0xdda0b5c87d105e) (w 0x5c63e681611596 0x6e007827f0035 0x626488825f1165 0xd3c2458cc500b1)) (q (w 0x61c128419b8cbe 0x6260c4801a835f 0x1d9a112c1e90ea9 0xedc28385250e72) (w 0x2ad430186950876 0x74c31f81ad036a 0xb8c173818b01a2 0x6640cd85c70222)))) (q (q (q (w 0x2f8411e84cf0162 0x66c1ee8055069e 0x89202ac1890036 0xb840fa80830ca2) (w 0x9541ee818900aa 0x15600d819b099e 0x7403e80e50279 0x32d203ec18f120a)) (q (w 0xb9c1d788710342 0x1f442f8ab50222 0x1f2c3d680751216 0x8f412a819917c2) (w 0x624066882b069e 0x73c00d80cd0162 0x3ca00dc00f00aa 0x224c1618911034e))) (q (q (w 0x15617d8033099e 0x6c02a83dd0269 0x68429e834280eb 0x15403a891119e2) (w 0xffa02ac4cf0036 0x40416082cb0196 0x2194364873b0082 0xa545a481150236)) (q (w 0x66402c818b0286 0xbc00d884b1062 0xe0a02cc4cf00aa 0x88c26240758316) (w 0x33c2768075105a 0x108c3f84075895a 0x1a442b784350ada 0x10bc4fc86470cce)))))) (q (q (q (q (q (w 0x24f40658d5b041a 0x46c02081810596 0xa945a48199022a 0x62c14a87610e76) (w 0x20e23b812280fb 0x310c267802f00f9 0x15402c801b00ea 0x38b424287a48163)) (q (w 0x2dc2bf40d1905a 0x126435b8a93031a 0xf743e6879d09de 0x14ac39886bc816f) (w 0x42c0b58d5b01b6 0xf740868de506ca 0x3447168341016e 0x310c267802f0332))) (q (q (w 0x16411880b100ea 0x3c02a801b0cae 0x20c02b834280b3 0x2dcc1d781fb06ba) (w 0x3c402e81990fae 0xbc0c581150236 0x109c4368e2d064e 0x133c07782c305c2)) (q (w 0x28f41f18a9280af 0x1eec02b888709de 0xb841ee82311c5a 0x6c32b80590586) (w 0x154267800f01de 0x24444eb887080ab 0x21d403e405799e2 0x54407c4059907e)))) (q (q (q (w 0x12640ca8df50e1a 0x1644378e2d0f5a 0x20fc00d81990f96 0x1540e780cd10ea) (w 0x15c0114059801e 0x83c00780cd10f6 0x6c02c80cd10f6 0x6e0078055039e)) (q (w 0x14cc0c5814701d9 0x15e0a187c280ab 0xb8a02cc13300f5 0x1d61f88649033a) (w 0x1c84382873f03f1 0x2d8c234851b19e6 0x1ee2c1802f15b6 0xba03ecacb0181))) (q (q (w 0xd2418640838256 0xdc46478257072e 0x2c617d803302ae 0xcc05883250149) (w 0x133c0c582fb059e 0x160c5b181f8816f 0x40403182cb0146 0x1d0c37a86ff00d2)) (q (w 0x1c3c38586d50d92 0x171c08a811b069a 0x18e0c5800f185a 0x33626780698612) (w 0x2a4441740d1816e 0x30dc456892f003a 0x36e256805709da 0x3c0cc80d10b92))))) (q (q (q (q (w 0x30dc17740d1816e 0x2402c8a9100ae 0x195c25680d10066 0x3c00d80b70106) (w 0x15e6f681b28013 0x3c05b80830199 0x1a0c0a440cd8036 0x3224428864f002a)) (q (w 0xc642ad801481a3 0x1944329859d1532 0x6fc048821f044a 0x1f240868acb01a2) (w 0x2ec43188dd1052 0x310c0cc80cd0b92 0x2dc04184cf0012 0x1032004c00f0036))) (q (q (w 0xb2c065893d0bea 0x10405d86e900c6 0x21b408a811b004a 0xb840cc87d7018a) (w 0x2dc0418009064e 0x3c00d84cf01de 0xb3c05840098316 0x1a4012c18b1346)) (q (w 0xa02034c00f001a 0x3c00680690b92 0x25ec1e583c680d3 0x15bc0b98473094e) (w 0x18c014853314e2 0x310c0cc818b0612 0x217a031c02500d2 0x5ca048cc430176)))) (q (q (q (w 0xa42998a710442 0x13f40cc80630122 0x158c32b80691886 0x2400d80250316) (w 0x3c0128083001e 0xcc05240258036 0x4ac43a406385f6 0x81442e887a80d3)) (q (w 0x664031808b001a 0x246007806900c7 0x242052c023029d 0x94052800d107e) (w 0x2600d800f0012 0x9600785cd051d 0x17c41a682b700e9 0x2c6414882f0123))) (q (q (w 0x2463e480910f9d 0x32243d8857900a1 0xda4188893505b2 0x46c078820d0732) (w 0x6840c58e2d022a 0x36c05880910352 0x8c40cc80250352 0x20c0c58b490cae)) (q (w 0x3c004801b1c36 0x310c02c80da80a3 0x386c0288033188e 0x146004800f0036) (w 0x217c1d7894d00e9 0x9341318da90be2 0x15401281a10352 0x3c70d80830316)))))))) (q (q (q (q (q (q (w 0x94084883e804b 0x2400d800f00a2 0x2e454881a2804b 0xe7a028c4ad09da) (w 0x146c28a8343009e 0x16a45658d5b0982 0x1ba43dd82cb0196 0x21b408a8e2d069a)) (q (w 0xb840cc87d700a2 0x133c07780b7064a 0x13e0c58b490b4e 0x13c03480630149) (w 0x424193404f801e 0x241188025009e 0x2600d800f0cae 0x3c02282bf19b9))) (q (q (w 0x76c1b98388804b 0x44a027c5cd0c0e 0x26c36481e30472 0x18fc32182cb10d2) (w 0x235c1648853072e 0xd440be8c550916 0x2c54483405182ae 0x11ec221841b0cce)) (q (w 0x266c16386050b5a 0x1a6c31d85ee80ab 0xdc40ab8c7908e2 0x1540c382ce80b3) (w 0x9c1fa805906aa 0x1d6c3b0833519ea 0x30b46f68d8d0d8e 0x22cc0828ad7008e)))) (q (q (q (w 0xb1c1b882571222 0xf42013c4cf02ae 0x11e0ec8af50c0a 0x408082970c86) (w 0x1c3c3a186c90006 0x55c61687070dfa 0x2d5c2dc85b48003 0xb2c3638003808a)) (q (w 0x1bcc00080a30c86 0x30b40ab870f0d8a 0x1ba436781168003 0x190c16581ad0006) (w 0xd3c0c382e305ce 0x11a000c0010b8e 0x1c1c37e870f0e86 0x14401380008007))) (q (q (w 0x3743e44047899e 0x45c0218cdc80ab 0x4440018b8b008a 0x3c2678157185a) (w 0x14401380470b06 0x9e00d8009099e 0x16ac29d87410ee5 0x18ec33385b108ae)) (q (w 0x181c1b986970d36 0x128c29d88ae8087 0xac30287650982 0x24440de80590e1e) (w 0x10c0ab837104ae 0x444001402b985a 0x42c18025008b 0x10c0138c2d0056))))) (q (q (q (q (w 0x6c00484cf02ae 0x317c016885e804f 0xcca023c00f05f6 0x30b4022406389ea) (w 0x18c43880458b06 0xefc037801d007e 0x217c3e584f5115a 0x784023806900a2)) (q (w 0x3d41274047801e 0x14608a811b069a 0x66412881af00ae 0x7840348047001a) (w 0xd440d74047801e 0x10c1ca8399001a 0x78402381eb06e6 0x940224047801e))) (q (q (w 0xa401580430002 0x3c0138069008e 0x662000c01b0012 0x3c1a888b30106) (w 0xae1bd8860804f 0x27c021c2791169 0x9c06787c910c6 0x242d3802b0d6e)) (q (w 0x6c00780010b92 0x5e41008170804f 0x9c0ab81990572 0x42e48009099e) (w 0x2fd2013c01b001e 0x4bc0b186b70086 0x7841268053001a 0x3c00085c9004e)))) (q (q (q (w 0x20ea000c01b0012 0x2b8c421883f019e 0x72013c00f0212 0x2a443e680b903aa) (w 0x20b40cc84ed095a 0x472015c5a710c2 0x235c41e864300c2 0x3c2e6835102fa)) (q (w 0xac06780548087 0x13c70d80830086 0x52015c00f004e 0xebc0574045812e) (w 0x1142fe808109ce 0x20b43e687af1596 0x12bc1d4831e808b 0x38b402284cf0d6e))) (q (q (w 0x13c04180430056 0x169c0078e1b004e 0x9449e86c6808b 0x11e0d485830356) (w 0x30b46cc870f008a 0x20c02780270056 0xae00785cd1c36 0x9340f0833f00a5)) (q (w 0x8644718398808b 0x19c0c382b30226 0x13c0418043008a 0x386c015808b004e) (w 0x4ea021c00f0b9a 0x2d7421e8955043a 0x6a44c38cf7127a 0x173402780270086)))))) (q (q (q (q (q (w 0x14c1264043801e 0x3664387804703c2 0xac0218029185a 0x8c470d804f0106) (w 0x9c32b80010b9a 0x6007801b0012 0x3bc44380cf10d9 0x15d473281668057)) (q (w 0x13d443d86ab092e 0xac05281e1001a 0x5e4100402b801e 0x1e44204860c8087) (w 0x1c440ec82c10ec2 0x942fa81270e1e 0x171c2e485830766 0x53c44380430572))) (q (q (w 0x9c0cc84b9074e 0x3c6168029064a 0x12143dd40258056 0x8c0a78e2d110e) (w 0x401584b9004a 0x6007801b0012 0x1c3a004cb010039 0x156c075400f80a2)) (q (w 0x1f5c07787ca8037 0x9e011886c804b 0xae29882610add 0x2ce446281290071) (w 0xe60c884f502d2 0x1fc66a8347003d 0x41b18686803f 0x157c32982f68087)))) (q (q (q (w 0x11600080e706c6 0x3542023c8c50085 0x1d2a027c0010386 0x215c44d82910a2e) (w 0x39c02340558316 0xd6c58740478002 0x33c02440578002 0x157a024c00109da)) (q (w 0x1f6c34340638002 0x1a62f88c890c92 0x1a1c011835710d9 0x162c46e8c890c92) (w 0x1d600081c304c6 0x2cbc0eb8ccf01ad 0x2bf412c813115ce 0x25f40ab83970552))) (q (q (w 0x403a818b06e2 0x32241b185d080ff 0x20600081c30be2 0x1fc44f8131004a) (w 0x1d6131802300ea 0xf6c131808103f9 0x1d4414883305c2 0x1d60c582630066)) (q (w 0x32f441482fd1071 0x1b40a2407f8046 0x26424d85790123 0x7246728b4b0f56) (w 0x19c430c82f102ca 0xd8c34486870482 0x26600082630266 0x219c04c85470f91))))) (q (q (q (q (w 0x21b42c588dd06e2 0x1d43cf82630046 0x359204cc26300fe 0xcc41ba81dd0dce) (w 0x25f41cb8b3f06be 0x1e3c0c5837102ae 0x17424d80be8137 0x38b408d8b4b0f76)) (q (w 0x17c412082f10392 0x40c582630046 0x4c46a98025068e 0x2d240c1809b113e) (w 0x8c019809913fe 0x1fc03a879f0316 0xfc446409984c6 0x90433282f30dce))) (q (q (w 0x146c1b185f10d0e 0xcc2c581fd0a3a 0x98c4148adb1066 0xb845a483db0002) (w 0x1e7c04c88291066 0x98c03f818b00ea 0x26ec38c8558807f 0x2b9c5548b9f173a)) (q (w 0xf6c00082590a36 0x2b5c0988afd01ee 0x55c4be8115072e 0xc7203ac18b06e2) (w 0x1fe2f88c890c9e 0x21ac0e1802910f2 0x24204cc00104c6 0x1ee415d809315e2)))) (q (q (w 0x72400e8ce51696 0xdc430c82f10c4e 0x25c434486870482 0x17c41b1867f1146) (w 0x21ac01488790486 0x2643cf800104c6 0x1fa048c03f106e 0x44e488790386)) (q (w 0x48403280fe8127 0x30a41a2832f018e 0x2cc421c8921184e 0x14742b685710a6a) (w 0xdc4672817f128a 0x21ac28e889b0126 0x6584c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,1416241617112322323451350796071661005269434374),(2,66527433515093),(3,702628069236203548),(4,62870636594536924688031878),(5,1026874047126208553),(6,14295179351),(7,262469584900308688262932987921),(8,12281348129),(9,127008694263848),(10,14631420108),(11,15973785825),(12,4665503911648129457602633107906601),(13,14967038156),(14,9798992004),(15,123708816482359),(16,4685941425715100115014),(17,17114497145),(18,85770363387932),(19,116556689252436),(20,712789),(21,3837386691425358962720),(22,8301998720599758676054),(23,7181353014),(25,1491011),(26,792724804889280552),(27,139649050722388),(28,123709353599124),(30,59243748473242993550229637),(31,1117018613884067937),(33,16779149469),(34,118761551331485),(35,129756869337245),(36,118211795673184),(39,15369773096),(40,1824005682270306321),(41,125909182627926),(42,614054530839197261578495139869),(43,17181745339),(44,314470019275912677502579228716),(45,12483698728),(49,118761551708317),(50,614087475174735033878471696413),(52,125905088028734),(53,1040449721154461736),(55,9799016488),(57,9195003944),(58,38386973828471077577613352),(59,127008962355252),(61,1416262034054337587190124413421619502958051360),(62,7933036797185160781960),(63,1117018616099012728),(64,15369216040),(65,8121049142),(66,572013783364026447),(68,17181909207),(69,117659958976566),(71,468429891147636781),(72,1117018613884362849),(74,100616924201000),(75,968387731620339857),(78,8781650092566125265071),(80,8032148676692188641883245681147970),(82,117661972283513),(84,468430992873914404),(86,8523726907),(89,2040039),(90,1824005133320118278),(94,932340241695645832),(96,8043717261627418091656),(97,779210707002597512),(103,15101255893),(104,1031444175865176228),(105,828762948428464278),(106,33551455035463848864268334),(111,9371900838335818244189),(112,117107988783156),(113,86321663090740),(115,117108525670452),(116,117107988668468),(119,2089175),(126,1116993323036344440),(129,945856537599049875),(132,8120885315),(135,968374534258720808),(143,8449622213886458642565),(149,8121049175),(150,968375087236694163),(152,3911146639523953696797),(155,4095636594410358423596),(159,123709958062295),(160,3911164660521278021664),(163,6308945939),(165,119860929085644),(166,828752495416508448),(167,139652339761278),(171,8523702358),(173,24741763350557),(174,1004406081533935756),(175,69822255308792517060386856),(176,15033565217),(177,117661972529180),(182,8191336271657402204310),(183,100615448461398),(184,8265109671721006538780),(185,2150175606767775981934046473355292),(189,1031427681042202664),(206,16779149373),(207,1130525566690705558),(216,3984965149814423920645),(217,14905541226988136824849),(219,119688342092256459813625888),(220,10773348927599370608644),(221,95118829191208),(224,90718635196456),(225,125905154768936),(226,4161118240),(227,314468810091766577251376955421),(228,125905692565556),(229,125905155432500),(230,227806962269875444903082770436),(231,126458199482470),(232,1026915284114505769),(242,968374537145409671),(243,274853519207667371243443904518),(244,12819292332),(246,100617059360808),(247,96218475716648),(248,127005338427432),(249,100616522227752),(250,127005875298344),(251,127004801294376),(255,127008022773871),(257,1035923583015108649),(258,963887428715618332),(259,2089182),(260,21103644583925042368377804664550244356),(261,69826370838587),(264,57727649128480),(267,136354543091832),(271,101716034101288),(274,968374537145385126),(275,1144040762948034725),(278,472950223541218124266982146088),(281,140749166706740),(282,828759099600601128),(285,136903760986196),(287,117661972430864),(288,15839232179),(289,140203102232628),(290,9150233644883486670889),(292,7010591510956447162408),(293,954832948111794231),(294,125358687854692),(297,12483674284),(301,1013432525932642388),(302,468429893160804397),(305,1876181),(308,1121520016501489748),(309,164714279950016639465063052577125869699076),(310,11879456808),(311,4686017986907825692713),(312,1153022671556288564),(313,1819512527667970077),(314,9371981930071911170222),(315,8781713155606768435252),(316,11879702568),(321,101717106917416),(322,136901613223976),(323,139646433435735),(324,802221719300356454291347898377),(326,1216014784571498502),(328,14647831753210179805225),(333,828757448319205416),(336,2150098843603716482096599866343456),(337,477437092348731421),(352,14942277077604128309252),(353,126452293746774),(360,69825632911422),(361,12282388532),(362,12550823988),(363,136903492665440),(365,8523224525002375233576),(367,36574064790963392701128745),(372,103916265316404),(374,101715899752500),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(383,123153758814294),(384,2751701009),(387,123709488226487),(389,123709689528480),(397,136901614297140),(399,1026944425064693846),(400,130857386958888),(403,8456421443),(406,1040449725517127830),(411,140754199961652),(412,123159530176599),(413,123159665344608),(414,47834259382294),(418,572010483016982557),(422,262151),(428,103916399468596),(429,12685107252),(430,12685000861),(432,12684992564),(433,12684861492),(442,69826370822199),(443,119857304707112),(444,846777896961876020),(446,140200551833772),(447,127002116546615),(448,4516073783759085583634290969691014211232333841),(451,117112082309172),(455,127008761045032),(465,16711860310),(469,846779546632224820),(474,468396903785177096),(479,123709353599109),(480,9408879910273146044456),(484,1026937276964839556),(487,15033663521),(489,1468229558850871302),(490,6612337908430164117279736797970438),(491,1843415),(496,53882311630898),(499,6936777500419930759220),(500,14942254549158349291524),(503,2576128489248662461534013315137540),(505,554002134573023268),(525,15053020595190753755202),(526,1130529415451304086),(527,53332421566493),(529,11953940566461274226692),(530,67706597951743497194602537),(532,572024229798355023),(538,53332622811168),(543,30226540074114248352202781),(546,123153423269975),(548,463926289976598566),(549,68916594074378699415814276),(550,120411020501140),(558,136353804877944),(562,69822679687185),(566,970583075800442688314964295726),(568,21103725760616665366321801553984733228),(584,828757449729155124),(597,14351972260597132320786),(603,846777897297674292),(617,117661972742198),(624,4026867729),(626,828762946817654836),(629,828762947287294004),(639,125358688600164),(640,2089133),(642,828760199582089268),(645,5838733331),(649,12685000756),(660,262472306053440099686055247938),(667,1031437027898433672),(668,828762948495392820),(672,828762947891413044),(684,91880170278820815613198341),(700,12483698833),(701,262472306053458114634320543810),(708,15436906723),(710,118208037281844),(711,69826370789398),(715,118761551192116),(724,6174711827),(733,9194176534),(752,131404324462644),(756,1468225711097044998),(762,468430992873742368),(766,125907839983761),(773,1648378493358686254),(781,1148536114828992564),(790,1144051208844984416),(792,3020136465),(795,118211795263540),(798,125909182160948),(800,140752186482740),(816,16711868600),(817,9261094287950488977460),(831,101165607051316),(832,17181294644),(833,119861197504711),(838,140754266996788),(841,959370087072161844),(844,127008962437172),(847,116556286443604),(863,1769950938648330244),(865,842263300809064500),(866,1751958533056086060),(867,1823994134176776196),(869,1842008532686258180),(876,314468810091766577252652097565),(877,21103644608692307258302842932247756832),(878,3318029),(881,3318031),(882,3350799),(883,572024229395554336),(884,25994340335139282386731012),(885,262470492037476332793191841836),(888,95668048920721),(890,3252517),(899,1769972931565568044),(901,1783483730447679532),(903,1819512527466643500),(912,14499618272979467206722),(913,16779174076),(923,9371981942711529709673),(925,3318085),(929,3318087),(931,14942340130748496445506),(932,15052948535398095282194),(936,722988418703555085364703068164),(938,968378385771675814),(941,3318097),(943,1040449724577095816),(975,136351858475049),(987,6510067772),(1015,138003005079700),(1076,1819524075560099884),(1102,554003234286264358),(1112,47831507533831),(1118,572017629976780822),(1119,69825297047574),(1122,138003206545556),(1134,130306355789908),(1140,17114800344),(1142,7932847631706153353351),(1146,8486529217774857560160),(1159,118761551667348),(1166,118210855846020),(1173,1062952874676174942),(1174,14227832899),(1177,17181548732),(1185,69822142816288),(1186,69825498669118),(1195,69822679760934),(1208,15839486140),(1214,69822679744544),(1222,16711852216),(1224,31435797989182994966487072),(1227,2040033),(1233,69825498636343),(1235,138004212932780),(1242,117112082899092),(1245,1787965337157812228),(1249,69825095983126),(1252,69825498677335),(1271,572008833883758630),(1276,6510067760),(1279,30239321489415),(1282,463918595073040425),(1287,1126024165952250003),(1288,53330475032593),(1296,130857722839185),(1305,936844940499099784),(1306,16711950520),(1309,69826371084375),(1323,140754602811564),(1327,15839232187),(1335,139648446742550),(1336,572010484829118496),(1345,828762948696850495),(1349,1116971880478548009),(1355,468429889603969029),(1364,69825297080375),(1367,572024229395554366),(1373,752158315597078564),(1381,14698602653),(1387,4161200147),(1389,572010485097603104),(1391,4501460462632102674469),(1392,47833453936695),(1395,32038784983802034472189980),(1398,14430150804),(1400,136354073288824),(1404,1117015317564457080),(1406,69822679752751),(1410,122060287959175),(1414,441397847553171511),(1416,1117010915222388856),(1426,468400752277372945),(1431,33539064520742),(1432,32039854998555396720312336),(1433,7674728314963237724242),(1438,34088820146205),(1439,1819512527466668073),(1444,2751725573),(1445,129754050429085),(1446,262462330902642123870004674578),(1449,4685941425713019543593),(1457,3837386691975785865248),(1470,8523595835),(1472,490934144717955118),(1475,130857387704535),(1480,2751725575),(1485,14905446623357140467741),(1494,436895898266763281),(1495,8523395679381877997718),(1499,34088014913568),(1507,1153061708313002129),(1515,2040021),(1524,53332622876701),(1530,15369773232),(1531,120410819035284),(1540,2039992),(1562,15369773244),(1563,118761551274117),(1570,15503999183),(1575,2089189),(1601,2040023),(1603,16711950551),(1604,15369781412),(1606,69822679760918),(1614,423386197889835030),(1618,14430150861),(1620,4161241117),(1621,15101255815),(1630,6510272567),(1634,6510051376),(1644,828762948495523990),(1647,544996034964398118),(1659,468430988847120391),(1663,1126026365982359730),(1666,5839044627),(1673,10773348927599706152964),(1685,124808865546388),(1688,8486529194685113376822),(1706,4058752127205888016406),(1707,999917878961954963),(1725,1319612968828518444),(1728,97315302334496),(1732,468429893160902701),(1760,855785096552431751),(1775,1035947774888738918),(1793,51132995616845),(1811,436900846203306001),(1814,335889),(1823,131407143190700),(1842,2089165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f540328c4f1145 0xfc41b80330122 0xe8c4d1814e807f 0x98c3598089189e) (w 0x19464184d280cb 0xeaa01fc03f04c6 0xe8a032c00106b2 0x1c400e40898052)) (q (w 0x417a406d80da 0x246000849080e3 0xbe2049c00105ed 0x407340998002) (w 0x27e00080e08137 0xbb2051c00101d1 0x416940af8002 0x2de00082d48163))) (q (q (w 0x6e205cc00106b5 0x40e440bb8002 0x31600081ca817f 0xd8a065c00105d1) (w 0x41b040cd8002 0x36e00084b681af 0x13aa06ec00109c9 0x419b40e18002)) (q (w 0x39e000827081cb 0x144a074c0010a09 0x429c40eb8002 0x3ce000858c81db) (w 0x2b9a07cc0011699 0x42f040ff8002 0x2e000800a8203 0x186a082c00106f1)))) (q (q (q (w 0x431b410b8002 0x44e000863c8223 0x344a08bc0010c81 0x4331411d8002) (w 0x48e00087508243 0x8ca093c0010cfd 0x434041298002 0x4d6000868c825f)) (q (w 0x1a4a09dc0010b2d 0x434c413d8002 0x51600082768287 0xe1a0a4c0010a81) (w 0x403b41518002 0x596000831a80ef 0x1b0a071c00101c5 0x414241678002))) (q (q (w 0x5ae00081c282d3 0x420c0c0010381 0x414140118002 0x61e00081ba8307) (w 0x2520bdc00102f5 0x414d40958002 0x43e000810e8313 0x10920c6c0010485)) (q (w 0x41f341958002 0x1dc71f81448003 0x19240ce8ca880ef 0x5ac0408c890f9a) (w 0x8c44383710be2 0x380c25f408184c6 0x27bc22b86450a52 0x7742e68b5312ae))))) (q (q (q (q (w 0x220401983710102 0xfc4308023110e 0xfc19d84cf04c6 0x2e452f408184c6) (w 0x20443f85f100ee 0x320c4424077807e 0xce203bc03f00ee 0x1dc4378263007e)) (q (w 0x2060278077807e 0x2fd4073829904a5 0x2e635b8057002e 0x1dc0408c870f3e) (w 0x53c12580528103 0x20403b82630046 0x9a46c08bf481cf 0x58c22e802902fa))) (q (q (w 0x39c131811300a6 0x20b203bc0770102 0x13e03b803f009e 0xfc03b80b91059) (w 0x20b4643804f0f3e 0x98c2698077007e 0x2dc049403f80ee 0x13e08081f104a6)) (q (w 0x21aa03bc08908b9 0x8c43d4081804e 0x5ac0a640b990f2 0x440c1817b068e) (w 0x25c406840e7807e 0x2d459f40d1807e 0x227405685b70852 0x1eac24d86330c06)))) (q (q (q (w 0x75c10a82a90566 0x68405f8cf7044a 0xbec267802f0162 0x98c43280e70b9a) (w 0x1eaa05ac03f0286 0x894149829f1442 0xd1c06b80eb09c2 0x2c443080b501a2)) (q (w 0x98c073818d10da 0x34661a80b5807e 0x1eac07681930031 0x96c270810d044a) (w 0x35c075839706d2 0x2c405a80d1068e 0x50c267801101ce 0x98c2c588dd007e))) (q (q (w 0x2d60b28c088033 0x98c01f801910d6 0x3460b286608033 0x85412f8d7b0175) (w 0x40c0cb40d78736 0x5d400e849b01b2 0x79414e863302ee 0x2df412986030a56)) (q (w 0x8940868329015a 0xb0206cc1e90162 0x2cfc07f851d125a 0x7a418880af01b2) (w 0x68405f80c519ee 0xe5c0e280690552 0xbc058826313f2 0x2d244a182fb099e)))))) (q (q (q (q (q (w 0xfc08680110032 0x3162f880e70b9a 0x1b1c28d84a50845 0x16d206cc73b0582) (w 0x48a080c3a1074a 0x1c2c06c86f500c2 0x39c2c582af167e 0xfc17d84cf005e)) (q (w 0x36443441038032 0x86410a806104be 0x4040a2c1030736 0xda41b6875503ae) (w 0x133c01780b10b16 0x645a4894305f6 0x39c2e6803f0022 0x40c0ef80d88203))) (q (q (w 0xbc073858b167e 0x6401f82fb099e 0x31608080c4829b 0x11c434d863b05bd) (w 0x126c31986030d2e 0x71415482b30f5e 0x4062e689430732 0x22742db85e90d29)) (q (w 0x48c31980610c06 0x1ebc3a186f50936 0xabc1598b3f0e16 0xbc073858b0552) (w 0x75c06b803f05f6 0x4041b4836d0eaa 0x133c01780b10b16 0x445a4894305f6)))) (q (q (q (w 0x17c407385cd007e 0x2b408140c5818a 0x89431981d70c06 0xaa43d980bf0936) (w 0x2c44fc8a1100d2 0x440738b491286 0x17c401f81431096 0x1d540eb814480d3)) (q (w 0x162c034836906da 0xbec267802f0162 0x39c00c8b491286 0xfc0a1884b0022) (w 0x4410889f880d3 0x39a06bc0e7007e 0x40601f80110422 0x162c4348b9101b1))) (q (q (w 0x2d2417d84cf005e 0xfc008801901ce 0x25c2fe8dde8207 0x84c56580670f66) (w 0x40c1a9825f0fa2 0x1d540eb81010736 0x2c403480d706d2 0x21fc42580e70022)) (q (w 0x1a6062803f0286 0x1a1a04bc51d0399 0x17c429b8af9083a 0x43405883110196) (w 0xfc03f80bf03d2 0xaec14f8632818b 0x126c06283df0406 0x50c02e80670f72))))) (q (q (q (q (w 0x2fc11285f101ce 0x46c01f80b100fe 0x1a6034803f0022 0x126c079806d00f9) (w 0x941a5843e80fb 0x5343dd807d01be 0x162c15482ab0566 0x133c16185cd064e)) (q (w 0x98c01181431692 0xfc00880e70032 0x2ec06c86f880ff 0x86410a806104be) (w 0xe6c1b4875503ae 0x2c42c5807f13f2 0x133c16185cd064e 0x39c00c81431692))) (q (q (w 0x1a417f803f0022 0x6344514019899e 0x7200cc0690032 0x152c655811f1aae) (w 0xfc2778307021a 0x6601f80d10032 0x33da034c0a500ed 0x1c3c37a80d9023a)) (q (w 0x18cc30180ad0e16 0xabc15987ad0936 0x250c2e6858b0552 0x21cc41f802f1692) (w 0x21e407382fb0286 0x44131885f0172 0x3fa03bc019007e 0x854030825f012e)))) (q (q (q (w 0x3c418b81d70432 0xbc5a489430162 0xe6c19580b9107e 0xda40a188730b9a) (w 0x14c19d80770732 0x44131885f0be2 0x21e4073803f05f6 0x4408a40538032)) (q (w 0x641d18053007e 0x29c420f86da80a7 0x19c11f40778a66 0x68415485790436) (w 0x19c43018c890c66 0x98c343892b0c92 0x1b643e4406781ce 0x11cc0338347019a))) (q (q (w 0x20ec43385330ade 0x21942e680190022 0x39c01f814304c6 0x2b4007823e80cf) (w 0x15c301857902b6 0x1adc00b8bf50f92 0x237403388610226 0x250c2c5883b10ce)) (q (w 0x98c00c886b0102 0x39c01f801100a6 0x3c0148052801f 0x72007c03f016a) (w 0x6c08884ed160a 0x5e5768ca5013e 0x55c12c834b0541 0xdc44be839715fa))))))) (q (q (q (q (q (q (w 0x1c4c2ac86ca8033 0x62c00584ab0e92 0x2e1c432401b801e 0x6c58685810b06) (w 0x96407f83750c06 0x2b5c57e894501ee 0x27e400c8115072e 0x218c433882906e2)) (q (w 0x62c0058033002e 0x160c0f3403f801e 0xdd4373801b161a 0x96407f8669165e) (w 0x2b5c57e894501ee 0x27e400c8115072e 0x20ac438887506e2 0xcc005818b007e))) (q (q (w 0x5c430401b801e 0x7200dc01b10de 0x74201fc13d020a 0x2540694053820a) (w 0x434005818301da 0x1c2033c00f00af 0x6a03fc0a30302 0x3ac01f406780ce)) (q (w 0x7a418a81ed03e6 0xfe0c180b1012a 0x2c0c1807f02de 0x6c058806710be) (w 0x41c06e4067801e 0x43c03f801d013e 0x21ba04bc0b10306 0x6c03388610092)))) (q (q (q (w 0x3c005807a8037 0x19e28d89908093 0x82c557804901a9 0x1e9415680ff0cd2) (w 0xa8c3e18adb00fa 0x1d4417806702ae 0x7143db80330016 0x3c4fc82a90316)) (q (w 0xac41c081b280f7 0xdb41b9818b0716 0x10043128128813f 0x16041d78b87071e) (w 0x3fc12a8d89011e 0xddc3d2809f198a 0x1bc41780331596 0xdb41b987c301e6))) (q (q (w 0x124418800f07ba 0x62c56d806700f6 0x2c03a882f0546 0x12600781570066) (w 0x82c5578bad01a9 0x1e9415680ff0cd2 0x1f0c56d803300fa 0x27e41cb82590552)) (q (w 0x3c41782a30316 0x29c02f828c80f7 0xebc1f9405f8156 0x11cc2b284010d2a) (w 0x35420d86e500be 0x23e29a8e2680bf 0x994047805f0281 0x331407f826704be))))) (q (q (q (q (w 0xddc3d28bad013e 0x1bc0c58adb1596 0x20bc15187c301e6 0x1ec1b683730066) (w 0x34c42e483dd001e 0x1d441781570092 0x12600780330016 0x15ec0d083b10151)) (q (w 0x2c340eb84a3006a 0x3fc2c18b2f1552 0xe5c0ab80590c0a 0x2bf41548371038a) (w 0x75c0ff405992fa 0x17e07f8b2f06ea 0x3cc037805910fe 0xe5c0e287cd15fa))) (q (q (w 0x21f40ab801912fa 0x5c202cc00f06e2 0x20b4019805902fa 0x1f3202cc01b0092) (w 0xacc5cd87af00fa 0x25f44ff86c70552 0x14c032407b9692 0x94c1ae800f016e)) (q (w 0x1b424d80c31466 0x5e41e7816101e6 0xcc02c879f00f6 0x124416837115ae) (w 0x17a029c01b02ae 0x25f41cb8afd04b2 0x1660ab83710032 0x9b424d806b0011)))) (q (q (q (w 0x5e41e7816101e6 0x14c47a85cf00b2 0x124416887d0066 0x112a004c00f0036) (w 0x5b2024c00f123a 0x21c329805395f2 0x3cc0aa80490002 0x23b40f7827480b3)) (q (w 0xf24092815900b6 0x74024840102a6 0x3c079806f123a 0x9042fb805280bf) (w 0x5745d740538ca6 0x60448e804900be 0x1bc02c8093043e 0x2d2a02ccaf101e6))) (q (q (w 0x16c01a827d03de 0xf242fb86870ce2 0x247400e80490802 0x1bc06680af01c6) (w 0x14c02c4035801e 0x2b2c5788035019a 0x7bc11a403581e6 0xf242fb8b4b04f2)) (q (w 0x62448e801d0802 0x3c40298035020a 0x2b2c0378af1117e 0x20dc25c868b01e6) (w 0x1a1a024c00f019a 0x10041e485f7033e 0x14c01a8105123a 0x2bc4079806f019a)))))) (q (q (q (q (q (w 0x94a01ac00f1596 0x17e43418015013a 0x193412087230bee 0x60407181670126) (w 0x2b2c57880351622 0x1a2c06680490a56 0x2eb437540358972 0x1261a9818b0696)) (q (w 0x1b1402487130569 0xd2c1a9839915fa 0x1f545f48535068a 0x2c0c58945006a) (w 0x20dc44d888506e2 0x3c019801b0012 0x7404881e88013 0x2c408680f30622))) (q (q (w 0x7a201ac10f0306 0x60c0868311012a 0x15c00440498016 0x38400e4053801e) (w 0xd2c0014057824e 0xe5c2fa81c50b06 0x7d41b488f510fe 0x3c402081490622)) (q (w 0xd43e681150236 0xbec01780b10306 0xe007887d0022 0xabc0d28abb0449) (w 0x1f201ac0b104aa 0x13841cd87af0552 0x106099801101fe 0x12940648adf0981)))) (q (q (q (w 0x85403089bb022a 0x1f43d740598432 0xdb41cc82a90566 0xd400889430082) (w 0x65443e82fb005e 0x3c00480530006 0xe2c1688592806b 0x1065be8b81041a)) (q (w 0x1a3c66f847d07a9 0xda418b81d700b2 0x1e409c80410732 0x23428c85210e8e) (w 0x1d0c3ad82c1018e 0x1c2c37486dd0dc6 0xbc0588b7d0e1e 0x56c4a18b4905f6))) (q (q (w 0x3c41a6811b1c5a 0x21fa020c011022a 0x14a422b80210ebe 0x16a42608521075e) (w 0x17402086e9094a 0x45408d834d0f5e 0x2d2401a87cd1c5a 0x21f44218003032a)) (q (w 0xbec017801100a6 0xe007801b0012 0x2c400180491109 0x1d2001c00f0012) (w 0x6c437883f0016 0x922004c00f0006 0x38402b81e902de 0xa8c3e58183012a))))) (q (q (q (q (w 0x21bc004882b0016 0x6c001887110ea 0x60404c4003801e 0x2609e801d0146) (w 0x6e00181690cc1 0x6e00d83a30005 0x21ba001cc830005 0x3c00d80030016)) (q (w 0x336200dc9a30007 0x2cc2010c18303da 0xbe20f80770c62 0xd60c181f31b81) (w 0xd402b802f02c5 0xac2fa84350ade 0x2542e4818b03d2 0x14cc267800d09fe))) (q (q (w 0xae00781830212 0x60c015815f039d 0x14cc26780830116 0x7cc07580088057) (w 0x1172004c18303da 0x3f400184cf007e 0x11740c180b100fe 0xac41b8003099e)) (q (w 0x302200dc0030036 0x6e00d802b82d2 0x11c02285f903a1 0x3e2017c00f186e) (w 0xf8426a85af0892 0x14cc25389451476 0x2a5c4dd40358b06 0x28ec01a80a1026e)))) (q (q (q (w 0x2a2c1cc40358cce 0x543f783fb017a 0x17e411389710086 0xbe01780cd0d16) (w 0x2fdc24f8af11665 0x74401d803102a2 0x3c0068533005e 0x1bc407f8244805f)) (q (w 0x226c0e8824704aa 0x2c406680930266 0x38b43dc4031801e 0xdb40188001031e) (w 0x342d3802f06e6 0x2c406680930316 0xbe1a386d88003 0xfec71680bd0f71))) (q (q (w 0x19bc3f788c5002a 0x1a2c2fc82270d0e 0x3442b889b005e 0x15428f856c8063) (w 0x7440a8849f010a 0x169c0c585330062 0x56a018c00f001a 0xdb4385403f8316)) (q (w 0xc4049404186e6 0x215c00087d5005e 0x6058800d1136 0x1b641a58bb70e15) (w 0xfc020803f0316 0x404d87d50522 0x6006889b10ae 0x2fdc2fb8c450295)))))))) (q (q (q (q (q (q (w 0xec0a880431a56 0x33404981d1134e 0x52017c00f0162 0x19243258c45136a) (w 0xbc2fc89710086 0x2cf40db402f819a 0xfc020803f0316 0x225a018c89b0522)) (q (w 0x1f5404d8001005e 0x20dc001800d0062 0xc4d18003001a 0x6140e340018036) (w 0x10d401a8172805f 0x51c4e4894314e2 0xbc65e818b1162 0x219c41d85cf16fa))) (q (q (w 0xa400084ff10d6 0xc00d8533099e 0x3a40e84001801e 0xbe5eb80008037) (w 0x1acc07289a31051 0x400184cf0112 0x9344474001805e 0x2f5c442402f801e)) (q (w 0xc60008003088a 0x12a4682833d07a5 0xce201ac8b101ea 0x600080030062) (w 0x4277831f027d 0x13fa001c00f10e2 0xc267802f05ae 0xe00780010ac6)))) (q (q (q (w 0xe200cc17d0031 0xf5c00040318136 0x4840fa8cfe8073 0x7425a8107025a) (w 0x60c0878095020a 0xc2a01dc00f0162 0x58c08b803f8322 0x1adc41f8019003e)) (q (w 0xe400082fb005a 0x1adc08b830a8033 0x2d241a686c68083 0x1040b1817d1736) (w 0x11943d68193003e 0x40168ad70032 0xbec01c8875107e 0x8409a401986e2))) (q (q (w 0x60c08a80f10242 0x435b8011012a 0x45c499803e803f 0x4010c6b7019a) (w 0x64c519812e805b 0xc0408d87ad00ba 0x4400f802d0f96 0x424b86b71056)) (q (w 0xb6a00cc0390032 0x4641cc805d0552 0xda418980f10022 0x2c40c181f5061e) (w 0xe41d18878803f 0xdfc0e740198032 0x22f41828ae10b5e 0x133c04580fb06e2))))) (q (q (q (q (w 0xe60188000805b 0xfe0c1802d0031 0x1cec08d81a10511 0x441a3827301b6) (w 0x14415a40418b92 0x974383870f0e2a 0x641cb839b06da 0x160c01480410006)) (q (w 0x642e480110bea 0x8400340418006 0xb400f81cf0082 0x4267812b0212) (w 0x85a003c03f0032 0x1c0008019099e 0xd2c285826a800f 0xe6401882051692))) (q (q (w 0x4ac2678397038a 0x21a2016c0110212 0x8140ad8b4907d2 0x133c000802d0062) (w 0x4445881090256 0x1b1a016c0190006 0xfbc1398743006a 0xb401c82051692)) (q (w 0x22c4084812b099e 0xb600c80111286 0x840b18b490411 0x444588943005a) (w 0x42409584cf0002 0x6c435f40218032 0x182c09b87890bce 0xa2c32182cd01aa)))) (q (q (q (w 0x270c18284570096 0x2b842c78c9d191a 0x3ec137837115ae 0x133c08480210116) (w 0x1c00c80030b9e 0x133c10b80008007 0x1c2001c0190006 0x2003c00f0036)) (q (w 0xba000c003132e 0x4007889101de 0x542ab82068007 0x3994354850114ae) (w 0x400b887b0033 0x4236401b801a 0x1c8428a81408043 0x19c2fa8b630042))) (q (q (w 0x160c01982ff0316 0x444f80030b92 0x204014806907ae 0xe000801b0046) (w 0x400dc0191145 0x19b450740038006 0xdf41874021803a 0x2c443d80950012)) (q (w 0x25c00680010306 0x7b454140098006 0xec1a380eb072e 0x21ec00881830162) (w 0x2040118737000a 0x400185a70012 0x8b406d4009801e 0xc3c026837d030e)))))) (q (q (q (q (q (w 0x1fc01081f30626 0x2e2008c1830162 0x228c00881830216 0x242d385890006) (w 0x202010c00f0002 0x2445180110052 0x842d385890006 0x202001c00f0002)) (q (w 0x26000887b002e 0xc842e186490e45 0x334079801d03ee 0xf7417f8131004a) (w 0x443d889f0026 0x5e00080031132 0xef4078832d0029 0x13c0eb803d0606))) (q (q (w 0x19443298b870b86 0x2b2c0718093058a 0xbfc0988025019a 0x604039801307ba) (w 0x226400480170002 0x444f887b0006 0x2600088390066 0x24014800d0101)) (q (w 0x400d80190002 0x226400880228013 0x7c00780010b12 0x225a008c0090006) (w 0x60c00888a30782 0x400180090162 0x28d444340038056 0x194c00340098002)))) (q (q (q (w 0x26c03183bf0f3e 0x1b2003c00309ea 0x126c22680c10276 0x4604d81670af2) (w 0x3c001800d0015 0x1741da87ba801b 0xf2c24084050022 0x172c0ee8a05002a)) (q (w 0x13e444c844d121e 0x26c00688a30166 0xc00580371122 0x2c92008c00f0002) (w 0x1012009c0030566 0x4c3dd849b0b76 0x172c0ee8a050796 0x228c05984f91132))) (q (q (w 0x443eb817f001a 0x4448800b01f6 0x2632008c00f0006 0x20e400688a302ca) (w 0x29ba006c0010022 0x20e407d8657000e 0x1e00080cf10f6 0x221c003862d1145)) (q (w 0x21ea003c001001a 0x4600080cf050e 0x4445181650011 0x40068887000e) (w 0x180c6aa40078032 0x4c3d5849b178e 0x8ec41480fb03ba 0x23a435685cb01ca))))) (q (q (q (w 0x9c436869f10c6 0x3c00080070102 0x2c17f40078006 0x26001800f0002) (w 0x22006c4b9000d 0x228c44885cf000a 0x3c0018001000e 0x173c00280b907ae)) (q (w 0x1c00088a31122 0x3bc006800f0006 0x3401480b8800b 0x160028001000e) (w 0x3c00184cf0015 0xc64388868007 0x607780050002 0x1c00080890009))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h81 h100 h110 h116 h120 h122 h123 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4026,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z984 u81 81),(R (R u100 Z1867 100) u116 116),(R u126 Z2799 126)⟩,⟨⟨Z288,Z4135,Z288,Z288⟩,(R u21 Z1130 21),(R u120 (R u100 Z2043 100) 120),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨(R Z538 u15 15),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3503⟩,⟨(R u32 Z791 32),(R u79 Z1596 79),Z2488,Z3811⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4047,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1018,(R u101 Z1891 101),Z2858⟩,⟨⟨Z353,Z4161,Z353,Z353⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R Z3260 u123 123)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1441 u76 76) u96 96),Z2347,Z3559⟩,⟨Z883,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u116 116) u122 122),Z3900⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨Z404,(R u120 Z1227 120),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3321⟩,⟨Z702,(R u85 Z1487 85),Z2409,Z3645⟩,⟨Z923,(R u100 Z1753 100),(R (R Z2642 u116 116) u123 123),Z3944⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4115,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1082 21),(R u101 Z1985 101),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨Z495,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2217 u123 123),Z3384⟩,⟨(R u79 Z761 79),(R u126 Z1544 126),Z2429,Z3706⟩,⟨Z954,(R u100 Z1801 100),(R u101 (R u85 Z2745 85) 101),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4031,(R u1 Z11 1),(R u1 Z11 1)⟩,Z992,(R u37 Z1873 37),Z2826⟩,⟨⟨Z293,Z4141,Z293,Z293⟩,(R u21 Z1141 21),(R u120 Z2047 120),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨(R u79 Z555 79),Z1372,(R u37 Z2291 37),Z3519⟩,⟨(R u12 Z795 12),(R Z1601 u96 96),(R Z2537 u81 81),Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4054,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1026,(R u101 Z1896 101),(R u120 Z2895 120)⟩,⟨(R Z378 u136 136),Z1182,(R u57 Z2080 57),(R u126 (R u120 Z3292 120) 126)⟩,⟨Z651,Z1447,(R Z2355 u62 62),Z3603⟩,⟨Z898,(R u101 (R u65 Z1698 65) 101),Z2600,Z3905⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1062 85),(R u101 Z1937 101),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),(R Z2167 u122 122),Z3326⟩,⟨Z714,(R u32 Z1501 32),Z2414,Z3663⟩,⟨Z927,Z1763,Z2649,Z3950⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4119,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1102 u150 150),(R u101 Z1996 101),(R u57 Z3118 57)⟩,⟨Z505,Z1325,(R Z2222 u123 123),Z3427⟩,⟨(R u79 Z766 79),Z1553,Z2444,Z3746⟩,⟨Z960,Z1817,(R (R Z2774 u56 56) u62 62),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1008,(R u37 Z1878 37),(R u120 Z2838 120)⟩,⟨⟨(R u79 Z331 79),Z4147,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1154 u151 151),(R u120 Z2051 120),Z3227⟩,⟨(R u12 Z570 12),(R Z1390 u123 123),(R u101 Z2320 101),Z3525⟩,⟨(R u79 Z807 79),(R u32 Z1620 32),(R (R Z2562 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1038 u116 116),Z1905,(R u120 (R Z2907 u116 116) 120)⟩,⟨Z392,(R u32 Z1196 32),(R u121 Z2100 121),(R u120 Z3298 120)⟩,⟨(R Z669 u69 69),(R u21 Z1456 21),Z2387,Z3612⟩,⟨Z902,Z1729,(R (R Z2615 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u37 Z1959 37),(R u121 Z2943 121)⟩,⟨(R u65 Z437 65),Z1256,Z2183,Z3352⟩,⟨(R Z721 u110 110),(R u32 Z1512 32),(R u79 Z2418 79),Z3670⟩,⟨(R Z932 u81 81),(R Z1787 u36 36),(R (R Z2672 u36 36) u56 56),Z3954⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4125,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1106 85),Z2009,(R u126 (R u121 Z3138 121) 126)⟩,⟨Z512,(R Z1336 u122 122),Z2255,Z3449⟩,⟨(R u79 Z773 79),(R u32 Z1560 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨Z969,(R u100 Z1849 100),(R u126 (R u120 Z2790 120) 126),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1885 37),(R u120 Z2842 120)⟩,⟨⟨(R u79 Z343 79),Z4153,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1159 85),(R u100 Z2055 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1422,Z2336,Z3550⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3870⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1044 21),(R u37 Z1909 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨Z400,(R u120 Z1215 120),Z2117,(R u120 Z3307 120)⟩,⟨(R (R Z692 u10 10) u142 142),(R u85 Z1475 85),Z2399,Z3635⟩,⟨Z908,(R u100 Z1749 100),(R (R Z2620 u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),Z3097⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3372⟩,⟨(R u79 Z752 79),Z1532,Z2425,Z3692⟩,⟨Z941,(R u100 Z1797 100),(R u37 (R u21 Z2719 21) 37),Z3981⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4130,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),(R (R Z2034 u36 36) u56 56),(R u126 Z3186 126)⟩,⟨(R u12 Z521 12),(R Z1340 u122 122),(R u100 Z2263 100),Z3495⟩,⟨Z777,(R Z1579 u15 15),(R Z2484 u110 110),Z3757⟩,⟨Z979,(R u100 Z1857 100),(R u126 (R u120 Z2794 120) 126),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4027,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z985 u81 81),(R (R u100 Z1868 100) u116 116),Z2806⟩,⟨⟨Z289,Z4136,Z289,Z289⟩,(R u21 Z1131 21),(R u100 Z2044 100),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R u79 Z550 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3505⟩,⟨Z792,Z1597,(R u57 Z2490 57),Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u101 Z1892 101),(R u120 Z2887 120)⟩,⟨⟨Z365,Z4166,Z365,Z365⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R Z3262 u123 123)⟩,⟨(R u79 Z645 79),(R (R Z1443 u76 76) u96 96),(R Z2352 u62 62),Z3560⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3901⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1057 21),(R Z1931 u166 166),(R u57 Z2927 57)⟩,⟨Z405,(R Z1229 u96 96),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3322⟩,⟨Z705,(R u85 Z1488 85),Z2411,Z3649⟩,⟨Z924,(R u100 Z1754 100),(R (R Z2644 u116 116) u123 123),Z3945⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4116,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R (R Z3104 u116 116) u122 122)⟩,⟨Z502,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2219 u123 123),Z3388⟩,⟨(R u79 Z762 79),(R u126 Z1545 126),Z2435,Z3742⟩,⟨Z956,Z1808,(R u101 (R u85 Z2746 85) 101),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4033,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u37 Z1874 37),(R Z2829 u56 56)⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1142 21),(R u100 Z2048 100),Z3211⟩,⟨(R u79 Z556 79),Z1375,(R u101 Z2313 101),Z3521⟩,⟨(R u32 (R u12 Z796 12) 32),(R u32 Z1608 32),Z2541,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1029,(R u101 Z1898 101),(R u120 Z2899 120)⟩,⟨(R Z379 u136 136),(R u32 Z1187 32),Z2086,(R u126 Z3293 126)⟩,⟨(R u79 Z656 79),(R u21 Z1449 21),Z2382,Z3604⟩,⟨Z899,(R u101 (R u65 Z1703 65) 101),Z2606,Z3907⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4089,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1064 85),(R u101 Z1938 101),(R u121 Z2940 121)⟩,⟨(R u1 Z421 1),(R u57 Z1245 57),(R (R Z2168 u110 110) u122 122),Z3327⟩,⟨Z718,(R u32 Z1503 32),(R u79 Z2415 79),Z3665⟩,⟨Z929,Z1765,Z2651,Z3951⟩⟩,⟨⟨⟨Z173,Z4121,Z173,Z173⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R Z3129 u62 62)⟩,⟨(R Z506 u76 76),Z1326,Z2250,Z3428⟩,⟨(R u79 Z768 79),(R u32 Z1554 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3747⟩,⟨Z962,(R u100 Z1845 100),(R (R Z2775 u56 56) u62 62),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,(R u85 Z1156 85),Z2052,Z3231⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u28 28) u140 140),(R Z1391 u123 123),(R Z2325 u110 110),Z3545⟩,⟨(R u79 Z812 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2563 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1039 u116 116),(R u37 Z1906 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨Z393,(R u32 Z1199 32),(R u121 Z2102 121),(R u126 (R u120 Z3301 120) 126)⟩,⟨Z671,(R u21 Z1458 21),Z2388,Z3613⟩,⟨Z903,Z1732,(R (R Z2616 u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),(R u121 Z2944 121)⟩,⟨(R u65 Z440 65),(R u121 Z1265 121),Z2188,Z3353⟩,⟨(R Z722 u110 110),(R u32 Z1514 32),Z2420,Z3689⟩,⟨(R Z933 u81 81),(R Z1788 u36 36),Z2700,Z3955⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4126,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1107 85),Z2011,(R u121 Z3143 121)⟩,⟨(R u12 Z515 12),(R Z1337 u122 122),(R u100 Z2257 100),Z3488⟩,⟨(R u79 Z774 79),(R u32 Z1562 32),Z2470,Z3753⟩,⟨Z970,(R u100 Z1851 100),(R u120 Z2791 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2849⟩,⟨⟨(R u79 Z344 79),Z4156,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1166 85),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),Z1424,Z2340,Z3553⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2586,Z3872⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4081,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨Z401,(R u120 Z1218 120),Z2122,Z3317⟩,⟨(R (R Z693 u10 10) u142 142),(R u85 Z1478 85),(R Z2404 u15 15),Z3639⟩,⟨Z920,(R u100 Z1750 100),Z2636,Z3917⟩⟩,⟨⟨⟨Z139,Z4101,Z139,Z139⟩,(R u21 Z1079 21),(R u37 Z1972 37),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z455,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3375⟩,⟨(R u79 Z753 79),(R u126 Z1533 126),(R u79 Z2426 79),Z3694⟩,⟨Z943,(R u100 Z1798 100),(R u37 (R u21 Z2720 21) 37),Z3983⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4132,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1111 85),(R (R Z2036 u36 36) u56 56),(R u126 Z3188 126)⟩,⟨(R u12 Z522 12),Z1341,(R u100 Z2266 100),Z3498⟩,⟨(R u12 Z788 12),(R u79 Z1591 79),(R Z2485 u110 110),Z3774⟩,⟨Z980,(R u100 Z1859 100),(R u120 Z2795 120),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4028,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,(R (R u100 Z1869 100) u116 116),Z2823⟩,⟨⟨Z290,Z4138,Z290,Z290⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u126 (R (R Z3207 u110 110) u122 122) 126)⟩,⟨(R u79 Z551 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3506⟩,⟨(R u32 Z793 32),(R u79 Z1598 79),Z2511,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u101 Z1894 101),(R u120 Z2893 120)⟩,⟨Z372,(R u85 Z1171 85),(R u57 Z2074 57),(R Z3263 u123 123)⟩,⟨(R u79 Z647 79),(R (R Z1445 u76 76) u96 96),(R Z2353 u62 62),Z3598⟩,⟨Z896,(R u37 (R u1 Z1678 1) 37),(R (R Z2593 u116 116) u122 122),Z3902⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨Z406,Z1235,(R (R Z2164 u110 110) u122 122),Z3323⟩,⟨Z708,Z1496,(R u79 Z2412 79),Z3651⟩,⟨Z925,Z1755,(R (R Z2645 u116 116) u123 123),Z3947⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4117,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1084 21),(R u101 Z1987 101),Z3105⟩,⟨Z503,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2220 u123 123),Z3390⟩,⟨(R u79 Z763 79),(R u126 Z1546 126),Z2437,Z3743⟩,⟨Z957,Z1809,Z2753,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4034,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1001,(R u37 Z1875 37),(R Z2830 u56 56)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4143,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u21 Z1143 21),(R u120 (R u100 Z2049 100) 120),Z3225⟩,⟨(R u79 Z557 79),Z1384,(R u101 Z2316 101),Z3522⟩,⟨(R u32 Z797 32),(R u32 Z1609 32),Z2551,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1036,(R u101 Z1901 101),(R u120 Z2900 120)⟩,⟨Z385,(R u32 Z1190 32),(R u121 Z2093 121),(R u120 Z3295 120)⟩,⟨(R u79 Z657 79),(R u21 Z1452 21),Z2383,Z3608⟩,⟨Z900,(R u101 (R u65 Z1704 65) 101),Z2607,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R Z1957 u110 110),(R u121 Z2941 121)⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1248 57),(R (R Z2169 u110 110) u122 122),Z3328⟩,⟨(R Z719 u110 110),Z1506,Z2416,Z3666⟩,⟨(R Z930 u81 81),Z1782,Z2656,Z3952⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4123,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R Z507 u76 76),Z1328,(R u100 Z2251 100),Z3445⟩,⟨(R u79 Z771 79),(R u32 Z1557 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3749⟩,⟨Z967,(R u100 Z1846 100),(R (R Z2777 u56 56) u62 62),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1880 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 Z334 79),Z4149,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1157 85),(R u120 Z2053 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R Z1392 u123 123),Z2330,Z3546⟩,⟨Z818,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u116 116),(R u37 Z1907 37),(R u120 Z2909 120)⟩,⟨Z395,(R Z1205 u56 56),(R u121 Z2106 121),(R u126 Z3302 126)⟩,⟨Z681,(R u21 Z1461 21),Z2390,Z3632⟩,⟨Z904,(R Z1734 u36 36),(R (R Z2618 u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4094,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,(R u37 Z1961 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z441 65),(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3357⟩,⟨(R Z723 u110 110),Z1517,(R u79 Z2421 79),Z3690⟩,⟨(R Z934 u81 81),(R Z1789 u36 36),(R u37 (R u21 Z2710 21) 37),Z3958⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4127,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1108 85),Z2020,(R u121 Z3144 121)⟩,⟨(R u12 Z516 12),(R Z1338 u122 122),(R u100 Z2260 100),Z3491⟩,⟨(R u79 Z775 79),Z1566,(R Z2482 u110 110),Z3755⟩,⟨Z971,(R u100 Z1853 100),(R u120 Z2792 120),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4044,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1016,(R u101 Z1889 101),Z2850⟩,⟨⟨(R u79 Z346 79),Z4157,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1167 85),(R u120 Z2057 120),(R Z3258 u123 123)⟩,⟨Z628,Z1429,Z2342,Z3555⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,(R (R Z2588 u116 116) u122 122),Z3896⟩⟩,⟨⟨⟨Z87,Z4082,Z87,Z87⟩,(R u21 Z1048 21),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨Z402,(R u120 Z1221 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨(R (R Z694 u10 10) u142 142),(R u85 Z1481 85),(R Z2406 u15 15),Z3641⟩,⟨Z921,(R u100 Z1751 100),Z2639,Z3941⟩⟩,⟨⟨⟨Z141,Z4102,Z141,Z141⟩,(R u21 Z1080 21),(R u37 Z1973 37),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨Z491,Z1288,Z2198,Z3378⟩,⟨(R u79 Z754 79),(R u126 Z1536 126),(R u79 Z2427 79),Z3696⟩,⟨Z945,(R u100 Z1799 100),(R u101 (R u85 Z2736 85) 101),Z3985⟩⟩,⟨⟨⟨Z284,Z4133,Z284,Z284⟩,Z1128,(R (R Z2037 u36 36) u56 56),(R u126 Z3193 126)⟩,⟨Z528,Z1358,(R Z2272 u76 76),Z3500⟩,⟨(R u32 (R u12 Z789 12) 32),Z1592,Z2486,Z3800⟩,⟨Z982,(R (R u100 Z1865 100) u116 116),(R u126 Z2796 126),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4029,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R (R u100 Z1870 100) u116 116),Z2824⟩,⟨⟨Z291,Z4140,Z291,Z291⟩,(R u21 Z1140 21),Z2046,(R u126 (R (R Z3209 u110 110) u122 122) 126)⟩,⟨Z554,Z1369,(R u37 Z2287 37),Z3517⟩,⟨(R u32 (R u12 Z794 12) 32),(R u79 Z1599 79),(R u121 Z2516 121),Z3817⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u101 Z1895 101),(R u120 Z2894 120)⟩,⟨(R Z377 u136 136),Z1180,(R u57 Z2076 57),(R u126 Z3291 126)⟩,⟨(R u79 Z648 79),(R (R Z1446 u76 76) u96 96),(R Z2354 u62 62),Z3602⟩,⟨Z897,(R u101 (R u65 Z1692 65) 101),Z2594,Z3904⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4087,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),(R u57 Z1239 57),(R (R Z2166 u110 110) u122 122),Z3325⟩,⟨Z709,Z1500,Z2413,Z3661⟩,⟨Z926,Z1758,(R Z2646 u123 123),Z3948⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4118,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R u57 Z3117 57)⟩,⟨Z504,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2221 u123 123),Z3422⟩,⟨(R u79 Z764 79),(R Z1547 u96 96),Z2439,Z3745⟩,⟨Z959,Z1811,Z2772,Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,(R u37 Z1876 37),(R u120 Z2837 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4145,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),(R u100 Z2050 100),Z3226⟩,⟨Z558,(R Z1389 u123 123),(R u101 Z2317 101),Z3524⟩,⟨(R u79 Z805 79),(R u32 Z1614 32),Z2557,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u116 116),(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨Z391,(R u32 Z1193 32),(R u121 Z2096 121),Z3296⟩,⟨(R u79 Z660 79),(R u21 Z1455 21),Z2385,Z3610⟩,⟨Z901,Z1712,Z2613,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1068 85),Z1958,(R u121 Z2942 121)⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2170,Z3351⟩,⟨(R Z720 u110 110),(R u32 Z1511 32),(R u79 Z2417 79),Z3668⟩,⟨(R Z931 u81 81),Z1785,Z2662,Z3953⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4124,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1105 85),(R u101 Z2000 101),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R Z508 u76 76),Z1331,(R u100 Z2254 100),Z3446⟩,⟨(R u79 Z772 79),(R u32 Z1558 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3750⟩,⟨Z968,(R u100 Z1848 100),(R Z2778 u62 62),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1882 37),(R u120 Z2841 120)⟩,⟨⟨(R u79 Z335 79),Z4151,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1158 85),(R u120 (R u100 Z2054 100) 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),(R Z1393 u123 123),Z2333,Z3547⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1041 u116 116),(R u37 Z1908 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨Z396,Z1214,(R u121 Z2109 121),(R u126 (R u120 Z3304 120) 126)⟩,⟨Z691,(R u21 Z1462 21),Z2394,Z3633⟩,⟨Z906,(R Z1735 u36 36),(R (R Z2619 u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z3052⟩,⟨(R u65 Z447 65),(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u79 Z751 79),(R Z1525 u62 62),(R u79 Z2424 79),Z3691⟩,⟨Z936,(R u100 Z1796 100),(R u37 (R u21 Z2716 21) 37),Z3960⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,(R u85 Z1109 85),Z2026,(R u121 Z3150 121)⟩,⟨(R u12 Z520 12),(R Z1339 u122 122),Z2261,Z3493⟩,⟨(R u79 Z776 79),Z1571,(R Z2483 u110 110),Z3756⟩,⟨Z972,(R u100 Z1855 100),(R u126 (R u120 Z2793 120) 126),Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1017,(R u101 Z1890 101),Z2852⟩,⟨⟨(R Z349 u69 69),Z4160,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z2064,(R Z3259 u123 123)⟩,⟨(R (R Z642 u5 5) u15 15),Z1435,Z2344,Z3557⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u116 116) u122 122),Z3898⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u21 Z1050 21),(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨Z403,(R u120 Z1224 120),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3319⟩,⟨(R (R Z697 u10 10) u142 142),(R u85 Z1482 85),(R Z2408 u15 15),Z3644⟩,⟨Z922,(R u100 Z1752 100),(R (R Z2641 u116 116) u123 123),Z3943⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4114,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1081 21),(R Z1983 u167 167),(R (R Z3101 u122 122) u123 123)⟩,⟨Z492,Z1293,Z2201,Z3380⟩,⟨(R u79 Z757 79),Z1543,(R u79 Z2428 79),Z3697⟩,⟨Z946,(R u100 Z1800 100),(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨Z287,Z4134,Z287,Z287⟩,Z1129,(R u100 Z2042 100),(R u126 Z3199 126)⟩,⟨Z532,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3501⟩,⟨(R u12 Z790 12),(R u79 Z1595 79),(R Z2487 u110 110),Z3810⟩,⟨(R Z983 u81 81),(R u100 Z1866 100),(R u126 Z2797 126),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
