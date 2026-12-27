import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2733369 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644882534) (lf 57349) (lf 57349)) (lf 4228243495) (lf 5839151123) (lf 3293443)) (node (lf 112711552868493) (lf 170428463464486) (lf 15101304989) (lf 3277117)) (node (lf 981886983818403986) (lf 4362592303) (lf 125909249589412) (lf 3342703)) (node (lf 8412526037914533249156) (lf 1477237857751433224) (lf 130857723101360) (lf 123156577386536))) (node (node (lf 4630585349) (lf 35737416605737) (lf 118761350267028) (lf 3424537)) (node (lf 10035244958226898321416) (lf 12819341499) (lf 69825364418639) (lf 3457353)) (node (lf 12819112087) (lf 1441187619047702576) (lf 130857387475110) (lf 3383707)) (node (lf 1384489) (lf 6241755205) (lf 137454121795762) (lf 15772057652))) (node (node (lf 10134560903) (lf 12953460905) (lf 16711885015) (lf 3309863)) (node (lf 12147925139) (lf 35738221977629) (lf 140202699579599) (lf 3490135)) (node (lf 123708011454621) (lf 680003) (lf 68726792429613) (lf 13087506460)) (node (lf 1433773) (lf 7449747535) (lf 17114816699) (lf 15033172035))) (node (node (lf 2751602697) (lf 169328817643570) (lf 68725987057755) (lf 3309873)) (node (lf 18790662152) (lf 106115557138605) (lf 1013431976714698912) (lf 3424613)) (node (lf 55528894341157) (lf 6912925767) (lf 69826438291503) (lf 14362632278)) (node (lf 7315234829) (lf 6510223439) (lf 1720444884832075870) (lf 138552827412566)))) (node (node (node (node (lf 1204357) (lf 2031851) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 1728659) (lf 3449251)) (node (lf 918828891648401540) (lf 106115288703145) (lf 16980353229) (lf 3408193)) (node (lf 1279072875734867980) (lf 8523341871) (lf 57731273252903) (lf 3252619)) (node (lf 2751782919) (lf 1794253) (lf 1007715) (lf 15771959336))) (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 52232641372183) (lf 3244315)) (node (lf 7674566190327676371080) (lf 16845889723) (lf 123710025195735) (lf 3195211)) (node (lf 999887088542466190) (lf 106115691389105) (lf 7047274537) (lf 3539327)) (node (lf 10920940892388331929636) (lf 14027432133) (lf 16711876792) (lf 13087801408))) (node (node (lf 13355835527) (lf 1466419) (lf 1794139) (lf 3457321)) (node (lf 12147925125) (lf 68723839311901) (lf 1843297) (lf 3342685)) (node (lf 417827) (lf 1859779) (lf 15906676941) (lf 16644276252)) (node (lf 1532079) (lf 7449862223) (lf 1711436586065690716) (lf 1925187))) (node (node (lf 92918464454789) (lf 103915996995749) (lf 53332555702301) (lf 3424565)) (node (lf 2293768) (lf 139101174472877) (lf 6913040483) (lf 3408231)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 17114718439) (lf 15436374118)) (node (lf 15906250925) (lf 6510223377) (lf 140204578824415) (lf 15033262176)))) (node (node (node (node (lf 1335431) (lf 17047576702) (lf 1335431) (lf 1335431)) (lf 12819226791) (lf 14832836819) (lf 3547567)) (node (lf 9731956871) (lf 105565532881064) (lf 9298167940976811278492) (lf 3522881)) (node (lf 103914654638229) (lf 12953575599) (lf 13208364209916567371814) (lf 3375485)) (node (lf 6912532487) (lf 1925327) (lf 811059) (lf 105565196386356))) (node (node (lf 11074183301) (lf 106114751783057) (lf 1540282755446259734) (lf 3391773)) (node (lf 1812127763) (lf 1548349) (lf 140202833862871) (lf 3342667)) (node (lf 10805813393) (lf 869299194305118384) (lf 909419) (lf 13087408144)) (node (lf 101716705222823) (lf 15906480325) (lf 8389615707) (lf 126456722931776))) (node (node (lf 7305658333200028598407) (lf 483379) (lf 6376087635) (lf 3244331)) (node (lf 5838659603) (lf 68723570745373) (lf 193520556818524) (lf 3408225)) (node (lf 1466531) (lf 11953940561512599404548) (lf 15906480301) (lf 11275624488)) (node (lf 1417261) (lf 14966972615) (lf 1711436585126035516) (lf 17046683715))) (node (node (lf 92368641532036) (lf 846777897163571364) (lf 12839492372788972978204) (lf 3359031)) (node (lf 1270064576834265106) (lf 139100905971869) (lf 55531981545509) (lf 3539303)) (node (lf 125906229469349) (lf 963883583311200390) (lf 17114718383) (lf 16912769148)) (node (lf 12684992653) (lf 14027448465) (lf 140203706269886) (lf 139653010145376)))) (node (node (node (lf 873787397950718084) (lf 8781505959783715618958) (lf 14564237461) (lf 3522833)) (node (lf 113811198697607) (lf 4228358203) (lf 53332690001999) (lf 3227975)) (node (lf 8117414157133615939724) (lf 17114325167) (lf 131407143297191) (lf 3473789)) (node (lf 127004935774343) (lf 5436448837) (lf 2056403) (lf 123157382692916))) (node (node (lf 1105927) (lf 11879686313) (lf 972895731106496662) (lf 3227941)) (node (lf 12013707411) (lf 33539064504349) (lf 17114603743) (lf 3359063)) (node (lf 15100813457) (lf 869298094524989600) (lf 1925347) (lf 10940022812)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 17114833147) (lf 138551351017536))) (node (node (lf 2751537159) (lf 12550824083) (lf 16846135515) (lf 3391789)) (node (lf 5838659603) (lf 139101174472891) (lf 123710025179345) (lf 3514795)) (node (lf 55528357437477) (lf 1026932878448541828) (lf 139104127393965) (lf 12886237248)) (node (lf 7315267629) (lf 14966972559) (lf 1139548160517701820) (lf 126458199326806))) (node (node (lf 86321394720901) (lf 846777897163456660) (lf 14832853149) (lf 3506487)) (node (lf 120407060603027) (lf 9298010295745849426076) (lf 13134568226422339960868) (lf 3211631)) (node (lf 125906229436549) (lf 1477237857751449668) (lf 9372022478413690945710) (lf 105564391079976)) (node (lf 1433647) (lf 15101206673) (lf 3195139) (lf 16644866148))))) (node (node (node (node (node (lf 155655) (lf 138553901154406) (lf 155655) (lf 155655)) (lf 3154436111) (lf 12470404365078690807826) (lf 3326211)) (node (lf 95118293049477) (lf 170428463464470) (lf 139103322218701) (lf 3277119)) (node (lf 1286173) (lf 8523358271) (lf 1062975421309026468) (lf 3482023)) (node (lf 1368103) (lf 12175328519692063703106) (lf 130857723101360) (lf 125355600674856))) (node (node (lf 4630814725) (lf 26941055115281) (lf 120960373522580) (lf 3473689)) (node (lf 10035389090457605750792) (lf 12685107379) (lf 12913153249393756520526) (lf 3490121)) (node (lf 14966841499) (lf 175926223028284) (lf 1071983720075411622) (lf 3408255)) (node (lf 26940786663461) (lf 7315497029) (lf 2040024) (lf 16644472884))) (node (node (lf 11208302727) (lf 11879653521) (lf 136904298930391) (lf 3375401)) (node (lf 99516339626117) (lf 68723839311925) (lf 14967038159) (lf 3539287)) (node (lf 123708011454609) (lf 1614019) (lf 13429720636300764741676) (lf 117658213859356)) (node (lf 1532077) (lf 5436465167) (lf 16846119099) (lf 15033983072))) (node (node (lf 139273) (lf 169328347856932) (lf 53332555816989) (lf 3326257)) (node (lf 2293782) (lf 106115557138589) (lf 1013431976446263456) (lf 3506533)) (node (lf 55528357404677) (lf 5839052807) (lf 69826438094895) (lf 15033720928)) (node (lf 90673421238059478307602444) (lf 6510223437) (lf 1720444884832075838) (lf 139652339056726)))) (node (node (node (node (lf 1335429) (lf 16912449643) (lf 1335429) (lf 1335429)) (lf 91277957943850287122137102) (lf 14698602707) (lf 3457285)) (node (lf 918828892453707908) (lf 136902151184565) (lf 14832738461) (lf 3440961)) (node (lf 88521223397525) (lf 11732696719620923932718) (lf 61029808365607) (lf 3449251)) (node (lf 6912548903) (lf 1925325) (lf 1007699) (lf 16644374568))) (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 1540282755446358086) (lf 3277083)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 140202833862875) (lf 3244363)) (node (lf 999903581619568790) (lf 106115691389089) (lf 7047258153) (lf 10939924496)) (node (lf 10920940888539839889416) (lf 14832771277) (lf 16711876792) (lf 117660629778496))) (node (node (lf 11208417415) (lf 434227) (lf 6376104027) (lf 3522857)) (node (lf 810733704834072708) (lf 33538661785629) (lf 53332690051153) (lf 3211615)) (node (lf 811043) (lf 1613893) (lf 15906676909) (lf 138548935098396)) (node (lf 1925295) (lf 14027448519) (lf 1711436586065690684) (lf 2031683))) (node (node (lf 79174032212100) (lf 103916265447589) (lf 68725987057693) (lf 3473717)) (node (lf 1269787) (lf 139101174472861) (lf 15504023779) (lf 3424615)) (node (lf 99517413531813) (lf 118211393151111) (lf 16040911055) (lf 1925283)) (node (lf 12684992677) (lf 12396644407632502292496) (lf 140204511707358) (lf 15772418144)))) (node (node (node (node (lf 1597575) (lf 16913465468) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 14564352197) (lf 3383707)) (node (lf 11745239183) (lf 136351858458792) (lf 1826911) (lf 3547567)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 13208337187768711561254) (lf 3391869)) (node (lf 88859811084653856798556166) (lf 1794243) (lf 679987) (lf 12080144436))) (node (node (lf 13221666949) (lf 12953460911) (lf 122610110881991) (lf 3490077)) (node (lf 10109185075051814371347) (lf 35738222026805) (lf 15101321431) (lf 3391821)) (node (lf 12953329821) (lf 869299194305118368) (lf 1007723) (lf 117657408552976)) (node (lf 101716705222821) (lf 13758931085) (lf 8389615675) (lf 12885778496))) (node (node (lf 1122313) (lf 417811) (lf 6376087579) (lf 3260715)) (node (lf 188423) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3440993)) (node (lf 1859747) (lf 15369609413) (lf 139104127590605) (lf 12080021539)) (node (lf 3288703013) (lf 16040714439) (lf 139105000063196) (lf 17047249022))) (node (node (lf 1155085) (lf 846777897163571348) (lf 15101305051) (lf 3408183)) (node (lf 10537361555) (lf 139100905906333) (lf 13134568226422340206660) (lf 3178861)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 16040714415) (lf 17046683683)) (node (lf 15906349229) (lf 15101206733) (lf 1148555359906676926) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 1450033) (lf 14832672917) (lf 3358995)) (node (lf 13892968591) (lf 4094124083) (lf 69825498701911) (lf 3375433)) (node (lf 8117414155484147122316) (lf 1144019871287689390) (lf 130857387704518) (lf 3506557)) (node (lf 127005338427527) (lf 6241787981) (lf 2056371) (lf 125356405981236))) (node (node (lf 2617319431) (lf 106114751766673) (lf 999917878962077846) (lf 3326245)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 140202699612375) (lf 3408215)) (node (lf 15101075617) (lf 1597507) (lf 2056427) (lf 92369446043676)) (node (lf 828759099802173576) (lf 1695823) (lf 16980599003) (lf 139650862661696))) (node (node (lf 2751537157) (lf 837768498751226002) (lf 14967070875) (lf 3457327)) (node (lf 5838659591) (lf 103916399665309) (lf 1013431976714764496) (lf 3539297)) (node (lf 29139809902597) (lf 1630279) (lf 9298226494919463764140) (lf 1335363)) (node (lf 4094009381) (lf 16040714383) (lf 139104060407996) (lf 14362173526))) (node (node (lf 112709673787525) (lf 4228276263) (lf 139103053766813) (lf 3522871)) (node (lf 120409073885339) (lf 1564735) (lf 130307497435301) (lf 3244399)) (node (lf 6641602578041397330052) (lf 1477224662940811272) (lf 16040960177) (lf 11274838056)) (node (lf 3288719399) (lf 1008921229322190992) (lf 3227907) (lf 139653278580836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139653412798566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 1761491) (lf 3350935)) (node (lf 112710479093893) (lf 170427658059798) (lf 123709890863261) (lf 3350935)) (node (lf 1279072875734867994) (lf 69823350956079) (lf 129757741613220) (lf 3359091)) (node (lf 3154452519) (lf 1695949) (lf 15973613744) (lf 126455112319016))) (node (node (lf 9592613182895642705925) (lf 35737416605713) (lf 120960776175764) (lf 3490073)) (node (lf 10035389090457605734408) (lf 12685107355) (lf 12913288357932669026382) (lf 3539273)) (node (lf 14966841495) (lf 175926223028272) (lf 7047274597) (lf 3441023)) (node (lf 57727649128487) (lf 7315628109) (lf 2039992) (lf 138550545711156))) (node (node (lf 13355786375) (lf 12953460881) (lf 16711950553) (lf 3408169)) (node (lf 10537312389) (lf 35738221912093) (lf 17114587351) (lf 3178845)) (node (lf 303139) (lf 1630403) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 1925293) (lf 6375989319) (lf 9372081034554964132026) (lf 15302418532))) (node (node (lf 335881) (lf 169328817643556) (lf 68725718605853) (lf 3375413)) (node (lf 18790662152) (lf 139101174472885) (lf 1013430876934635680) (lf 3539301)) (node (lf 55528894275589) (lf 56630687948871) (lf 13503516619794991923246) (lf 15302156388)) (node (lf 11879686309) (lf 5436448785) (lf 1720444884831944766) (lf 125359358771296)))) (node (node (node (node (lf 1597573) (lf 16913358972) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 14430134419) (lf 3482023)) (node (lf 1171471) (lf 136901614280873) (lf 16980353181) (lf 3473729)) (node (lf 103914386186381) (lf 12953575611) (lf 61029808136231) (lf 3187075)) (node (lf 56627600613383) (lf 1695939) (lf 1007667) (lf 138549740404776))) (node (node (lf 11074117765) (lf 106114751783081) (lf 1540282755446358038) (lf 3293467)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 15101321435) (lf 3260747)) (node (lf 999903581619536014) (lf 106115557171377) (lf 1925227) (lf 92368640737296)) (node (lf 10920940892388331929608) (lf 15906513101) (lf 2056315) (lf 123158187999296))) (node (node (lf 13355901063) (lf 3959857203) (lf 6241869907) (lf 3162411)) (node (lf 1237015) (lf 68723570810925) (lf 1585320401457348688) (lf 3318163)) (node (lf 1351843) (lf 6778626117) (lf 16980484301) (lf 139648446742556)) (node (lf 1532067) (lf 14966989007) (lf 1711436586065559612) (lf 2031811))) (node (node (lf 92368171745412) (lf 103916265447573) (lf 68725718491165) (lf 3506485)) (node (lf 1270064574820999186) (lf 103915996946589) (lf 8634112179769926238370) (lf 3457383)) (node (lf 125905692598437) (lf 127007486173319) (lf 16040911023) (lf 2031651)) (node (lf 11611185293) (lf 15101206735) (lf 140204511707326) (lf 16644833376)))) (node (node (node (node (lf 1335443) (lf 17047683198) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 14832836805) (lf 3293455)) (node (lf 13892722831) (lf 136352328261800) (lf 53332690034775) (lf 3178821)) (node (lf 8117288054694580748428) (lf 17114341567) (lf 13208364209916567142438) (lf 3416479)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 1666398938913718322) (lf 13087703092))) (node (node (lf 13221798021) (lf 11879702673) (lf 999917878962176198) (lf 3522845)) (node (lf 10134659219) (lf 35738222026781) (lf 140202833862863) (lf 3178833)) (node (lf 15100813469) (lf 869299194305052832) (lf 1941739) (lf 16644177936)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 8523833435) (lf 15772155968))) (node (node (lf 2751537159) (lf 12550840499) (lf 8255135771) (lf 3309867)) (node (lf 5838659591) (lf 106115557187765) (lf 193520556818512) (lf 3473761)) (node (lf 1351717) (lf 13758931077) (lf 139104127590573) (lf 12080930868)) (node (lf 4094042157) (lf 13893165199) (lf 139105000063164) (lf 123159664394326))) (node (node (lf 24740957921293) (lf 828761849185206420) (lf 139103322218715) (lf 3424567)) (node (lf 12550643867) (lf 7084401006900703232156) (lf 13134568226422340206628) (lf 3244397)) (node (lf 99517413499013) (lf 4765294601) (lf 140203773452495) (lf 17046986878)) (node (lf 15906218125) (lf 123709085556881) (lf 3162371) (lf 15301697636)))) (node (node (node (lf 872488965) (lf 35737416622121) (lf 120960776290500) (lf 3375385)) (node (lf 1187857) (lf 8254873627) (lf 69825498701903) (lf 3408201)) (node (lf 8117414157133615890572) (lf 1581121) (lf 130857387704486) (lf 3539325)) (node (lf 783718705347707014) (lf 7315529805) (lf 1859763) (lf 126455917625396))) (node (node (lf 4764803079) (lf 12953460909) (lf 999917328870719638) (lf 3211559)) (node (lf 99516339626131) (lf 68723570860061) (lf 14967070935) (lf 3424599)) (node (lf 106113677893777) (lf 565315) (lf 1941613) (lf 98966515908636)) (node (lf 828759099802157192) (lf 5436465223) (lf 16980598971) (lf 14362001475))) (node (node (lf 73733) (lf 1482805) (lf 9224371956933029675162) (lf 3178801)) (node (lf 14429642899) (lf 139100906021045) (lf 8302034753247350751392) (lf 3375461)) (node (lf 55528894308389) (lf 5839118407) (lf 1957999) (lf 1597603)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 2089087) (lf 15772336214))) (node (node (lf 95118293082253) (lf 3422871575) (lf 15101305037) (lf 3359035)) (node (lf 12550627475) (lf 4362592315) (lf 129757741859012) (lf 3285391)) (node (lf 8412526040113757855906) (lf 1477237857080344584) (lf 15973843152) (lf 13087604776)) (node (lf 4228259887) (lf 1728595) (lf 3252619) (lf 15435915366))))) (node (node (node (node (node (lf 1106053) (lf 2031723) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 1794259) (lf 3416479)) (node (lf 112711552966797) (lf 170428463366166) (lf 139103322218653) (lf 3375425)) (node (lf 10478164998020038606860) (lf 8523341883) (lf 1892455) (lf 3391859)) (node (lf 56628003282983) (lf 1679555) (lf 15839396016) (lf 11275165736))) (node (node (lf 9463472261) (lf 35737416572945) (lf 1761367) (lf 3522841)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 12913288357382577635406) (lf 3162443)) (node (lf 855771900466610318) (lf 175926223011888) (lf 57731273498665) (lf 3506559)) (node (lf 26940786647049) (lf 100344827939109294114897932) (lf 16711876792) (lf 139650057355316))) (node (node (lf 11208351879) (lf 7084346957107568115856) (lf 136354476007638) (lf 3424553)) (node (lf 12147990677) (lf 68723839311917) (lf 17114587343) (lf 3277149)) (node (lf 319523) (lf 1728707) (lf 16980484325) (lf 126454307012636)) (node (lf 1433763) (lf 7449731143) (lf 2072701) (lf 15436636262))) (node (node (lf 92918464454791) (lf 103916265447603) (lf 68725987057741) (lf 3391797)) (node (lf 18790662152) (lf 106115557073053) (lf 1859683) (lf 3359079)) (node (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 13503584176538449985582) (lf 15435874339)) (node (lf 12685025453) (lf 53331750395921) (lf 1720444884026638398) (lf 126458870415456)))) (node (node (node (node (lf 1204359) (lf 17046683755) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 14698569875) (lf 3514795)) (node (lf 1216014783430647814) (lf 136902151184553) (lf 139103053652125) (lf 3506497)) (node (lf 121506572230797) (lf 140200686117051) (lf 13208364209916567371846) (lf 3219847)) (node (lf 6912598055) (lf 1794255) (lf 811091) (lf 139649252048936))) (node (node (lf 13221601413) (lf 11879702697) (lf 1540278906820018198) (lf 3326235)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 123710025162959) (lf 3293515)) (node (lf 999903581216882830) (lf 7121298999747529801888) (lf 893035) (lf 105562780467216)) (node (lf 10920940892388331913224) (lf 14832738501) (lf 8523849851) (lf 125357211287616))) (node (node (lf 13356032135) (lf 3557187603) (lf 6241869851) (lf 3195179)) (node (lf 188435) (lf 68723570810909) (lf 1585320401457348688) (lf 3375457)) (node (lf 1368227) (lf 6778560517) (lf 16980484269) (lf 11274616867)) (node (lf 1053944579064430754) (lf 16040730831) (lf 14020088513050138345532) (lf 16913031292))) (node (node (lf 92368641532038) (lf 103915996881045) (lf 12839366271999406604316) (lf 3522869)) (node (lf 1270064576834273307) (lf 139100905971885) (lf 1876069) (lf 3506535)) (node (lf 99517145063557) (lf 127008023044231) (lf 17114718415) (lf 2031779)) (node (lf 15906218149) (lf 123709085573265) (lf 140204511576254) (lf 138553498501216)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 14832836757) (lf 3440913)) (node (lf 11745222791) (lf 1531963) (lf 69825498701915) (lf 3227973)) (node (lf 8117414157133615939732) (lf 17114325179) (lf 13208364209366475784230) (lf 3441021)) (node (lf 127005338443943) (lf 1679437) (lf 2056419) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 106114751766697) (lf 999917878962176150) (lf 3178789)) (node (lf 10403094675) (lf 68723839311931) (lf 15101321423) (lf 3277139)) (node (lf 12953329809) (lf 869299194036617376) (lf 1958123) (lf 139647641436176)) (node (lf 828759099802173604) (lf 15906480269) (lf 8523833403) (lf 16644571200))) (node (node (lf 73735) (lf 12148170899) (lf 14967087323) (lf 3326251)) (node (lf 712727) (lf 106115557187741) (lf 193520556802128) (lf 3490145)) (node (lf 29140078370853) (lf 15369543813) (lf 130307497500845) (lf 12885426211)) (node (lf 3288702989) (lf 16040845519) (lf 139104999932092) (lf 125358687682646))) (node (node (lf 42333143965709) (lf 846776247694688404) (lf 16980353243) (lf 3473719)) (node (lf 14698127515) (lf 9298023808194401632412) (lf 13134550210374361710628) (lf 3309933)) (node (lf 125906229502117) (lf 5436399625) (lf 140203773452463) (lf 98967321215016)) (node (lf 8707709976289488437388) (lf 14027432081) (lf 3187075) (lf 15772450916)))) (node (node (node (lf 2483101701) (lf 35737416622097) (lf 120960776290452) (lf 3408153)) (node (lf 44533509398537) (lf 94905178124558541550665754) (lf 69825364451415) (lf 3424585)) (node (lf 14966595739) (lf 1441187619047702576) (lf 127008761233574) (lf 3359103)) (node (lf 1035923583015338118) (lf 5436448781) (lf 1728691) (lf 12080472116))) (node (node (lf 4765048839) (lf 11879686289) (lf 15101272279) (lf 3227943)) (node (lf 10537312403) (lf 35738221977645) (lf 17114587355) (lf 3473751)) (node (lf 123705863938193) (lf 581699) (lf 68726792429645) (lf 105563585773596)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 17114816731) (lf 14362894422))) (node (node (lf 2751537157) (lf 1387141674136125476) (lf 1810525) (lf 3211569)) (node (lf 14429642887) (lf 139100906021021) (lf 1013431976714764448) (lf 3391845)) (node (lf 55528088969221) (lf 6912860231) (lf 69826438291535) (lf 14362001443)) (node (lf 7315365933) (lf 1712209) (lf 69826438225983) (lf 16644751446))) (node (node (lf 112710479126669) (lf 4228177943) (lf 16980386013) (lf 3391803)) (node (lf 14698111123) (lf 69823350956091) (lf 129757741858980) (lf 3309935)) (node (lf 8412490009117514285188) (lf 1477237857751449608) (lf 15973843120) (lf 117659019165736)) (node (lf 7449485359) (lf 6107619411) (lf 3260675) (lf 15772467302))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10aa40cc3610855 0x1d2240dc3650932 0xac416085d9091a 0x188438586d2903b) (w 0x38c410c4d1103f 0x5d417682789047 0x16bc2f241758186 0xc3c18981ce904b)) (q (w 0xc4e2c585e4861f 0x10c236fc7150dbd 0x209e30e86130d72 0x92c130482981ce) (w 0x20b639086b89057 0x19e428985910509 0x1b04306860f0dda 0x14a40c584310d7e))) (q (q (w 0x1c84338482f86c2 0xa0c419c61d1063 0x1c4a41ac24b01c6 0x20e636888378e2a) (w 0x20f6268883b8b92 0x1241fc53f08ce 0xa02420c05500b6 0x5a40df8309030a)) (q (w 0x17dc2fe86370ca2 0x18de00285f50bf6 0x17aa421c0d701c5 0xcc1ac48458b32) (w 0x174c20e841f0a8e 0x1872423c4070b76 0x39c424c42d105a 0x1634141484b80c6)))) (q (q (q (w 0x1c9433c884d8bca 0x1af436086090c1e 0x12dc2568394909f 0x214e2c9842c90a3) (w 0x21562e98599083d 0x1c7a42bc5b90ba5 0xb0413048598e42 0xc440e7485b8b26)) (q (w 0x13a4287485d861a 0x18c638a863090bf 0x1eda430c5b90bad 0x1a22431c7ed0276) (w 0x1c3c35448658e2a 0x21a639086ce90cf 0x21b626a886b8e3e 0x1c1630987050b29))) (q (q (w 0x1fb2437c319039d 0x1c2c33448718b46 0x131418a85ee8cd3 0x1bb438186be90e7) (w 0x21de418866490eb 0x1b5a434c8690d71 0x21e634786d78db2 0x134a43dc8650ccd)) (q (w 0xa7407844d38dae 0x199c131429d88aa 0x12cc21b44558c0e 0x21fe2c585e090fb) (w 0x1792440c5b90ba9 0x1c8434348838606 0x221e4188686910b 0x73a227c44f01d9))))) (q (q (q (q (w 0x80c1404889846e 0x90419c4203840e 0x223633882809117 0x176a447c24b04c5) (w 0x166c2ea48918a8e 0x225644383249127 0x1aba319c60f0c65 0x6fc1c186550d9a)) (q (w 0x30412b8272912f 0x226e17285d69133 0x195a44ec2b10bad 0x107a32bc1bf0c0a) (w 0xc4c215489f880a 0x228e17885d69143 0x107a452c5bd039d 0x21e419248a7891a))) (q (q (w 0x1c5433348a989aa 0x1dbc3e680189157 0x22b62a685da8f9b 0x221438f48af891e) (w 0x22c614685a4910b 0x1b9a459c53d0bb5 0x16d42f248b58e42 0x22e62a3857c916f)) (q (w 0x6fa45dc48309b5 0x11fc43046558caa 0x22fe189842c917b 0xc8a460c46b0211) (w 0x19c414248c3910e 0x19a438b48c58c26 0xb3c2e682610cd3 0x1c2c38b48c788d6)))) (q (q (q (w 0x232633485cc8e2f 0xa02465c46b0b99 0x230c14048cd8606 0x219438948cf8606) (w 0x1a2a468c32310cb 0x1682469c6470e16 0x219c37c48d58b86 0xc1446bc5650706)) (q (w 0x1c9436088a091b3 0x19d433c86090c1e 0x183e181849b0502 0x1c9435ec70b0d79) (w 0x16342c988830856 0x1a7a307c49b0c1e 0x2286369869f8e16 0x237626a88db86fe))) (q (q (w 0x19d246fc5b90bd5 0xa0433ac7250e16 0x1c242fd48e18bca 0x73a471c0050ca2) (w 0x1c2c32348e585de 0x239616e88e48c8f 0x135c41cc8390b99 0x23a6125825e91cf)) (q (w 0x172a475c7130b95 0x126c21548ed8562 0x3dc23d845c91df 0x23ce181832491e3) (w 0x73a47ac24b0501 0x13da179c2df05e6 0x21ac2f248f782ba 0x180e302860291f3)))))) (q (q (q (q (q (w 0x19e4302c6d90d81 0x23ee36784d08d83 0x10ac47ec6b90c26 0x240618188f491ff) (w 0xc8a481c5af0b99 0xd141b8490590f2 0x24262a484fc920f 0x1732485c2b10669)) (q (w 0x21ec19148d191a2 0xe52486c26110f7 0x16142bf83cb0aa2 0x20e4268490f868a) (w 0x16140f4857c9073 0x244e22085a29223 0x24562be89110ab5 0x245e10681b10339))) (q (q (w 0x172a48cc5c1039d 0x1b04142491b90ca 0xdc41e58584923b 0xd140ce820d06e3) (w 0xdc248fc04f029e 0x181c4754371868a 0x247e28c891e91d7 0xdc2490c6d90d45)) (q (w 0x1464027891f0362 0x146630f80e886e3 0x3a4313c6110c4d 0x182431080e8923f) (w 0xc9c491c68b0c13 0xdc64898370924b 0xce419b82e710b9 0xdc42d249278266)))) (q (q (q (w 0x17f42fd800486e3 0x2236309888c9253 0x15f20cec14f0339 0x2084074492b87f6) (w 0x16141d6855a9043 0x194074492d8afe 0x24c6295837c925f 0x24c2499c40b11a9)) (q (w 0x1844325493180ca 0x19ee308867a8c97 0x46249ac197039d 0x1844337493781ea) (w 0x6fa337c88f0c23 0x228426b48e391c6 0x194632881be9273 0x13ca49dc5910501))) (q (q (w 0x1941be493d8b12 0x1aae3558382927f 0x73a4a0c2d5039d 0xde24a1c2ed05b6) (w 0x3a24a2c4d71142 0x1836350860d0c46 0x12fc4a3c0f708b9 0x151c27f49498b7e)) (q (w 0x199c38a861e9297 0x253e36f869c929b 0x19124a8c131015d 0xa403649538dbe) (w 0x25560f582728053 0x23324abc28f0b49 0x1a8244ac303112a 0x256631186a18e06))))) (q (q (q (q (w 0x23344adc58d1105 0x1b3c30986710e3e 0x92413b467189aa 0x257634583248e3f) (w 0x257e03280630e59 0x3a44b0c81f09ad 0x17f42fd884092c7 0x259e2aa84fe92cb)) (q (w 0x39a4b4c58d0bc9 0x17d4002496b9066 0x187407145f58bee 0x10bc35c86130bef) (w 0x1874073461381ae 0x192638186488d73 0x2474217496d8c46 0x246629d891892df))) (q (q (w 0x25c60a2814904c5 0x39a4b9c2c90645 0x17ec420800501a6 0x1c2c31045fb8bfa) (w 0x38c310c68b0bfb 0x17b24bac3251083 0x53c48b49778b72 0x25e64a68262922f)) (q (w 0x174074497b81d2 0x25fe027819c92fb 0xa124c0c1310239 0x14024c1c42f0b26) (w 0x13ec2c0498586ae 0xc9c31080e6930f 0x262e03280e69313 0x26362d7830311a1)))) (q (q (q (w 0x263e0ae852b0355 0x45a4c8c8c311e9 0x1f4055499381e6 0x9842c685cc932b) (w 0x181c3338713132f 0x10c443484d48c0f 0x1c4e4ac80e68ccf 0x263a4acc3570849)) (q (w 0x126c3c7499980ca 0xc5c2f9499b8efe 0x267e48f86da933b 0x265e38d866d132d) (w 0x190a4d0c87909ad 0x3dc08b49a38e42 0x21ee43d825e934b 0x16824d3c405086d))) (q (q (w 0x1b2a155c2ad0556 0x129c156c38310ce 0x219e2e0899c894f 0x25024cec227064d) (w 0x221c143494185c2 0x11142d14887864a 0x26ae20284209353 0x13d24d6c2c9064d)) (q (w 0x15fa4d7c2630b22 0x16a24d8c585075a 0x25b407445a98882 0x26d603281ac9367) (w 0x26de217858f0a1d 0x2b24dcc233066d 0x1c2c39249bb8126 0x26fe22285a6937b))))))) (q (q (q (q (q (q (w 0x1b824e0c4eb0a3d 0x12bc21a46e18e2e 0x102c25484348e2f 0xb5c17381ce9387) (w 0x271e25c85ee938b 0x9c24e4c23d0671 0x272e0e1825502fe 0x27362af8561112d)) (q (w 0x13d24e4c2e11391 0x15040ac85cf0dc2 0x274636c86e2939f 0x1baa4e9c53d0ba9) (w 0x1e8442849bd937a 0x8f442e48518f2a 0x1bb24eac3330672 0xfb427146ed8e06))) (q (q (w 0x276625984e293af 0x276e1f684af09c5 0x148a373c9a30dcd 0xd6c28f49a386b6) (w 0x3d415749dd8306 0x269e21f89a693bf 0xdfa4f0c5470ba9 0x17b2351c6d90d46)) (q (w 0xc3c4dc49e38b2e 0x27962ce82709373 0x9d24f3c5690bd5 0x180c00249e98b3a) (w 0x27ae04880ac8c07 0x14424f6c1c905ed 0x255413a49ef89d2 0x27c6258843692ab)))) (q (q (q (w 0x1a424f9c5470a05 0xfe405746918d26 0x27de016811c93eb 0x27e61b084e90a25) (w 0x18924fdc9190bd9 0x11c05349d193a2 0x217419b40478086 0x1c2c37549fd8276)) (q (w 0x1c2e23f841e8dd7 0x27fe17482d9039d 0xbe60e081c905f1 0x178a500c4eb0a35) (w 0x15c448c4a038b5e 0x1d1a502c5f10bde 0x17ba503c8030592 0x21bc5024a0985f6))) (q (q (w 0x140a437c56910ce 0x28362e98a0b8b2e 0x24640e783170bdd 0xb40f6817e941f) (w 0x54412d402d829a 0x171629d85c484b7 0xdca2bcc5370af1 0xd242764373868a)) (q (w 0xd661a1835889db 0x156a0cfc14f033d 0x5340bf455b8a6a 0x5ee0a6817a82ff) (w 0x5f20c0c14d0301 0x14bc2a2417d829a 0x150e29785428a8b 0x100a0c9c1470325))))) (q (q (q (q (w 0xcf41a844038682 0xd4619f8366867b 0x159a0b3c14502cd 0x14c42b243678a62) (w 0x5a60a281688acb 0x243a2b3c52513f1 0x7344e5490f838a 0x211e1c988469397)) (q (w 0x18da4e6c5311399 0x18040024637828a 0x17e62fc80048c03 0x92002c5ff0009) (w 0x186c05940258c16 0x17fe32681be8167 0x6fa305c64f037d 0x19640f141bf8ca6))) (q (q (w 0x82e32d820a83c7 0xa7a30dc67d053d 0x1a9c1c1429f8cfe 0x193e35483828c9b) (w 0xe0a329c6ad0705 0x1ac41c146598d5e 0xe9e35983a68707 0x1652201c6b70805)) (q (w 0x1c8405945958e0e 0x186e390861a8167 0xa7a0f1c71503c5 0x1c541d3429f8e2a) (w 0x165638a8594874f 0x82a012c7030049 0x1b64312420b8e06 0x18d634986348c4b)))) (q (q (q (w 0x17fa30cc6930c31 0x1c3432645ff8e1a 0x17e638785f88c9b 0x193a305c70f0c15) (w 0x1c2431c464f8e1e 0x18fe384863e8c73 0x1a6232dc7090d2d 0x1bf4002467d8e12)) (q (w 0x6fe37e81be800b 0x1852329c6fd0ca5 0x1b3431646158d9a 0x180636686008c5b) (w 0x18ea32cc6cd0cb1 0x1a14317463b8d0a 0x198e34286628c5f 0x621c6c38d0031))) (q (q (w 0xd0c00c4347868e 0xcee19d80188687 0x621a2c3450031 0xe1c00c43498692) (w 0xe4e1c98018870f 0x6233fc77d0031 0x1ea400c46858f8a 0x1a5e3e780188d27)) (q (w 0x6234cc7d30031 0x1f1c00c46a78f7e 0x1ab63e180188d53 0x62357c7950031) (w 0x1d0400c46b18e62 0x5e00b83948033 0xe52359c75d0729 0x4c1ca400d801a)))))) (q (q (q (q (q (w 0xe563b586b28027 0xcea276c15309d9 0x54c1a4433b8eb6 0x19fe3a8867e8693) (w 0x1a4a342c7650d09 0x1dc434b46938eb2 0x1a663ba86988d2f 0x1aa2353c7610d4d)) (q (w 0x1d8c35646a98ed2 0x1abe3aa86ae8d5b 0x62358c72b0d61 0xe2442340198e72) (w 0x1ade0ae89ae8d67 0x15bc009800d068d 0x238a366c409108a 0x1f3236cc24f049a))) (q (q (w 0x20240068013002e 0x1ca433d82828dfb 0x255417b82728e07 0x225a383c59b0b82) (w 0x13dc29781d90746 0xd843ce470989ea 0x10041b189288e1b 0xe9a387c42d0862)) (q (w 0x11b41a6807707ca 0xb2439e40778a7e 0xfb426d43a78586 0x178a38ac4b507cb) (w 0xc413847218aba 0x472395c9cb04aa 0x24e41c04731805a 0x1d06249843c8e7b)))) (q (q (q (w 0x176c2eb81e91149 0x61c0c688e283d3 0x1d762dc85ee8eb7 0x9cc01881ef02fd) (w 0x176c2eb859b04e2 0x95439582728ed7 0x8ec11881ce8e57 0x1dc606789288477)) (q (w 0x3b23bec497116d 0x62c4f740b18162 0x1e5612a89de81db 0x1ea6073827f0359) (w 0xa040af825111c5 0x5140d447bf8356 0x102c47847c3828e 0x2ea3e2c5bb097a))) (q (q (w 0x95c3e3c40d01ba 0x1ea23e7c0bd01e6 0x38a3d4c64b0c4e 0x15430147d3819e) (w 0x1f4c074884580b6 0x229643584d0908f 0x180c12880cf0505 0x5640c481850cae)) (q (w 0x22de0d781ad02be 0x33c471c2530505 0x23c442288b691e3 0x22de24b84d0908b) (w 0x6b413e84f10b29 0x1bf213ec0e7035e 0x1d741eb84f18976 0x164c141493992ee))))) (q (q (q (q (w 0x272e2de85d6935f 0xb4e16981bf0d01 0x1a0626283150eb9 0x194245bc463116d) (w 0xbf418087a912ca 0x1a4419382c5064a 0x189c3e9864b0f86 0x25960c585128f87)) (q (w 0x21124efc8450705 0x107a4fcc67b0c96 0x284e2468a11818e 0x220449c83b50bad) (w 0x12f437e43b58b72 0x5c34949398986 0xa0250ac00d0026 0x6241424a178b1a))) (q (q (w 0x3400986989433 0xc5419a4a1b9022 0x1dc60698770943b 0x1b3c33d88591099) (w 0x6fc341484d8db6 0xd620dfc2990616 0x47421183b3005e 0x14cc2e4430b818e)) (q (w 0x17342d884a68d07 0x28862d985cc943f 0x288e06e80df0f99 0x28960fe81ff0bc5) (w 0x9e2390c5ad0e41 0x4cc50e4a27852a 0x19343798544943b 0x151629781d9073a)))) (q (q (q (w 0x7f40fd8a171449 0x17543908582942f 0x1ad632686b48e43 0xa1a514c6630705) (w 0x6aa515c1fd03f6 0x14bc3414a2d82be 0x28be0ea85d08d07 0xadc5104a318a82)) (q (w 0xe6449e85c89443 0x16c074493d8a7e 0xf141e4850e9467 0x69e0d380e8946b) (w 0x161251bc2fb0501 0x13a42794a398ad2 0x28f61f086aa9477 0x175a51fc54f10b9))) (q (q (w 0x1782520c2770b36 0x1792299c5330a62 0x17c2521c2ff0b6e 0x10142114a458ad2) (w 0x2926032837e948f 0x127426a83c10bc1 0x293617f83229497 0xc2a527c0350685)) (q (w 0x294620282f10262 0x2942529c05501d1 0x7645174a51891a 0x29562b485f2945f) (w 0x295e0af805b035d 0x6ba52cc62501c5 0x148252dc0e912da 0x4dc4f54a5d8ad2)))))))) (q (q (q (q (q (q (q (w 0x297e2c48a4a93d7 0x298620280c70845 0x293a398c731144d 0x1ed450a4a4f829a) (w 0x298e37d8564942b 0x178a532c49d0bc9 0x15bc46f4a678b6e 0xbbc2a7888094d3)) (q (w 0x1cae39581ce94d7 0x2aa536c23f046a 0x130c1f88129021e 0x29be06f80910026) (w 0x29c604a83f10155 0xfc42b5836907b9 0xcd2539c4c3012a 0xc540998a05047a))) (q (q (w 0x196437b854294eb 0x1c06380856494ef 0x161a53cc81f01cd 0x239251fc335147e) (w 0x29ee43088df0ae2 0x1952526c2b71499 0x287253ec21d0442 0x4c3534a7f85c6)) (q (w 0x2a063ee8017001a 0xe041f481310e69 0x22841c04a838c1a 0x21642f248a189aa) (w 0x189c4974a858d0e 0x2932543c4d70db6 0x6b2432ca2110ca 0xe02544c32511a6)))) (q (q (q (w 0xd2c0328a8b8c1a 0x11ac265874914c2 0x3c40824a8d88be 0x173453e85b10c5a) (w 0x18d441b87d31442 0xb2436d86d10c4e 0x1944516892881e3 0xbf40678a2d84fe)) (q (w 0x192c1918a5301ce 0x173438e86910c4e 0xb401480ae951f 0x1cc4513848b14de) (w 0x1d24014c131018e 0x16c454782b10592 0xefc1f184a70892 0x1cd40328a8707be))) (q (q (w 0x86c113821d0442 0x1f2c40488070eda 0x1f7c3db8a8d0342 0x1f4c300402d8ff2) (w 0x288418082c70caa 0xc941938a5314ae 0x1a44313864b106e 0x201c3b686db0da2)) (q (w 0x24f450f47318f96 0xc9c34486df106e 0xc0454447d3877e 0x29b4014493d830a) (w 0xb243a484a70892 0xfa43e987350562 0x2a1c1ef83bf07c6 0x201c3b78a8d005a))))) (q (q (q (q (w 0x1fe43ef87cb1012 0xa60d082950f6e 0x186c2fe80b101cd 0x94419186870d16) (w 0xb615b85b305fa 0x24f449282c70ca9 0xe0c317802d14fa 0x19445083e10cb2)) (q (w 0x1d240638a470696 0x117c235846708c2 0x2c63e588070eda 0x39c0678a331251) (w 0x874110865100ca 0x294c3e588070eda 0x20dc51086db0c4e 0x1cc405884d10da2))) (q (q (w 0x1fe401480b109a2 0x27e2014c7b70fbe 0x18bc352802d14fa 0x132c32c83830702) (w 0x119c2358303093a 0x1ca2016c06508c2 0x186e44180b1923e 0x291c1a58065005a)) (q (w 0x117c2358749018e 0x16bc3e588070eda 0x57c02d80248c5f 0x135c4948399073e) (w 0x189c36b88f114a6 0x1c7438c871b0cf6 0x194444b853f0b92 0xe0a02dc21d0442)))) (q (q (q (w 0x191c2e488450a7e 0x1a243458831106e 0x125c02d83250d0e 0x219418185af093a) (w 0x16c452888280b7 0x1db401485af0c5e 0x1f7c3fc87cb100e 0x165c2f940298f6e)) (q (w 0x1c6616487488c5f 0xa63fc852b0051 0x10f2398c6910645 0x236c26b47d3880a) (w 0xad4491832290cb 0xc14162865491b7 0x248c192832705fe 0x249654283229247))) (q (q (w 0x135250fca510e91 0x248c2384a27933e 0x19432686590d8a 0x294603288209247) (w 0x1caa521ca43112d 0xeac2e9472b91ca 0x83c37e854d0b06 0x237c2f684bb0982)) (q (w 0x16e4535872b0ae2 0x1cae40988090ede 0x295e2fe868b0645 0x287c23488db112d) (w 0x89c10e82210e6a 0x1edc3e588070eda 0xe844914a6d80ca 0x29b448f86a50702)))))) (q (q (q (q (q (w 0x1f2c403876d0996 0x1943fc852b1026 0x125c24e87b70606 0x1aac47885fa94db) (w 0xd3c1a6867b0c4e 0x14ac26b873d0db6 0x236c50f45fb80ca 0x8741108735112e)) (q (w 0x201c032876d044e 0x191c42248db8f96 0xc94343868b1062 0x17ec1f1838311b6) (w 0x1db424e849714da 0x14ac40987cb100e 0x236e3db83030ff2 0xe0c3948627108d))) (q (q (w 0x211e110821d1486 0x1cd44238463143d 0x1f2c403876d044e 0x68439588151026) (w 0x20c432389de943f 0x1ca4343868b0efa 0xf8450f891f064a 0x201c3b68a270736)) (q (w 0x1943fc852b0f96 0x205446d87b70606 0x20840d082950e56 0xa54395881511b6) (w 0xa43ef81a100ca 0xc9444285e68053 0x123c23d86fc8e57 0x20862de85d888f7)))) (q (q (q (w 0x20c442c895b0505 0x11ac53f874891b7 0xf7c36b84d6923f 0x154407685870dde) (w 0x15a42df86fd1002 0x17bc502855d0ade 0x14ac3b783150be2 0x247c10d87f90926)) (q (w 0x28124adc21b102a 0x1b9c0d649df861e 0x20040c580ed0dcf 0x17c250fc55d0ad2) (w 0x256c50f8a6d862a 0x124c03287f90a56 0x204a4adc029102a 0x124c4ef895b14d6))) (q (q (w 0xa440a88090ede 0x188c350838092b7 0x29fe07383e914df 0x75427a85890b9d) (w 0x20dc36f81d903a6 0xfa426986ee950b 0x200409b873501da 0xb842ae8569066a)) (q (w 0x131418a89df0be2 0x20243b7821b123e 0x27ea269c7f90a56 0x247e11e8233061e) (w 0x134c50f84c514d9 0x134e03287f90a56 0xb94535830f0769 0x20544ad84d31026))))) (q (q (q (q (w 0xa43ef88090ede 0xb8c099830a876b 0x117c2358749080a 0xe0c542865689a7) (w 0xd3436883070612 0x14ac39e84d70bf6 0x285c115495b80ca 0x1a6c33d8a8510b2)) (q (w 0xdf234ec6a50d3a 0x24a41ad89fb869e 0x33406780d3087a 0x20c4515822a943f) (w 0x39c30f861d150a 0x13dc4a981aa94db 0xd444a9c4e90316 0x57c1a78a8586fa))) (q (q (w 0x29b406780d31252 0xe0c33e86630d3a 0x256c1f483e30d56 0x1b6a331c0650a56) (w 0x14ac26b85fb0f52 0xc2432b469d80ca 0x17244228541060e 0x188c41b88310c92)) (q (w 0x3a42d7861f0c3a 0x198c34e83e30706 0x1db424e849709a6 0xc743ef87cb100e) (w 0x1943fc852b0052 0x4f439a44d3876a 0x289c171830b07d2 0x117c2358749080a)))) (q (q (q (w 0x8241838a2c8cc7 0x178441280cf0a82 0x216452980e70b92 0x1b3c313864b106e) (w 0x198c26886db0da2 0x201c3b685af09a6 0x14ac01487df0f96 0x134e1da80650ff2)) (q (w 0x88c1428251112d 0x192435081ad143e 0x3a430e86231062 0x1d2439a84690d56) (w 0x86409981370306 0x8cc04d8573066a 0x21740e786fd03f2 0x153c2cc85bd0b76))) (q (q (w 0x117c2ed85d70a9a 0x2024403876d0ede 0x198e032852b0f96 0x3b433e8a5306a1) (w 0x177c3558627116a 0x17ec1a686db0d9e 0x14ac432873d09ae 0x1db424b849d00ca)) (q (w 0x125c33187cb100e 0xb9424983b5093a 0x1f7c01484d31026 0x4dc51f45fb8ff2) (w 0xf7c1f48735108b 0x20243b7821b0bf6 0xa4269881305ca 0x201c3b6869c8bf7))))))) (q (q (q (q (q (q (w 0x125c24e87f90f96 0x153c39487208d3b 0xcd417d885d13f2 0x1cd41c18245026e) (w 0x1a741ef83e907c6 0x127424b86630bf6 0x201c3b6876f0926 0x14ac3ef87cb1012)) (q (w 0x204c17283b50ff2 0x1d221dac02909a6 0x198c19a84630266 0x1bf41dd893910ba) (w 0x73c11985bb0a9a 0x175c2de85db0a9e 0x1f7c3b7880908be 0x198e0c581aa8bf7))) (q (q (w 0x1a76032899f099d 0xfa439a82451089 0xed42fd869d07be 0x1dbc269881305ca) (w 0xa601487f91012 0xcd21dac96b050d 0x73a269c245026e 0x16f428f851b042a)) (q (w 0x176c2eb854f0b2e 0x10841d783588bf7 0x24060869d883e 0x124409880a88e43) (w 0x21161c7809507e2 0x2092432c5bd0ba9 0x85c50748a5914a 0x256e535875d11be)))) (q (q (q (w 0x3a24b5c83311e1 0x15b429049d193a2 0x23942a785d4943f 0x16bc41c4a2d839e) (w 0x294e0068358947f 0x29b620f8421075e 0x15a42f585970a39 0x17ac2cb851a951b)) (q (w 0x2a342b483711523 0x2a4e33d86f0951b 0x9244f78a958502 0x2a5e2f585a10aba) (w 0x250c54cc3191409 0xb244684a9b85da 0x246c19148d188d6 0x127424b86589237))) (q (q (w 0x14ac016805a953b 0x27e40d381aa805b 0x24f202dc6270c96 0x125c35541a7843a) (w 0x29f413e493d893a 0x164c12886270c96 0x1df447087290e46 0x19c41f086ab0b6a)) (q (w 0xd343b88601127a 0x34c067852b069e 0x2a2a13ec303076a 0x9f42958a8b87c6) (w 0x57c3528a84953f 0xe0c33e877100b6 0x127424b8a9f127a 0xc0c1da80d30a56))))) (q (q (q (q (w 0x5643df405b84fa 0x19ec32586df09ee 0x238439487230b22 0x75444b47bf8bca) (w 0x16dc2da88cf112a 0xf841f187bf0b1a 0x34c13e805b0ce2 0x69c18183b5019e)) (q (w 0x25ac073405b8a56 0x23722dac7711252 0x179c35583c707c2 0x16d449e80b10efa) (w 0xc0c295834f069a 0x21645338a7c8163 0x24c4352869b13f2 0x1bfc33e856506a2))) (q (q (w 0x14ac54e893d0706 0x2a2c24b849d0606 0x2c40c5852b034e 0xb4a1a8c05b0312) (w 0xa5c36b8897116e 0x15b42f381cf0e4e 0x161c2c2854f0aba 0xc8c19281d50436)) (q (w 0x134442389228acb 0x1a3c42c86d70efa 0xf841f185650d0e 0xa22b2c8a107be) (w 0x5c50d45b59226 0x110420f46719022 0x21e4268467d880a 0x62c37385128dff)))) (q (q (q (w 0x39a373c52709d2 0x17ca3dfc1ad12da 0xf9c26b484787a6 0x21e623584d087cf) (w 0x8f611e8233039d 0x10f2450c28b0b49 0x25ae066892386b6 0x25b606380c90031)) (q (w 0x27e634388310505 0xb2446883230b1a 0x2a1606083449437 0x236a4b6c0c112d9) (w 0x8540ce48db8606 0x2572545c51f0a36 0x14e4276495d8bfa 0x236c343832489db))) (q (q (w 0x3042104a9f8606 0x274e15889d29543 0xd1a22cc4590b89 0x21ac2f04aa3881a) (w 0x16bc2f0486b89a2 0x169e14585a6954b 0x24640e783170bd9 0x289a553c23f046a)) (q (w 0x2aae1f48aa980ca 0x2a044d88aa70e66 0x15a424984c7097e 0x2ab63b087dd151a) (w 0xfc448ac56f1229 0x1f7424584791502 0x17a411a892c955f 0x2a6c4a182ed0b42)))))) (q (q (q (q (q (w 0x99e098830b04ce 0x1b342f4c07f0239 0x101c06381311536 0x48c2b885ec8d9b) (w 0x1fc08e81151286 0x101c36684c71502 0x31c55782670b32 0x48e3b087dd0262)) (q (w 0x2a3a133ca09152d 0x1f0a366c1a7139e 0x129a078c6db01e2 0x134426b83e107c6) (w 0x11ac36685b101e2 0x3c629580650592 0x119c366c461094d 0x1b9c5548a8706be))) (q (q (w 0x48c39983e9044e 0x1d7c3f080f10e86 0x177403287db0f7a 0x1f5c27480290b4a) (w 0x104453d40f18b6a 0x215a091c5b904ce 0x2a04133c54d0912 0x3c409184c7097e)) (q (w 0x2ab43ec84ed0316 0x14ac3d587610fba 0x168c2da80290fae 0x24c05540f18052) (w 0xc642f64123846a 0x250c13944118ae2 0xb430d46e7818e 0x2c2016c5af00ca)))) (q (q (q (w 0x1d7c016827d0312 0x1f5c03287db0f7a 0x16d43d580f10fc6 0x1f640588564805b) (w 0xd4402d818b0312 0x1ef43af87610fba 0x1940d387e10fb6 0xb418187d70a56)) (q (w 0x1eac07887e304ba 0x2a9c2c2402d8b6a 0x2c620d827680b7 0xa601488a10059) (w 0xb61a6853f09e5 0x1352078c3b106b1 0x63c14041a7946a 0x644142427d8602))) (q (q (w 0x1944300877106a3 0xef428745658caa 0x69e0d385b58782 0x2aa30dc6f906cd) (w 0xc9a37cc0ad004e 0x12ec21a4225844a 0x59e0ee81668f87 0xdc628d83710a39)) (q (w 0x150a4e7c2c30b95 0xfa426a4a098de6 0x2b4013808a94f7 0x11fc21240278156) (w 0x2a1e2a385d28117 0x15a448f4a8f8b76 0x2a5e2a48586923f 0x10b2553c58b0859))))) (q (q (q (q (w 0x2202434c4d110d2 0x15c44ff83310af6 0x153c2ed4aad92ee 0x2ac60498126955f) (w 0x10e421b83d106e5 0xcca206c40d1567 0x21a255ac9c9061e 0x108a55bc8390b16)) (q (w 0x5dc27f4ab9880e 0x13ac27f4abb8a96 0x2afe27584fc957b 0x10c2560c4050871) (w 0x12344304ac386c2 0x23e647c84d0958b 0x180a563c4eb06e1 0xe0c38780d101aa))) (q (q (w 0x21d42874ac98d56 0x21d42894acb8862 0x2b36075810490eb 0x26da44fc43f113d) (w 0x176a4dbc82d116a 0x26f42f14acf88fe 0x21a61ff8868937b 0xc9a568c461092a)) (q (w 0x2b4e1638a2f945e 0x222a56ac0d7085d 0x13ac2d0488b8512 0x2b6652c866c95af) (w 0x2b761608adb84c2 0x2b7e20e8033083d 0x184a570c6271085 0x293a309c33f0682)))) (q (q (q (w 0x108c13c827304ae 0x126c181884e95c7 0x2b9e2b885f095cb 0x17c2574c3f909c1) (w 0x2bb62b78aeb896a 0x176a577c1ef02f5 0xbac2eb4af185d6 0x2bd625c85f095e7)) (q (w 0x2bde2b784c70be1 0x175257cc48d0bb1 0x15542dc8afb85d2 0x2bfe2dc841095fb) (w 0x98c580c6110dc9 0x10dc1e884389607 0x2c1e2208436960b 0x2c2620f83af0841))) (q (q (w 0x26c2585c9f90645 0x16bc4414b0d8472 0x2c46164898c961f 0x2c0a589c47d0849) (w 0x110c2d14b0382ba 0x27c606f89f0962b 0x13621a804d086d 0x2c5e06f836b0875)) (q (w 0x2c6620284410099 0x10f258dc2c31055 0xfcc2724b1d81be 0x2c8609a84de963f) (w 0xdc2591c56906e1 0x9ac27f4b258b2e 0x151c2a68358964f 0x2cae03180e69653))))))))) (q (q (q (q (q (q (q (q (w 0x39a307c18b0c1d 0xb3c1304b2d81ae 0x5041718116965f 0x222e172888a9663) (w 0x2192599c4b109b5 0x12dc27148658a8e 0x2cd6107858289c7 0x174a59bc4eb0a01)) (q (w 0xeb420e8b398b32 0xc0c1414b3b8752 0x2cfe205804c967b 0x27825a0c86d0bcd) (w 0x106413a4b438b72 0x2be03f80ae968b 0x244c3de4b4787ee 0x15fa309c7cb0c26))) (q (q (w 0xdcc21a4b498ae6 0x140457784fc9697 0x2d362a5850495df 0x10725a7c5b9150d) (w 0x12d45344b5188fe 0x2d4e20c850094d3 0x24525aac2c30645 0xa1248ac38507da)) (q (w 0xc5c3ca4b5790a6 0x73c48c89430f2b 0x2a8a5acc23f046a 0x10ee21d843706de) (w 0x6ea444c22d1111 0xe0a0ddc197045e 0x225a551c3a50896 0x5ea5adc3070612)))) (q (q (q (w 0x13f40f58b5d806a 0x22442e9859709fe 0xbcc4104b5f8a8e 0x214c1414821839e) (w 0x2d86416883101ae 0x174c0f982a1039d 0x1b641304b638bae 0x1f0e20587c28db3)) (q (w 0x232e2d782cf1195 0x5a22abc5570a05 0x180431c80db1432 0x22fa0b4c6550ca2) (w 0x19e231cc3030936 0x35c1428a1994b2 0x11ac164883894b3 0x295e52b80e296cb))) (q (q (w 0x220243fc87f0859 0x151c55e4b678a9a 0x2dae2cf827496d3 0x10b25b6c0d70509) (w 0x35c218491d923a 0x5240a38a5896df 0x2dc62b4897694b3 0x2dce2ae84930be1)) (q (w 0xc0c5bac6750bc5 0x17cc2cc843c96ef 0x1d061ad874096f3 0x5260a4814716d9) (w 0x2db62d7849b0bc1 0x39c03288b10e9d 0x35c0a486790c4a 0x145a0a4c9130ebe))))) (q (q (q (q (w 0x17bc2ae85991246 0x52e0a581470be2 0x287a28bc3e909ad 0x33421e4923832e) (w 0x2dee2b4892c943f 0x2ad44e489b91281 0x5260a4876c9373 0x147455ac3d3120d)) (q (w 0x2dfe2758b2296fb 0x2862459c2b11165 0x105455f4b8181ae 0x2e162cc84229707) (w 0x11c25c3c57113fd 0x162c4774b898736 0x13525c5ca4b077a 0xbec0a54b8d87be))) (q (q (w 0x1314546876711ea 0x24040718773019a 0x19b441888b50c4a 0x1d4c0a389710cca) (w 0x51e52c875f0292 0x51e0a389570ead 0x18940a3892f0e9d 0x1d4c0a2888f0cda)) (q (w 0xf3c2bc41458292 0x161a0a3c57f0b0e 0x1c2a0a4c54d07e6 0x22ba0a5c405087e) (w 0x5143b6470b85d6 0x1d3e2028b06828b 0x2a8a3a9c3ab1675 0x11dc35947578a5e)))) (q (q (q (w 0x1c1e2dc87068d67 0x2452206c00f0819 0x149c4a9475f8722 0x1db61c288448ecf) (w 0x1be037800700e1 0x1c82038c52701d9 0xecc08c40ed8812 0x13a447b4721875e)) (q (w 0x108c01a80f08ee7 0x228c52085db0b32 0x211624680c705e2 0x57412584550c89) (w 0x1b941ba84f688ab 0x144c22a81ab0cde 0x574274818b0a4e 0xdd60b282628357))) (q (q (w 0x124c24d895b0f75 0x2112322c7b50eb2 0x13fa337c2f11122 0x21162a389e10b2e) (w 0x19ba451c4ed0b41 0x11dc50a466f891a 0x15ac47285fb0912 0x2d5c0c185210ada)) (q (w 0xd6c30e8831105a 0x20bc41480e70f62 0x19143da875900ca 0x1eac06b89a90f5a) (w 0x20b45ab45fb9226 0x22be2fb86459062 0x17ee45885fb0ef1 0xd8420080d1085d)))))) (q (q (q (q (q (w 0x98c58084f691ef 0xa6414d8280922b 0x24ee49d851092a7 0x13a4287c3610a1d) (w 0x25c62dc8a5492b7 0xbbe2a782ef0bb5 0x1292520c0d10859 0x10ba252c64f0d96)) (q (w 0x32454246cb86c2 0x364129828494b3 0x2a8e2bb85f2950b 0x12161f9848509c1) (w 0x113622684510999 0xc82580c43f16a1 0x27e6181824b13f2 0x51424f84a1112d))) (q (q (w 0x2cee1268260960f 0x2d5e26a839b09a1 0x1d6a4e6c1451399 0x514384475b828a) (w 0x17d60a285f48e13 0x17e2002c1450009 0x51430145f9828a 0x24a60a289288c07)) (q (w 0x1952300c1450c01 0x51432b4655828a 0x19460a286508caf 0x182a2ffc1450bfd) (w 0x514387460b828a 0x290e0a28a428e1f 0x29f244bc145112d 0x5141694a7d828a)))) (q (q (q (w 0x6fe0a281be85a7 0x15923b8c1450ee1 0x5145644565828a 0x2d6e0a28b5a9593) (w 0x5a236cc1450db1 0xf7c2c34145828a 0x2e3e1f0889682d3 0x190630086410325)) (q (w 0x2e24329c6530d8d 0x1f5c0ae877e8d8f 0x2e462bc85809713 0x1ab2398c7310e51) (w 0x1fac00b800d0026 0xc9c17e8a7c9727 0x4f419a4b958646 0xc245ba88f4972f))) (q (q (w 0x4725bac18f0ac2 0x98a08dc11b023e 0x2e1c4bb411f82ba 0x24d60a78934970f) (w 0x1b142374b998a42 0xdbc28f446f8c9a 0x1254355464d8332 0x32421146c58932)) (q (w 0x268e0c189a29737 0x2e7612580d70505 0x146a5cfc045120d 0x2c725d0c51d009e) (w 0x62c47a4b1d86de 0x14dc122892a9747 0x111429a83910716 0x13fc5ae828b0b56))))) (q (q (q (q (w 0x14e429a81c509fa 0x96c2d0438b9012 0x2c642028b4a8723 0xe2e1c587f69257) (w 0x9925d2c5910a1d 0x11540d44ba782ba 0xa2c3d0818b02ba 0x1e241c585270436)) (q (w 0x190c45a81aa8353 0xe2e2d288088357 0x9041c581a91011 0x14e429b83708353) (w 0x6a60d487ff0717 0x1c0222ac0d70c89 0x6a440447018cae 0x13fc5ae84fc8353))) (q (q (w 0x2eae20085949753 0xd125d6c3f90af9 0x2a7a019c033016e 0x10c205bc49b01ae) (w 0x202254fc49b15ca 0x26bc56a438b8716 0x2c062028b00975f 0x2ec623f840515bd)) (q (w 0x13d25d9c301112d 0x20d20edc1db03be 0x13143ee81df81ae 0x25dc45882fb0f42) (w 0x1f725dac53711be 0x1a1c4188913173a 0x1e8417d82c30642 0x14dc29d88b10bda)))) (q (q (q (w 0x20340d487b50436 0x82444b480d976a 0x20364068808976b 0x195a5dbc4451011) (w 0x1f725dcc2b3057e 0x2edc3f58441016e 0x20240d487b50436 0x15923eec80d1022)) (q (w 0x63c41888ab06ea 0x1a2415982bf019e 0x243441a88950d0e 0x86c3e4852d064a) (w 0x6a43da838b0ffe 0x13fc3d087f70496 0x14d42d581b3051a 0x1f743da83030a72))) (q (q (w 0x6a4404880d1022 0x934127875a8a5b 0x1d6e0328a888a73 0x86c294818b0606) (w 0x1e241c587ff0f6a 0x225a1c5c52d0352 0x2eb23c4c2b7058e 0x22a23d0c5350a6e)) (q (w 0x15f417d849307be 0x1e843f585ed0bd6 0x14b4123838b1022 0x72c29b853b038a) (w 0x6a43da821b0a6a 0x71617d8af48353 0x15fa0e5c8c31739 0x6a60d485350a6e))))))) (q (q (q (q (q (q (w 0x2b9442987030bcd 0x91e24d80d70606 0x2a7c429850d11c1 0xc0c123849b15ca) (w 0x554132438b81ae 0x14b635186ee8a1b 0x1bac40c858f0a1d 0x126c5b687250d7a)) (q (w 0x13cc4a783788a6b 0x14ee37f83268a6f 0x1c0a351c9b70c39 0x2c3c37fc84f10a6) (w 0x97a381c30301ae 0x234c0d747a182ba 0x1241b947b5864e 0x1f2602e87708093))) (q (q (w 0x5ea3eec7710ca1 0xac413040318062 0x1fde24d8b6e8fd7 0x13ca3ffc2fb0ef9) (w 0x97a0b3c4f702ce 0x157c2f04809849a 0xd6c524480d893a 0x12cc21f84dc9023)) (q (w 0x17fc37944dd8902 0x56411081ae8de7 0xfae35a83ea912b 0xf8c1c083a109ad) (w 0x15c2fc865e8d6b 0x299a2fcc22900ba 0x1941c0465f85fe 0x19440c489289153)))) (q (q (q (w 0x34406a86029187 0xf401d898291c3 0x182c31e403b81ae 0xbfc32a403d8326) (w 0x3144ac494f860a 0x299e2c4851092b3 0x24a21f3c46707cd 0x82428840db81b6)) (q (w 0x3540724b0f8402 0x12e4574405580aa 0x25c618a897096db 0x28125b7c3030bc5) (w 0x1e9a53aca7505ce 0x5841324bad96e2 0xc644bb4bb7857e 0x94432a4bbb8aee))) (q (q (w 0x148e2b68522977b 0x57412581570c6d 0x14604880508c6f 0x20225dfc5691401) (w 0xbec5b848098576 0x2f0e5a787a49783 0x28325e2c31516e1 0x151c44882b10a1a)) (q (w 0x55c16582648a1b 0x2f262b485ec978f 0x14721d1c3a30a85 0x2f362758bcb8ad2) (w 0x1661b1805906f9 0x6ba28ac18b0a29 0x165c27e4bcf83ba 0x2f4e2bb88de97a3))))) (q (q (q (q (w 0xc3a471c0d911c5 0x6a40e7430f8352 0x21760d4885c839f 0x24b2493c1a9124d) (w 0x6a4179492d8352 0x250e0d4894285e7 0x27124a0c1a91281 0x6a44ea49c58352)) (q (w 0x21be0d4886e93ab 0x27fa4fec1a913f9 0x6a447249ff8352 0x283e0d48a0e91cb) (w 0x7a2006c1a90019 0x6a411d41e98352 0x4e0d480128477 0x28b200bc1a9002d))) (q (q (w 0x6a45364a2d8352 0x277e0d489de94db 0x294a54dc1a91535 0x6a43734a538352) (w 0x2ab60d48aac8dcf 0x16a11ec1a90479 0x6a44dc405b8352 0x247e0d4891e9373)) (q (w 0x22225b1c1a916c5 0x6a45ac48898352 0x20860d4882096b3 0x2e625bdc1a916f5) (w 0x6a449a4b998352 0x6a60d48b86926b 0x1e443d389710f39 0x1dd45e6876892e3)))) (q (q (q (w 0x1aba5c3c14f0eca 0xc0432a46af801a 0x12965ad84a497ab 0x1a5a5ebc13915d1) (w 0x4c3544bd9802e 0x1d125edc00d002e 0x1aba5eec1330276 0x2d32357c0170026)) (q (w 0x5c33f4b4d82da 0x10445074bdf801a 0x2f8e18c8ae697c3 0x13a427a4be591ca) (w 0x2fa618c81ce97cf 0x2f625f5c079006d 0x19525ecc00d0026 0x1cea5f6c2b3057e))) (q (q (w 0x53413a4bef8592 0xc645514bf182a2 0x2f965f288609547 0x29a5f9c171166d) (w 0x8e40e74bf58126 0x3d40e74bf7845e 0xbcc08e811700fa 0x12fc2638a1497f3)) (q (w 0x5c0098018942b 0x131c5c94bfb801a 0x12e45f24bfd897e 0xafc0b0825e97ff) (w 0x2f7e0098bde9803 0x238c601c2010325 0x8dc42e4a85950a 0xb6444489fc980b)))))) (q (q (q (q (q (w 0x77412f488985d2 0x30261f684e0980f 0x2a1c5e8c54717a1 0x303611e83349817) (w 0x259a5becb7d0a3d 0x18c39a496782da 0x30462b6851c981f 0x1e560e789190f29)) (q (w 0x1bf243ac87515a9 0x12dc6044c13896e 0x16ec2a686fc982b 0x12fc37e4c178bb6) (w 0x306e02187cc9833 0x9e412a816b039d 0x2c1a60ec94304e6 0x8142f14c1f8a82))) (q (q (w 0x25764ae80e69843 0x2ba2537ca6f01cd 0x85c5b14ae9827e 0x308e2dc875d11be) (w 0x1bf254cca99141d 0x3062612c4ab096a 0x15c44964c19898e 0x3042613c9c505ce)) (q (w 0x16f449ac1cf126a 0x2e941414c298b2e 0x1b0c35f867b0dda 0x124c5f04ba58d96) (w 0xbec2ae8ba497c3 0x3925d2c75d11be 0x21dc5ce4c2b80ae 0x157429048779056)))) (q (q (q (w 0x12841b28aca985b 0x26f64de89ee985f 0x6fa4f7c1830509 0x30c614281bf8402) (w 0x20aa379c6f30a85 0x25344154c338562 0xb0c61bc843186b 0x2c8625c8b209873)) (q (w 0x6fa61dc0f70229 0x6da0dfc285059a 0x20aa61ec14d029e 0x210a0dfcb9d037e) (w 0xd6c6164c3f8c3a 0x11d424186fc985b 0x310e1e786fc9883 0x73a59ec24b1679))) (q (q (w 0xbf45ea4c458a9e 0x2a1c2cb894a97ab 0x312611681e8988f 0x242a625c94d1085) (w 0xfa41bf490b85f6 0x313e17985d6989b 0xcca628c14d1295 0x4ec4448339180a)) (q (w 0x18de0ad86369113 0xc3a0f4c20f03d1 0x131c46f4afd95fa 0xf5c3ae4c058ade) (w 0x1e42629c5b90bda 0x2ad45454c558bf6 0xd6c0c189c09517 0x574625888e956b))))) (q (q (q (q (w 0x315e22b86ae9897 0x1ade13288b30d6d 0xc3a459c63704c5 0x165c2eb4c598a9e) (w 0x317612e829098b7 0x25340724c5f8b4a 0xba41728b5c98c3 0x22025aec4fd09fe)) (q (w 0x25c0e7488198b2 0x2dc462c857e812f 0x217262cc91f0ad2 0x15dc4bb4c6385d2) (w 0x319612e82928aef 0x22ac4154c678342 0xba4187857698d3 0x2174606457793fe))) (q (q (w 0x3126624833498d7 0x8f2636c94d04c9 0x90c2c34c6f90ca 0x31ce14885a498e3) (w 0x15b42b58395039d 0x165c2dd85bd06e2 0x21aa63ac54d0a9e 0xc746394c778aba)) (q (w 0x15a42b5867098f3 0x31ee18b81ce8ce3 0x15fa63acc750bad 0x26ea63ec54f03ce) (w 0x8342bf49bb846a 0x2f9e2938be698ff 0x31fa640c5730af9 0x22144b44215842a)))) (q (q (q (w 0x25a618188cf0646 0x2ea65d481e509fd 0x2fa263fc1831859 0xd843074be9862e) (w 0x320e25b84da8c1f 0x123e2a9848f0ba5 0x314c5b38c570bad 0xc9c17d82b10eba)) (q (w 0x271a62bc5b9064a 0x12fc5ed49c785f6 0xbd615082f4990b 0x140a44ec5ad1139) (w 0x114c07741eb83d6 0x97e0ab825e81df 0x1dca229c43f1761 0x4e45b647738a4e))) (q (q (w 0x137609a84dc96db 0x24aa5d8c15318a1 0x250c3ca492b8882 0x30765f88c1c8f2b) (w 0x2a1253ac31514e9 0x1c0784a858006 0x167c21184fb15c6 0x1234139859b0bb2)) (q (w 0x9ce17880c704f2 0x309a4adc52512b5 0x2f4c5b14ae385d6 0x1945964bd38eba) (w 0xbec2498b60965b 0x309e2dc8b7113ce 0x3112628c3cb0a35 0x31162eb85db0b7a)))))))) (q (q (q (q (q (q (q (w 0x18c0744c8785e6 0x31c61fc8c709913 0x1cd2609c4ad1825 0x2f8c6434c8b9912) (w 0x144e5498512991b 0x73a462c8c50c39 0x16444b74c8f8ae6 0x257243ac0d710ea)) (q (w 0xe54507495d80c2 0x124c46f856f0ae2 0x2dc41088bcc941f 0x13ac2ba83709923) (w 0xfbe1f784e09927 0x138609a8c1309c1 0x32561928b610d0d 0x272e47289cb039d))) (q (q (w 0x53c0a98bcb0ee9 0x6ec5cf8b989797 0xd220ddc1c90ada 0x2e660098017001a) (w 0xc4c2f08a4b11b1 0x1b6c3948b570a66 0x20522f0c3410b16 0x292e3f888d99352)) (q (w 0x25ee032815d12f5 0x57445586df0d6d 0x212642480e28d6f 0x21225cfcad904c5) (w 0x38a424c40101a2 0x59436c4827904e 0x1e0236ccbb704ca 0x1d4c4284bb79352)))) (q (q (q (w 0x2d7a272c4e509be 0x21462d185471706 0x325e23b848917bd 0x229e05f8409114d) (w 0x25c6249849b12e1 0x2bc264cc81f01c5 0x15dc4304c9b891a 0x4b404989fe8aef)) (q (w 0x1ce62468738993b 0x4725dac3c71769 0xce264fc079018a 0x1bf20f4c33303d2) (w 0x73a19cc4770912 0x12245fd420f841e 0x19525fdc48d08ee 0x1952650c2b5058a))) (q (q (w 0x2f4a651c2b90596 0xc925e9c5b90972 0x10043204ca5843e 0x32a663f887e994f) (w 0x264a655c7f70c8a 0x26a43db4993817e 0x18744188b3d195b 0x329a657c0d71086)) (q (w 0x2d84322842d0612 0x329e06b8613105a 0x126c3fb8c2d10fd 0xa1459e81830f5a) (w 0x1874418882d10b2 0x92c06b8caf1086 0x1dbc5e98814985b 0x20525e9c47f1352))))) (q (q (q (q (w 0x32be5ce82fb16e2 0x12fc5c987eb16cd 0x32c63f8875d18a6 0x135c1b183a106f5) (w 0x225c31f83e30326 0x32ce24a84990ca2 0xafc13281d3064d 0xec659870e996b)) (q (w 0x194431f81930002 0x203a01dc0d70c26 0x141c65a803b16e2 0xbec12580d7050a) (w 0x32c45ce830105fa 0x1b6c5ce82fb0496 0x20c441686a10d1e 0x188c31286271156))) (q (q (w 0x684421861f0c3a 0x2e720c9cc2d17a6 0x38c30e88311782 0x35c61681930f76) (w 0x20c459e8cae8327 0x21646554bd38c3a 0x30b624d80d7105a 0xbec43187eb1891)) (q (w 0x18744558831173a 0xc7412588430c3e 0x255c23f876f0992 0x210c616861c9893) (w 0x312662487ed1957 0xbec07188331739 0x20542bb833918a6 0x64c4ab876f1892)))) (q (q (q (w 0x75401d419381ae 0xa0c1438a5704a2 0x1b6c31186a1105a 0x18744188a2b0c4e) (w 0x315c5e080d701c6 0x1894616868f0f4e 0x1e443cc80e30c3a 0x1e8c3cf89571352)) (q (w 0x35c28381a10326 0x19e43128b2c8077 0x2f4c07141938f16 0xa442d280d70f6e) (w 0xb6411e4bc18076 0x218c0f4833705b3 0xc740c98b9d05f6 0x64e3b7847f0992))) (q (q (w 0xc1c21684011165 0xa140c486130936 0x314c19c41e98496 0xbec0f488150aee) (w 0x22ac418882d173a 0x201c06b861f0c3a 0x64c3f680e30ede 0xec06b878b0526)) (q (w 0xa4e4d481939782 0x1e046558c590f1d 0x21443f245778ea2 0x126c29981e89167) (w 0x214642887fa8a67 0x56c3fa870f0ca1 0x98c4e0829902ae 0x124c218835b04c2)))))) (q (q (q (q (q (w 0x22cc29988510eba 0xa1417d81830402 0x20b442c811f173a 0x187c30e88ab1062) (w 0x35c3098577165a 0x64c5e0824b0076 0x31cc3d141938526 0x1392149c03b0326)) (q (w 0x1396222847f0276 0x2d8417d8c2d1759 0x1874272879912e2 0x1ddc149831d165a) (w 0x141c01d81930f46 0x64e1cb88968077 0xd0a149c48d189d 0xd4c1ca8013002e))) (q (q (w 0xd1c21144e586ae 0x4c0068a53002e 0xd042154533872a 0xf1c531433f867e) (w 0xd06218887f0e1e 0xf1e02b83631051 0xf1a2bbc6190db5 0x82418943c781aa)) (q (w 0xc4e1a0887f085a 0x12342dd8407128d 0x5740ab81448683 0x329c01f87f6828b) (w 0x126c06b882d0c8a 0x214624d88fa8c33 0x2cf45728675117d 0xc4a43fc49b0606)))) (q (q (q (w 0x326a189c82d10b2 0x22ce24682eb18ea 0x29f2189c3130d71 0x22fe193832305fe) (w 0x516309824b0289 0x23ee23b84890d5d 0xd64017802b0151 0x10b61ff842c8153)) (q (w 0x10045204947893e 0x27060988bf892e3 0x2d5c26a88b71479 0xc240c288f4947b) (w 0x16f42a78c6a9483 0x2d42529c5d70bb6 0x22ac08f4a6386b2 0x2f0661a80e2975b))) (q (q (w 0x22ac416885304c1 0x2f4e071861f0c3a 0x2fe6246813314a5 0x272a215c58f0855) (w 0xb941778c5b0a46 0x2c605885028a47 0x226a624c31715ed 0x305e1728339182e)) (q (w 0x2f8c19c8c49039d 0x99c5358c1917ca 0x117c2914be58ede 0x191436d8183099e) (w 0x194073861d0c4e 0x133e06b83df0796 0x6a6174830f0351 0x54c1ca84070b41))))) (q (q (q (q (w 0x6a4440452382a2 0xd1c06584229103 0xe5400b800d0026 0x96a2a9c55309ca) (w 0x2e62d084230172 0xc662dc831916c5 0x92c0ae8b0317cd 0x8042b286189607)) (q (w 0x20c43228b6106ea 0x38c30f861d1156 0xb2c15c80d71092 0x1e1c39d8783186e) (w 0x92c213878f1336 0x2b6408f42cb8c26 0x2d8256cc7f30c33 0x22ac418882d03d2))) (q (q (w 0x126c071861f0c3a 0x18643fd87f503d3 0xb2e12582cb01ae 0x1d443b28b030ed1) (w 0xbac5788a530a7a 0xb2c24688b30266 0x15fc1e7800c8597 0xba4196817b0b0e)) (q (w 0x13f4282859713c2 0x11dc24485a3082a 0xb2c5af85470b4a 0x2c0c4e987a08597) (w 0x31b4074432d8496 0x2bca3d0c2c10ecb 0x35c41347f5891a 0xdfa4e9c3611167)))) (q (q (q (w 0x92c56e47138e26 0x302c2dd84e495bb 0x2a3c2724af1950e 0x2b1c55f856b082a) (w 0x144a547c5a30a8e 0x144e4b782850b1e 0x7a24b7c9ef0a3d 0x18c39b41e981ae)) (q (w 0x124c2c98ba48e6f 0x62c41785290a26 0x1d445f0482f86c2 0x29ac2dc882f13a6) (w 0x309c2fb482f81ae 0x32124f7c0d70f0a 0x2bce3ae8b7118a6 0x92454684071145))) (q (q (w 0x2d841418493141e 0x18744188af305f6 0x16e44f7806501ce 0x228e06b8a6b04ce) (w 0x168c13584150a09 0x16e45a7854713c2 0x54c591876884d7 0x9ae13585a48ed3)) (q (w 0x9ae135882f1145 0x144e43a85930a25 0x10722fdc8a10bf5 0xc4211482f8b32) (w 0x12ac4f340318a06 0x21d60c585668957 0x294a4f7c4c717c5 0x283e3b7831d10c6))))))) (q (q (q (q (q (q (w 0x9440d281a30e11 0x128424f831f0b22 0x2d843478283050e 0x187431286df1062) (w 0xc0c06b80e30c3e 0x57c1a784f6834b 0x27fc62244f78a56 0x294e1758bf88e13)) (q (w 0x2e4a579c31515ed 0x73a581c4770912 0x16f44b38bf71692 0x14ca2dec5470b2e) (w 0x259e35988550a9a 0x298e23f8adf14c5 0x2ec454385bd15e1 0x144e06b85128b7b))) (q (q (w 0xd842894b498316 0x2d40654ba58316 0x25e64bc8b2c9763 0x2c9a3d0c15d0f41) (w 0x16944488b5f0b2e 0x298a593c547150e 0x2b3c2eb854d0b32 0x3c42cc8b5094c7)) (q (w 0x9b40648acf0bae 0x2f9e1f68c8297c3 0x2f824b3c47f12ce 0x2ce45a84be188fe) (w 0x154e23f84e50aa6 0x4c59cc395068d 0x229c4ac8599091e 0x11fc272855316a2)))) (q (q (q (w 0x138e1f684e2891f 0x20c4416835b175d 0x39c0c1861d0a42 0x272a2a9c0d7076a) (w 0x14a45d248a785de 0x2bdc4f78c7a92b3 0x2d4617d8b7293df 0x32825b9c4c71909)) (q (w 0xbbc4e58b9503f2 0xf8422f84630cb2 0x272e26a84d116ae 0x135a5d2cca11729) (w 0xc925fcc3e308d2 0x309e1808c0b843a 0x2fe432c8ba5974a 0x1d344e58499092a))) (q (q (w 0x6ba622c80f0eea 0x17c27c83810a8a 0xd3402c860102be 0xc1460540598cb2) (w 0x2ac0f8802680bf 0x22442cb8b5c804f 0x108a0f8c547150e 0x73a27cca0d04de)) (q (w 0x20bc2eb4545846a 0x194e3298470905f 0x21644168b8b09a9 0xb141108326941b) (w 0x17d62fa8694858b 0x36a34acca304c1 0x256c3fe40db81b2 0x81430d4b5d8a62))))) (q (q (q (q (w 0x2d744ad85670c9e 0x159e10d8586840b 0xdfc1bc80210679 0xd6c214896e8043) (w 0x10a65c6858486f3 0xeb61d683a909f9 0x328230dc361127d 0x7ac018464f8c02)) (q (w 0x7ae09d87788063 0x252249fc0d71679 0x36c1a84949880e 0xbf45ea86510c02) (w 0xd4602e89fa81b7 0xbd62b78c7d05e9 0x20b44db85df0861 0x147402789068bbf))) (q (q (w 0x25f4300495b8a36 0x25be1d885d88c03 0x7360e681c9114d 0x25f60bc83570a05) (w 0x205430885b90659 0x1e8c43a860f0de2 0x1fb43fc878b1002 0x220424985ee865b)) (q (w 0x1de43a885b9104e 0x1de41b082cb01ae 0xb2e3c0878b0f0a 0x92c4ac80d715b1) (w 0x25643bb42cb8596 0xcb2165c2cb0f3a 0x1972165c2cb18f2 0x2152196c2290bfe)))) (q (q (q (w 0x26a43c5460f891a 0x26de165895910eb 0xb2c4db89a91001 0x1e2c2938b488597) (w 0x1e3a4dbc3610ff2 0x35c54f49fb84d6 0xd843c089fb153f 0x14a45a44ad98bf6)) (q (w 0xd8416589b715b2 0x2b9442c863895b3 0x228c07388050c3a 0x1f9c2fd880101ae) (w 0xb2c3c2880100ca 0x2b94553463995b2 0x228e24d80d70716 0x2002553c2ff112d))) (q (q (w 0x2f844b349b7936e 0xb2c4db8445137e 0x18e601d82cb8c72 0x16140af821b14b5) (w 0x19406b84cf0626 0x305c40a856b0936 0x1dbc3e58507178a 0x57e3c587f90a56)) (q (w 0x2164191889d1105 0xc0c36d86cf0d22 0x290c1bb88948627 0x20b442c864711de) (w 0x1a2c34885e107c2 0x22dc26a8b570d0e 0x229c0fc83131396 0x162189c49b0a56)))))) (q (q (q (q (q (w 0x1a7c06c8ba50efa 0x1a4432586df10b2 0x1b4436786d3109a 0xce426883bb0db6) (w 0x171c181831308be 0x14ac3b788070f96 0x205424d866f0e92 0x141c0af87b717ca)) (q (w 0xb2c31c878b0ff2 0x32ac16540598fda 0x15b458188a681b3 0x19418185530ad6) (w 0xec06c87630f02 0xbec2a940d98596 0x292c2b48b7100ca 0x1b6c622415f8f02))) (q (q (w 0x39c31286270d1e 0x9ac4fd806501ae 0x19bc30980d902be 0x36616580590076) (w 0xea0afc3030f1d 0xb2c02c80d90bf6 0x69206cc9a900b3 0x7e43c587f90f96)) (q (w 0x1edc23f876f114e 0x69601d8be5102a 0x69415882950ed5 0x11fc06c82cb0076) (w 0xb9450741a580b2 0x1324165803b034a 0x16606c805908fe 0x3662db83070bc9)))) (q (q (q (w 0x696202843f0869 0x230a135c56b1401 0xefc21542cb830a 0x63c4de43138b6a) (w 0x25fc28d43778612 0xb5411e442b8a3a 0x133e4e489d513fa 0x168218dc2170635)) (q (w 0x2aba2dac15102a6 0xba42ed45e185d2 0x263c0fd81ae85d3 0x160a2f2c15d00ca) (w 0x4c1b945fb87a6 0x19453c46398796 0x25223b1cbf90c97 0xda428d476b88f2))) (q (q (w 0x58c27a489d8aea 0x88416387b482c7 0xb1c15b8b068f6b 0x39c04f84d49187) (w 0x35c5b0861d0d9e 0xe0c64c83e691df 0x87c32b88ef0932 0xc8c19282c7056e)) (q (w 0x35c42080d715a2 0x2b4c510865087cf 0x2efc0278bcc9083 0x139423e841c91df) (w 0x97e166825e9293 0x259e0bc89e91309 0xe0a152c2a505ed 0x31c44f42f788c2))))) (q (q (q (q (w 0xd141a38434913f 0x1b2c228820492ff 0x1b7c41688b5005a 0x1c4c30f861d077e) (w 0x13a4283882901ce 0x2e42228c3610a4a 0x1b2a4c7c3850752 0x1874455882d10b6)) (q (w 0x16024dbc0e30c3e 0xa43bf49bd8ab6 0x272e1208c3c9393 0x54c0a7801116f9) (w 0x11be1d2846e93d3 0x148a156c2ad0945 0x53427f44a38b7e 0x5344f9452382a6))) (q (q (w 0x157c156415382a6 0xf161e2889693e7 0x4b41ea83db16f1 0x27f61e5837293f7) (w 0x3a24a7ca9d129d 0x280607187c98f92 0x9da507c35d0861 0x128a4b6c75512da)) (q (w 0x269a251c38f0712 0xeac26f4a4b8962 0xb0c164896c94f3 0x53400881510562) (w 0x54623984de829b 0x2c2a44fc481113d 0x10824b6c24b0586 0x10fc20e4aaf8882)))) (q (q (q (w 0x118424c889695b3 0x12042114b0388ce 0x2d26254804c960f 0xb441118bcf0b95) (w 0x29f45ea832496bb 0x1a3c5ca82b7058e 0x19406b80e70c4a 0x22c4450878f0f76)) (q (w 0x165c1d7896e96e3 0x1a2441b85d092df 0x7f417e8b0296f3 0xc9c19184d709aa) (w 0x1b744168ad49607 0x22c43d34b7d86c2 0x16b44684b8b902a 0x2b4424c8658971b))) (q (q (w 0xb2443c8b950ec6 0x1a3c36d8c45102e 0x35c07386250c4e 0x1f44407828b0f76) (w 0x1fc42d2810300ca 0x1e3c22087e3088a 0x12641ae88288ec7 0xf8c23384d69723)) (q (w 0x1b6c5c88659178b 0x39c5b8862715a2 0x203c33780d7102e 0x1f8c22287f10fa2) (w 0x1943b1874d0882 0xda413547638f1e 0x7940f781468fa3 0x1d8c2d141ef8382)))))))))) (q (q (q (q (q (q (w 0x1d8e40a8b8b0f4e 0x25e222cc4590b41 0xb0c3b249798496 0x35c63088e896e3) (w 0xfa44d0899c91d3 0x1f8c06b8b9e9343 0x2e2e0aa824b1226 0x2e7e24c83e10ccd)) (q (w 0x644462c8c501cd 0x10145574bcf80ae 0x1d8c5c58814955f 0x198e03286628ec7) (w 0x2e2e24584790019 0x245238bc3690e2d 0x11f458f491589d2 0x2a862048aa0963f))) (q (q (w 0xcf25f0cc310505 0x57448a433d8732 0x245625e84e48733 0x24325f2c479083d) (w 0x305e1818c0b8496 0xe3c2484c318592 0x126c51f4c45870a 0x192e32584d4947f)) (q (w 0x20b422a89dd0861 0xd4c589445581ae 0x149406b8aca93bb 0xec3ce870d09d2) (w 0x1d744bb84930aba 0x1e6c48987970f4a 0xc663aa83189597 0x1e9418c8c0511f5)))) (q (q (q (w 0x2b2e5e183199596 0x314c57e82f513c1 0x1d54565848d11f6 0xbd618c87a50b72) (w 0x1b8a18cc217039d 0x228c3c848fb8dae 0x117c5284acb851e 0xbd43d3849b164e)) (q (w 0x2bf63d280590eee 0x2bf401d8acb0f39 0xbd43d387a50b4a 0xbd4489879685eb) (w 0x1e961fb812285eb 0x3222565ca710af1 0x25fa4b0c3e912c2 0x10ee21d80df01ba))) (q (q (w 0x1a724bfc0070195 0x3c464d4afd9762 0x1014246841d15be 0x1bac49d4b138882) (w 0x11043cb46eb8cf6 0x2ec64d487989277 0x23b419a42f585ea 0x16140f9831891db)) (q (w 0xdc20f9c2a10b0e 0x271419a431993c6 0x29d62628a7493c7 0x1e8a5e1c9130f45) (w 0xbec18c4c498b46 0x25643ce85690aa6 0x1e5c147877700ca 0x1e8c2d287a31786))))) (q (q (q (q (w 0x1ca43758724989f 0x255c3d146eb8bc6 0x1bfe37f882498af 0x30b462cc61d1315) (w 0x1e5c06b89590f3a 0x312462787a70882 0x1dde62b87770f46 0x258a624c3e9144d)) (q (w 0x8cc4e2496387d2 0x313e493813313aa 0x315e24d80d70dfd 0x146c28e804f122d) (w 0x1e8c3bb8bb0922f 0x8cc4ff8c6e8eef 0x44e07a81129763 0x31ae2728549157d))) (q (q (w 0xdca636cc9909ad 0x24a23e1c7c3167e 0x241a59fc05d00ae 0x10d2637cbbf11de) (w 0x1b6a639c441080a 0x206c44b4c7595c2 0x4dc04980269037 0x9145cb40278462)) (q (w 0x15bc26088de972f 0x12741f084cc98f3 0x10e61b7843898f7 0x2c643a780b50689) (w 0x37c21c40b598e6 0x3f607e87c68873 0x30ea007c00f12fd 0x24f451e497f88f2)))) (q (q (q (w 0x3fe07f87c69877 0x24da055c0910155 0x8c6118823b138a 0x19f211dc357148d) (w 0x10142208adf016a 0x10ce21985f2816b 0x2832189c3bd0625 0x79c10743bd8936)) (q (w 0x141c10241e78542 0xe141e589bc840b 0x1b9c11789230376 0xa342d483710b3a) (w 0x241c1e888468377 0xd5403d83b8841f 0xf4620788d480f7 0x13f2207c1770aad))) (q (q (w 0x89c4d6455789ca 0x7f41ce88968f8f 0x288419383230ba2 0x1564174484795a6) (w 0x28cc02a892885d3 0x13542308b8e80ab 0x225a2accb5709a2 0x300c14248d5978a)) (q (w 0x7642e549078506 0x2a92190c2c70642 0x1bf2104c8250412 0x2ff2491c47308fa) (w 0x96407e49378972 0x966064896681fb 0x27ea205c40b1691 0x14a430d4967898e)))))) (q (q (q (q (q (w 0x7ce0f381f28c37 0x30ba380c5310e01 0xec44c749bd8abe 0x27ee1ae8b9e931f) (w 0xe62331c5290cc5 0x4f411843998a4e 0xcfe19f870e8463 0x176a387c22712b9)) (q (w 0x35c45744f989f2 0xe6e1cd86c6915f 0x2e9a363c0d3179d 0x1a0c420495d9156) (w 0x1a0e34188469083 0x892255c5bf0955 0x83428e4225858e 0x27b2106c5971232))) (q (q (w 0x112c2e648478382 0x2cfc07449ed8b62 0x28ce0e984f4941b 0xa0a566cacd0255) (w 0x278214dc29b0532 0x9aa569c5471416 0x13ac484801306da 0x12042228b2084d7)) (q (w 0xc0c3988b6e9643 0x9ec19082ca8e63 0x94e12982510b1a 0xb2e2598a7913b1) (w 0xa1a1f2c4af07c9 0x184c181828304a6 0xdfc19e837c84a7 0x5462568150867b)))) (q (q (q (w 0x19435ccb610d71 0x137a4ecc30301ae 0x324c63744df8902 0x2d265d6867294f3) (w 0xcf25c7c5a705e9 0x1b6c1de433d8bea 0x204a1dec61d0c4e 0x9f406d45f59352)) (q (w 0xc662b4831881b7 0x2e7e2df84bf0bdd 0x29822fac5f50fdd 0x2de41934a61891a) (w 0x2de611082c70a82 0x7d60fa83b70ab5 0x2912104c49b0411 0x126c38143b7862a))) (q (q (w 0xadc1288b0a8ab7 0x20c44168bae948b 0x2ebe1aa8424975b 0x15125e7c72916dd) (w 0x12cc26d4545847e 0x2ff6181832289b7 0x300e1f0835d11b9 0x2d8410d86cf0851)) (q (w 0xc6424982fb192a 0x156c3d38a8d0ad2 0x26a43cc82f50f2e 0x168c22087770f22) (w 0x2f0c2ad87968853 0x1e4417a89a90f32 0xd7c4a24bc38eee 0x22d4102494587c2))))) (q (w 0x10045be469b8d36 0xdf41a88b3f02ce 0x1e7c355869b0c36 0x14944a284e90f26) (w 0xb3c9a90f32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(7,98966516703367),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,99143871166988698312605766),(18,15680038727219794739205),(19,62871669760841434258440337),(20,1026920227353051177),(22,13134644787616005505101),(24,4787215711312213245700122248380584),(25,7342691439533838475398),(29,139103724535895),(30,262474118076930293647676858374),(35,6494006103054195196039),(36,126457663250575),(38,999917878962176135),(40,7305658333200229924999),(42,14647975850254233051154),(44,139103523110999),(45,1148548760823152785),(47,1441221704109383721),(55,11275468937),(56,1612349146651205673),(59,15385147562957692182545),(61,8707854109071897665669),(69,1139534415279980692),(75,837764099563708551),(84,68916446482411162749247630),(85,7674638256168252833927),(87,62871706577752443885592712),(88,584376917884796147473245946020),(89,15237379927543069720595),(90,1121518367771648162),(91,572010484829003824),(92,75566202645143020033753268),(108,210015244501051),(109,421967749342211455522532582618571519180804),(118,125358822563987),(119,1270067325613342747),(120,130307430326404),(126,118210050556051),(127,986406527840714899),(137,6936818032816577216652),(141,8228238752157111845004),(143,1387164214124494889),(145,936844940499099788),(162,51509734987502575367690101888523583492),(163,1144044063160664238),(164,139103322087600),(165,139103322169492),(166,89618586804285),(168,123709756735648),(169,139103590449315),(175,1144006668691431464),(177,107598382910851810972770309),(179,26675181569090436933145956385297419548589755498548),(180,15839133777),(186,828761848849604741),(189,810742502202318980),(190,1026919682631073957),(191,1026915284316102788),(192,1026919682362613892),(201,507587455961990950708201242668),(206,95668787273862),(207,126455515504774),(210,123709958054086),(211,108211847831768195333365839),(212,1148557006153949346),(213,1337625720956297257),(221,41875732776545441840859784664675795101),(223,51513832130822087532393477757483761686),(226,140203706294335),(229,391848905870377013),(230,139102986395829),(231,102266259734690),(237,13134550210374361653293),(239,5838979125),(241,126034501461787381667758092),(243,105016045478050),(244,4685950429614880235561),(245,1013402285940146216),(247,139653413183653),(248,1139536614571647144),(249,114362028630178),(250,138554371768461),(257,170427658133519),(258,7261414630130764430353781572075586),(260,14093884498192760496175),(261,128452426897000134244352014),(262,77078282337941328869294242),(263,9408965495159814340742),(266,15839125671),(274,1441220604597739537),(280,66498041319243261519470732),(285,1031445275376517253),(286,106115355779234),(291,572017632325853249),(297,63144820938417884861338469122250555396),(300,125906430894213),(301,102266662445202),(303,11363757328498919055401),(307,17114833101),(309,1040457422635303047),(313,139100570427549),(318,1396172513696170031),(329,1139548156356477085),(333,170428396429334),(334,155039394127890),(335,126035017979635242799349786),(338,9298023808193461977243),(341,124258908332187),(342,262472306053458114634320543810),(354,1441187617906696221),(357,1013428677844246688),(361,307041168527758110209454997532),(364,1139516821281841314),(372,1139531665762689197),(375,139102986346669),(377,1139514621251829917),(378,136901278269492),(379,1010196854899879905402200621122),(380,1135011022027219100),(389,68916889231285583149793437),(391,1148524020670759074),(393,108211478896886720404004943),(396,140204444541118),(397,1144045709878091962),(400,114859759342613973703311405),(406,32038674262801896899411984),(412,139104865722574),(413,80273342496835),(414,6652887871751647589935397692555268),(415,14648255077280829849604),(416,139103120875677),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,1477237859160735749),(428,125358017388676),(435,1648386740299874350),(440,136905171460322),(441,126457663250566),(442,1387164214124494853),(443,38387896273771601955954735),(444,93700274433761563279679538),(449,15053020595190753755202),(451,923326993851793540),(453,4686022490508124414017),(454,932334193106534532),(456,9224389965831766179986),(457,986377388634980484),(458,119860593524899),(460,3800484180133484576809),(461,307041169708493862060008423452),(465,1639370194458026028),(467,810733703222796349),(470,125909249695949),(474,34087410778120),(475,140203236507841),(478,1265581320789745743),(482,2150170653798176453410861072367660),(483,6308945927),(488,1017933924859789459),(498,1013430876934693071),(499,309517049934625056153391317009),(501,262472305868950137102397882384),(503,8302034753246746378385),(513,1801489334743490578),(517,1013430327178879111),(518,1035946675980648595),(519,8449626711987857039533),(520,17114808495),(532,136904701280308),(533,1071983720075215016),(534,1540282755714834454),(537,77078245444445487419154622),(540,1040450275608510599),(541,8523395679932774629508),(550,1585320401255948368),(551,1270066224088440850),(552,311998672632262977016006098952),(553,139103322169477),(554,1860113654864396375),(556,76776087722477128122843314),(567,269902968640626434001976442908),(573,1139547059999326365),(578,1013431975707672733),(583,76473007712840831697797300),(593,17114554531),(594,2150173131189928839054456693186604),(595,311992929939422362203222278210),(597,140203236532443),(615,8301904129064598519968),(617,106115624304785),(621,1013430876934693072),(622,123709488234653),(623,1013431976445870237),(624,9150598491436335333533),(625,123709555335328),(626,125908712800453),(630,15436906723),(632,9408956492909435797708),(635,1603336999258103813),(636,76473265985273361249894581),(646,11364333886019655467061),(647,13208364209916567371863),(649,468430991934406694),(650,13208364209916567142441),(651,193520556802065),(652,3407880),(657,15839568035),(662,1616849446199934984),(665,8412706209390170570900),(666,38388006954236044213231703),(667,32644834507279763107266628),(668,2150190453584401461496005454520324),(669,3579091739246523285552),(673,1639370194458083372),(674,102266460979345),(681,1071983710746165256),(683,1062975421309206734),(684,7139717697535322645810782765695020),(685,572025878663061569),(690,51509735027119074660946957828498800644),(691,15839395889),(699,2892049),(700,1144045712428351662),(714,1878068121400131634),(723,136903694753973),(724,16711868600),(730,16778936483),(734,139103590645929),(738,1144052860663316666),(751,1022576859681883557469633372182),(752,139102986444973),(754,10920940921526195445801),(756,66498484090639526938181777),(762,16912449632),(763,3375126),(764,163422896224259110650398244873),(765,1062963875161890992),(766,3449113),(767,1751958533056086060),(768,1824111785142272006),(769,1842008532686258180),(770,3514711),(771,1878069770264739893),(772,3448840),(773,1769972931565568044),(774,2695176),(775,1139540462593613972),(776,3547445),(777,67),(778,3318031),(780,454892702778335254),(781,1477237308465381417),(784,2629913),(786,3514649),(787,3547417),(790,3318043),(791,1148548762098712766),(792,3416349),(793,3514653),(794,3547421),(795,51510160965148391581751650419803832326),(796,1035947775090065607),(797,3350821),(799,3252519),(800,252559716987521837668862312452),(802,1860038328989302806),(803,3449129),(804,3481897),(805,436900846270488598),(806,1040455773166313607),(807,2150098845719558013830938960642052),(808,1783483730447679532),(809,307041169708493860410606764060),(810,1819512527466643500),(811,1842030525603495980),(812,14942340130748496445506),(813,3252549),(815,1720444884026400827),(817,162734633459748),(819,3579091736498750930966),(820,3121461),(823,16980025501),(824,1076487319165960318),(826,3137847),(829,3547447),(830,136903963369620),(831,756685010740740136),(832,140204712845505),(833,63144820480369490933441471402446692412),(834,1026900988382969956),(840,3547457),(841,864771401797632064),(842,122112871452837652644347933),(843,1134987379439861884),(844,1143994578694602878),(845,6673224751624865988059311284781122),(846,1026939476390346884),(847,3449161),(848,3481929),(849,84931097580054907558871062),(851,963850593599782998),(852,1035908187637710950),(853,14610298737421724516418),(854,1008886589873487968),(855,981897982156111924),(856,657604719426961424),(857,16980336856),(858,12987985065750416695304),(859,126039851738175487900819497),(860,423386197889564680),(862,3449175),(864,2810167),(866,119687567288493311217205314),(867,6912622599),(869,1540287703248683030),(870,20937876497285489741964483696322510914),(875,3514721),(876,6247244631740855199448113017634822),(879,3416421),(880,3121509),(883,6789217068525882196125),(885,38387896273771601955635238),(886,3481959),(889,32947139744644019507281964),(892,7674638256168252850309),(894,136354073264332),(895,4686035996358532907030),(896,4095636594410358423596),(897,572025878461734977),(898,1860053722890649650),(899,77078282130749907755303060),(900,1139531664957227170),(901,139101979811997),(902,1035926876180766772),(903,292768063391186961),(905,468418346409443336),(906,1148541614803321039),(907,8523409190731657134287),(908,1116978477883990077),(911,846776246755033139),(912,7564052382712339865754),(917,4685968442362645954608),(920,572024230267854908),(923,139647641436169),(924,139103053307932),(926,3837359667078345818120),(928,968389378672681031),(935,136904097587350),(937,139102718140621),(939,15053034108739421585474),(941,3837215535395447840806),(942,140204712902846),(943,1148556458747240655),(945,17047003262),(946,32988905897992),(947,3800484180132679155720),(948,140204443983974),(949,17114554525),(950,76170591772475986719899784),(952,218257487486980),(953,13134545706772720951337),(955,12953485364),(958,1720444883154198590),(964,2535563670948496279326200072478766),(970,9408654724793481052317),(976,3726535066004918345736),(978,923334141616988300),(980,15975348776831556067336),(986,37782769078483210838769672),(991,3837138962656239206408),(993,77077507502626044578029774),(994,139102919516317),(995,11806479192864413949969),(996,218271849136151),(998,136349240836228),(999,118209647976595),(1000,127008962699471),(1001,122060220711062),(1006,32038969451239472898433028),(1013,169337474687026),(1018,139104999710877),(1019,1540300898059345990),(1023,1720480069539602523),(1028,1387177408666705956),(1030,14093884496543895789647),(1032,1477290086164463657),(1036,1540287703718486098),(1037,3813571725788089097428966604677465285943738412),(1038,76473782579684604398510133),(1039,2892057),(1040,76473265944715673285705885),(1041,53332622934038),(1042,1720444885033271358),(1043,51682885550102),(1044,423386198426435592),(1045,20670021685),(1046,3383639),(1047,1139531666500911292),(1048,3383607),(1049,2547993),(1050,4161183766),(1051,3416445),(1052,4612235510914550038588),(1053,1589839396126687324),(1054,4612235516962065334364),(1055,4612235513113774637133),(1056,119697677108564913964982318),(1057,2293847),(1058,139103590383780),(1059,1135012671898640540),(1060,6308945939),(1061,423386199231741969),(1062,1589840493758890006),(1063,1544804497485185046),(1064,1855552871975321687),(1065,1540282755446104086),(1066,1139540462862532756),(1067,140204713017564),(1068,3383679),(1069,1387154319325175837),(1070,106115691282594),(1071,13208364209916567396422),(1072,140204712886460),(1073,136350247157824),(1074,139103590383803),(1075,140203706269883),(1076,3579091739248268337174),(1077,4686022494356415168604),(1078,210562987049040),(1079,1148544913472061602),(1080,15034155104),(1081,140204511518913),(1082,15100870696),(1083,47832917049397),(1084,1585335794821480477),(1085,2398355985748044693540),(1086,1013428677844287638),(1087,4685909891719199367190),(1088,1148557006153965730),(1089,1720444884831944769),(1090,3137857),(1091,292768063861080086),(1092,9335065917328412975266),(1093,1139516820744904864),(1094,227053312294950),(1095,20669964324),(1096,139103590645948),(1097,139104060145843),(1098,89464348029149190027550728),(1099,262470492037476332793191841836),(1100,103366442524819),(1101,1139548159443738805),(1102,1148544913740849359),(1103,123709488013469),(1104,16711688373),(1105,572013784035156033),(1106,4686035998008270356542),(1107,1139531664151920802),(1108,1477237857751433257),(1109,3416373),(1110,139102986543292),(1111,6308945958),(1112,16711590057),(1113,6308945990),(1114,3383655),(1115,1585336894333083677),(1116,139104194699472),(1117,9335065933273479381197),(1118,140204712927420),(1119,122113314269300151913250857),(1120,10478313637150787346444),(1121,21104029996757999467943174895263260718),(1122,27490341011464),(1123,4612235510911798231069),(1124,1391681012522254396),(1125,14020097521897922011165),(1126,1396185707835703334),(1127,571992890830897190),(1128,4612235510912603635741),(1129,2629929),(1130,58488567378209362966962027421277470764),(1131,274854729019115366590001463342),(1132,17047494782),(1133,1860056471401144342),(1134,3837359668177857462280),(1135,140204713033950),(1136,1842020080779714564),(1137,170430141284371),(1138,1139514621721690274),(1139,4612235510914415722556),(1140,391846156487131144),(1141,1878069772278399036),(1142,940892767538240884294380634220),(1143,140203236565127),(1144,20804255763),(1145,175930383802416),(1146,170428463489062),(1147,188023401275411),(1148,4686022487209388245054),(1149,2924897),(1150,188572754493532),(1151,3579091739247999860806),(1152,1396185707835727910),(1153,1711437685778513980),(1154,194068164886588),(1155,93702598165043754723098630),(1156,125909249663172),(1157,869291495843684413),(1158,292768064666509362),(1159,1071976571437711533),(1160,15973613741),(1161,2040023),(1162,1031446924644434117),(1163,1071983720075305137),(1164,1148555905367113890),(1165,4612235516959917588540),(1166,3468379744108309430294),(1167,1148544911525945506),(1168,3514697),(1169,136354543149262),(1170,4686022485558174400572),(1171,869295894964748445),(1172,1787965337157812228),(1173,1121522765952377038),(1174,1135037963283333292),(1175,2293801),(1176,1477236207812902953),(1177,1017933926738911410),(1178,8523413677835724071074),(1179,140202699489376),(1180,136354408882380),(1181,1121515616307167284),(1182,119688342092277903713206338),(1183,1396185709312221237),(1184,869298644079460514),(1185,851279847053607069),(1186,3837386691425694507076),(1187,1540300897656692758),(1188,69219305189674169667272909),(1189,139103590695076),(1190,2531609),(1191,2576128492272046993798201755557932),(1192,7674638254518985392264),(1193,170428396429350),(1194,828761849185280148),(1195,16711688361),(1196,6912925737),(1197,1071983720075542734),(1198,1878056573977665577),(1199,11275468809),(1200,6510313489),(1201,53332488101896),(1202,13208337187768711561257),(1203,9408807865323961450646),(1204,572008834085126182),(1205,999917328869679127),(1206,562985691710398486),(1207,1139535514053419196),(1208,188022797295635),(1209,1441220604597878813),(1210,35738289045526),(1211,140204713033918),(1212,47832312913956),(1213,55528894382121),(1214,1062975421308903557),(1215,986376289861664908),(1216,8117414155483744444556),(1217,12618969110135271899158),(1218,125909249327237),(1219,8781681617762845589669),(1220,292766964349321224),(1221,18790817814),(1222,572025878327337020),(1223,9371981930071911170222),(1224,292768064666509350),(1225,990895282853224595),(1226,62870636653085369849487502),(1227,1927609366165815349),(1228,1333121018595975206),(1229,9371909852130196578344),(1230,1441187618913329169),(1231,2891784),(1232,3579082717203525869585),(1233,1071983720074371111),(1234,8117553784115428565140),(1235,123709958054038),(1236,2040033),(1237,118761685811348),(1238,1441220604597764125),(1239,170429872848918),(1240,15973589168),(1241,2433032),(1242,1333122667527872550),(1243,3800421128089433776150),(1244,9408708773487171616928),(1245,936844940499099784),(1246,38387232159456451411697686),(1247,16711950520),(1248,76472675441733133644497041),(1249,1013430327178879174),(1250,869298643609600157),(1251,140204511600703),(1252,8412679167448890220630),(1253,106115221495971),(1254,314470321470415540720478142508),(1255,14020088513050138124341),(1256,2924552),(1257,6912983127),(1258,869298094524874912),(1259,1013431976446255264),(1260,572008835561562153),(1261,1013428677844263072),(1262,1031448024223162516),(1263,1148539963723579554),(1264,139105000005820),(1265,58337681351883070110957725),(1266,1022420481855627428),(1267,140204511650014),(1268,15503900835),(1269,7674714826158011121799),(1270,1711436584253612092),(1271,140201625485474),(1272,9408852906269715611783),(1273,21103746043025966528323443807335579714),(1274,8301827554674377588872),(1275,66497856797758229383905413),(1276,4685765761686911189014),(1277,53332153065494),(1278,126457864577158),(1279,1139516821281816738),(1280,26644512834),(1281,1720444885033402430),(1282,1148539963522252962),(1283,9298194926832661831741),(1284,1747456585514975276),(1285,1130533264211607716),(1286,218271849136146),(1287,1540282755446333462),(1288,990910679371653277),(1289,1139529467074879645),(1290,1148540514217754688),(1291,1720545490481061935),(1292,2547734),(1293,4612122903329531731990),(1294,1148524020469465245),(1295,999917328870719511),(1296,1711436584052072507),(1297,136353871487108),(1298,1720444884831576111),(1299,53332622835720),(1300,11252991316006586122306),(1301,170427591024662),(1302,9335178503470605254818),(1303,114859759342597481028878381),(1304,14020088501504192159789),(1305,107598382910851810972803117),(1306,13208337187768711766095),(1307,170437120507942),(1308,140203236393136),(1309,13134568226422474448964),(1310,980554901272097694702830632989),(1311,4686035998008136097852),(1312,1396185707030372393),(1313,519972560299795235629690440237428496515116),(1314,562985691710447638),(1315,120960709066900),(1316,1477237857751449641),(1317,140202833797270),(1318,1441221708136063035),(1319,108312969494662),(1320,53332622934057),(1321,139101174251677),(1322,1148555359436914878),(1323,35738289143830),(1324,896315842521899142),(1325,468400752277356552),(1326,140203236311206),(1327,14094897809208564785231),(1328,1139528916379541661),(1329,9335079445721897435324),(1330,14093884496543492988990),(1331,13208422760010325221414),(1332,140204712927439),(1333,140204712566957),(1334,8412697201091672653972),(1335,468418346275225608),(1336,932341890627543180),(1337,127008023109777),(1338,1148536115432800413),(1339,269902968788186869195566759980),(1340,1148554809681158358),(1341,193520556818449),(1342,14905446628855839596585),(1343,3837359653880313552904),(1344,981902380337037398),(1345,74959341374821065919332360),(1346,11438305440071300743187),(1347,139105000005852),(1348,31434469665959508711882760),(1349,8818584123006264868998),(1350,140204444541150),(1351,139104932913381),(1352,1148548762367148230),(1353,2941239),(1354,197366498344998),(1355,125908041703600),(1356,140202632118434),(1357,9408839380625144430749),(1358,122408425186410819356295234),(1359,572010484829044801),(1360,118760410620051),(1361,1148555359436914863),(1362,1720444885033402462),(1363,21103644591356310488466182758950354988),(1364,53332622835753),(1365,53332622516241),(1366,9408978994413220331682),(1367,136903627669652),(1368,7010550965915685666961),(1369,8486475169637499846790),(1370,127008961519655),(1371,37782510954696409709248534),(1372,120960977502356),(1373,125909249466541),(1374,129757876101284),(1375,129757876101316),(1376,118761685827734),(1377,1540287703718486038),(1378,140204712624285),(1379,136905171460325),(1380,6936846556150277352341345514569732),(1381,628945781760990156851004973196),(1382,703217044707568014481454235677),(1383,139104060448956),(1384,563003285842878486),(1385,1139536612960993444),(1386,188022327492678),(1387,1126026915805282482),(1388,1013430876867543236),(1389,32988906012694),(1390,35737684910102),(1391,120960776290437),(1392,3547223),(1393,77077433585028865186873501),(1394,12655038445049581412374),(1395,140202632265903),(1396,1013431976714281105),(1397,1148548761964372158),(1398,140202833731774),(1399,8449626707038980866180),(1400,139103590645966),(1401,17114456257),(1402,140203706294462),(1403,17114456254),(1404,1139548160517439645),(1405,1139548160517480621),(1406,68916741657328593749074052),(1407,17114833071),(1408,139103322169540),(1409,479170744280076426255796122605867265130540),(1410,972895731106570390),(1411,1013425378033901716),(1412,118761350340756),(1413,292768064666484758),(1414,130855642439849),(1415,13208337187768711503919),(1416,572025878327336989),(1417,9335174022963003924637),(1418,16711950551),(1419,999917878962151559),(1420,136904097587335),(1421,169333179818037),(1422,1040453574143393927),(1423,123709555318944),(1424,140204444491933),(1425,140204444541154),(1426,138005421342951),(1427,1139547610292125864),(1428,139104127328388),(1429,18790662161),(1430,18791194665),(1431,1387177408264028189),(1432,68010194790009567702106260),(1433,9408852908468806017232),(1434,1071986467646464175),(1435,127008962543780),(1436,65894242622850078675615876),(1437,169328817692725),(1438,1396185707835727894),(1439,218257487446025),(1440,4685968444013859700798),(1441,140204712960188),(1442,8006774238283755307172),(1443,7563957791726800871560),(1444,1400675013006606377),(1445,69521425955105635693084806),(1446,125907236135081),(1447,140204712960220),(1448,140195182403647),(1449,1031448574045749397),(1450,1441220604597878837),(1451,193520556818509),(1452,9408654726442077364369),(1453,314468809833471633322033012780),(1454,63144333702548070753345090521059696648),(1455,1139536614571540648),(1456,227055460081726),(1457,9335178522162974015650),(1458,4612235510914549817373),(1459,140204712763580),(1460,139103724937380),(1461,950360688592978068),(1462,140202833838225),(1463,1720444884832075841),(1464,562985691106279432),(1465,1148544363783618662),(1466,572024229797994543),(1467,1400689311288770625),(1468,4612140932571649646633),(1469,9408974511706863960236),(1471,140204444541157),(1472,2547799),(1473,1062976521022185689),(1474,138003474841748),(1475,89618654216292),(1476,8412679160296561352741),(1477,121509860581509),(1478,9260828528286292754461),(1479,1121515067424079924),(1480,436896997912526856),(1481,1008926177124515936),(1482,14906410421716555104297),(1483,869299194304897169),(1484,124809201172684),(1485,990907379897245829),(1486,170430141284405),(1487,17114554558),(1488,130857387704455),(1489,1396172513494868009),(1490,14906410421716554948637),(1491,1387164214594281513),(1492,8707894651362471190696),(1493,15385134050510213890067),(1494,1860034479557951510),(1495,990910679035838597),(1496,1139536612759576738),(1497,2150158270771006118245676999983148),(1498,2251609936497299083896645445173292),(1499,136900472733736),(1500,15089914069593136472110),(1501,140204712976559),(1502,1819512526996881452),(1503,140203236565190),(1504,4026966038),(1505,136901278294068),(1506,193522435891277),(1507,1387137825308483613),(1508,140204511649982),(1509,15503483006),(1510,140203236565158),(1511,1945624866200600641),(1512,139105067114692),(1513,423386197755600918),(1514,1819512527936544812),(1515,123709958094993),(1516,1135026966690889852),(1517,1035947774888738918),(1518,106113677393948),(1519,981897982156013608),(1520,767560909431251638797497368598),(1521,17114579119),(1522,986407079744086164),(1523,123709823844559),(1524,140200551743650),(1525,59243416400319521383055493),(1526,14905446628856040955950),(1527,6198808639032118452264),(1528,101167217795220),(1529,1040457421158785193),(1530,6494042131851214160008),(1531,102266461036706),(1532,193520556679197),(1533,139103053660188),(1534,175930383802428),(1535,9408979012007419617442),(1536,11363649248705133297709),(1537,3837359668178327298056),(1538,17114833103),(1539,11363685274753373192237),(1540,1013431976714690720),(1541,35738289143861),(1542,7121298999747663904928),(1543,16644177929),(1544,127008761045158),(1545,136354543165644),(1546,123709823770784),(1547,69823350931509),(1548,140204377366732),(1549,1116984526607818884),(1550,6789217066326523355284),(1551,172884213794315999365151217887529065201710),(1552,14093884496541143916583),(1553,1148557008100360354),(1554,1148554259522642124),(1555,175926222905385),(1556,9335183031808640229538),(1557,18790662151),(1558,1860113648220643415),(1560,572025876515299357),(1561,20671078453),(1562,18858082357),(1563,5838962741),(1564,68725315739701),(1565,980554901272097694701622673437),(1566,101166882300067),(1567,3375191),(1568,1139547060267884750),(1569,1117024113858846924),(1570,1135030266232430748),(1571,139103590645924),(1572,53332622319624),(1573,55531176108073),(1574,12101532540045724098568),(1575,106115221438621),(1576,1071983720075501775),(1577,140204712779966),(1578,1139547607807819828),(1579,572025878663061566),(1580,27649187862),(1581,139103456428220),(1582,105565532782645),(1583,136902083936309),(1584,20736819208),(1585,1139516821416157346),(1586,136351858360373),(1587,136351857418281),(1588,27984887861),(1589,1040457422635385037),(1590,53332488618006),(1591,1148544913942167758),(1592,129757472956561),(1593,136904097587398),(1594,2891863),(1595,8818115691462561349724),(1596,140204712845519),(1597,1585336894333091919),(1599,127001042673703),(1600,129756332417199),(1603,1139531663682060445),(1604,2293777),(1605,18792513680),(1606,9408979010358152020125),(1607,1076474122878681250),(1608,1148557008704413871),(1611,1139532215585407016),(1612,2891798),(1614,5131999333438996736523977849225361),(1615,8117414157133615865989),(1616,14905446628856040898589),(1617,14905446626656480772125),(1618,1441187619047596049),(1620,7748727289401961281181636551303190),(1622,15101067328),(1626,1441321209911746605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733369,get4 s2733369 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733369 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14de1f1853f0a6d 0x2df624a83ff11fd 0x14dc1c1863b02cd 0x13a43c9879f128a) (w 0x1e6417a8b7d0a4a 0x35c4fd41679352 0x1afc37682048a6f 0x23dc59f84508c77)) (q (w 0xe0c35588e10c76 0x59c1a6834f0a6e 0xbd43c9879f16fa 0x1c4a0b3c9a90f32) (w 0x180c59f83c70996 0x18ec47b43c791c2 0xe0c3558525078e 0x11843c9879f08ce))) (q (q (w 0xbd44d4879902ce 0xf1c34d8350878f 0x119c23085250f26 0x26a43cc82f502ce) (w 0x244c3cb870d0a6e 0x1e743cd89a90f32 0x199a0b3cbc30852 0x141424981b302d2)) (q (w 0x1abc5a68549140a 0x1d5457b8b9f09ca 0x5a62d289a90f32 0x15bc1d3876b09c9) (w 0x2d34343857f0646 0x2fa45d68bf70a96 0xa440b482fb062e 0x1ddc3c882f50eaa)))) (q (q (q (w 0xe2a0b4c0d70b4a 0x1c340b487a70b5e 0x1e444d4879905ea 0x59c214879d0eee) (w 0x2a320b3c5a31276 0x11ac26b41698926 0xbd61f084d48367 0x11ac164868309ad)) (q (w 0x13341ce85c8862f 0x59c3d1435188ce 0xe2e18085fe82cf 0x67a1cecaf318dd) (w 0x34c61543a78086 0x1261ea8048878f 0x3022157c5c3055d 0x25040b343d5896a))) (q (q (w 0x12d65c287f48853 0x2a0410b83ed0b09 0x15342dd8233181a 0x2b3c44d88a7039a) (w 0x736172876108fe 0x564111807503c5 0x1d636f854103b6 0x56623a84831501)) (q (w 0x59a0edc2e502cd 0xac43b089411056 0x85e2758aba83c7 0x16dc1288307053d) (w 0x27945a982788447 0x27141188bf48467 0xa7e1ac842284a3 0x2b9424d88531615))))) (q (q (q (q (w 0x133623c89a485cb 0x4c40868ab11389 0x14de18889c4821b 0x18ee1fb854d0771) (w 0x59a278c4c109e1 0x152c0a346678e0e 0x51e194885d0622 0x1dfa2bdc57b1751)) (q (w 0x3184597469b9226 0x1afe45081668d5f 0x15840c78a170415 0x137a0c7c3090406) (w 0x19ec4d742038282 0x4ac1ec81268417 0x93e1278baa87b3 0x2aa226fca2d02cd))) (q (q (w 0x2fb445f470787c2 0xf4400b470d80be 0x1d562c689ce87a3 0x10c23bbc9a90fdd) (w 0x25c402a479191fa 0x121e24385da8f27 0x14623aac75504c1 0x130c21e451992ba)) (q (w 0xa40b3479786d2 0x1e6645881668053 0x26c20ddc56d0375 0x14820d8c5210362) (w 0x30423cdc56b06d2 0x1e7e62d879d832e 0x1e8e12b80c104ed 0x26223d3c4190b45)))) (q (q (q (w 0xb0c10d82430e6e 0x31a4339473781ae 0xf8c58148538586 0x74c34786db112e) (w 0x262447486250c4e 0x60c0dc805301ce 0xbf439b8853050a 0xb0c5688b0b0602)) (q (w 0x59c01d824b102e 0x1e3c06b89fb1162 0x1cde3b1880f0c26 0x1e9c33e87e30f76) (w 0x68c14248538fe2 0x187447489891062 0x35c40b80e70586 0x59c125803b00ca))) (q (q (w 0x1e9c33e87e30f76 0xac438f41a390a6 0x19644988b9506f2 0x19c427283970ff6) (w 0x20c41a5880f0c26 0x189434786230d42 0x194073861d08aa 0x2b5a1bcc56b01ae)) (q (w 0x85c0e782550b86 0x1c1bc8389053e 0x1dd41b88a8b0ada 0x35c0328b910342) (w 0x104c33e87e30ec6 0x1ad432c429f8b46 0x1fec158852b172a 0xa7c2ce84eb04ee)))))) (q (q (q (q (q (w 0x1a845c8880f0c26 0x1b6c312868f0c46 0x35c03280e70c4e 0xa7e33e87e30ec6) (w 0x20b414f84950859 0x19406b80e70c3a 0x19f43f188530346 0x26a43dd87f10f4e)) (q (w 0x15b4563892c8347 0x115462c429f8382 0x170c155845d0926 0x15ec06b829f039e) (w 0x13fc1a9854b0ce2 0x312c3fd84eb158e 0x168c4ab84130f1e 0x1dd445081670076))) (q (q (w 0x1f8a0d1c1a30ec6 0x168a0d1c1a31226 0x68e0d1829f882a 0x244c0b38c4b0fc5) (w 0x1fec4ab878f1142 0xdc63b181a3166e 0x2f5453e81850eb5 0x288435a8659112e)) (q (w 0x1a8436d8b7915a2 0x188c3138817106e 0x1944c580590c3e 0x203c30981a10a56) (w 0xde606b89fb0ff6 0x1eec4d487370fe1 0x10b648987e306e2 0x2f5415b8a7d0649)))) (q (q (q (w 0x119c44a8659172a 0x205c324868f15a2 0xde402c86230c4a 0x68429580651316) (w 0x1fc406b89fb085a 0x184c48989a90fc6 0x68c59b87fb101e 0x68e1b887bb0ec6)) (q (w 0x28521b8cb250be5 0x15a454682431362 0x10b65078ac886f3 0xde639783790345) (w 0x189c36d816909a9 0x35c1bc8b2b07d2 0x19b40df41698346 0x6fe12580d70cf2))) (q (q (w 0xde60068b8b175d 0xdc62ba84c706e1 0x1d2c1cb876b17b1 0x126424a885b0cb2) (w 0x241c01f882715aa 0x2f5430583710c7a 0x68430985071016 0x187c455825d0076)) (q (w 0xbec1258285105a 0x20c45ce82fd0602 0x2c6c06b80e30c3a 0x1894455868f196a) (w 0x68c06b80e30c3e 0x1a3c517403f82d2 0xb1c30f8625106e 0x8943108b2a82d3))))) (q (q (q (q (w 0xdc617e8a44858f 0xfe4ab803f0f31 0x2dba119c1710465 0x4dc096445590b2) (w 0x13ac2bd89168c43 0x15d62ba8aea8af7 0x245c21581c11259 0x19c62038be48857)) (q (w 0x2a32083c0eb020d 0xc640d1471f897e 0x1d2e17d83030e6f 0x101c56b82690bb1) (w 0x1d0a134c5bb08ee 0xb243984763891a 0x214e0068b388f4f 0x1ab43538a9f1795))) (q (q (w 0xd161ad83450d26 0x214242dcbef0f19 0x2ecc1f34851985a 0x1cb41b889fb15a2) (w 0x184c3c387790f1a 0x1394135489b81ae 0x1e9c3d5426b8ad6 0x1de23d3c5af0e86)) (q (w 0xb243a1485b90b6 0x27243ea48b18f56 0xa1c55a8ad4917f 0x1ca4392867b0d7a) (w 0x1c9606b830316de 0x2dbc392820b0e51 0x82e2d780d70606 0x2f3a392ca1f0769)))) (q (q (q (w 0x10ac33d81a30aba 0x162427382831646 0x154a215c74b0b22 0x1e043a580650ad2) (w 0x11143d684410faa 0x1942a948e98b46 0x11043ea87810e96 0x23f62d184450f5a)) (q (w 0x1b7c41b84f704a5 0x1ca439186910cf6 0x82c5b787e50856 0x68c2d788fd0aba) (w 0x1eb43f485a511d2 0x171c22087d501ae 0x82e2d184450f02 0x5c449a82a31689))) (q (q (w 0x13ac10b823317e6 0x82e3cc820a8467 0x1642a38b83164d 0x82c3bb85a5051a) (w 0x111422087d502ce 0x82e0b388a10b46 0x1de43c6855b0e6d 0x1afc105861d1316)) (q (w 0x30b40d1425381ae 0x19bc129842b8632 0x6ea129c1670416 0x30744f481c10466) (w 0x109c33780c7051a 0x6ee12981670b46 0x101c12a82ab055d 0x15b41358943039e))))))) (q (q (q (q (q (q (w 0x13ac10b8ac71516 0x59c22087611392 0x1e640dd820b0b46 0x35c5b085f68377) (w 0x8cc26288be8467 0x6ec17d84c902ce 0x2a342498b7f0f32 0x11043d542338416)) (q (w 0x214a129c6bf0b46 0xf461e882af8026 0x1c84098895f01d1 0x2b5c20383d11212) (w 0x59c12a879909d6 0x6ec15382a90542 0xa9e22088be8543 0x2dbc39486270542))) (q (q (w 0x59c2ae856b0636 0x6ec3cc84c90b46 0x16bc10582530d7e 0xa9a129c2330346) (w 0x168c0b38253158e 0x94e10587990992 0x94c2d184410fc1 0x1e32129c1670cde)) (q (w 0x2d84337861d1316 0x94c06b849b18ae 0xbec3cc82330346 0x6ee10581670376) (w 0x2d842b4849b0345 0x10aa119c20b0aa6 0x1874032823305f6 0x94e06b820b1316)))) (q (q (q (w 0x2a1459f874b0465 0x1de430985071062 0x1aac61f863f0d7e 0x21a2119c7870c26) (w 0x2fe2150c49508c6 0x27ec150823318ea 0x6ec06b82530e76 0x1e9c3f042338416)) (q (w 0x157453c8a8f0346 0x59c11989c9158e 0x11040dd86bf0416 0x1dfa0ddc7990b46) (w 0x2cf43d589570c32 0x6ec12e803b0496 0x255c4bd877e8417 0x97401d87d70496))) (q (q (w 0xb0460542338376 0x594158876484a7 0x1e743208c5b00ba 0xa440d08c8703f2) (w 0x97430985070b4a 0x94c3a1848d0376 0x8cc3d58303119a 0x92c10580cf01a6)) (q (w 0x97401d87d70ec2 0x1e7c14841658376 0x6ec12e85a5190e 0xc8c3a182b1091a) (w 0x1d843d5830304a6 0x82e0dd825d0076 0x82c4ab811f0efd 0x19cc41888ab0d0e))))) (q (q (q (q (w 0xec3eb824b02ca 0x2a020b2c1bb04ba 0x82e23b8489180a 0x2eec1058b630631) (w 0x5940d185b90ec2 0x2a3c0dd825d0076 0x3a44a6837482cb 0x11040b2420b80ba)) (q (w 0x8ce419898a82cb 0x5942d14253850a 0xa9e25e8b9282cb 0x2cf2154c46b0e85) (w 0x231a18dc5af16ee 0x74002862b053a 0x230408280cf01a6 0x189431980e901c6))) (q (q (w 0x2cbc167846b0cda 0xa760dd824b0c26 0x168c22284410fa9 0x59414e87e08857) (w 0x25ea14ec9130856 0x113444b442b8496 0x2dbc4428b54889b 0x68a27bc5af0606)) (q (w 0x2b1c2ae84f714f2 0x244c0dd81650fc2 0x13dc4ab87aa89ef 0x1334135462b9226) (w 0x15b457789c50832 0x18ac54580070b46 0x1d840dd825d0266 0x2b1c275829d0e86)))) (q (q (q (w 0x1e48984f70f56 0x2fa41488b0d1731 0xc6438f8315098e 0x2c8c2d28569151a) (w 0x244c3b081bb04ba 0x131e1618c1684d7 0x313c147842b0efd 0x9ac0d184c70f56)) (q (w 0x1d840b287e10376 0x1c3eb829d0e86 0x19a441540079226 0xf214ec5cb04d7) (w 0x187441882850402 0x92c001883501c6 0x100407780b28007 0x25e40ad8145067e))) (q (q (w 0x20b432886550c5a 0x35c4188285030a 0xb3c14e40b38496 0xfc18a829081df) (w 0x9742ee85a50632 0x1ddc003803f8376 0x7a43c6414582ca 0x68c43f87b912ae)) (q (w 0x6ec3bb880b028a 0x51600380d702ca 0x30b4003861d1659 0x1b044834201800e) (w 0x35c02e8057067e 0xb3460385ca80af 0x141c02b80e4853b 0x194430e849b01ae)))))) (q (q (q (q (q (w 0x199414e860b0c7a 0x92c2d78c2d0e22 0x15e62b83070612 0x15a19fc55b0f66) (w 0x80419f89570f0e 0x15e0a280070376 0x2ca100c9a90fd1 0x2ce1258b2f04be)) (q (w 0x235c4e783a51205 0x127c25081ff106e 0x24fc381831b0ce6 0x184c3d682c313f2) (w 0x1e0218dc5af01ae 0xc6c06b89570466 0x1c0a282011352 0x68c02b85070376))) (q (q (w 0x15ec60889e28467 0x18643f2433f89d6 0xa1417d8183067e 0x1d145ee8233173a) (w 0x16943c080650d5e 0x141c4d4831b12ae 0x35c0dd824b04ba 0x5140d180570402)) (q (w 0x15e003842713d2 0x24da01fc007007e 0x15a42d2803f0362 0x19e4302843106b6) (w 0x6ec18c82fb173a 0x2c8c2cb89e70926 0xfe02b800701ae 0xf341fd81f5008d)))) (q (q (q (w 0x16144d8857f09b2 0xa440ce891f0656 0xd6c52e8211007e 0x2e7433c86050862) (w 0xc644f382fb0926 0x168c2d285690b2e 0x6ec12e8a791646 0x1da406b842702ca)) (q (w 0x1e003850700ae 0xe2a01fc28d02cd 0x151437c404785fa 0x1cb44af8c4c80af) (w 0x1cb44af8a7e828b 0x68e171816682cb 0x1e320d8c4270d35 0x124c17d875d037e))) (q (q (w 0x210c41388350c4a 0xc743c388a102ce 0x1c3c283610bba 0x6c60d8877f01ae) (w 0x59a0ddc5b70ca1 0x11ac47342018516 0x1cb439d83e90467 0x1d4411e824505ae)) (q (w 0x6c43c782b10b5e 0xd8406b8790851b 0x244c34d899b0523 0x11ac0d880070f0a) (w 0x2aca16bc73b0f02 0x325c0078adf15fa 0x1104202800714da 0x512171c0590efe))))) (q (q (q (q (w 0x31cc158835b09a6 0x22ac35084c304c2 0x38c17d861f0c46 0xb8c58280cd106a) (w 0xa2c5c786b30496 0x2c4c2d484050882 0x1e343c080590efe 0x1c3c2852509de)) (q (w 0x15fc1e78c96828b 0x2c9c2a38bb10b0e 0x1d443c681450f06 0x92c3f584d2828b) (w 0xa2c59581670e5a 0x313c0a386270c22 0xd843fb80d70d86 0x1e143a887830d36))) (q (q (w 0x1e040d8878f000e 0x14d20a3c14505ae 0x1e14496869b0aba 0xa3417385c7000e) (w 0x51c27787850a4a 0x6c43c78781000e 0x1162146c14505ae 0x101406e80b504b6)) (q (w 0xc340928c570efe 0x1e3c2e3875105f6 0x1b6c14e844c824b 0xd7c45588370b2a) (w 0x1c4c30f8627069a 0xfa45958a6f052e 0xcd4396895f047a 0x1dec0668125172e)))) (q (q (q (w 0x149427487510f0e 0x92c0a384ef09da 0x16bc003878516ea 0x1e0414581670266) (w 0x51416b81b10f1e 0x15dc53d4125851a 0xfa404684930146 0x1cb44af81270256)) (q (w 0x8f4122832901ea 0x23609987510436 0x12f420685c50721 0x1dfc20284410e9e) (w 0xcd417d830d18ae 0x4cc1468125011a 0x6c43c785c70516 0x13b40a282d70f02))) (q (q (w 0x313c003814709de 0x2360a282d70ea2 0x54458f84e317bd 0x234222831d03d6) (w 0x28e272841c811b 0x2ba092c67b11e9 0xcca057c13d048a 0x1b2093c33705b2)) (q (w 0x27f20a2c0ad0df2 0x1f44ca80a7008a 0x25fc29940a78092 0x1e4523823b06aa) (w 0x1a0a0a3c1311716 0x227c0b341b193da 0x8f6063816683d7 0x1de42e3885b0586)))))))) (q (q (q (q (q (q (q (w 0xa361f988ba8517 0xa5e2a384e5157d 0xb5e2b88b350bd9 0x24aa16cc4c51531) (w 0xb8e1c28007098a 0x1e3417184c70f1d 0x23e2186c08d0ef2 0x31c39d846b02be)) (q (w 0x10144958b090926 0x1e3c2d78007070a 0x2343bc816705c6 0x57e3c6830d0882) (w 0xb8e34585fd1085 0x126443c430d8efe 0x189c0b488970db6 0x35c17e88430542))) (q (q (w 0xc34191832703fa 0xa2c063873b08d6 0x2343bc87870ef6 0x2542186c1670efe) (w 0x1e3c414805316b2 0x1e143a880d71146 0x2343bc8167000e 0x29ec396807f0e76)) (q (w 0x135439d83df06c2 0x1dfc003878510f2 0xc663bf80d71932 0x74404389811135) (w 0x1d445f18a9b0f2a 0x2340af877f072e 0xc644cd84930916 0x59c3c68397061a)))) (q (q (q (w 0x744502408782be 0x216c19182fb17aa 0x266c24c8659010e 0x35c56883190926) (w 0x1de43a887870ef6 0xe5c0af877f011a 0x57c3bf82e30f1a 0xc662308b7c810f)) (q (w 0x24a218dca0d0d55 0x35406886c5003a 0x38c07488791182 0x265c30f86d10c66) (w 0x206a00ec46b0c0e 0xc9c2c9824d03fa 0x98465a846116aa 0x22ac303882d0d1e))) (q (q (w 0xb0c30f861d0c4a 0x1e1c3bd884301a3 0x1de41cb80070f0a 0x1dfc3c68087011a) (w 0x1b445fc408782be 0x76235801d0c0e 0x356097810b0259 0x42426b839f0619)) (q (w 0x1e1c3bd846b003a 0x18c4046828b0efe 0x7631386db0c3e 0x187c06884670c0d) (w 0x31c00e873a81a3 0x1e1c3bd80d102ce 0x1dfc3bc80070f0a 0x1dfc421808d0516))))) (q (q (q (q (w 0x1f0a00ec78d1226 0x2f7a063c38f0976 0x592085c4570986 0xbc3b687830a4a) (w 0x37433f83570056 0x1d3c58c892b019a 0x132400387850216 0x19f4557834b010e)) (q (w 0x28fc3c7402b803a 0x42e12b8166805f 0x57e00382910f09 0x124c00389d30f09) (w 0x16c4230883882cb 0xac0b2877e849b 0x1e3c4cd870282cb 0x95e3bf808d0ef2))) (q (q (w 0x1d442b783f100b5 0x1cb4163889a80b7 0x1dfc04687790f1a 0x1dac5ef805b0056) (w 0x1dfc04380d704ae 0x11ac39d84670056 0x266c0af405b8f1a 0x57e5ef877f0ed6)) (q (w 0x72c12bc2fb15ed 0x1de41618a3f0f1e 0x1dfc043815f011a 0xa2e3c6805b0056) (w 0x7940f6813114e1 0x166c1f382770e5a 0x17ac54d82fb17d2 0x1e1c3bd856f15ee)))) (q (q (q (w 0x79604687790ea2 0x35c0f2899b1045 0x21c0af828b02ce 0x74015877f02ca) (w 0x2e3200ec05b0f1a 0x15bc57b85eb05f6 0x2343bc8ab71336 0x2eb4343415f8efe)) (q (w 0xbec1b081e58646 0x1c3c285bf0bde 0x2f7c017808d0ef2 0x1cec3bf80d702be) (w 0x59402d801d10b6 0x2343c680870056 0x23442c6890c803b 0xbb40b3402b8582))) (q (q (w 0x16e0b58166805f 0x59a043c25d04b5 0x9d40b3415f84e2 0x5ae0ba816682cb) (w 0x59a0bac2d502cd 0x9dc0b3425b85c2 0x9d613c816684e3 0x59a065c25d0195)) (q (w 0x2f40b340c38186 0x3060608166817b 0x59a136c26d02cd 0xa240b340c98192) (w 0x5be0b7816684ef 0x59a12ac25502cd 0xb740b3427985b6 0x5c60b881668513)))))) (q (q (q (q (q (w 0x59a0bbc17702cd 0x9740bd417982f2 0x60612e818082f7 0x59a0bec25d02f9) (w 0xbc40b3426f84de 0xb1e4a181668517 0x59a16ac95502cd 0x97417c42db91ca)) (q (w 0xb86509816685bb 0x59a176c7cf02cd 0xc2c0b342f194d6 0x3b6076816685f3) (w 0x59a185c6e702cd 0x2cc40b3430d9372 0xcae12e8b5e8653 0x59a19bcb5902cd))) (q (q (w 0x19bc0b342ef85de 0xe2e52c8166867f 0x59a1c8cb9b02cd 0x222c0b3439f8f2a) (w 0x10365f8816687cf 0x59a139c27302cd 0x169c0b3444d97fe 0xee12e803a88b3)) (q (w 0x59a05cc25d0171 0x97401840b18162 0x136627c81668063 0x59a247c25d091d) (w 0x229c0b344e392fa 0x96612c816689ef 0x59a267c4cf02cd 0x22640b344f99542)))) (q (q (q (w 0x14d612e8afc8a67 0x59a207c40f02cd 0x97400745459576 0x9765308166801f) (w 0x59a2bbcb6b02cd 0x7340b3457b8f46 0x85e10b8166839b 0x59a134c26902cd)) (q (w 0x30cc10041679422 0xa1452087dc8b27 0x55456945958496 0x1f5c00387d90cc6) (w 0x1dfc100824b023e 0x169e33b8649051e 0x5ea2d8cb430fc5 0x1c00d8ad303de))) (q (q (w 0x47c3eb85b10bba 0xa3c3bf82010496 0x17b65e889e08b8b 0x1f6c15c85a70b29) (w 0x1c3ec818b0f7a 0x47c3eb85b1178e 0xa3c3bf82010496 0xa7c2f645a78b8a)) (q (w 0x92c08f87d70b26 0x47e147877f0402 0x223c0aa8ad31711 0x164e175828f0402) (w 0xcaa2d8c32b0fad 0x1f5c33988ab023e 0x1dfc100824b0732 0x1c3ec834b051e))))) (q (q (q (q (w 0xd2c1cc85b08657 0xa3c3bf82010496 0x198a1ccc0070fb2 0x47c2d8c66b0c92) (w 0x1c3ec828f0efe 0xc1c31b45c58732 0x2e7c6298a808c17 0xebc2e2860b0fc6)) (q (w 0xbec06780d30732 0x1f6c19588f5050a 0x62c100824b0f7a 0x1c3ec828f0efe) (w 0x2a040d48b668657 0x1d8418a8c53173e 0xac42d343998fc6 0x1f5c08f850c875f))) (q (q (w 0x92c3398b491156 0xcac147877f0402 0x1d0c1d78264823f 0xc1c31b832b0b26) (w 0x1f6c067839911ea 0x47c14280d30f7a 0x1dfc0c582010496 0x16c400387d9051e)) (q (w 0xc1c06780d30c6e 0xe6408f88f5050a 0x80412587bd0fb6 0x1f64147877f0316) (w 0x16c43bf411f800e 0xcae00387d9051e 0x86c2c383a90a09 0x19454081ad0a92)))) (q (q (q (w 0x1f8c5cf8af70a52 0xcac0aa8b890c16 0xa1417d80cf01a6 0x19ac418864911ea) (w 0x92c3de87db0cca 0xa3c3bf818b0402 0x2a02195c0070fb2 0x2e7c57b85711362)) (q (w 0x19440f183070fc6 0x1f6c17d81fd066a 0x4cc147877f04be 0x1f841958b2f0e86) (w 0x86c100824b023e 0x21742c488ec83c7 0x157429e854b0a22 0x1d841ef85850b0e))) (q (q (w 0xa3c3bf85290316 0x1d0c09980070fb2 0x47c3f0832b165e 0x19cc41b82010496) (w 0x173a0fec6770dda 0xac42d98223089e 0x7fc19a865106ce 0x139c2a5851110ba)) (q (w 0xe8c1af85010a0a 0x7f41c08a490696 0x19dc41b86a10dda 0x1bec0f18ba30ce6) (w 0x56c3b886290dea 0x1ef43b087db02aa 0x1f64294825f0316 0xa3c3bf8065000e))))))) (q (q (q (q (q (q (w 0x2cbc3a18133019e 0x92c08f87e10656 0x98c10d84ef0402 0x47e100824b0656) (w 0x804125832b04c5 0x1524272850483c7 0x1f8c5cf8af71502 0xbec0f181550c16)) (q (w 0x6b4321883111ea 0x62c3de87db023e 0x1c3ec85290402 0x33c147877f00ca) (w 0x6ac4cc411f81a6 0x6ae3bf818b0fae 0x47c0c5824b04a5 0x80400387d90356))) (q (q (w 0x165208fc28f0efe 0x56c0ab88f5060e 0x47e08f85a482b7 0x20c4324815b0cc5) (w 0x231a0d5c6650cd6 0x9542d041e38b5e 0x9e413841fd8b82 0x1014051421b84aa)) (q (w 0x9c21440a3887e 0x115c1d586fc8447 0x20b42fe879284a7 0x290a13cc6870d16) (w 0x216436d88b716ae 0xb1430e8627077a 0x2d3c02c432b80be 0x204c268845f0342)))) (q (q (q (w 0xcac36d881510f2 0x201c13c80550c4e 0x2d9202ac8490f96 0x20dc3aa42798b16) (w 0x271c191432b9156 0x20542d6832b0d12 0x174423587ed0b5e 0x163459786110e3a)) (q (w 0x112c15643678582 0x11944f942ad88da 0xe6609a84848703 0x20b43228ca90861) (w 0x16444b243a390b2 0x28ca1d4c8b50502 0x12ec2f543af83b2 0x2ca458043bd8b7e))) (q (q (w 0xb4a227cacf08a6 0x19ec1918b3d0536 0x2c2a14dc3030d22 0x1f8222bc24b0582) (w 0x121616182c10ec6 0x1f7a25dca9d0ab1 0x2752286c7d9000e 0x1f82093c12718c6)) (q (w 0xb041618743090e 0xc0c37544878562 0xb0c4c845118316 0x25dc0f3857e8b17) (w 0x17c1628aa683cf 0x47c3ef45938646 0x133a2d3c7ab0b2b 0x11ac30344cf8276))))) (q (q (q (q (w 0x151c2ab45b1859e 0xaba248c4911732 0x1412157c409080e 0x30422e2c54b02ee) (w 0x320416d419b8336 0x17ae1678c368b9f 0x9c2305cc370fbd 0x1e4538461982ee)) (q (w 0x122c2f44629866e 0x18ae489878a8bd3 0x237c611856f192d 0x21d43c0801d0ea2) (w 0x228c3c2462d8f16 0x2343bc877f000e 0x18ac316878f0f16 0x15f2046c8750f02))) (q (q (w 0x2c9c64b83cd07ae 0x1643c5808d0a8e 0x2eda046c62b0efe 0x763c5808d003a) (w 0x2364e1840b06e5 0xf2432f43738886 0x299a2beca770de6 0xdca315ca2503f6)) (q (w 0x6c21b9c007071e 0x22b20d8c3bf0586 0x11fc60a438f8906 0x12dc1f7462d8276) (w 0x18de3b78a5287df 0x7231ecac30fbd 0x14ac2e988011852 0x1fe407882e90a4a)))) (q (q (q (w 0x1acc3b7848f0dfa 0x2c04229843f1226 0x1c5ed42e988fe 0x2c543fc448f8dfa) (w 0xba631682e88c7f 0x123a322cc4115e1 0x7c4294848308ea 0x7c63228957003a)) (q (w 0x9041478c3d1111 0x149401d880088eb 0x7c423a87df0ff2 0x1f5a241c62d05d2) (w 0x120c00e852b00b2 0x7c631682e903e2 0x16642dd84e50061 0x151c4488a870b2e))) (q (q (w 0x18b42ca847f00b2 0x99c6128ae68063 0x1992174c76f061e 0xac443b82610bbe) (w 0x2054431885d066a 0x2004384836105d2 0x132406b84750ede 0x9040f8824b063a)) (q (w 0xec23f85e10062 0x12a437e40318b2a 0xac461a8c8883e3 0x21745eb83350e6a) (w 0x31042f0876f0966 0x3192174c0310c5a 0x218c17481270482 0x2c543b7831d0992)))))) (q (q (q (q (q (w 0xf3c62840318062 0x224402c81cc85d3 0x76c09d83e7089e 0x10f20e6c47f0062) (w 0x2eb461f43e79446 0x28ac327447581ae 0x1f344ba8a570072 0x8c1a5857b0722)) (q (w 0x164427a84f302aa 0x166430988f10506 0xcfc3a488070bae 0x120e57086e48723) (w 0x149440082ef1851 0xc0c5c084830722 0x1dbc3db87f9102a 0x14f43ef85d701ae))) (q (q (w 0x73423f8acf117a 0xfc4df42ef8f32 0x1dbc22688148723 0xc8c181847f0722) (w 0xb8e17782b105c6 0x73417183910f6d 0xb8c1c887de85c7 0x99c6128be285c7)) (q (w 0x1cd42498bd685df 0x18743028b2b0862 0xc0c49f8bad0cf2 0x1d2464382ef102a) (w 0x200406b89b706c2 0x11fc4d4876f0076 0xbbc4d487de85df 0xb8e0e68cad05c6)))) (q (q (q (w 0x29a425c81591845 0x1b2a177c7610fc6 0x184c06d827f0802 0x9fe23f8a6281b7) (w 0x21541d88be71501 0x317413686b30116 0x1f7c4df844504fe 0xb8c0e6847f00b2)) (q (w 0x14ac326801c8117 0x216461088f484ff 0x1f321c8c3091062 0xec600e806900ce) (w 0x820a3c0c5028d 0x8635583eb0cb6 0xfae0d0831d18bd 0x2c9c0ac83ed0b9d))) (q (q (w 0x22c3b08547108a 0x323a200c1a107d6 0x173c0f788b910ca 0x5641f5840107da) (w 0x17740458547164e 0x6840e687ab0ec2 0x1cca0acc2ef000e 0x19b43128c8918e2)) (q (w 0x151c3cc84871056 0x1eac0ac801d05c6 0x68462f4159839a 0x151c14f850483df) (w 0x5643ea8029164e 0x198a14fc3eb0342 0x554171c0651366 0x1c3ec829f05df))))) (q (q (q (q (w 0x1743b88c3a853f 0x1b5c07480e317f2 0x2ff434784018c4a 0x72226c2b10863) (w 0x2ff43f144838f32 0x121e4558689180a 0x2a04125848504c2 0x743cc84770912)) (q (w 0x6ec3824485853e 0x21ec3b8868702c2 0x1f8c0ddcb0b0646 0x161417d83cd1846) (w 0x65404c85730432 0xff42048347055e 0x7240fc822f0172 0x13b43b087bd0fb6))) (q (q (w 0x82c00387d909d2 0x15343cc824b0fae 0x174c14f801d01e2 0x101c1e84099890a) (w 0xa8c13085a1090e 0x13b41258761039e 0xa7c00e8799000e 0x174c2a7854d0bae)) (q (w 0xc0c0dd42a3890a 0x16141e68c230fc6 0x16841fe82af0ae6 0x8bc04c8009010e) (w 0x153415181c903f2 0x1d843de87db0ba6 0x1c3ec84e909da 0x1e6412587d70416)))) (q (q (q (w 0x2614f801d090a 0x2164382877d0805 0xc8c0678687000a 0x16e43f183031616) (w 0x13a410580090b5a 0x1f6436387bd0fae 0x92c0ac87d5000e 0x1614f801d0f32)) (q (w 0x7e432887711069 0x1d0c3f18c870606 0xb0415982bf10c2 0x1f5c002820b0562) (w 0x12143cc824b0b7a 0x743b087bd0fb6 0x1eaa002c5a7053e 0x143ef4009823e))) (q (q (w 0x2660de801c810f 0x7208fc15502bd 0x5c400e41598482 0x6ee549896482e3) (w 0x23aa0dec185110d 0xc8c58586890b1a 0xa7e4a4848e8483 0x130444e859713cd)) (q (w 0xace00387ec8547 0x14741ad81831305 0xa9a15fc0d70a36 0x88432b42a78986) (w 0x2ee4191832705fe 0x153c57d42ff80be 0x100e11f81f687a3 0x101e4e5828f0f99))))))))) (q (q (q (q (q (q (q (q (w 0x932242c9a90f99 0x244c3b7424d93da 0x13061a186a7090f 0x130400389590d51) (w 0x18c35844ed8f9a 0x293c02981b90486 0xd0c276801d029e 0x35c2288696829f)) (q (w 0x168c20a80f110ae 0x1304342833b0eea 0xd0c3b780070d52 0x1b5453d40f1829e) (w 0xdf412186a10d62 0xd2c1ac8361131e 0x1aa4276801d038e 0x53c1a1876f000e))) (q (q (w 0x1214356849b0bba 0x1aa2078c0f10982 0x3c434280070a4a 0xa3c4e540f18f9a) (w 0x16bc181891a829f 0x53c3ac814d038f 0x1c3548529003a 0xd0c291853d0ede)) (q (w 0x293c078894b0d2e 0x95c48d433b8692 0x740a78759029a 0x13942da85290b5a) (w 0x13fc29e84a30826 0x1dd45c3876f0b46 0xd244a586970676 0x3c42778343149e)))) (q (q (q (w 0x2e7c57b84e484af 0x71c0e5877505f6 0x1d640a684ff0a7a 0xd0c48986a7029e) (w 0x293c078894b0d2e 0x244c35340f18692 0x1aa4078801d12b2 0x10642d540f1800e)) (q (w 0x62c00e414d881a 0x95c0a6803f0a26 0x1aa448986a706c2 0x1f340788343000e) (w 0x128c602839481e3 0x22c356414d84ce 0x1aa40a686991146 0x121c353876f000e))) (q (q (w 0x1a5c07881530eb2 0x1f320a7c407029b 0x40c07880cb155e 0x54c02c86a70052) (w 0x734356801d01e2 0xfc41ed8144838f 0x16ec1ca83f10b0a 0x6438587f5027a)) (q (w 0x1ada09ec245038e 0x105c074861f0a56 0x95e24684b4828b 0xcfc12b8145105d) (w 0x71c00c873905d6 0x3c40a9868500c2 0x53c09e86b1003a 0x72030c14d0d2e))))) (q (q (q (q (w 0xa3c124868512f6 0x2ab42d085ed0402 0xd1c07883490352 0x1842dc83d1061e) (w 0x294a09ec7cd0d2e 0xa420a2c69700c2 0x108c353845f0936 0x1a641a380f1155e)) (q (w 0xe4c37e848f027a 0x1ab40308387071a 0x1afa09ec697039a 0x1bf40a2813d0196) (w 0x1841c38393071a 0x1642488b26827b 0x1bf419f84450f32 0x1841c3838d0726))) (q (q (w 0xe1c37e85a30d2e 0x166030838d0726 0x108420e848d0195 0x218416f80b88197) (w 0x1a6400c8bfb0b72 0x111435688a315ba 0x123c02c80d70196 0xd1c07883490dfa)) (q (w 0x1841c38393071a 0x6609e86930d2e 0x1a9c02cc9130f99 0x7200cc01900c3) (w 0x130c58b40cb92ae 0x4f61e6825281e3 0x24aa0a2c4b3054d 0x3141bc414d800e)))) (q (q (q (w 0x54e1c28c6a829f 0xfba057c3f7015d 0x14ac2f241a98272 0x15e0058056838f) (w 0xdda129c52f0de5 0x14bc53b42578ac2 0xa4618182e4851f 0x432153c4991805)) (q (w 0x7fc315410d8a6e 0xb96161832a85bf 0x942111c1a30445 0x2c3144251826e) (w 0xc3e0ec8a7685d7 0x7211bc2370039 0x16c00e42398472 0x8b6116801c80b7))) (q (q (w 0x7213bc2770039 0x8bc00e42438486 0x1a6034801c845f 0x72033c0670039) (w 0x65400e416f82de 0x65e0cb801c832b 0x720ccc1990039 0x5cc00e416d82da)) (q (w 0xfe01f801c82e7 0x720dbc1b70039 0x6e400e41b5836a 0x6760d0819c803b) (w 0x5ea0bfc1a102fd 0x6840c0417b8342 0x5f60d0817c8303 0xa52037c1a100dd)))))) (q (q (q (q (q (w 0x68403641b98342 0x6860d08c5c80db 0x342001c0cf0005 0x13143e940d18586) (w 0xcae0b88500852b 0x2632108c2110339 0x2564065433b8586 0x1f3400386a90687)) (q (w 0x30e402c86a70d26 0x120c02c86a70032 0x6600386a912b2 0x1f3202cc03f0b55) (w 0x160a00cc0610032 0x1024583406183ea 0x90c09f89f4868f 0x39400f82628693))) (q (q (w 0xdde2e1845c803f 0x1ff21bcc2c31781 0xcc21bec807000e 0x8bc0e7433184ee) (w 0x12bc0f843878472 0xd54062842283e3 0xe361c2847b080a 0x5c009800d0031)) (q (w 0x4e22183e4801b 0x5e2a483530a09 0x161a1c9c40515b1 0xe240a9439582b2) (w 0x1cd41218586879b 0x99433686251912 0x9961f987b70586 0x165c2e98813072a)))) (q (q (q (w 0x15240aa81710aae 0x200429483f3002e 0x11f41c48385079a 0x15241ca43d1888a) (w 0x8c4055439587e6 0x1f7c4ac83948157 0x200423e83530726 0xc4c0104231888a)) (q (w 0xb24084837f08ca 0x18c441688b50d42 0x187c30e86231026 0xe5c13780e9071e) (w 0xd843e588070992 0xefc010426f80ca 0x42440c837f08ca 0x188c318882d0d42))) (q (q (w 0xd84074861f0c3a 0xff440982c90213 0x9bc5c284230ba6 0x13bc264839702f6) (w 0x1edc3e5880707a2 0x1f7c40080650462 0x111423e83530726 0xdfc1e0802082f7)) (q (w 0x22d435083ff0a1e 0xb2430e86230212 0x139c2e9881301d2 0x1d240bd85031416) (w 0xee4039807f0102 0x13bc264839700f6 0xd843e5880707a2 0xd4c1c987df1002))))) (q (q (q (q (w 0x19411887b708fa 0x861fa809d088a 0x6bc0c680230679 0x1af432388f7136a) (w 0x1a7c30d806506c2 0x862a480208047 0xd1c00c8039011d 0x195411e80850c2a)) (q (w 0x1f1c11282c30e92 0xa64103838f1026 0x201c4ce83250562 0x28405283c3044e) (w 0xfcc2a483b900e6 0x89c011868b0c2e 0x13bc03280210e6a 0x1f7c40087cb07a2))) (q (q (w 0x1edc23e83530726 0x204a010c4450462 0x5540b885d304ca 0x15242ab85050b2e) (w 0x11f41a98389070a 0xf340108231088a 0x8e2bb84228043 0x1ce24583530849)) (q (w 0x15742c88a370be5 0x20c445a851512ca 0x5cc4c2407b8316 0xd5c4d5408189d6) (w 0x1040228ac0811f 0x3d404b80188143 0x25e095812d01e6 0x36a052c2bb1675)))) (q (q (q (w 0xe9412940db84f6 0x4262c485ca81eb 0x5ce18285611405 0x217c5528b0f0789) (w 0x16bc27489cd0bc6 0x6361e585fa82f7 0x174c16d83ab05ad 0x6be2dc854d16ce)) (q (w 0x10c0e7805b0131 0x2840da4207832a 0x175c26f8195082e 0x3242cd82550032) (w 0x9dc2bd827502be 0x3042050c15903b6 0x76c2ea41b5832e 0x152c11c85868463))) (q (q (w 0x9960b885048473 0x9be25889f11695 0x15a451c89110419 0xb5e4ac880284f7) (w 0x6942f883d304dd 0xc162588405087e 0x6da189c19500d5 0xfb4006433d840e)) (q (w 0x12ac0ac8a391362 0xb742bc43478ad2 0x3216ec3350b06 0xb2e165815113b6) (w 0xb2a1a9c43f0276 0x12dc00642cb887e 0x152c55e437f82a2 0x5b427f438982da))))))) (q (q (q (q (q (q (w 0x2ee41c1438f8aaa 0x29e0538be8872b 0x321d5c5c505b1 0x321dccaed173e) (w 0x4400c43bf812a 0xb92005c0150016 0x32008c0a504a6 0x165c13d889d07e6)) (q (w 0x5625584b113ce 0x15a41de82a30019 0x6bc1de800c84f7 0x165c55141af98f2) (w 0x26c413d42a3836a 0x14213dc1590ad2 0xdbc0cc806701be 0x2a441c3890e80a3))) (q (q (w 0x15a425c886710de 0x7f40e743bd8956 0x30c4fb827083fb 0x16fc38b800c8787) (w 0xbc30c43c58b32 0x95612a8932805f 0x8465e688ef0421 0x3212fc24b04bd)) (q (w 0x12c457685ef0b7e 0x6bc2b882da8797 0x4240d343cd9686 0x2c6a084c89704a6) (w 0x15740e243d18c22 0xf4e18a8af4838b 0x3a1edc0630bf1 0x11dc006400f81aa)))) (q (q (q (w 0x99c63c8c2301ab 0xfd61ab83aa87df 0x10400ec1710039 0x12e1b5843d0096) (w 0x295431781b51231 0x7f21b5c00b0ad2 0x2f342758217032e 0x31411d44078016)) (q (w 0x292c0908304881b 0x2c00a41218596 0x7f2090c121002b 0x139400684eb081e) (w 0x4b44b380490126 0x7f60058405087a 0xbae09882eb028d 0x37c21e80a703f9))) (q (q (w 0x4c41758019163a 0x1dac1768405066e 0x139452340a78016 0x2d1c1df80ac83fb) (w 0xfc400640ad8262 0xbae1218b47015a 0x125c1f182ff0705 0xbae09882ea85ff)) (q (w 0x7ec092430580a6 0x158c2f3872b0e52 0x1cd2092c303093a 0xcde64480e9060a) (w 0x12741f0855f1681 0x104e2cd85d8877f 0x1bc43948a5f034d 0x165c1c744158db6))))) (q (q (q (q (w 0x1fe42a385d91042 0x321c7c00b05e6 0x15fc2cb8573075a 0x99c27843ad8b0e) (w 0xcda210c00b1846 0x11243be87290c4e 0xf6c35a44238606 0xc9413e88f11802)) (q (w 0x19ec30889210dae 0x28ec37286e30d22 0x287c537427d8496 0xfc431c8449981e) (w 0x24e437e85730b02 0x151c1c7822f0f8a 0xe841d2827d0ff2 0x108c329839b072e))) (q (q (w 0x40c2e38801077e 0xc0c20287cb100e 0x9f622f8421102a 0x1b2426a8bb91209) (w 0x11c424e83e1024a 0x1122092c3030ca6 0x24e437e8a7306d2 0xe841f1839b8f8a)) (q (w 0x9f42118125072e 0x1f2c40381030b8e 0x117c2108815080a 0x1cd46078c4884fb) (w 0x11260ff8700874b 0x4963e588070249 0x1424345869f06f5 0x117618188cf0646)))) (q (q (q (w 0x252c27e80351445 0x117440e8597087a 0x16041f88639181e 0xe3c2a3822f0ae6) (w 0x101440085250ff2 0x24e41258421102a 0x1c9201ac7c50dfa 0xda43cd8c0f0306)) (q (w 0x24e437e803514e6 0x205420283030f8a 0xe5c1d083e30842 0x49201ac45f04fa) (w 0x108440a80350846 0x244c08185c708be 0x1f2c4038430806b 0x1d2421088150582))) (q (q (w 0xd6489803508be 0x1dac58d894d066d 0xd4409846b0e92 0xd440984c7102a) (w 0x4961058770806b 0x1bf201ac9130069 0x1ed213ec7d102a6 0x1bc438e810902ae)) (q (w 0xf4418082fd0db6 0x2004294818b0b16 0x1dac21587f904fa 0x201c3e580650586) (w 0xe3e03286088213 0x1c3402f82210975 0x1a2c3698a4d064e 0xb0c0848815071e)))))) (q (q (q (q (q (w 0xfac3a487cb100e 0xd4235846708c2 0x426261891480bf 0x1f2c40387070ca5) (w 0x1fe21c7c03500be 0x1f14032827d0a32 0x17a420c863a87a3 0x1fe2211c13100fe)) (q (w 0x2b02215c52b04fa 0x46420e84390066 0x4c403f84230bd2 0x288c1e882b1074a) (w 0x1d242028939071a 0x17c40984931002 0xce005845f006a 0x108a08cc00b1845))) (q (q (w 0x51c1e8843b0562 0x1f141d28a73001a 0xe841cd438d8016 0x132c24e8653072e) (w 0x46440a838d092e 0x200401987c50856 0x1f2c403803508be 0x1d2402f8813080a)) (q (w 0x20840c084028067 0x18ec091810905e6 0x51c03f854d07ee 0xe9426189390262) (w 0x17c409845f0926 0x51e00580350e92 0x17c409845f1845 0x11403641818016)))) (q (q (q (w 0xfc42b980ad07ba 0x7f411d82350136 0x11600587c51382 0x24400788590ffd) (w 0x3a451180190c3a 0x1d9a007c0c5017e 0x1141a587f902ba 0xf8c1c74045948e)) (q (w 0xe94022800f1552 0x1943a4881308be 0xcc0a38181102a 0x22a2007c03500be) (w 0x127432983a10c1a 0x205400784970996 0x19429481470302 0x17c3e58807006a))) (q (q (w 0x2da43fc400f8066 0x1943b287a102aa 0x10542c940338582 0x189c210868f102a) (w 0x19429480e90c4a 0xcc40087cb100e 0x3c23484630582 0x17c409803508be)) (q (w 0x3e18e803503de 0x52c1658111089d 0x341f984da8067 0x279a009c01306e6) (w 0x2ccc13783f3078a 0x23437e40358e2a 0x141c26e83f307da 0x244c00787ed087e))))) (q (q (q (q (w 0x12cc56f843a808b 0x101422f80451002 0x244c00787ed087e 0x48440a40458016) (w 0x236033801880bf 0x4d41ea83990019 0x11461887488137 0xf9400640459226)) (q (w 0x2052088c28d0d66 0x204c2028045006a 0x3c3f684b30222 0x1fb421f845f1226) (w 0x442007c913001e 0x12ac06340358966 0x2ccc38a83f3001a 0x2a1c2a383ac808b))) (q (q (w 0x51e0c581aa818f 0x225c0ad86751019 0x62c12580a504c6 0x51c12f85af16ea) (w 0x2941668896828f 0x1944e8414b9056 0x1104438415b8ee6 0x3c31b87b68303)) (q (w 0x7be0c6843c8357 0x2a7460783e1144d 0xae465184d3112e 0x98c13081610562) (w 0x1f2c40384010cda 0x22ac34a41618496 0x3a41dd861f0cb2 0x16ec2a68c0f0dfa)))) (q (q (q (w 0x201c2eb85db09a6 0x217438481f90f96 0x24e20fcc00b0bc2 0x24c4dd812d07ee) (w 0x3a439a8053026e 0x19b406686251912 0x7e4158826115b6 0x2c38485e110ba)) (q (w 0x11a43db845f0496 0x1d243f6800f08c6 0x4aa0d5c9130356 0x37407989930a6e) (w 0x620fcc00b0266 0x8d62028b1d0102 0x52c33686251401 0x16bc11a880116ea))) (q (q (w 0x2d6a11ac8070f96 0x8ee5e08835059a 0x986125820b0ee2 0x24f40fc82350ff2) (w 0x1edc22f8493093a 0x119c3e58807001e 0x8d6235874908c2 0x98e1f0886d1019)) (q (w 0x19b431287c90475 0x2dd413186ab0296 0x288c04b414b8b5e 0x9f4040885d097a) (w 0x25e00581330712 0x201c04b814b1001 0x98435540978f96 0x2cfc3b880e68477)))))))) (q (q (q (q (q (q (w 0xa7406c80030ca2 0x184441b88590722 0x1b6c36886cf0c4e 0x52c11d83e109aa) (w 0xe12585af0416 0x327c03c806904a1 0x4520a5c00b0266 0x2fc0798993021a)) (q (w 0x1fe2086c00b0266 0x1f2c40380970006 0x1edc11a88130fda 0x1d242308467001e) (w 0xe3f6881308d6 0x29412f8a41112d 0x187c30e88ab1062 0x201c3e5806501d2))) (q (q (w 0x25e2308467093a 0x101413e84bd1639 0xfdc03f80aa8417 0x2002055c00b0266) (w 0x1f2c403820b028e 0x7e40848a46828f 0x10340a38019017e 0x192c4b588dc828f)) (q (w 0x14ac032823b07c2 0x1fe420287cb100e 0x11ac3a48097028e 0x3c3db846708c2) (w 0x1e94037420b88be 0x2714173817d006e 0x31404283550236 0x1cd201bc00b0266)))) (q (q (q (w 0xdc00c80ab1556 0x25c0a3820b1272 0x118423587490006 0x1edc0d5881308ce) (w 0x244c22f87ed001e 0x24e41d980b88007 0x7e408a859b0b3a 0x37407980fd0176)) (q (w 0x117c0998003017e 0x11ac3a4800f0f6e 0x1fb40d58813080a 0x1f41fd40039226) (w 0x15fc0fb8017079e 0xb9c2a5816d0472 0x2bc607403782b2 0x29d43a4406f80a6))) (q (q (w 0x1fb40d5881308d6 0x3c3db8003102a 0x29d2001c00b1226 0x12bc05140858016) (w 0xd4c00140978952 0xb2a007c00f0f6e 0x110c00940a38282 0xe22f8003001e)) (q (w 0x52c511810d0031 0x9c54b87f8801f 0x22dc269816113fe 0xf8c1f486db0e6a) (w 0x31b4313830907be 0x1d240ac80e3106a 0x4dc56640138016 0x322430087351946))))) (q (q (q (q (w 0x1b543138635031e 0x1b1c3e588070db6 0x4dc64e40278496 0x135c1f4873509a6) (w 0x10043938679004e 0x9e00587cb100e 0xce42a687eb0bb5 0x9a055c4c31272)) (q (w 0x1d2400980cd019e 0x3340f783388027 0x217441a87090a9e 0x2ac00982fb0622) (w 0x201c00184010cda 0x1d2412581590f96 0x7ba009c00b080a 0x33424483391272))) (q (q (w 0x217441a87090a9e 0x2c20282fb0622 0x4c3408814804f 0x4ac09b8c0e8027) (w 0x414262831501d6 0x334312863301d2 0x2cbc56d88150cda 0x4c40982cf03c6)) (q (w 0x200412587490006 0x24c1fd40138fda 0x1e6c4d885850432 0x2312055c1970ada) (w 0x1e6c21e8183019a 0xce4607893906d2 0x27fc38484d30912 0x92c20280270156)))) (q (q (q (w 0x9e009800b02b2 0x204c167826b1195 0x4c13d8815004e 0x294c009c7ed0e92) (w 0x232441540278016 0x92c09288348157 0x122c23c800c815f 0x1fe2007c00f0173)) (q (w 0x21743e58037015e 0x4cc0ac833505f6 0x2dd416686510562 0x16bc05582bb1002) (w 0xc0098a75102a 0x2c40380271026 0x1cd46078962804f 0x29cc028800e806f))) (q (q (w 0x1fb40098003006e 0x7645ea400f804e 0x187c1b38601135a 0x2ac06980cf0d12) (w 0x204c1bc802b0b62 0x10c440a84c507de 0xb043e588070006 0x4e00587490f6e)) (q (w 0xc8c2688bf9129d 0x22ac34786db196a 0xb0430f86250c4e 0x134424983ee804f) (w 0x189c2d886db1026 0xae00580030c3e 0x4e3f6800f0025 0x31ec0fd83e30729)))))) (q (q (q (q (w 0x1df419188f309ae 0x216434786db1202 0x187431286271062 0x1f1419b40518606) (w 0xc028833b1026 0x1082028c7cb100e 0x1dac19b40af891a 0x2ee16186070c3e)) (q (w 0x1b6c26881b109ad 0x189431388370d1e 0x2ec40940bf8c3e 0xc0288815015e) (w 0x3c00987ed0f6e 0x4dc6338126801f 0x205440980270f6e 0x3a430f802b0b62))) (q (q (w 0x201c001803700ca 0x2c3f6800f0f96 0x71c14740138e92 0x2942e48bc5112e) (w 0x20dc32486db04be 0x187c31186271156 0x29440748497093a 0x29d440a85af00ca)) (q (w 0x18dc40987cb100e 0xc3f6800f0026 0x2052013c7b70016 0x135c05783e105fe) (w 0x2fc34786db1026 0x294407486250c4e 0x1f2c403800300ca 0x4c00787ed004e)))) (q (q (q (w 0x4e00581ce801f 0x249a013c00b10b9 0x2c163402b8016 0x1460058428806f) (w 0xb6a057c00b1389 0x2c50240bb8016 0x37600589de818b 0xc32075c00b0615)) (q (w 0x2c48f40f38016 0x416005838a81fb 0x2b8a086c00b073d 0x2c64341158016) (w 0x49600588808237 0x13da093c00b0525 0x2c21d412b8016 0x52e00581f2828f))) (q (q (w 0x2ec20b0c00b17d1 0x2c05a416d8016 0x5f6005820c816b 0xb620c7c00b189d) (w 0x2c26741978016 0x6c600581e68357 0x32320e3c00b0445 0x2c4f741cf8016)) (q (w 0x78e005838683b3 0xeaa0f3c00b0679 0x2c05041ef8016 0x7ce00582068143) (w 0xef20d7c00b035d 0x2c1e641f98016 0x3f7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14429167669),(2,139104932773974),(3,2040039),(4,136903559659584),(5,163),(6,14631420108),(7,136354475991093),(8,8458527413569567915116554631888940),(9,12483674284),(10,140203236532439),(11,15369609380),(12,9798992004),(14,8449401510561984184360),(15,11364455386441161293829),(16,125909182652621),(17,8117450199125244149812),(18,15680038727219794739205),(19,12953575596),(20,1026874047126208553),(21,106115221553309),(22,13134644787616005505101),(23,8449410521610939695156),(24,139103321989173),(25,139103322169501),(26,1139534415548580055),(27,103915527053364),(29,139103723774005),(30,262474118076930293647676858374),(31,136901613223976),(34,1148541614803321047),(35,1751958533525987372),(36,15436669071),(37,4645221509601186605065140856848424),(38,999917878962176135),(40,106115557081140),(42,982999348172499781776480477213),(43,7674683292164526555269),(44,136903693598760),(45,95118829191208),(47,136354543100030),(48,9298230995219213844621),(51,79723788034088),(52,79723788017704),(54,75325540171817),(55,1117005420483026953),(56,1612349146651205673),(57,1031443075682246804),(58,8458074321168365905515481684746257),(59,15385147562957692182545),(61,1022615550695096432830133616681),(64,127008962027560),(66,140202162528413),(67,16980295766),(69,139103523578070),(70,657605269384101928),(71,1031443076353261701),(75,1031448024693047511),(76,828759099466383400),(77,9408852909568586104989),(80,9335020881330796134440),(81,123709488111773),(82,169333179768885),(83,77077470609135694175674420),(84,68916446482411162749247630),(85,563017029805113397),(86,8043717261627418091656),(87,106115557081245),(88,584376917884796147473044504628),(89,1022631564349997881333666717737),(90,136904097628375),(91,572010484829003824),(92,14832746653),(93,139100905914420),(94,86321663205428),(95,84931650950845872730546229),(96,10000425012),(97,86321663090740),(98,140202632265900),(99,9335083946572611190959),(100,10000310324),(101,16711688232),(104,5699666615676275420161756730236981),(106,139103053660364),(108,210015244501051),(109,56830784629256706962851107893556862980),(110,140202632290476),(117,828760199649271860),(118,125358822285364),(119,563017030878797853),(120,118761685901447),(121,1148524020200898612),(122,4021840619162602684460),(126,140203236270257),(127,986406527840714899),(130,109411407282228),(131,10478448742390829391884),(132,125909048418501),(133,12013690932),(134,1148513574035103796),(136,9335065933273747882199),(137,6936818032816577216652),(138,9408866404422468894877),(140,140204712902876),(141,139102986289309),(143,846777896961212453),(144,17114603735),(145,936844940499099788),(146,140204712665279),(147,139104999555229),(149,139102986289204),(158,136354408931537),(162,122609976574048),(163,1040453574210543748),(164,139103322087600),(165,13960208573),(166,136904097587406),(167,981903479848280197),(168,123709756735648),(169,127008962724045),(172,12953460776),(173,463926291520200745),(175,846777896962129972),(176,17114325164),(177,107598382910851810972770309),(178,828760198978109492),(179,990910679371456564),(180,1265580220942393389),(181,828757449729155124),(182,139103590424753),(183,90718635196456),(184,125905154768936),(185,14093884498193162969135),(186,106115557187636),(187,125905692565556),(188,125905155432500),(189,34897343597550057887119129673395410492580658888748),(190,9408970011955728621740),(191,1026915284114505769),(192,136904231805024),(198,129756265242800),(199,12953518237),(201,507587455961990950708201242668),(202,96218475716648),(203,17114521772),(204,127004801294376),(205,127008761045127),(206,95668719894569),(207,126455515504774),(208,105565531840553),(209,106115556941876),(210,123709958054086),(211,108211847831768195333365839),(212,123709823770769),(213,123708011642932),(215,1148557009174061108),(216,1148557009174233277),(217,1585335794821365789),(218,127008761045032),(219,828759099600830504),(220,136352328261673),(221,11474343244840013709353),(222,2398355979150572199958),(223,129359711841280129877147701),(226,140202832945215),(227,7674764375102713897012),(229,391848905870377013),(230,16980385985),(231,1148557008100360349),(236,17114456236),(237,139101174472756),(239,5838979125),(241,12483698728),(242,3210048756537667059734),(243,56221839806623085169639464),(244,4685950429614880235561),(245,123709487816756),(247,1148543813490868276),(248,1117016417613045964),(249,56221839806624734437081128),(250,138554371768461),(252,140203236532264),(253,1148557008570081332),(254,8449599697538193670292),(256,136902151184436),(257,1013431976446140573),(258,7261414630130764430353781572075586),(260,14093884498192760496175),(263,9408965495159814340742),(264,1148544913941979177),(266,15839125671),(267,127008962355252),(269,842263300809064500),(274,1441220604597739537),(278,106114751782952),(279,11879702568),(280,1139548160517480500),(281,4612235510913610252317),(283,106114751766568),(286,10537312308),(288,4612172442925433061398),(289,11879456808),(291,572017632325853249),(294,1711436584387829820),(295,15385134050510213914643),(297,4021840609816753848364),(298,1017933926738911284),(299,4686022491058282995759),(300,125906430500916),(301,106115557072948),(302,1139528916379344948),(303,1387177408263987241),(305,4686022490508124471375),(306,1062975419294580776),(307,17114833101),(308,76473265994285508910686260),(310,103916265185332),(311,77077507516135194125549774),(312,846774597487591476),(313,139100570230836),(314,846777896022474804),(315,106115287646248),(316,4612122919273859915805),(318,1117019716550607063),(319,8523413693776159121509),(324,139100906020916),(325,139100905775156),(327,32946918338680239438708780),(328,4685909891719199424534),(330,140202162569366),(331,1139537714687459534),(333,8782597832631763190715382524772374),(334,114859316620756203868667949),(335,69219305189674169667272806),(336,436899197472710678),(337,1148544913472086056),(338,9298023808193461977243),(339,468427693399597064),(340,7895909093815544946774),(341,124258908332187),(342,2535563672762512274618839613325341),(343,14161658060),(345,15503982688),(351,12618969193159205863511),(354,1441187617906696221),(357,15101255840),(361,307041168527758110209454997532),(362,828760199582089268),(363,1135033558256771113),(366,2832537684056136789855388580817790189064912949),(367,115465624213968196416708655),(368,1139529467074682932),(369,6912548900),(370,1878069771338522677),(372,127008761323727),(373,981871040161447976),(374,118208037281844),(375,11073806377),(376,140204712501300),(378,193520556818511),(379,1010196854899879905402200621122),(380,68916889231285581740482612),(386,981871040160661513),(391,269902968788186869195566759985),(393,6457112606110146134056),(395,63145470000283397004500115044417675293),(396,563003285842878534),(397,84628718488134521172017170),(400,114859759342613973703311405),(404,68010194789996373361197108),(405,1031448572635545640),(406,32038674262801896899411984),(408,7121298999746991915048),(411,1261144249736601640),(415,16979828788),(416,139103120875677),(417,136902150512727),(418,571996005891846891673629016196),(419,1148544913673560104),(420,8301741978034784763944),(424,114860939934234693262360653),(425,15101255873),(428,125358017388676),(437,9408879931164336685096),(440,68723839295510),(442,1387164214124494853),(443,8191345281055680061594),(446,876646),(447,1013432526202044576),(448,1416267479735343670697610428981491993435193373),(449,15053020595190753755202),(456,1860056473280094255),(457,123709823836356),(462,1148544913942167745),(465,15238051006223309529110),(466,136349106315358),(467,126455515504777),(468,1022632168038130917407990292518),(471,13134550210374361554989),(472,1116972981668618280),(474,34087410778120),(475,140203236507841),(476,140202833707198),(479,572013784035090494),(481,66497856856305024539598900),(483,2293767),(485,1148541614467678398),(489,140203706294465),(492,932349587209011350),(493,19949084011750379718066185),(499,9150584977888808321156),(501,136893560168489),(506,9408870920114911879220),(512,15827878430676097712157),(515,9408879935013968576552),(517,1013430327178879111),(519,8449626711987856973876),(520,17114808495),(521,1139540462862303411),(534,6936846556150277352340245331492868),(537,77078245444445487419154622),(548,4095636594410358448172),(550,57126430927220841975914525),(552,311998672632262977016006098952),(553,139103322169477),(554,1860056473280561217),(555,292768064196550678),(556,136903694753844),(567,269902968640626434001976442908),(570,5839044670),(577,16710533160),(594,2150173131189928839054456693186604),(595,311992929939422362203222278210),(605,551315923019910383822771350907974771392556),(611,69827377504309),(614,986391683225854100),(617,106115624304785),(620,76473265985273361249894452),(624,9150598491436335333533),(625,1062975421308510260),(626,125908712800453),(632,1148554259388358860),(636,118760410341428),(646,14362132566),(648,38387896273771601955659817),(651,193520556802065),(662,1616849446199934984),(665,103366442246196),(666,68916741657315399273840693),(668,2150190453584401461496005454520324),(669,3579091739246523285552),(673,1639370194458083372),(674,125909249400884),(681,1071983710746165256),(684,7139717697535322645810782765695020),(685,572025878663061569),(690,51509735027119074660946957828498800644),(691,15839395889),(698,1148544913673674942),(701,103365100068916),(702,4259615214474626482376950595803867541219426348),(723,14362001472),(724,16711868600),(738,125907236134964),(756,7564011834922329342097),(757,68725315641373),(762,16912449632),(763,3375126),(766,3449113),(767,1751958533056086060),(768,1824111785142272006),(769,1842008532686258180),(770,3514711),(771,1878069770264739893),(773,136353803632693),(775,1139540462593613972),(776,3547445),(777,67),(784,8191223667918795579534),(786,3514649),(787,3547417),(794,3547421),(798,12618689956779578343446),(799,125359426822244),(800,252559716987521837668862312452),(804,3481897),(808,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(812,14942340130748496445506),(817,162734633459748),(819,77078282130749906077515828),(824,120411020042388),(829,3547447),(840,3547457),(846,1026939476390346884),(847,3449161),(848,3481929),(849,84931097580054907558871062),(855,4611924736697375571976),(857,16980336856),(858,12987985065750416695304),(860,423386197889564680),(863,16711688244),(867,6912622599),(870,20937876497285489741964483696322510914),(875,3514721),(876,6247244631740855199448113017634822),(879,3416421),(880,3121509),(885,38387896273771601955635238),(894,136354073264332),(895,4686035996358532907030),(897,572025878461734977),(903,292768063391186961),(907,8523409190731657134287),(908,1116978477883990077),(920,572024230267854908),(926,3837359667078345818120),(928,968389378672681031),(935,136904097587350),(937,139102718140621),(939,15053034108739421585474),(941,3837215535395447840806),(942,140204712902846),(943,1148556458747240655),(946,32988905897992),(949,17114554525),(952,218257487486980),(955,138555176222816),(958,1720444883154198590),(964,2535563670948496279326200072478766),(968,3579091739247999762454),(971,1040449725517127830),(980,15975348776831556067336),(991,3837138962656239206408),(994,139102919516317),(998,136349240836228),(1000,127008962699471),(1028,1387177408666705956),(1032,1477290086164463657),(1039,2892057),(1042,1720444885033271358),(1043,51682885550102),(1044,423386198426435592),(1045,20670021685),(1046,3383639),(1048,3383607),(1050,4161183766),(1051,3416445),(1052,4612235510914550038588),(1053,1589839396126687324),(1054,4612235516962065334364),(1055,4612235513113774637133),(1056,119697677108564913964982318),(1057,2293847),(1059,1135012671898640540),(1061,423386199231741969),(1062,1589840493758890006),(1063,1544804497485185046),(1064,1040401339421261911),(1068,3383679),(1073,136350247157824),(1074,139103590383803),(1075,140203706269883),(1077,4686022494356415168604),(1081,140204511518913),(1083,47832917049397),(1084,1585335794821480477),(1086,1013428677844287638),(1089,1720444884831944769),(1094,227053312294950),(1096,139103590645948),(1097,139104060145843),(1098,89464348029149190027550728),(1099,262470492037476332793191841836),(1102,1148544913740849359),(1105,572013784035156033),(1106,4686035998008270356542),(1109,3416373),(1111,6308945958),(1112,7896071240446439505981),(1113,6308945990),(1114,3383655),(1115,1585336894333083677),(1116,139104194699472),(1121,21104029996757999467943174895263260718),(1122,27490341011464),(1128,4612235510912603635741),(1129,2629929),(1130,58488567378209362966962027421277470764),(1132,17047494782),(1133,1860056471401144342),(1135,140204713033950),(1136,1842020080779714564),(1137,170430141284371),(1143,140203236565127),(1144,20804255763),(1145,175930383802416),(1148,4686022487209388245054),(1149,2924897),(1151,3579091739247999860806),(1153,1711437685778513980),(1156,125909249663172),(1157,869291495843684413),(1158,292768064666509362),(1161,2040023),(1165,4612235516959917588540),(1166,3468379744108309430294),(1169,136354543149262),(1170,4686022485558174400572),(1175,2293801),(1180,136354408882380),(1183,1396185709312221237),(1187,1540300897656692758),(1189,139103590695076),(1193,170428396429350),(1196,6912925737),(1197,1071983720075542734),(1200,6510313489),(1204,572008834085126182),(1206,562985691710398486),(1207,1139535514053419196),(1209,1441220604597878813),(1213,55528894382121),(1215,986376289861664908),(1218,125909249327237),(1219,8781681617762845589669),(1220,292766964349321224),(1221,18790817814),(1222,572025878327337020),(1225,990895282853224595),(1228,1333121018595975206),(1231,2891784),(1232,3579082717203525869585),(1233,1071983720074371111),(1235,123709958054038),(1236,2040033),(1238,1441220604597764125),(1242,1333122667527872550),(1243,3800421128089433776150),(1245,936844940499099784),(1246,38387232159456451411697686),(1247,16711950520),(1249,1013430327178879174),(1257,6912983127),(1259,1013431976446255264),(1260,572008835561562153),(1262,1031448024223162516),(1267,140204511650014),(1269,7674714826158011121799),(1272,9408852906269715611783),(1277,53332153065494),(1278,126457864577158),(1281,1720444885033402430),(1283,9298194926832661831741),(1284,1747456585514975276),(1291,1720545490481061935),(1292,2547734),(1293,4612122903329531731990),(1294,1148524020469465245),(1297,136353871487108),(1300,11252991316006586122306),(1301,170427591024662),(1304,14020088501504192159789),(1306,13208337187768711766095),(1310,980554901272097694702830632989),(1311,4686035998008136097852),(1317,140202833797270),(1318,1441221708136063035),(1319,108312969494662),(1322,1148555359436914878),(1325,468400752277356552),(1330,14093884496543492988990),(1331,13208422760010325221414),(1334,8412697201091672653972),(1336,932341890627543180),(1341,193520556818449),(1344,981902380337037398),(1345,74959341374821065919332360),(1347,139105000005852),(1348,31434469665959508711882760),(1354,197366498344998),(1358,122408425186410819356295234),(1362,1720444885033402462),(1371,37782510954696409709248534),(1372,120960977502356),(1374,129757876101284),(1378,140204712624285),(1381,628945781760990156851004973196),(1384,563003285842878486),(1391,120960776290437),(1396,1013431976714281105),(1398,140202833731774),(1401,17114456257),(1402,140203706294462),(1404,1139548160517439645),(1407,17114833071),(1410,972895731106570390),(1416,572025878327336989),(1418,16711950551),(1421,169333179818037),(1422,1040453574143393927),(1423,123709555318944),(1424,140204444491933),(1429,18790662161),(1439,218257487446025),(1441,140204712960188),(1443,7563957791726800871560),(1447,140204712960220),(1448,140195182403647),(1451,193520556818509),(1453,314468809833471633322033012780),(1454,63144333702548070753345090521059696648),(1456,227055460081726),(1460,139103724937380),(1462,140202833838225),(1463,1720444884832075841),(1464,562985691106279432),(1465,1148544363783618662),(1469,9408974511706863960236),(1480,436896997912526856),(1486,170430141284405),(1487,17114554558),(1488,130857387704455),(1490,14906410421716554948637),(1491,1387164214594281513),(1494,1860034479557951510),(1498,2251609936497299083896645445173292),(1502,1819512526996881452),(1503,140203236565190),(1504,4026966038),(1506,193522435891277),(1508,140204511649982),(1513,423386197755600918),(1514,1819512527936544812),(1515,123709958094993),(1518,106113677393948),(1520,767560909431251638797497368598),(1521,17114579119),(1525,59243416400319521383055493),(1532,193520556679197),(1543,16644177929),(1544,127008761045158),(1545,136354543165644),(1548,140204377366732),(1549,1116984526607818884),(1551,172884213794315999365151217887529065201710),(1555,175926222905385),(1563,5838962741),(1564,68725315739701),(1569,1117024113858846924),(1570,1135030266232430748),(1571,139103590645924),(1578,1139547607807819828),(1579,572025878663061566),(1587,136351857418281),(1591,1148544913942167758),(1595,8818115691462561349724),(1599,127001042673703),(1604,2293777),(1605,18792513680),(1608,1148557008704413871),(1616,14905446628856040898589),(1618,1441187619047596049),(1626,1441321209911746605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733369 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a005c00b07e9 0x1d2416780ab0b5e 0x734409805f8006 0x2052103c00f0f6e) (w 0x28c1034085810a 0x1eda051c7b7001e 0x14d443e420786a6 0x3c202843f08a6)) (q (w 0x11fc04b81108417 0x4460078097887e 0x17e409805f001d 0x82c02f41118222) (w 0x16bc055405f8222 0x10fc2408045102a 0x28c161800f0006 0x17c00780331026))) (q (q (w 0x10fc23f80348007 0x8dc0138332801f 0x6b2019c02b0266 0xa01ac18705be) (w 0xe9c04c40039226 0x19244cc4045836e 0xd3c0ea86230a72 0x1d9452d80e912f6)) (q (w 0x17e032815d02b6 0x1bf2051cc0f01c1 0x10b2070c29f0042 0x22ac3128605003e) (w 0x2772088c6730cf2 0x209c3ef415b8042 0x99c37e415d8006 0x57424d881515e6)))) (q (q (q (w 0x7343f684470d66 0x5763db80030fbe 0x7c285824f0ac9 0x92c14280d9053a) (w 0x82455288370b5e 0x19ec31386110e4e 0x18f436186bb0c0a 0x204c40387cb0936)) (q (w 0x1f7c400836102ba 0x6a416e401f8006 0x303c17d845f07f2 0x1abc43b80ab0a7a) (w 0x16bc3a482cf01de 0x5641258813102a 0xc3ef880112b2 0x2eb4485882a8157))) (q (q (w 0x39430f861d1156 0xe141f684e0830f 0xd8460781868353 0xc3ef895902b2) (w 0x138403781868413 0x2ac240820907f2 0x20041b0895902b2 0x1fb443180030fbe)) (q (w 0xd840ae87b7003e 0x205400187df1002 0x1bc6098ae8803f 0x17ac3ef40ab981e) (w 0x124c41442098006 0x1bf4057806f17c6 0x8243a4876b143a 0x1f7c1b0895902b2))))) (q (q (q (q (w 0x204c00f8af30006 0x1f7c400836102ba 0x29ea00fc0030f6e 0x442037cb2b103e) (w 0xf4142891d07fe 0x1b3c1a883c7053a 0xe8c388861d0cca 0x16bc125850703d2)) (q (w 0x315c18383090936 0x3f408a8a1c8223 0x1d240888815073a 0x204c40387cb0bd6) (w 0x1edc00187df0076 0xfe42c340fd803e 0x1abc0778c0f0a7a 0xa7401e40ef8496))) (q (q (w 0x22ac41b8391014a 0x3941b1861f0c3a 0x12040558187118a 0x1f7c40380ef0e92) (w 0x5642d7824b0006 0x1f7c01d88130a0e 0x63c3a4403d8006 0x92c0328c670d5e)) (q (w 0xd1c01e8814814b 0x1f7c01d8813014a 0x3f43f688630006 0x1f7c06b87b7003e) (w 0x1d4c621401f8006 0xf6359857f0b0e 0x7c052c0d7136d 0x1f7a055c0030fbe)))) (q (q (q (w 0x30640e740ef9146 0x1234077881504ce 0x34407440ef9026 0xe0c5e988e100ba) (w 0x126c51f826308ce 0x303a02ec2c30b5e 0xcda07ec05305d6 0x1f7c40387cb01a2)) (q (w 0x7c05587490006 0xc6402e88150ed6 0x1f2c055874901de 0xd8400f87ed100e) (w 0x17600187df1002 0x1f7c01d85eb1025 0x156c40940ab8006 0x7c00187df0076))) (q (q (w 0x196423380be81a3 0x35c4b68bd501ce 0xc3ef88070f96 0x4c0e880ef803e) (w 0x125424c82a310ce 0x1f7c01d88130926 0x2f4a088c5690006 0x7c16187df01ae)) (q (w 0x3f408881158006 0x204c06888150ed6 0x1d2400187df0076 0x1763f6805d0156) (w 0x204c01d89591001 0x2ae02e80030fbe 0x3bc06b82211311 0x126424a801f0586)))))) (q (q (q (q (q (w 0x19405580030fbe 0x2ac08a87ed00ba 0x7c052874880bb 0x1f7c409803b1002) (w 0xd0437e40a58006 0x6a411781491826 0x17423f80a50236 0xec40089591026)) (q (w 0xee00187df1026 0xec16180030c15 0x1dac04d401f803e 0x11bc2e5403b8902) (w 0x3d202ec5af1206 0xb943478cb50db2 0x187c31288ab0c0e 0x2ba04dc2c301d2))) (q (q (w 0xae0158033045a 0x124c24d83b71029 0x11ac13c88fe8067 0x2f542d988d0814b) (w 0x1a8a055c659112e 0x20d2057c84301ae 0x35c05788b316a2 0x35c4db87b8815f)) (q (w 0x143f040d18bd6 0x7c0018008800b 0x3be4ac88048013 0xbaa07ac49d04c5) (w 0x446034807912fe 0x2400f84c70009 0x26a43ea41158006 0x210417582a88293)))) (q (q (q (w 0x32240298b3f0e66 0x1a2438e8b9f0136 0xbec17e83010c4a 0x33c33688ab0c22) (w 0x1ef45e08b1b121a 0xb0c12586c70fb6 0x7c00387d9000a 0x1f8c4d487d50006)) (q (w 0x7c0018009022a 0x4410e83268137 0x2fc455868f08ce 0x3a40ab861f0c4a) (w 0x14a4161805f16e2 0x1f643ed87bd00ca 0x14004809b000e 0x7c0a48003003e))) (q (q (w 0x70402240038006 0x46065801e8013 0x1eb43d8849b13a5 0x7c00180070022) (w 0x26e57f812680bf 0x2ba05fcc370005 0xd845a187af0a4a 0x2bc15880be815f)) (q (w 0x443dc87b10f76 0x7c02f80070006 0x1cba057c01f1352 0x189459580e5060a) (w 0x1eec3d9876b037e 0x171c068873f01ae 0xc00f80070f62 0x4602f80af0022))))) (q (q (q (q (w 0x6202fc0690119 0x26a4008408d8222 0x286449f4011803e 0x2be00180d70022) (w 0x2fe17d8b730eb9 0x72c3a382b11589 0x201413380bf08ae 0x35c00f80071006)) (q (w 0xdd43fd40bf8006 0x32d414280c701b6 0x20b4347822f0682 0x46c24988ab1062) (w 0x209c30f861d0c4a 0x1d34071848d03be 0xd841258817101e 0xc06b80bf136e))) (q (q (w 0x64c00640c78022 0x15bc0e8880b0b7e 0x17c4062875d0bde 0xc0424984950932) (w 0x77c41382fb05fa 0x32e00180d70c26 0x1ddc3a285b90135 0x26dc1b080c70196)) (q (w 0x4400180d7017e 0xa04dc0af003e 0x4604d80111872 0x237c08c856f01a9) (w 0x26a400f409b84ce 0x1ff40f440118022 0xc008801f000e 0x2be001801112b2)))) (q (q (q (w 0x1c3f380310f61 0x440018959003e 0x2c7c1bf82028063 0x1abc5ee8747088a) (w 0x1f9c3d880d70496 0x2bc01882d700ca 0x4400f80070006 0xdfc4eb800c8063)) (q (w 0x2be2228b1f02a2 0xc00889590061 0xc600f801107d6 0x1c1338b730135) (w 0x1fcc00b800c817f 0x2e9c5798b9f02aa 0x2e745f0880905f6 0x22ac418825f0166))) (q (q (w 0x1ff4008861f0c3a 0xc06b88050f62 0x7c003824b0062 0x35c05f82d71316) (w 0x4400f8007100a 0x2422018c0030062 0xc2059c00d09ca 0xe008800312b2)) (q (w 0xc740d085a5003d 0x2ba001c0110006 0x2b2c2bf4011826a 0x70411f854b00fa) (w 0xc63098400803f 0x3205fc0870fc1 0xbd432c40c782a6 0x32e5fc88b7153a))))))) (q (q (q (q (q (q (w 0xa5a068c2ab06ed 0x122406a40db8fa2 0x31bc108857481ab 0x39623382f681c7) (w 0x3201dc4b90075 0x2be2088c4cd0bd2 0x95208ac0030516 0x1394009811b8006)) (q (w 0x85c3e881b50656 0xd12093c00309d6 0x2efc04084070812 0x9c20a4c00311de) (w 0x54600185d90836 0x8bc0ca80670039 0x9a45b441538006 0x36e001854701b6))) (q (q (w 0x101420c81090099 0xc06080c90032 0x35420b80f0809b 0xc06080c90032) (w 0x5c400180a081e3 0xc02c40a18006 0x426489881280b3 0x4540a8844d0e91)) (q (w 0x9944a585970b3a 0x5c440387b70a8e 0x16208ac0030c26 0x45440a41518882) (w 0x456001815103f6 0x422047c0c9011d 0x28608480a1022a 0x28404bc0970fd9)))) (q (q (q (w 0x9d2050c10902a2 0x47a08ac00305de 0x45407882e30826 0x9cc3a4844d0006) (w 0x1edc3e588070372 0x20040fd88150a8e 0xc050810901b6 0x25e4898109012e)) (q (w 0x15cc2c1813d07cd 0x138c05881770026 0x224c06a8597031a 0x5b444888650462) (w 0xc0ed84050a8e 0x16a2050c0970212 0xc04b80a10402 0x228c5b48800812f))) (q (q (w 0x311a050c00302e2 0x1fb423f800302e2 0x204c04b87df0142 0xf414481e28143) (w 0x111c00185471686 0x205440980970992 0x2d3a058c7b70142 0x205405887ed08fe)) (q (w 0x2863db88130142 0x2c6001823d0c1d 0x126c02a899f1479 0x15603287cb100e) (w 0x2ec4ac8c911001 0x1d2402a88151686 0x111c00185470162 0x204c04b87df0992))))) (q (q (q (q (w 0x22e202ac0a10f6e 0x136427283ed0ae6 0x2a1c09585990b76 0x1543f6847f0a8e) (w 0xf202ac0031026 0x734223854702da 0xf604b881300aa 0xf402ac0030905)) (q (w 0x1400382d68143 0x2c60508097007a 0x26c0d883d701a9 0x26e2a38b43169e) (w 0x1f9a05dc49b13b1 0x80462a80bb12b2 0xc4d480070b4a 0xf404b80050142))) (q (q (w 0x26c07740a18162 0x2c4050800700aa 0x1604b803d000a 0x11404c81430625) (w 0x5641658259036e 0xc13b8171024e 0x25e00181aa807b 0x31a04dc10b01fd)) (q (w 0x442050c4b7095a 0xa1a058c0030346 0xea2063cbad1346 0x62c19186871062) (w 0xc0bc898481b7 0xa0c0c28bbc81e3 0x1a45f540ff850e 0x4c0a9801906ae)))) (q (q (q (w 0xbb410d8131003e 0x7e0018171047a 0x1a608580c102c9 0x1512084c55f0559) (w 0xc047410b8b3a 0x177400f8c8a811f 0x235200fc749024e 0x5cc3be8a4d0642)) (q (w 0x20dc42c868f0db6 0x187c30e86250c4e 0xc0c4038613003e 0x49c40085af01ea) (w 0x2f143c4401f800a 0x1b6c0b9877d0646 0x189431388590d1e 0x4562d780f50c3a))) (q (q (w 0x16bc18188d1003d 0x1aa00fc7ed000a 0x84c51189390c42 0x2640e4831103e6) (w 0x56402281b704b2 0x5c00f87b704ee 0x7e001812702e2 0x1dac3e6804b0df9)) (q (w 0x86c0f182ed0016 0x13c42028749047a 0x1160018171002e 0x2f5409781d7020d) (w 0x18d419189ad05f6 0x12e164846b0d22 0x58413882a5025d 0x150c27f81d10b3a)))))) (q (q (q (q (q (w 0x1c745e285d10a7a 0x1bdc026804b0db6 0x10f4300804903de 0x13bc06680cf01a6) (w 0x101440386130b8e 0x5c400b84f1024e 0xb242358103063a 0x12e0018005008a)) (q (w 0x1f340cf88470af5 0x2c511843d009e 0x13c409384050b8e 0x40c18e8171002e) (w 0x72005c003000a 0xc0298c0f0486 0x7402580e6803b 0x94a005c0450016))) (q (q (w 0xc8c5e282fd0602 0x20dc34786db0ba2 0x187c312862702d2 0x11423582c90016) (w 0x372005c00509de 0x1edc13b81590012 0x7c40a84f10016 0x1fb40b88017024e)) (q (w 0x3344d340098006 0x7740f080248017 0x15f4301801d0696 0x1d5c0c181910726) (w 0xa1c22f846508da 0x23c4005898d0482 0x1a1c346883110b2 0xc8c492855f0ac2)))) (q (q (q (w 0x13bc2d783030e62 0x5c0f888070c26 0xf43db82c902e2 0x240f58749000a) (w 0xc3ef81271002 0x27f40a5857a8017 0xf2c4f881a50f9a 0x49c0f8800b102a)) (q (w 0x23c2028171002e 0xc3ef8009087e 0x59c22f81688013 0xc045e283fd112e) (w 0x20b45d686db085e 0x3f4073861d0c4e 0x184c3a4823d0ce2 0xdc42138447100e))) (q (q (w 0x1fb406b89fb15a2 0x2f14147400b8006 0x5a441b86db0ba2 0xb24421861f0c4e) (w 0x20041b0800b08d6 0x109c30984ef0292 0x2b442ad8815063a 0x2406b800513f6)) (q (w 0xc034401d8fda 0x26460d81b6803f 0x9dc00f815904b2 0x963db800302e2) (w 0x133407e401d803a 0x187419180e70562 0xc0c5d681350d0e 0xf6001823d01ae))))) (q (q (q (q (w 0xf601e803b1029 0xbec18183b91029 0xf438c81e4808b 0x141b0803d81ae) (w 0x5c400b80450012 0x147a025c003003a 0xac42bd87cd0332 0x35c01e824106b6)) (q (w 0x2af4040853d0006 0x114025880109d6 0x240b88005002e 0x11d2004c003003a) (w 0x24012401786c2 0x4c0cd80188013 0x7f408b811b01f2 0x85c11e81a30172))) (q (q (w 0xc3e884eb01e2 0x184c08a80e8803b 0x7a012c30300ca 0x2e8410a87cd09f6) (w 0x2ae4009856d1822 0x9f405c82590236 0x200427587d1042e 0x8f44038005004a)) (q (w 0xc740dc81eb0fda 0x10f201ec0030012 0x1ea406686a51022 0xfa411387bf0eb6) (w 0x14a426280a70e6a 0x101400480650316 0xf440a81eb0fda 0x10cc33840458006)))) (q (q (q (w 0x2efc2b482110b7e 0x2054022880104fa 0xc11e8009007a 0x2d6c24b8558807b) (w 0x2f1414081d3060e 0x1b6c1248035035a 0x20c445a88590c92 0x1874311862704e2)) (q (w 0x3d417180e902aa 0x14a40c580650c26 0x8f440380030b5e 0x1d240f587ed0346) (w 0x1163a480850006 0x11440081330039 0x24002803d0f6e 0x18045d2401d8e92))) (q (q (w 0x33c30986870c3a 0x304080403d81a6 0x1ec2e085bf0cce 0x36c17d812f007a) (w 0x33414a835b0092 0xc7429485070206 0x282201ec003098a 0x1b6c02385d1178a)) (q (w 0x187c3138169106e 0x205401e80e7076a 0xc741648b110372 0x62c2358065100e) (w 0xfa4330822a807b 0x6b426b80cb03a6 0x192436d80350cc6 0x188c31388b510b2)))))))) (q (q (q (q (q (q (q (w 0x62c03286130c3a 0xd6235892f0a52 0x342728597081d 0x2bcc4398197173e) (w 0xd440a8003062a 0x14277803d0f6e 0xd6004801d100e 0x10f4082809b0031)) (q (w 0x3c425e8a23163a 0xc275840504fa 0xd63ef80351002 0x11b4225830f1235) (w 0x26344b48a890792 0x184c16483030a22 0x201c10385af0316 0x292a01ec52900ca))) (q (q (w 0x13bc01e88151446 0x23c00e8009000a 0x1f7c01a87ed087e 0x102c08289c2803b) (w 0x1c5c49180e1083e 0x1fb421f801d1002 0xc3ef8405006a 0x10c1b68520803b)) (q (w 0xfc4056403580da 0x1edc0378735048a 0xf606b855b0936 0x7c27c817d130d) (w 0x6e41748345041e 0xe744778bbf0422 0x3c401a803d102a 0x13ac00282170ad6)))) (q (q (q (w 0x3400489591002 0x132422380730ce2 0xc11e801d084e 0x18742ae8454803f) (w 0xc0c06b80e70aa6 0x14744dd819c8087 0xd64ad8ba1006a 0x15b42b580370221)) (q (w 0x4d439a83f9006a 0x8f406b83030e1e 0x38c40a84eb01e2 0x200400f87ed084e) (w 0xc004801d12b2 0x116c2b5800c806b 0x9141fc8ae90b0a 0x504194811d0112))) (q (q (w 0x3c401a87b70346 0x256440084eb042e 0x56c2408009003a 0xc11e801f0fda) (w 0xd62d78042803f 0x1bf2021c46b10a1 0x4c49182af01a2 0x20b415f856d0ad6)) (q (w 0x85c275861d1062 0x1d2402187ed0142 0x244ac8801003e 0x1160018005003a) (w 0x1cd41fc81c709a5 0x1fb406b80451656 0x1edc10b80270086 0x200400f8749006a))))) (q (q (q (q (w 0x24032801d12b2 0x2c7a022c003000a 0xd443180450042 0x1d2402187ed00ca) (w 0x244ac8801003e 0x83a010c005003a 0x8440dc81050cce 0x20541ce88ef177e)) (q (w 0x256440084270042 0xc00f8009003a 0x196425280fe8013 0x8f4017401d8c26) (w 0x14c4288401f8006 0x862d78529004a 0x22012c9130011 0x120c004402f8b46))) (q (q (w 0x42c00f40358006 0x165c059401f8006 0x7c08681d90822 0x1cf200fc0030ed6) (w 0x8fc1a5858707be 0x10e001854b0b8a 0xfdc2a485670a75 0x3145cf8a810926)) (q (w 0x1ccc021816103b2 0x1d0c458846b1342 0x14a4002831d003e 0x1f8c00480070fb2) (w 0x1f5401a80650042 0x943ec802f088a 0x860048007000a 0x8601080250b4d)))) (q (q (q (w 0x9600184590f59 0x1c4ac80110fcd 0x14004803518ae 0x1122017c3030042) (w 0x1bfc1b883c90442 0x281c03287311312 0x171c06b802f12b2 0x16bc01a80070042)) (q (w 0xbe0048303000a 0x10e01089590069 0x7c32c8ba50e8d 0x189c34786db178a) (w 0x2e440738ad10c4a 0x10c1be87e700ca 0x184c00280ef1352 0xbc01a8009000e))) (q (q (w 0x1ec2002c02101ae 0x1c01a89590d7e 0xc01080050012 0x1a1c2c6888c800b) (w 0x2616488d10646 0x57a00fc0030d7d 0xc0b240218006 0xd6001816a805f)) (q (w 0x5d2021c0030401 0xc12d40458006 0x1260018270808f 0x8f2025c00304e9) (w 0xc060404d8006 0x14e001826c809f 0x76a034c0030191 0xc145406b8006)))))) (q (q (q (q (q (w 0xde001803680db 0xb52028c00300a1 0xc17040738006 0x20600182ec80f7) (w 0xbe2042c00305e1 0xc07640898006 0x26600182d2811f 0x3aa014c0030051)) (q (w 0xc079409b8006 0x29e001833e8143 0x7aa056c0030219 0xc29940b38006) (w 0x316001825c8183 0x2f2064c00302cd 0xc0d140bd8006 0x30e00180c281a3))) (q (q (w 0x9da01fc003007d 0xc0b740db8006 0x16e001805a81bb 0x79a070c0030661) (w 0xc01140e38006 0x3a600181ae8047 0x25a001c0030785 0x30c00c40eb8086)) (q (w 0x25e06d80968187 0x299a076c9590fbd 0x3c6375858d152a 0x19c09480f705d5) (w 0x19e09880df0122 0x2c742ce8a4f0091 0xd6c249855d0a36 0x1ca41bd8a7b16de)))) (q (q (q (w 0xd2c20286a50db6 0x2994224409187d2 0x18c1a6873c81bf 0x23e41148a9d07d2) (w 0x17fc32a80e50cba 0x16bc1df82570cae 0x16bc06f8a0281e7 0x2f1425d865481bf)) (q (w 0x1e5c098811081eb 0x28ac10f80cd0e6a 0x1c9c33d86d701ea 0x200406fc0df0e52) (w 0x29340ea82b101e6 0x201c20288f30646 0x1fe44688749009a 0x3ce00285af0606))) (q (q (w 0x1df45328bc50635 0x21642fe86d711e2 0x1a1c345868f1062 0xc0c40380f301eb) (w 0xac406f40f38b5e 0x23cc1918a4d03aa 0x1d240268807080a 0x20042d7830311a2)) (q (w 0x16bc079852501ea 0x1418187f9100e 0x3f41a58a8281bf 0x12343e280c50112) (w 0x3ce0028813080a 0x180407380010ee1 0x285c65083db0ca2 0x75433d862711e2))))) (q (q (q (q (w 0xc0c19182b511e6 0x285c01886788003 0x1b6c065c0cb1942 0xc0c19188f30002) (w 0x3de018872681eb 0x201c079874901ea 0xc0c19182b101be 0x644b7827e81e7)) (q (w 0x19043cb801b001a 0x23c44a980cd01a6 0x16dc048867b0536 0x4c439a821f0132) (w 0x1f14062808901fa 0x40c0268081091a 0x7544098807080a 0x1fe429288010562))) (q (q (w 0x200dc0050606 0x1ca4065400181ee 0x6c3a480010db6 0x201c479832301e6) (w 0xdea000c0df0606 0x3341f48a7b0e82 0xd2c09880e70e6a 0x1f14062808901fa)) (q (w 0xc43a4848d00da 0x1a3c34f85fd0dae 0x37c40980010d16 0xa43098405100e) (w 0x63db87df000a 0x20402680670119 0x600087ec8037 0x13e02780690031)))) (q (q (q (w 0x39a02fc05f05d5 0x187426a8325013e 0xc0c46d884d0d0e 0x1ac0ac80e080cf) (w 0x1a406e804a80db 0x82025c0c10032 0x9c02d854f1126 0x8603580db00da)) (q (w 0xaa013c0bd0185 0x33c051402b81b6 0xcbc32a81370c02 0xbec18485410c4e) (w 0x209406c883d0db6 0x16bc40387cb10f2 0x1a6002846b0ff2 0x23601688fb1789))) (q (q (w 0x24616882bd0cad 0x2442e680310e35 0x13a412b808d0706 0x125c24e8b1d1002) (w 0x201c3e580690926 0xe423587f90b5e 0x20ec5e24031800a 0x216401840398a7e)) (q (w 0x27aa018c8790d9e 0xf7c1f487350762 0x2c740bd880080d3 0x1f2c0188493092e) (w 0x16bc2358039100e 0x1482018c0050ff2 0x2c740cc849318ee 0xc4292880106de))))))) (q (q (q (q (q (q (w 0xb4415e88b510b2 0x1a40d982330d9e 0x1fe42d780c10096 0x14202846b01b6) (w 0x15c511812c8063 0x124c39a81370126 0x20e418883df07d2 0xac402880450466)) (q (w 0x11ac0ac85af0062 0x204c3f6802b0e92 0x43ef87ed0052 0x84000402b800a) (w 0x143f680290056 0x532015c0550003 0xa1a018c0b5188a 0x10d4066835b0376))) (q (q (w 0x15a022c18b086e 0x9c00c80790226 0xa401540278262 0x220a03cc00500d3) (w 0x11433d84930e52 0x334181818b050e 0x2e43bb8b050b5e 0x101422080c900f6)) (q (w 0x1f9c3f2852709d2 0xac000800700f2 0x11603c87ad000a 0x3c44b4853f0701) (w 0x16bc164891b131a 0x1ee0c583030a4e 0x29b42a680530bb5 0x1d3c582814501aa)))) (q (q (q (w 0x1420284410d66 0x1941da80cd0b52 0xc0c0c5807b0fde 0x1f9c3f487c10fca) (w 0x1143a28001000e 0x1401580790f5a 0xac02185a88057 0x1a43ea40018002)) (q (w 0x1fe2000c0050002 0xf04514402b800a 0x13541148b57128e 0x7540ff884d109e) (w 0x91c181829100ce 0x126c40387b7016e 0x10e00080d70c26 0x10a022c8db0bed))) (q (q (w 0x1143db404380aa 0x116000849b01ae 0x2029c07302fd 0x1ec2033c0430176) (w 0x4033806992b2 0x10e02280070086 0x2d82010c0211025 0x1cd430e84d305f6)) (q (w 0x204c035806f1316 0x10c01080d70936 0xb445da40218002 0x229443587910532) (w 0x11ac1508ab7107e 0x1a72022c5af0936 0x43c1ec40678b3e 0x9c0548041084a))))) (q (q (q (q (w 0x254538803d07e2 0x1cd412280b10bd2 0x1334223808f00de 0x1d2409980d1009a) (w 0x201c3fc82fb008a 0x109c30980d70dfe 0x8400080430936 0x86021801f000a)) (q (w 0x1c3f38303002d 0x9e01080010fda 0x1f9c01383430f59 0x8400087ed000e) (w 0x862368c1e8003 0x14000863f0fad 0x1fcc4ac803e804f 0x9c0158007137e))) (q (q (w 0x29b2013c0050002 0x1c5c0278adf08e6 0x10142598b1d028e 0x17d201ec005087e) (w 0x21c00084c9001e 0x3e00084c90bea 0x4c00680fb022d 0x16042b6856b006e)) (q (w 0xd245a381f500fa 0x1409f824307f2 0x1060598000807f 0x1cc449281091001) (w 0x1d24164803d131a 0x16bc00084c90082 0xc0c00788070c26 0x201ec001040e)))) (q (q (q (w 0x1f7a01ec03d162a 0x46000803d0022 0x106000844500b1 0x10e00084c900f5) (w 0x10402180eb0f55 0x9c00780110e86 0x1f7c28687db0f7a 0x22a007c03d0002)) (q (w 0x844924011800a 0xb241b8898d1236 0x1f2c403800f0e92 0x8601385af0606) (w 0x1b7402e802d1185 0xd8424f8bad0e22 0x840818703137a 0x426484e904ae))) (q (q (w 0x3c06b87cb100e 0xb601385af0606 0x1cd44c983b1007d 0x187402e8b2b0562) (w 0x1f2c40384c90e22 0x120409a81031026 0x280a01ec001009a 0x21645d6828718fe)) (q (w 0x25cc3a4403f9062 0x127c01f8687007a 0xf640087030942 0x17d201fc525004d) (w 0x109c00084c90116 0xfc0164041800a 0x171c06b8303007a 0x1eda016c00f0082)))))) (q (q (q (q (q (w 0xb6000802d012e 0x5fa01ec59f0111 0x474001804903da 0x6f2001c005009a) (w 0x861818021043a 0x1401b803d0135 0xd640bf8022807b 0x24c091805700fe)) (q (w 0xfe401e81c10392 0x1204026870f0e6a 0x204c0108005026a 0xc7418181b90022) (w 0x35c01684270002 0x167c0014011801e 0x50406884810112 0x35c35c4003800a))) (q (q (w 0x860168065001e 0x180c2c8854102c5 0xe0c4718283003a 0x62436f80771062) (w 0x2cac1da861f0c3a 0x76032852b01ae 0x248c538856b00c1 0x1cd41fc824517ae)) (q (w 0x124c250849f003a 0x201c01384c90042 0x1d240e688130f96 0x4ec07688010006) (w 0xb400080110f6e 0x76002800f084e 0xd7403b807516b5 0x20a430f858f07fe)))) (q (q (q (w 0x3c06b8b2b1096 0x8603280270a56 0x1442b680610245 0x4ec1fc824509a6) (w 0x2d7444b4023800a 0x127c41b80770c92 0x8430f86230942 0xc1c01187351656)) (q (w 0x200400e82fb0612 0x3b43a4852b00ca 0x201c01684270006 0x16bc00780d70f96) (w 0x1edc01381cd1026 0xba001c0010022 0xb12007c00500a6 0x2008c89511a6))) (q (q (w 0x462000c0031352 0x76406a800d097e 0x2054001c267010a 0x1b3200ec8130002) (w 0x428b8a7b034e 0xadc17e83228043 0x9e1808ca48047 0xe941af852d1469)) (q (w 0x195c4b0880701ca 0x2741f48225004e 0x6a013c023100e 0x9c00dc7350262) (w 0x184c3b584c501fa 0x1f7c40a801d09d2 0xb6000802b0a4a 0x1b5c01084c50035))))) (q (q (q (q (w 0xb4343868f116a 0x1f7c40a88070c26 0xac29284e9011a 0x9a00dc001003a) (w 0x1b84518402180c6 0x84180832d075e 0x184c19189ad0046 0xb24292880709d2)) (q (w 0x6c3a4846b0056 0x69c2534021803a 0x20dc36b824d10f2 0x1a1c344868f116a) (w 0x1d2401080010592 0x13a4309808d0036 0xac2928807003a 0x9bc002875e8037))) (q (q (w 0x171c2838405087e 0x1f7c00d87ed003a 0x29200dc001102a 0xc5a010c49906ca) (w 0x1bbc34888370dae 0x23410286f10dd2 0x13a40528021092a 0x8600083610a4a)) (q (w 0x9e000806308a1 0x741b084c90015 0x1fb2016c01b0206 0x440a802d0076) (w 0x2db45768922805b 0x843f68001102a 0x5c17d802d0e92 0x6c06b80270e6a)))) (q (q (q (w 0x5e309802b003a 0x16742a8889d0019 0x374041804903ee 0x64056803703c6) (w 0x20458e82a310ce 0x15a402684c50ed6 0x101440a80171002 0x2582006c0010fbe)) (q (w 0xc04196401988d6 0xb241918023064e 0x135c1f084a68037 0x1b5c126887917f2) (w 0x6c344868f106e 0x219c00981d10032 0x11ac16484c50546 0x201c309800d0e92))) (q (q (w 0x1fb42b480e91026 0x200440a87df002a 0x2952006c001002e 0x165c17d806f0926) (w 0x17c28d85530e6a 0x2c3b5835b01fa 0xc40980d70e92 0x205400b88010ad2)) (q (w 0x342138447011e 0x2e00080050992 0x16b40e88039112d 0xc042498a5506d6) (w 0x11ac50d8ab705f6 0x2b444fd800b0592 0x184c001881306e2 0x5c40087f9100e))))))))) (q (q (q (q (q (w 0x400680d7102a 0x7e4400400b800a 0x2c3f68815002e 0x2052005c0550002) (w 0x11c070400d8002 0x340ac8315032e 0x1b2009c00b0f6e 0x303c2284015824a)) (q (w 0x1400087f901ae 0x38c0254017826e 0x2dec0e1804700b6 0x5440980171002) (w 0x2840ac80130fbe 0x3400587b701b6 0x2e02a80050c26 0x2c18081850011))) (q (q (w 0x2c00280288013 0x4e613800a801b 0xa407780071029 0x1400580010fe2) (w 0x5e2628030802b 0x2c0028067001d 0x53c01a81d8801f 0x6e40268671001e)) (q (w 0x225a007c00b088e 0x1b6c44a86b50026 0x14ac32486a10d1e 0x1fcc31186250c4e) (w 0x2e441b88ad106fa 0x19406b89591316 0xb5c002800b0052 0x109c0078013800e)))) (q (q (q (w 0x29c309831d0052 0x1f52007c0050016 0x1c3f389590302 0x2c00a800f0fda) (w 0x189c36d8bc4801f 0xa84153898b0156 0x14ac06b80110012 0x201c3fc88130e92)) (q (w 0x2c014861300ca 0x184c0148013000a 0x1f52004c00b000a 0x1c00b87e712b2) (w 0x3c00180090fda 0x22ba001c00b002a 0x2f242cb88291346 0x200418a85690066))) (q (q (w 0x109c07687b701ae 0x2a004c00b001a 0x1c00f800f80d2 0x2c032800d0012) (w 0x11044ac85a68013 0x1fb415980250fce 0x2c00180150012 0x600088d90007)) (q (w 0x1a3403881c5063d 0x26d43218649116a 0x22c409c8733044e 0x14940c58b21015e) (w 0x1f7c28687d7017e 0x140058121063a 0xbec41880c6800b 0x39c57a85970c3a))))) (q (q (w 0x35c400856913ce 0x1944ac89a90972 0xc00080050016 0x3ac0768800800b) (w 0x1eda004c00b001e 0x24003856907a6 0xc00081210b4e 0xa)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h10 h12 h15 h16 h27 h28 h36 h44 h58 h59 h64 h79 h91 h106 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733369 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4151 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R u57 Z2080 57),Z3325⟩,⟨Z289,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u106 Z2368 106),Z3602⟩,⟨(R Z669 u69 69),(R u27 Z1558 27),(R (R Z2591 u116 116) u122 122),Z3825⟩,⟨Z933,(R (R u36 Z1844 36) u44 44),(R u120 (R Z2908 u116 116) 120),Z4025⟩⟩,⟨⟨(R u1 Z39 1),Z1193,(R (R u106 Z2167 106) u122 122),Z3434⟩,⟨(R Z374 u16 16),(R u85 Z1475 85),Z2399,Z3656⟩,⟨(R u79 Z756 79),(R (R Z1628 u28 28) u64 64),(R (R Z2645 u116 116) u123 123),Z3881⟩,⟨Z989,(R u37 Z1910 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4045⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1226 120),(R u106 Z2252 106),Z3505⟩,⟨(R u106 Z495 106),Z1512,Z2425,Z3722⟩,⟨Z819,(R u37 (R u1 Z1677 1) 37),Z2771,Z3948⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R u121 Z3144 121),Z4085⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2332,Z3550⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z1537,(R Z2485 u128 128),Z3778⟩,⟨Z901,(R u36 Z1773 36),Z2824,Z3998⟩,⟨(R u21 Z1086 21),(R u36 Z2016 36),(R (R Z3232 u59 59) u64 64),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4157 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),Z3333⟩,⟨(R Z296 u69 69),Z1431,(R u106 Z2372 106),Z3615⟩,⟨(R (R Z697 u10 10) u16 16),(R u27 Z1571 27),Z2604,Z3854⟩,⟨(R u27 Z944 27),(R u101 Z1891 101),(R u57 Z2923 57),Z4029⟩⟩,⟨⟨(R u65 Z64 65),(R Z1205 u56 56),Z2188,Z3445⟩,⟨Z401,(R u85 Z1488 85),Z2409,Z3663⟩,⟨(R u79 Z772 79),Z1637,(R u36 Z2657 36),Z3886⟩,⟨(R Z1011 u28 28),(R u101 Z1932 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4066⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2276,Z3512⟩,⟨(R u106 Z505 106),Z1516,Z2435,Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u120 Z2791 120),(R Z3958 u60 60)⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),(R (R Z3179 u58 58) u64 64),Z4092⟩⟩,⟨⟨Z179,Z1319,Z2344,Z3566⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z1541,(R u57 Z2490 57),Z3786⟩,⟨Z906,Z1808,(R u120 Z2837 120),Z4004⟩,⟨(R u85 Z1106 85),(R u36 Z2029 36),Z3251,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4161,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1166 85),(R u106 Z2144 106),Z3339⟩,⟨(R u79 Z331 79),(R (R Z1441 u76 76) u91 91),Z2379,Z3619⟩,⟨Z709,(R u79 Z1587 79),(R Z2616 u59 59),Z3873⟩,⟨(R u27 Z956 27),(R u101 Z1896 101),(R u57 Z2927 57),Z4035⟩⟩,⟨⟨(R u65 Z69 65),Z1216,(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨(R u1 Z417 1),Z1500,Z2414,Z3670⟩,⟨(R u79 Z805 79),(R Z1654 u128 128),(R u37 (R u21 Z2716 21) 37),Z3905⟩,⟨Z1020,(R u101 Z1937 101),(R u57 Z3111 57),Z4072⟩⟩,⟨⟨Z139,(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),Z3521⟩,⟨(R u12 Z516 12),Z1520,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1737 u42 42),(R u120 Z2795 120),Z3982⟩,⟨Z1076,(R u101 Z1995 101),(R (R Z3184 u58 58) u64 64),Z4101⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1336 u122 122),(R Z2354 u42 42),Z3572⟩,⟨(R (R Z644 u5 5) u15 15),Z1545,Z2551,Z3792⟩,⟨Z924,(R Z1813 u100 100),(R u120 Z2841 120),Z4014⟩,⟨(R u85 Z1110 85),(R u120 Z2047 120),(R (R Z3262 u123 123) u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1180,(R u106 Z2158 106),Z3399⟩,⟨Z345,(R u21 Z1449 21),Z2387,Z3645⟩,⟨Z721,(R u79 Z1599 79),Z2639,Z3877⟩,⟨Z972,(R u37 Z1906 37),(R u121 Z2940 121),Z4041⟩⟩,⟨⟨Z88,(R u120 Z1221 120),(R Z2220 u123 123),Z3491⟩,⟨(R u65 Z440 65),Z1506,(R u79 Z2418 79),Z3716⟩,⟨(R u79 Z812 79),(R Z1658 u128 128),(R u101 (R u85 Z2745 85) 101),Z3942⟩,⟨(R Z1038 u116 116),Z1957,(R u121 Z3132 121),Z4077⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1280 121),(R u101 Z2310 101),Z3528⟩,⟨(R u27 Z528 27),Z1530,Z2466,Z3763⟩,⟨Z896,(R Z1761 u100 100),Z2799,Z3988⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),(R Z3209 u122 122),Z4126⟩⟩,⟨⟨Z284,(R Z1340 u122 122),(R u106 Z2362 106),Z3578⟩,⟨Z651,Z1551,(R Z2567 u58 58),Z3820⟩,⟨Z929,(R (R u36 Z1839 36) u44 44),Z2858,Z4019⟩,⟨Z1129,(R u120 Z2057 120),Z3319,(R Z4145 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4152,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1141 21),(R Z2086 u42 42),Z3327⟩,⟨Z290,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2369,Z3610⟩,⟨Z671,(R u27 Z1560 27),(R Z2592 u122 122),Z3830⟩,⟨Z936,(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2909 120) u128 128),Z4026⟩⟩,⟨⟨(R u1 Z45 1),Z1194,(R (R u106 Z2168 106) u122 122),Z3436⟩,⟨(R Z378 u16 16),(R u85 Z1478 85),(R Z2404 u15 15),Z3658⟩,⟨(R u79 Z766 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2646 u123 123),Z3882⟩,⟨Z990,(R u37 Z1911 37),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1227 120),Z2255,Z3508⟩,⟨Z502,Z1513,(R u79 Z2426 79),Z3724⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),(R Z2776 u56 56),Z3951⟩,⟨(R u85 Z1062 85),(R u37 Z1962 37),(R u121 Z3150 121),Z4086⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2333,Z3551⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1538,(R Z2486 u128 128),Z3782⟩,⟨Z902,(R u36 Z1774 36),Z2826,Z4000⟩,⟨Z1102,(R u36 Z2022 36),(R (R Z3233 u59 59) u64 64),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4158,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1154,(R u121 Z2102 121),Z3334⟩,⟨(R Z298 u69 69),Z1433,(R u106 Z2373 106),Z3616⟩,⟨Z698,(R Z1577 u15 15),Z2607,Z3861⟩,⟨(R u27 Z945 27),(R u101 Z1892 101),(R u57 Z2924 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1206 u56 56),(R (R Z2191 u44 44) u59 59),Z3446⟩,⟨Z403,(R u85 Z1490 85),Z2411,Z3665⟩,⟨(R u79 Z773 79),Z1638,(R u36 Z2663 36),Z3899⟩,⟨(R Z1013 u28 28),(R u101 Z1933 101),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4069⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1239 27) 57),(R u37 Z2278 37),Z3515⟩,⟨(R Z506 u76 76),Z1517,Z2437,Z3752⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u120 Z2792 120),Z3959⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64),(R Z4097 u60 60)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1325,Z2345,Z3568⟩,⟨Z618,Z1542,(R u121 Z2516 121),Z3787⟩,⟨Z920,Z1809,(R u120 Z2838 120),Z4008⟩,⟨(R u85 Z1107 85),(R Z2035 u56 56),(R (R Z3258 u123 123) u128 128),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4165 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),(R u106 Z2145 106),Z3341⟩,⟨(R u79 Z334 79),(R (R Z1444 u76 76) u91 91),Z2382,Z3620⟩,⟨Z718,Z1588,(R Z2618 u59 59),Z3874⟩,⟨Z959,(R u101 Z1898 101),(R u57 Z2928 57),Z4036⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1217 120),Z2201,Z3456⟩,⟨(R Z429 u10 10),Z1501,(R u79 Z2415 79),Z3672⟩,⟨(R u79 Z806 79),(R Z1655 u128 128),(R u37 (R u21 Z2720 21) 37),Z3908⟩,⟨Z1026,(R u101 Z1938 101),(R u57 Z3112 57),Z4073⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1251 27) 57),(R u37 Z2291 37),Z3522⟩,⟨(R u27 (R u12 Z520 12) 27),Z1525,(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1755 106),Z2796,Z3983⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128),Z4102⟩⟩,⟨⟨Z247,(R Z1337 u122 122),(R u106 Z2356 106),Z3574⟩,⟨(R u79 Z645 79),Z1546,(R Z2562 u58 58),Z3810⟩,⟨Z925,(R Z1814 u100 100),(R u120 Z2842 120),Z4015⟩,⟨(R u85 Z1111 85),(R u120 Z2051 120),(R Z3263 u123 123),Z4141⟩⟩⟩,⟨⟨⟨Z35,Z1182,(R u106 Z2161 106),Z3401⟩,⟨(R u79 Z346 79),(R u21 Z1452 21),Z2388,Z3652⟩,⟨Z722,(R Z1601 u91 91),(R (R Z2641 u116 116) u123 123),Z3878⟩,⟨Z981,(R u37 Z1907 37),(R u121 Z2941 121),Z4042⟩⟩,⟨⟨(R u1 Z91 1),Z1222,(R Z2221 u123 123),Z3496⟩,⟨Z455,Z1507,Z2420,Z3718⟩,⟨(R u79 Z813 79),Z1659,(R u101 (R u85 Z2746 85) 101),Z3943⟩,⟨(R Z1040 u116 116),Z1958,(R u121 Z3137 121),Z4078⟩⟩,⟨⟨(R u12 Z155 12),(R Z1282 u91 91),(R u101 Z2317 101),Z3540⟩,⟨(R u27 Z532 27),Z1532,(R Z2482 u128 128),Z3764⟩,⟨Z897,Z1765,Z2804,Z3991⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R (R Z3210 u122 122) u128 128),Z4127⟩⟩,⟨⟨Z286,(R u27 Z1352 27),Z2365,Z3579⟩,⟨Z654,Z1553,Z2586,Z3821⟩,⟨Z930,(R (R u36 Z1840 36) u44 44),(R u120 Z2889 120),Z4020⟩,⟨(R u21 Z1130 21),(R Z2059 u100 100),Z3321,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4153,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),Z3328⟩,⟨Z291,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2370,Z3613⟩,⟨(R (R Z694 u10 10) u16 16),Z1562,(R (R Z2593 u116 116) u122 122),Z3833⟩,⟨(R u27 Z941 27),(R u101 Z1889 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4027⟩⟩,⟨⟨(R Z61 u10 10),Z1196,(R (R u106 Z2169 106) u122 122),Z3437⟩,⟨(R Z379 u16 16),(R u85 Z1481 85),(R Z2406 u15 15),Z3660⟩,⟨(R u79 Z769 79),(R (R (R Z1631 u16 16) u28 28) u64 64),(R u36 Z2650 36),Z3883⟩,⟨Z996,(R u37 Z1913 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1228 120),(R u106 Z2261 106),Z3509⟩,⟨(R u106 Z503 106),Z1514,(R u79 Z2427 79),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2777 u56 56),Z3952⟩,⟨(R u85 Z1064 85),(R u37 Z1969 37),Z3155,Z4088⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2339,Z3563⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1539,(R Z2487 u128 128),Z3783⟩,⟨Z903,Z1782,(R Z2829 u56 56),Z4002⟩,⟨(R u85 Z1103 85),(R u36 Z2024 36),(R (R Z3234 u59 59) u64 64),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4159,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3335⟩,⟨Z300,Z1435,(R u106 Z2374 106),Z3617⟩,⟨Z705,(R u79 Z1582 79),Z2613,Z3866⟩,⟨Z946,(R u101 Z1894 101),(R u57 Z2925 57),Z4032⟩⟩,⟨⟨(R u65 Z67 65),Z1213,(R (R Z2193 u44 44) u59 59),Z3447⟩,⟨Z404,(R u85 Z1493 85),(R u79 Z2412 79),Z3666⟩,⟨(R u79 Z775 79),Z1643,Z2700,Z3900⟩,⟨(R Z1014 u28 28),(R u101 Z1934 101),Z3105,Z4070⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u37 Z2281 37),Z3517⟩,⟨Z512,Z1518,(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),(R u120 Z2793 120),Z3960⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R (R Z3181 u58 58) u64 64),(R Z4098 u60 60)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1326,Z2349,Z3569⟩,⟨(R (R Z640 u5 5) u15 15),Z1543,Z2537,Z3789⟩,⟨Z922,Z1810,(R u120 Z2839 120),(R Z4011 u60 60)⟩,⟨(R u85 Z1108 85),(R u120 Z2045 120),(R (R Z3259 u123 123) u128 128),(R Z4138 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4166 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),(R u106 Z2154 106),Z3388⟩,⟨(R u79 Z335 79),(R (R Z1445 u76 76) u91 91),Z2383,Z3632⟩,⟨Z719,(R u79 Z1589 79),(R Z2619 u59 59),Z3875⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4037⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1218 120),(R Z2217 u123 123),Z3458⟩,⟨(R u65 Z434 65),Z1503,Z2416,Z3689⟩,⟨(R u79 Z807 79),(R Z1656 u128 128),(R u101 (R u85 Z2736 85) 101),(R Z3915 u60 60)⟩,⟨Z1036,(R u101 Z1939 101),(R u57 Z3117 57),Z4074⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1268 121),(R u37 Z2296 37),Z3524⟩,⟨(R u12 Z521 12),Z1527,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761⟩,⟨Z883,(R u106 Z1756 106),Z2797,Z3984⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R (R Z3206 u122 122) u128 128),Z4124⟩⟩,⟨⟨Z261,(R Z1338 u122 122),Z2358,Z3575⟩,⟨(R u79 Z647 79),Z1547,(R Z2563 u58 58),Z3813⟩,⟨Z926,(R u36 Z1822 36),Z2849,Z4016⟩,⟨(R u85 Z1112 85),Z2052,Z3317,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1187,(R (R u106 Z2164 106) u122 122),Z3432⟩,⟨Z353,(R u21 Z1467 21),Z2390,Z3653⟩,⟨Z723,Z1606,(R (R Z2642 u116 116) u123 123),Z3879⟩,⟨(R Z983 u91 91),(R u37 Z1908 37),(R u121 Z2943 121),Z4043⟩⟩,⟨⟨(R u1 Z92 1),(R u120 Z1223 120),(R Z2222 u123 123),Z3500⟩,⟨Z491,Z1510,(R u79 Z2421 79),Z3719⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),Z2753,Z3944⟩,⟨(R Z1041 u116 116),(R u37 Z1959 37),(R u121 Z3138 121),Z4083⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1288,Z2325,Z3545⟩,⟨(R u79 Z551 79),Z1533,Z2483,Z3775⟩,⟨Z898,(R u36 Z1770 36),Z2806,Z3992⟩,⟨(R u21 Z1083 21),Z2009,Z3211,Z4128⟩⟩,⟨⟨Z287,(R u27 Z1355 27),(R u106 Z2366 106),Z3589⟩,⟨(R u79 Z656 79),(R u27 Z1554 27),(R (R Z2588 u116 116) u122 122),Z3823⟩,⟨Z931,(R (R u36 Z1842 36) u44 44),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4021⟩,⟨(R u21 Z1131 21),Z2064,Z3322,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2096 106) 121),Z3331⟩,⟨Z293,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2371,Z3614⟩,⟨(R Z695 u16 16),(R u27 Z1566 27),Z2594,Z3835⟩,⟨Z943,(R u101 Z1890 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4028⟩⟩,⟨⟨(R u65 Z62 65),Z1199,Z2170,Z3439⟩,⟨Z400,(R u85 Z1487 85),(R Z2408 u15 15),Z3661⟩,⟨(R u79 Z771 79),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2651,Z3885⟩,⟨Z1001,Z1931,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z126 65),Z1229,(R (R Z2274 u76 76) u100 100),Z3510⟩,⟨(R u106 Z504 106),Z1515,(R u79 Z2428 79),Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R u120 Z2790 120),Z3954⟩,⟨(R u85 Z1065 85),(R u37 Z1970 37),Z3158,Z4090⟩⟩,⟨⟨Z173,Z1315,Z2343,Z3564⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1540,Z2488,Z3784⟩,⟨Z904,Z1791,(R Z2830 u56 56),Z4003⟩,⟨(R u85 Z1104 85),Z2026,(R (R Z3236 u59 59) u64 64),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4160,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),(R u121 Z2109 121),Z3337⟩,⟨(R (R Z326 u5 5) u15 15),Z1438,Z2375,Z3618⟩,⟨Z706,Z1583,(R Z2615 u59 59),Z3868⟩,⟨(R u27 Z954 27),(R u101 Z1895 101),(R u57 Z2926 57),Z4033⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨Z405,Z1496,Z2413,Z3668⟩,⟨(R u79 Z776 79),Z1653,(R u37 (R u21 Z2710 21) 37),Z3903⟩,⟨(R Z1015 u28 28),(R u101 Z1936 101),(R u57 Z3106 57),Z4071⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u37 Z2285 37),Z3519⟩,⟨(R u27 (R u12 Z515 12) 27),Z1519,(R (R Z2457 u16 16) u44 44),Z3758⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1728 36),(R u120 Z2794 120),Z3981⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R Z3183 u58 58),Z4100⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1331,(R Z2351 u42 42),Z3570⟩,⟨(R (R Z642 u5 5) u15 15),Z1544,Z2541,Z3791⟩,⟨Z923,Z1811,(R u120 Z2840 120),(R Z4012 u60 60)⟩,⟨(R u85 Z1109 85),Z2046,(R (R Z3260 u123 123) u128 128),Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R u106 Z2156 106),Z3394⟩,⟨(R u79 Z343 79),Z1447,Z2385,Z3635⟩,⟨Z720,(R u79 Z1595 79),(R Z2620 u59 59),Z3876⟩,⟨Z969,Z1905,(R u121 Z2939 121),Z4040⟩⟩,⟨⟨Z87,Z1219,(R Z2219 u123 123),Z3488⟩,⟨(R u65 Z437 65),Z1504,(R u79 Z2417 79),Z3703⟩,⟨(R u79 Z811 79),(R Z1657 u128 128),(R u101 (R u85 Z2742 85) 101),Z3917⟩,⟨(R Z1037 u116 116),(R u101 Z1941 101),(R u57 Z3118 57),(R Z4076 u60 60)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1271 121),(R u101 Z2304 101),Z3525⟩,⟨(R u27 (R u12 Z522 12) 27),Z1529,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨Z894,(R u106 Z1758 106),Z2798,Z3987⟩,⟨(R u21 Z1079 21),(R u101 Z1998 101),(R (R Z3207 u122 122) u128 128),Z4125⟩⟩,⟨⟨Z262,(R Z1339 u122 122),(R u106 Z2361 106),Z3577⟩,⟨(R u79 Z648 79),Z1550,(R Z2565 u58 58),Z3816⟩,⟨Z927,(R u36 Z1825 36),Z2850,Z4017⟩,⟨Z1128,(R u120 Z2053 120),Z3318,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1190,(R (R u106 Z2166 106) u122 122),Z3433⟩,⟨Z372,Z1470,Z2394,Z3654⟩,⟨(R u79 Z754 79),(R (R Z1627 u16 16) u28 28),(R (R Z2644 u116 116) u123 123),Z3880⟩,⟨(R Z988 u91 91),(R u37 Z1909 37),(R u121 Z2944 121),Z4044⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1224 120),(R u106 Z2250 106),Z3501⟩,⟨(R u106 Z492 106),Z1511,(R u79 Z2424 79),Z3721⟩,⟨Z818,(R u37 (R u1 Z1672 1) 37),Z2770,Z3946⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),(R u121 Z3143 121),Z4084⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1310 u28 28) u58 58),Z2329,Z3546⟩,⟨(R u79 Z556 79),Z1536,(R Z2484 u128 128),Z3776⟩,⟨Z899,(R u36 Z1771 36),Z2823,Z3997⟩,⟨(R u21 Z1085 21),Z2011,Z3231,(R Z4130 u60 60)⟩⟩,⟨⟨Z288,(R u27 Z1358 27),(R u106 Z2367 106),Z3591⟩,⟨(R u79 Z657 79),Z1557,(R (R Z2589 u116 116) u122 122),Z3824⟩,⟨Z932,(R (R u36 Z1843 36) u44 44),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4024⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z3323,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
