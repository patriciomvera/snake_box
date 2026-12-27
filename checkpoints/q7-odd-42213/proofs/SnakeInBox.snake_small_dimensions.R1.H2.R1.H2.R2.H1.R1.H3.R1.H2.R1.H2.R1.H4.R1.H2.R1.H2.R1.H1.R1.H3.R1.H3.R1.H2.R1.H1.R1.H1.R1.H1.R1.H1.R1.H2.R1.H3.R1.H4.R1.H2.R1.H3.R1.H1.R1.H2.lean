import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2612479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047249022) (lf 57349) (lf 57349)) (lf 1044928033423917192) (lf 16040730831) (lf 17181909224)) (node (lf 92919001325703) (lf 3288670225) (lf 14564368537) (lf 1157564759124410592)) (node (lf 14295441557) (lf 68723570860085) (lf 17114587355) (lf 3162443)) (node (lf 811043) (lf 14295801989) (lf 136904835915945) (lf 1335363))) (node (node (node (lf 1089541) (lf 136354877866086) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 6510223437) (lf 9372081034554964132026)) (node (lf 13892722831) (lf 12550840499) (lf 14967087323) (lf 3227927)) (node (lf 18143619768329) (lf 12685058221) (lf 141302345474257) (lf 3228003)) (node (lf 11342749829) (lf 43985163288584) (lf 13429788191944845393964) (lf 17046986878))) (node (node (lf 13221798021) (lf 15906250925) (lf 14698586323) (lf 1153060609606910140)) (node (lf 936845489248239752) (lf 99517749035156) (lf 123709890978005) (lf 3211559)) (node (lf 1532059) (lf 17114325167) (lf 129757943185572) (lf 9664225296)) (node (lf 88859811084653856798556166) (lf 1925327) (lf 140203773452463) (lf 116560312827956))) (node (node (lf 1122313) (lf 7449600047) (lf 119311307415701) (lf 141304358756543)) (node (lf 46732801122323) (lf 104465887019174) (lf 9298167940976811344076) (lf 3309885)) (node (lf 990895282450497676) (lf 1597507) (lf 1071984270166999206) (lf 13087473688)) (node (lf 26940786663461) (lf 15906480325) (lf 1007699) (lf 138550679928886)))) (node (node (node (node (lf 286739) (lf 15772319828) (lf 286739) (lf 286739)) (lf 368675) (lf 13893165199) (lf 2056315)) (node (lf 92919001391241) (lf 11879686313) (lf 136904298930389) (lf 3227907)) (node (lf 12147925125) (lf 1423205656064065580) (lf 17114587343) (lf 3293515)) (node (lf 1859747) (lf 5302181895) (lf 893035) (lf 15033172003))) (node (node (node (lf 2483200005) (lf 16644923512) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 6510223377) (lf 68726792364093)) (node (lf 1187857) (lf 12550824083) (lf 9224371956933029675162) (lf 3293467)) (node (lf 17593863946248) (lf 1564735) (lf 1153045214564942032) (lf 3309933)) (node (lf 12148056197) (lf 57179973910536) (lf 139104127393965) (lf 13087604776))) (node (node (lf 2617319431) (lf 12684992653) (lf 14698569875) (lf 2089087)) (node (lf 3422724115) (lf 34638307680295) (lf 14832853205) (lf 3162411)) (node (lf 12550627475) (lf 12819292335) (lf 1892455) (lf 126453501706256)) (node (lf 127005338443943) (lf 1679437) (lf 1076488969238724782) (lf 15772057652))) (node (node (lf 2751537159) (lf 11879702671) (lf 990909030104334484) (lf 1153061709118423230)) (node (lf 46732801122309) (lf 8254890043) (lf 1576312652513886286) (lf 3277119)) (node (lf 12751945870) (lf 811075) (lf 8121032807) (lf 10201423896)) (node (lf 468400752277372964) (lf 15906480269) (lf 679987) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 483375) (lf 8781650092566125265038) (lf 8523833435)) (node (lf 9731940485) (lf 797232803100295312) (lf 1117015867454554264) (lf 3326211)) (node (lf 7822230218758660702340) (lf 139100906021045) (lf 53332689952801) (lf 3277139)) (node (lf 29139809902597) (lf 13893165191) (lf 1941739) (lf 1925155))) (node (node (node (lf 10000343173) (lf 17047576702) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 114912791199888) (lf 68726725247036)) (node (lf 97316511015053) (lf 33538661720085) (lf 68725718605909) (lf 3293473)) (node (lf 118757524668552) (lf 1432213954964701230) (lf 13060772241828601151522) (lf 3187075)) (node (lf 56628003282983) (lf 876635) (lf 7449927759) (lf 11275165736))) (node (node (lf 4765048839) (lf 1433647) (lf 46734814781461) (lf 69826438225983)) (node (lf 10403094675) (lf 34088551858214) (lf 15101305045) (lf 3309867)) (node (lf 14832328853) (lf 17248542897) (lf 495453140528414758) (lf 138548129792016)) (node (lf 100617059360903) (lf 6241755205) (lf 7449747505) (lf 12214362166))) (node (node (lf 2751537157) (lf 16040452263) (lf 14967054535) (lf 17249067261)) (node (lf 10268876947) (lf 12819341499) (lf 15101321423) (lf 3178821)) (node (lf 14899724430) (lf 1859779) (lf 66527500754985) (lf 139648178307096)) (node (lf 97318121824421) (lf 6376005711) (lf 2056371) (lf 1925187)))) (node (node (node (node (lf 1597575) (lf 138553498501216) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 6510223439) (lf 16980598971)) (node (lf 13758734477) (lf 3557187603) (lf 8255152219) (lf 3227925)) (node (lf 1252030384766599174) (lf 16980091061) (lf 53332622835744) (lf 3318163)) (node (lf 95119098552453) (lf 5436399685) (lf 1941613) (lf 16644333688))) (node (node (lf 11074117765) (lf 7315234853) (lf 6107603027) (lf 141304224653533)) (node (lf 936828446616682632) (lf 270245118056103956) (lf 68725718556749) (lf 3227941)) (node (lf 1269787) (lf 12819292335) (lf 15906709669) (lf 10939924496)) (node (lf 30239724199943) (lf 1794253) (lf 7449731119) (lf 139649252048936))) (node (node (lf 11208351879) (lf 4228243495) (lf 46734747664404) (lf 69826371108926)) (node (lf 945853788618653843) (lf 104465887019174) (lf 139103053717709) (lf 3244337)) (node (lf 103364428988556) (lf 17181425852) (lf 128108608413863) (lf 92369177608216)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 495455339618631728) (lf 126456051843126))) (node (node (lf 2751668233) (lf 8781505959783715618958) (lf 14899937478) (lf 141304224751841)) (node (lf 14295408787) (lf 12550824091) (lf 15101321423) (lf 3162439)) (node (lf 1335331) (lf 11953868503918561476612) (lf 860201) (lf 12080930868)) (node (lf 128104984289417) (lf 7449862223) (lf 137454121795762) (lf 16644595832))))) (node (node (node (node (node (lf 155653) (lf 123159530176596) (lf 155653) (lf 155653)) (lf 1044931881915957384) (lf 14027448463) (lf 17181909208)) (node (lf 84122371432581) (lf 11215841098488869093392) (lf 16711950553) (lf 3162371)) (node (lf 99516071190661) (lf 68723570810925) (lf 17114587343) (lf 3195211)) (node (lf 1351843) (lf 954875284410613892) (lf 16712016041) (lf 1597603))) (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 794705) (lf 2072701)) (node (lf 11745222791) (lf 12148170899) (lf 16846135515) (lf 3277079)) (node (lf 18143619751945) (lf 139100905971885) (lf 141302345441489) (lf 3309923)) (node (lf 99517413499013) (lf 468418346409820168) (lf 16980484301) (lf 98967321215016))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 14295916691) (lf 1153060609606779068)) (node (lf 1204243) (lf 846776247694688404) (lf 139103322218715) (lf 3227943)) (node (lf 1794203) (lf 2089151) (lf 127558517031076) (lf 13087408144)) (node (lf 88859811120685952352403462) (lf 1794243) (lf 131407143362735) (lf 123157382692916))) (node (node (lf 1140924423) (lf 4058562945784431820814) (lf 990910679573217476) (lf 140204578824415)) (node (lf 29138736029701) (lf 1531963) (lf 1826911) (lf 3326269)) (node (lf 120958896734348) (lf 565315) (lf 1044962122311188646) (lf 116558433779736)) (node (lf 22542605918217) (lf 13758931085) (lf 1007667) (lf 139650191573046)))) (node (node (node (node (lf 9518817198302440767492) (lf 136353669906516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 16040845519) (lf 8523849851)) (node (lf 684626317392527492) (lf 97318390276241) (lf 123709622493337) (lf 3252619)) (node (lf 14295408773) (lf 12685107381) (lf 1843297) (lf 3342667)) (node (lf 1351717) (lf 6912794631) (lf 909419) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 16912449643) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 123709085573265) (lf 68727664902236)) (node (lf 26940249612297) (lf 6863008549520194945170) (lf 1810525) (lf 3178785)) (node (lf 17593863929864) (lf 69823216705591) (lf 1153045214564909264) (lf 3342701)) (node (lf 6641602578041397330052) (lf 647245) (lf 1135037413930401964) (lf 116559507521576))) (node (node (lf 4764803079) (lf 15906349229) (lf 1744981) (lf 69827243663455)) (node (lf 5570207763) (lf 34638307680279) (lf 16980353243) (lf 3195179)) (node (lf 14698111123) (lf 17114325175) (lf 56631493189671) (lf 9664552976)) (node (lf 100616656707719) (lf 5436448837) (lf 1144045712696787118) (lf 136351522422836))) (node (node (lf 1140924421) (lf 16040468655) (lf 990910679573102740) (lf 1153061708313116862)) (node (lf 10182836929063844724740) (lf 4228341787) (lf 1576329145188302926) (lf 3309887)) (node (lf 14899429518) (lf 1614019) (lf 860263) (lf 15771828248)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 67076786634802) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 876591) (lf 1712209) (lf 8523833403)) (node (lf 11611021453) (lf 1466419) (lf 1794139) (lf 3350935)) (node (lf 30238247673875) (lf 16980091067) (lf 53332555735073) (lf 3178845)) (node (lf 10773096719422698307588) (lf 127007486173319) (lf 1958123) (lf 1335403))) (node (node (node (lf 11074084997) (lf 138555109113976) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 123159329751184) (lf 141304224768237)) (node (lf 97316511015049) (lf 32988906012708) (lf 53332555767885) (lf 3326241)) (node (lf 14496768148) (lf 12819325111) (lf 1892579) (lf 3219847)) (node (lf 30239321546759) (lf 12175328519692063703106) (lf 7449927727) (lf 15771959336))) (node (node (lf 9597689991) (lf 3288719399) (lf 51132995510293) (lf 69827176546398)) (node (lf 12013707411) (lf 34088551858198) (lf 139103322218701) (lf 3326251)) (node (lf 12684845197) (lf 17248526513) (lf 468430992672604198) (lf 139647641436176)) (node (lf 127005875364007) (lf 7315497029) (lf 7315529777) (lf 13087719478))) (node (node (lf 22541666230281) (lf 12819226767) (lf 122060287918278) (lf 141304358969569)) (node (lf 99516071190675) (lf 16845873339) (lf 17114603743) (lf 3227973)) (node (lf 53328528744465) (lf 1613893) (lf 7047274537) (lf 11274616867)) (node (lf 97318121824393) (lf 7449747535) (lf 1859795) (lf 1597547)))) (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 53331750412305) (lf 17114816731)) (node (lf 918828891648401540) (lf 3959873587) (lf 6376087635) (lf 3277077)) (node (lf 1253401) (lf 1548461) (lf 53332488618016) (lf 3342687)) (node (lf 11611218085) (lf 5436399625) (lf 8389501005) (lf 16912449571))) (node (node (lf 13221601413) (lf 7315365933) (lf 5704933395) (lf 141304224653501)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 12839366271999406669900) (lf 3309861)) (node (lf 155035032051730) (lf 1564855) (lf 15637979301) (lf 92368640737296)) (node (lf 56628540203047) (lf 1925325) (lf 69826438291535) (lf 100067638165556))) (node (node (lf 13355835527) (lf 3154436111) (lf 50583239688212) (lf 141304358985967)) (node (lf 1220629) (lf 12752183474) (lf 14832804045) (lf 3326257)) (node (lf 120956615032972) (lf 140750240579760) (lf 127008828350631) (lf 98966247473176)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 60480119504944) (lf 12214689846))) (node (node (lf 79790579942186610048679940) (lf 1450033) (lf 14899888326) (lf 17249050873)) (node (lf 117110136283283) (lf 16845856923) (lf 17114603743) (lf 3211591)) (node (lf 303139) (lf 14295867589) (lf 8121032745) (lf 12214255651)) (node (lf 792726454291169416) (lf 7449731087) (lf 2039929) (lf 16912449603))))) (node (node (node (node (node (lf 155655) (lf 126458065109076) (lf 155655) (lf 155655)) (lf 1044931881915941000) (lf 14966972615) (lf 16712007896)) (node (lf 92918464454789) (lf 11879702697) (lf 15101272217) (lf 3187075)) (node (lf 117108257235077) (lf 1423171021246464044) (lf 1827023) (lf 3244363)) (node (lf 1368227) (lf 1630279) (lf 136355080093864) (lf 14227767331))) (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 6510223377) (lf 68727732019261)) (node (lf 13892706439) (lf 12550856883) (lf 14832853147) (lf 3326231)) (node (lf 17593863946260) (lf 16980091061) (lf 1013431976714764496) (lf 3342691)) (node (lf 12148121765) (lf 57179302821896) (lf 16980484269) (lf 100066832859176))) (node (node (lf 1105927) (lf 11611185293) (lf 1794259) (lf 1139548160517701820)) (node (lf 1543675923) (lf 103366241058964) (lf 15101305051) (lf 3309863)) (node (lf 14698111123) (lf 12819325111) (lf 129757540286628) (lf 116557896908816)) (node (lf 100617059377319) (lf 1925339) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 22541666164743) (lf 11879702695) (lf 990910679573217428) (lf 1153061709118554334)) (node (lf 46730922074117) (lf 4228358203) (lf 69825498701915) (lf 3211583)) (node (lf 12819062927) (lf 581699) (lf 1071983720075411622) (lf 123155503644696)) (node (lf 26940786663433) (lf 15906611405) (lf 811091) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 138552693194836) (lf 1106053) (lf 1106053)) (lf 876589) (lf 14966972559) (lf 8389615707)) (node (lf 756683911430455428) (lf 11879686289) (lf 136903762026649) (lf 3260675)) (node (lf 14295670933) (lf 1548475) (lf 53332690051153) (lf 3162451)) (node (lf 29140078370853) (lf 12027736546106338197510) (lf 876643) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 16913358972) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 123709085556881) (lf 68727664902204)) (node (lf 2951695242168969052168) (lf 1482805) (lf 53332555817045) (lf 3211553)) (node (lf 119307280490633) (lf 69823216672815) (lf 1153045214430691536) (lf 3285391)) (node (lf 1368103) (lf 745549) (lf 1957999) (lf 123156577386536))) (node (node (lf 2617434119) (lf 15906218125) (lf 51132995625029) (lf 69827243663423)) (node (lf 3422740499) (lf 30239992635415) (lf 123709890928845) (lf 3244331)) (node (lf 10403094669) (lf 17114325167) (lf 61029808136231) (lf 15771762704)) (node (lf 127005875314855) (lf 6241787981) (lf 7449976913) (lf 138550545711156))) (node (node (lf 22541666164741) (lf 12819226791) (lf 14967054547) (lf 1148555359906676926)) (node (lf 10182981044251920580612) (lf 8254906427) (lf 15101321435) (lf 3326271)) (node (lf 14899724442) (lf 1630403) (lf 7047274537) (lf 136349643374616)) (node (lf 468400752277372936) (lf 1695823) (lf 2056419) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 483363) (lf 6510223439) (lf 17114833147)) (node (lf 13758505101) (lf 3691421747) (lf 6376104027) (lf 3211529)) (node (lf 30238247673863) (lf 12685058221) (lf 53332622934096) (lf 3277149)) (node (lf 10773132750418740527108) (lf 15503777927) (lf 1925347) (lf 1925283))) (node (node (node (lf 13221568645) (lf 139654620758136) (lf 13221568645) (lf 13221568645)) (lf 7315267629) (lf 123159329734800) (lf 141304224768221)) (node (lf 114910844559497) (lf 32988906012692) (lf 68725987057749) (lf 3178789)) (node (lf 14496768136) (lf 1564859) (lf 15638225061) (lf 83572547584016)) (node (lf 56628540153895) (lf 1695949) (lf 8523735119) (lf 136350717116456))) (node (node (lf 11208302727) (lf 4228259887) (lf 50583239802948) (lf 69827176546366)) (node (lf 14161191059) (lf 30239925518358) (lf 15101305037) (lf 3178801)) (node (lf 14832328845) (lf 12752224432) (lf 495453140528185382) (lf 10200834072)) (node (lf 127005338427527) (lf 7315628109) (lf 60480388137040) (lf 116560447045686))) (node (node (lf 1677860873) (lf 16040583343) (lf 14899937490) (lf 17249067257)) (node (lf 117108257235091) (lf 12819325083) (lf 1843423) (lf 3293509)) (node (lf 158331889188880) (lf 5704884293) (lf 991337) (lf 11275624488)) (node (lf 128104984289447) (lf 6375989319) (lf 1859763) (lf 1925315)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 6510223437) (lf 17114816699)) (node (lf 9731956871) (lf 3691405331) (lf 8255168603) (lf 3162391)) (node (lf 18143619768341) (lf 16980091053) (lf 141302345490649) (lf 3162467)) (node (lf 99517145063557) (lf 5436383241) (lf 8389500973) (lf 16912769148))) (node (node (lf 11074183301) (lf 11879686309) (lf 12470404363979179180050) (lf 141304224522429)) (node (lf 936845489248256140) (lf 103366241173668) (lf 12839492374438441861196) (lf 3326245)) (node (lf 155037179535378) (lf 17114325175) (lf 15906414757) (lf 98965710602256)) (node (lf 56628540137479) (lf 1695939) (lf 69826438291503) (lf 12080144436))) (node (node (lf 13356032135) (lf 7449468967) (lf 121510599237829) (lf 141304358887647)) (node (lf 29138736029715) (lf 12282380454) (lf 16980353237) (lf 3178813)) (node (lf 120958896783508) (lf 17181425840) (lf 131407143297191) (lf 100065759117336)) (node (lf 8486322024707295297670) (lf 14027432077) (lf 59380607877168) (lf 15772074038))) (node (node (lf 84122371432583) (lf 3288719401) (lf 15101272277) (lf 17249050849)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 17114587355) (lf 3227975)) (node (lf 319523) (lf 117111747289221) (lf 16712016103) (lf 12215148598)) (node (lf 1044931881915957412) (lf 14027448519) (lf 141303956185305) (lf 16913031292))))) (node (node (node (node (node (lf 286727) (lf 14227955796) (lf 286727) (lf 286727)) (lf 385069) (lf 16040714439) (lf 140754200363224)) (node (lf 92919001325701) (lf 11879702673) (lf 16711884953) (lf 3195139)) (node (lf 117110136316053) (lf 1423205656064114732) (lf 2089183) (lf 3260747)) (node (lf 1466531) (lf 6912860231) (lf 1925227) (lf 14228414548))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 663569) (lf 68727731888189)) (node (lf 927837190414786694) (lf 12282388627) (lf 16846151899) (lf 3244315)) (node (lf 13745371906056) (lf 16980091053) (lf 1153045214564942040) (lf 3178861)) (node (lf 11611185285) (lf 57179973926920) (lf 15906480301) (lf 11274838056))) (node (node (lf 1543577607) (lf 15906218149) (lf 1728659) (lf 1153060608667254972)) (node (lf 1812111379) (lf 1499191) (lf 139103053766869) (lf 3326247)) (node (lf 14698373275) (lf 17114325179) (lf 129757942939812) (lf 123154966773776)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 1144045712696983726) (lf 12080472116))) (node (node (lf 1677795335) (lf 12819243183) (lf 972894631594852500) (lf 1153061709118554302)) (node (lf 46732801155093) (lf 4094124083) (lf 69825498701903) (lf 3244351)) (node (lf 14966841499) (lf 680003) (lf 1908841) (lf 126454038577176)) (node (lf 26940786647049) (lf 14832738445) (lf 811059) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 385059) (lf 16040714383) (lf 8389615675)) (node (lf 1155085) (lf 11879653521) (lf 136904298930329) (lf 3293443)) (node (lf 117110136283269) (lf 16980091067) (lf 53332690051105) (lf 3227987)) (node (lf 24741763391493) (lf 15503843527) (lf 1007723) (lf 15436374118))) (node (node (node (lf 9463472261) (lf 17046683755) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 123159329751244) (lf 68727664771132)) (node (lf 2951695242168969035784) (lf 33538661834773) (lf 68725987057755) (lf 3244321)) (node (lf 10268868744) (lf 1432179320012849198) (lf 1859683) (lf 3252619)) (node (lf 30239724216359) (lf 876623) (lf 8523735143) (lf 126455112319016))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 51132995624981) (lf 69827243532351)) (node (lf 5570224147) (lf 34638307581975) (lf 139103322218709) (lf 3260715)) (node (lf 12684845205) (lf 12819341489) (lf 495453140528414790) (lf 136349106503696)) (node (lf 127004935774343) (lf 7315529805) (lf 7449976881) (lf 139650057355316))) (node (node (lf 1677795333) (lf 11745419407) (lf 14564352199) (lf 141304359002361)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 15101321435) (lf 3350935)) (node (lf 122058542629006) (lf 1728707) (lf 8121032807) (lf 138548666662936)) (node (lf 468400752277356552) (lf 5436465223) (lf 2056403) (lf 15436636262)))) (node (node (node (node (lf 1335431) (lf 136354475212896) (lf 1335431) (lf 1335431)) (lf 876603) (lf 663631) (lf 16980599003)) (node (lf 13758472325) (lf 3959857203) (lf 6241869907) (lf 3178773)) (node (lf 1252013892092182534) (lf 1548469) (lf 53332622934048) (lf 3211615)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 2056427) (lf 16643981347))) (node (node (node (lf 10000375941) (lf 139654889193596) (lf 10000375941) (lf 10000375941)) (lf 4094009381) (lf 1728595) (lf 141304224768189)) (node (lf 792713258540826760) (lf 29140413874196) (lf 68725987057741) (lf 3195173)) (node (lf 118757524668552) (lf 17114325179) (lf 15235326117) (lf 9663963152)) (node (lf 56627600613383) (lf 1679555) (lf 8523735087) (lf 138549740404776))) (node (node (lf 13355786375) (lf 7449485359) (lf 50583239802900) (lf 69827176415294)) (node (lf 12013756563) (lf 34088551759894) (lf 16980386013) (lf 3211569)) (node (lf 14832607387) (lf 140750240579760) (lf 495452590436827174) (lf 10939990040)) (node (lf 127005875298439) (lf 14027432133) (lf 60480388137008) (lf 123157516910646))) (node (node (lf 2751602697) (lf 16040452239) (lf 14497235142) (lf 17249067233)) (node (lf 12147925139) (lf 16845889723) (lf 140202833862863) (lf 3342661)) (node (lf 158336117121040) (lf 5704818693) (lf 8121032745) (lf 12080021539)) (node (lf 128104984289445) (lf 7449731143) (lf 1728691) (lf 16643981379)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 663629) (lf 16846119099)) (node (lf 11745239183) (lf 12282405043) (lf 4501428942933745877018) (lf 3211543)) (node (lf 13745439023113) (lf 2072765) (lf 123709890961617) (lf 3195235)) (node (lf 12148088997) (lf 57179973926980) (lf 7315497005) (lf 17046683683))) (node (node (lf 13221666949) (lf 12685025453) (lf 1745107) (lf 1153060609606910172)) (node (lf 936845489248256136) (lf 103366241173652) (lf 12839492372788973043788) (lf 3162407)) (node (lf 1269907) (lf 1564847) (lf 129757943185604) (lf 100065222246416)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 140203773452495) (lf 13087703092))) (node (node (lf 891803995215036551) (lf 4228243471) (lf 121510599237781) (lf 141304358887615)) (node (lf 46730922074131) (lf 12752183462) (lf 16980353229) (lf 3244349)) (node (lf 120958896783500) (lf 17181409456) (lf 1071984270166999238) (lf 10201096216)) (node (lf 1384489) (lf 14832738501) (lf 1007715) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 3288703017) (lf 16711885013) (lf 17249018081)) (node (lf 12147957909) (lf 1548349) (lf 1827035) (lf 3342663)) (node (lf 417827) (lf 13758931077) (lf 15638257833) (lf 1597475)) (node (lf 8560081976655523119240) (lf 14966989007) (lf 140754200363224) (lf 17046683715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb1241cc4dd0c89 0x20ee08481a30642 0xb1241ec29f05b5 0x195a0cec109033a) (w 0x9140ac483f8c16 0x178422a48418486 0xd0411648438c56 0x178432b4337866e)) (q (w 0x211e07382b4908b 0xc5c15f4849852a 0x213628184729097 0x213e2a985e705a9) (w 0x86419681af05a1 0x1a2c35a86cd0326 0x2c34186890d0a 0x214e0f9835490a3))) (q (q (w 0x158242ac277014d 0x16bc32a48578bea 0x216e2f7866490b3 0xb4a42ec5e305a5) (w 0x185431f485f852a 0x1f343e7866f10c3 0x19fc40c48638f96 0xcfc11648658cf6)) (q (w 0x19c43214867866a 0x19ec41b48698c2a 0x1ccc381486b8cea 0x21be18c886890db) (w 0x13ec438c6770a4d 0x21d6283847490e7 0x19a243bc5690bb5 0x19c441a48798686)))) (q (q (q (w 0xb7a43dc86b1066 0xd2c16d487d8696 0x220627a847490ff 0x45a441c6150c81) (w 0xa2411648858d3e 0x97c12d82d0910f 0x97e04c815e84b7 0x1912444c295056d)) (q (w 0xb42445c4ab0b32 0x1c64384488d835a 0x223e10c83b30da2 0xafa448c1cb05b9) (w 0xc6432148938546 0x225e1a1835c912b 0x1b4e10c86930da5 0xb7a44cc43f08c9))) (q (q (w 0xb6a44dc33b0396 0x1864116489d854e 0x1a8639786a0913f 0x4043e046e78dce) (w 0x137423248a181fe 0x1a9634986a49147 0x7a452c23d0459 0xafa3fcc7990ff2)) (q (w 0x71416f48a7864a 0x22ae25a876e9153 0x195a456c4f508f1 0x17dc16e48af8c22) (w 0x22ce30b84a89163 0x86245ac5e908b1 0x16bc32c46d18da2 0x11240a284a8916f))))) (q (q (q (q (w 0x61c16e877c8893 0xa7c45348b9830a 0x22ee2cc8540914f 0x14fa45ec60b0c5d) (w 0x10bc45fc3d707b6 0x230e31a85f89183 0x2316136826506a9 0x2da463c675101d)) (q (w 0xf842d548c9829a 0x187e30f85f89197 0xe7a466c5e90569 0x156430248cf86e6) (w 0x234e14a82d091a3 0x1cd246ac6150cc9 0x1cbc34448d780ee 0x236e00586cd11b3))) (q (q (w 0x1c0434286f106f1 0x91c2d548dd8766 0x81246fc53f0a86 0x23862d58241048e) (w 0x8b2468c47f11a1 0xe7a188c3110646 0x236438248e3870a 0x7aa46cc3b30016)) (q (w 0xbdc31048e5805a 0x239e15385f905b6 0xaca474c1ad05a9 0x1841d048eb852a) (w 0x1d642bc839e91db 0x23c614f82c091df 0x12a2479c37308a9 0x132c25448f58286)))) (q (q (q (w 0x111430b88f78286 0xe3c3b5836d078e 0xdcc2d1853e91f3 0x23f62d1854091f7) (w 0x23fe2ac846f0c09 0x8b415486190bf1 0x15041bf819b003e 0xdb40e485a30a7e)) (q (w 0x156c3b5805d030a 0x25405c49018ab2 0x24160d282bc9207 0x23ec47f890111dd) (w 0x156c2ac838511f2 0xc9c11648ef8846 0x1a4c34843138626 0x150c12088ca8d23))) (q (q (w 0x1a4e0cf8541040a 0xbec06c80db08b5 0x7c23782a90bf2 0x150c0d086051197) (w 0x23842d383e1045a 0x23e602e818506da 0x68430288cb0459 0xdb447c85410336)) (q (w 0x12d43b5805d030a 0x18aa465c7630ede 0x23b446548f99176 0x182431548cb870a) (w 0x11bc15488ed8bf2 0x1664302822d003e 0x150c29f819b0342 0x6141b688cb06e6)))))) (q (q (q (q (q (w 0x1dbc25a876b00ba 0x166431548cb8ec6 0x232a47fc60b11f7 0x156c2ac81c90846) (w 0xa942fc48cb91a2 0x9bc13681709203 0x18ac0d388ba920f 0xa9c152801f045a)) (q (w 0xb6a484c76b06da 0x182c484890b8676 0x19d43b784b50ee2 0x1740c2890703b2) (w 0x23443b1855b0ab2 0x224a465c8ef1196 0xa94116489381ee 0x115c063813a91df))) (q (q (w 0x4ee305862a818f 0x138c484c4230a29 0x150a465c8cb121b 0x19ec3b7490f8316) (w 0x23443b188cb096a 0x244630b85f89197 0x22f2489c5e305a1 0x62c15b4915896a)) (q (w 0x24662118518922f 0x232c48dc5590c01 0x247625a862a9197 0x146a48fc33306b1) (w 0x11fc2ff49218846 0x249630e822c9247 0x15e4493c423074d 0xe14495c0791253)))) (q (q (q (w 0x24be14a82d4925b 0x8b2498c59d0c59 0x15e40f649338282 0xd7418d8866926b) (w 0x10a428c493786be 0x1a2c344800a9273 0x9b413283568d13 0x24ee2f484568d17)) (q (w 0x5cc28d493d856e 0x150c1b9845a927f 0x250e0a0816c9283 0x187a4a2c0730251) (w 0xf4c315461f888a 0x74c47782da928f 0x23ec29f4949830a 0xee41dd88e69297))) (q (q (w 0x1504020801f0706 0xa7c15e48e78a7e 0xa9417b85f8929b 0x74c0c2822d1292) (w 0x25460e4822c929f 0xdb421b88fb11cd 0x156c2ac805d030a 0x112c30586490c46)) (q (w 0x181423788e692a7 0x254c22a48e786da 0x2556194865492a7 0x1644123846f129d) (w 0xdcc29f85430c0a 0x12d42ad855912a6 0x254e0a0815e929f 0x24ca4abc0e71111))))) (q (q (q (q (w 0x6140b8816d04de 0x252a499c18510ce 0xe0a4a5c4b50c16 0x150410283e1010a) (w 0x76439e82890336 0x24cc28d821b02e6 0xdb421187c9030a 0x252c25a844b00ba)) (q (w 0x24cc073845a9267 0x11c44a58373096a 0x236c10c49338c0a 0x15644a7893291b7) (w 0x62c49e49338ab6 0x253e03c83a69297 0x2532499c9331195 0xf841c1494d834a))) (q (q (w 0x1a4c2a08543006a 0x239c0ec4959833e 0xee42fc8621044a 0x7c1c184470546) (w 0xdb429f85410082 0x23ea473c05d030a 0x239a47dc60b096a 0x1040cf83830776)) (q (w 0x24cc47d853f0a82 0x156c2ac836d0c92 0x24fa47dc6230896 0x19d447349338846) (w 0x1040cf83830776 0x239e1b6853f0a82 0x7c22382a311d9 0x1740c2836d0352)))) (q (q (q (w 0x86c2d548ed8b32 0xe0c01f88f103b2 0x2564476854307c2 0x6141b688e70b22) (w 0x24f2473c62300ba 0xa5415a48ed81ce 0x39c4a5894091e3 0x23ec47386750f9e)) (q (w 0x112c465855b0ab2 0xe7a473c91b096a 0x1b3410c48fb8846 0x24fe2f382d08d9b) (w 0x250622b85e10c55 0x8b2382c7050765 0x18ba4a5c3210616 0x256e22a89598bc2))) (q (q (w 0x257630d850111e9 0x23824afc5a70a81 0x150c1f08383006a 0x22d415b49618a82) (w 0xada4b2c0e712c7 0x19ec300496781ce 0x35e06b82aa92d3 0x25a24b5c093049d)) (q (w 0x2440b1496d8ab2 0x25c62d2864492df 0x25ce03c80750e75 0x195a4bac5a50a81) (w 0x12cc22a49778bc6 0x1a14341800a92f3 0x219c0a4816c8d07 0x6840cd801f045a))))))) (q (q (q (q (q (q (w 0x1740c2836d12c2 0x20b4225855b0ab2 0x4fc0b646858392 0x1814238868492f7) (w 0x24ac3db46858ab2 0xd52342c3850d0a 0x25b4342497d8676 0xd52342c8cb11ce)) (q (w 0xcf433348e785fe 0x24962cb892492ff 0x259a4c0c4b50a2d 0x4a24c1c17b02fe) (w 0x1b941974985822a 0x262630a8666930f 0x18124c5c0e30255 0xe042a1498d88fe))) (q (q (w 0x264606d884a931f 0x15e403c828103d9 0x26561c289289327 0xd52465c92d1195) (w 0xaa42fc82f305ee 0x181400f822d08de 0x25840d081f10336 0x202402e818506da)) (q (w 0x156446587ab0392 0x23444b686850ab6 0x156e09f815c85e7 0x18ba342c0930179) (w 0x11aa465c2b50bc6 0x4fc06c48d18702 0x254217496181f2 0x18124b6c0b7017e)))) (q (q (q (w 0xbce1798559090e 0x5724cbc48d0c09 0x4fc0b449998286 0x267606d81329337) (w 0x18aa4cfc43f08e9 0xbe42fc49a18956 0xc0c31642fb85f6 0x18409749a38b3a)) (q (w 0xecc4368716934b 0x9bc053486d89d6 0x26a625a8920934f 0x24d24d5c4b50a35) (w 0xf842a0493580f2 0x14924d7c543135b 0x1e40f649b187fa 0xbcc33f881a9367))) (q (q (w 0x109c2ee49b59236 0x246c33a89b4936f 0x26d603c81269237 0x252a4dcc43f08cd) (w 0x26ee1ae8359050e 0xd641af828d066d 0x26fe2418602937b 0x19042f8823d0579)) (q (w 0x109c1d349c18482 0x27162d786529387 0x271e2be85330ac5 0xa424e4c5c10459) (w 0xd741ac826b047e 0x273633f89be9397 0x11ca4e7c4f108e5 0x19a24e8c44509da))))) (q (q (q (q (w 0x20b44a549d389e6 0x15f430049d58632 0xc3418d822c93af 0x276e1b9854493b3) (w 0x172a4eec05d05b9 0x9140b149df880e 0x278e299856093c3 0x4d24f2c1b50aa9)) (q (w 0xce44ec49e780aa 0x153a4f4c35d06be 0x182c32949eb8bbe 0x27be27a852a93db) (w 0x15924f8c53b08cd 0x27d62d689f3870a 0x4ca4fbc329107d 0x18124fcc1350062))) (q (q (w 0x3fc16249fb8afa 0x27fe21383a893fb 0x9941ae4a0180ee 0xc544a588671407) (w 0xd7c1468866940b 0x27c13c4a0786b2 0x252c5028867050e 0x275a502ca07062a)) (q (w 0xccc1164a098cfe 0x28360a082fc9417 0x267a507c33d05b1 0xcc162499f88fa) (w 0x5040ae4a118062 0x28562cc85449427 0xb1250bc5af1009 0x99c4524a1981b6)))) (q (q (q (w 0x286e02b8562914b 0xafc16282a11149 0x41c2334a1d86be 0x28862d789ec943f) (w 0xaf2511c5330ac9 0xdcc1d44a258bea 0x287e21f8a1e944f 0x11e2348c6910015)) (q (w 0x9042a24a2989e6 0x28b603b83a89457 0x28be17f832906b1 0x280e19c8a0305b1) (w 0x1d4a518c1d705b9 0x27c0b84a338502 0x20f413682dc946b 0x16bc2ed4a37853e))) (q (q (w 0x13cc23a4a39884e 0x28f619482de9477 0x16bc2eb4a3f835a 0x290e2d6866c9483) (w 0xd2416f826f02e1 0x291e13282de948b 0x29262cc86090c89 0x1d42525c2810e69)) (q (w 0x16405b4a4d8502 0x133c2324a4f80aa 0x294e135892494a3 0xd7252ac5330abd) (w 0x1592523c339148e 0xd42334a578b5a 0x296e19d82de94b3 0x151252ec60b0ca9)))))) (q (q (q (q (q (w 0xd1c3344a5f8bda 0x1902530c925045a 0xafc50e85f10b22 0x215250ec31906b2) (w 0x1644d34855881e 0xaae0c382aa934f 0x1722310c5970c41 0x164c2e345c98b26)) (q (w 0xe5e1b683968b8f 0x7621c1c36b0705 0x6140ee41d9830a 0x76e0c281da83bb) (w 0x16aa2e5c5930b95 0x60c0d545ab8b22 0x35e17c80d68357 0x229217cc481143d))) (q (q (w 0x164c4ef48a58306 0x212e07f884a93bf 0x6fa2d0c5890b41 0x5f40e141bf82fa) (w 0x7060be81c08387 0xde221ec3670879 0xd941c6437986c6 0x14c62c68530871b)) (q (w 0x6520c9c17b0325 0xc8c4e0419582f6 0x23862c888e08647 0x21424e0c56b1471) (w 0x1a3c005485182f6 0x1a1e343800a8d1f 0x862005c68d0015 0x1b2c10c468d8d92)))) (q (q (q (w 0x86636782188d93 0xeca365c7010765 0x1c1c1d946cf8e06 0x1c0e38483b28e03) (w 0x10f21d9c70b0765 0x1c4421e47078e1e 0x10f6386843c8e13 0x14c2385c7210a61)) (q (w 0x1c7c298470d8e4a 0x1c4639185308e1f 0x1a72298c71d0a61 0x1cc435f469d8e62) (w 0x1be639886f88d7f 0x1b2a346c7310d19 0x1cc421e46cb8e62 0x14c63988530887b))) (q (q (w 0x1a1a35bc7330d6d 0x1ccc36446878e66 0x1b3e39986ce8d93 0x1a62387c7330e1d) (w 0x1cbc35c46998e5e 0x1b0e39786c28d73 0x1bf2379c72f0de5 0x1cbc38346fd8e5e)) (q (w 0x1c2e397870a8e0f 0x862005c72d0015 0x1cb438042198e5a 0x1aa638c86a88e03) (w 0x1bd2358c7190d61 0x1c6434746f58e32 0x1c0e38c87028d1f 0x1af2376c6ef0dd9))))) (q (q (q (q (w 0x1bbc36346bd8dde 0x1b8e37786e28d8f 0x1b6a359c6ef0d65 0x1fd400f46db8dde) (w 0xef61de801e8ddf 0x7a1b7c36f003d 0x1dfc00f436b86d6 0x1c763f9801e8e33)) (q (w 0x7a1b0c361003d 0xdc400f436d86da 0xede1db801e86e3 0x7a1e1c3c3003d) (w 0x1f9c00f471f8f52 0x1c8e3fe801e8e43 0x7a392c801003d 0x1fbc00f472d8fa6))) (q (q (w 0x1cc63b0801e8e5f 0x7a399c7eb003d 0x1d0c00f47618f7e 0x7600e83c6803f) (w 0xf1a3a1c783078d 0x641e340138026 0xf1e3ca87428033 0x35a377c7950ddd)) (q (w 0x5e438c40d7830e 0x1c763c9871c8e33 0xdc21b0c78106c1 0x60438643718312) (w 0x1c460c087108e1b 0x1c3a298c1810a61 0x604385470f8302 0x1c7e3ba871e8e17)))) (q (q (q (w 0x1c8a390c7870e41 0x1e8439247238f3a 0x1cb63be872c8e4b 0x1cc2397c78f0e5d) (w 0x1e2c39947318eae 0x1d0e3bc87608e67 0xb7a00fc739003d 0x15e450047399292)) (q (w 0x1a4e2c186928ec3 0x12ac2f98a150c61 0x236a3bfc46b08ce 0x6443c1c299052e) (w 0x1fe23d4c2bb056a 0x20a40098019003a 0x1f4e0e685628f7f 0x1f9e0cf82a30581))) (q (q (w 0x26da3f5c5af0f89 0x7342b047ef8aea 0x19ac11f8a528fe7 0xd741ac86690feb) (w 0x200628387fd8686 0xd64143828d1415 0x16b432a48db86be 0x25262f686090aca)) (q (w 0x2da4dbc29305a5 0xaf2500c26704e6 0x10e446c4a1f807a 0x108c1d448d98876) (w 0x22d645a82b49473 0x191c3218241113d 0x294e23f8602913f 0x8b2531c6150cd1)))))))) (q (q (q (q (q (q (q (w 0x1a22532c28d050e 0xca41aa4a678226 0x22be27288ae94d3 0x106620c84210765) (w 0x1772535c5ef08ed 0x2832445c51b1116 0x29be30c8a6d8542 0x29c609482cf03d9)) (q (w 0x29ce2c4858b0bad 0x29d60be817b03d1 0x185c27f844511ed 0xa8c22380d891ef) (w 0xeca53bc0f7027e 0x29943a74a79895a 0x1a8a53dc7991052 0xb4a53ec1190016))) (q (q (w 0x26dc1614a7f823a 0x16824dbc0db023a 0x115a394c7030e52 0xa741694a818872) (w 0xa7c4854a838226 0x2a1e06d8458950b 0x145a544c4ad08a9 0x116a545c4ad09ca)) (q (w 0xd0c3f14a8d805a 0x18643214a8f8676 0x2a4e04e81709523 0x141c54ac34314c5) (w 0x2c34d4a978ce2 0x2a660da85528d37 0x1efa54dc10d08c9 0x194a54ec50509fe)))) (q (q (q (w 0x2a7e2ea8a499492 0x223a550c0910181 0x14542da86130966 0x2a8e45786590cae) (w 0x20c400980190e49 0x2a9e3388a62954b 0xd6a554c5990ba9 0x16bc2a74aab8686)) (q (w 0x2abe04980b6955b 0x1752558c4210a35 0x299a559c5890b16 0x1e40944a67822a) (w 0x2a563388a94956b 0xe3255bc5af0ba9 0x18b44154ab98366 0xc1255dc5890b1e))) (q (q (w 0xba43468abd8dba 0xd5419e8680957f 0x8643744ac186be 0x2afa561c2e50662) (w 0x2afe318862b0b1e 0x18aa562c32906b5 0xa6c2f54ac78b1e 0x2b2e28284789593)) (q (w 0x1952566c60f0c5d 0x1152567c25504ae 0x1962568c36706c6 0x220a569c25504ae) (w 0x219c1ad4ad58ce2 0x2b661c283a695af 0x2b3a56dc18b03d5 0x244e12a82531226))))) (q (q (q (q (w 0x154a56ec29f057d 0x94c16b4adf8bce 0xb9c2f54ae184aa 0x2b1e2c48ac695c7) (w 0x2b960be817b03d5 0x3ba573c2330c61 0x10dc23a40ef8d36 0x2ba602785528d37)) (q (w 0x2bae03680e50255 0x2ba2576c3f90a9d 0x141c41b4ae9809a 0x1e844188ad695df) (w 0x2bc603c81ea95af 0x1a2438a80df097d 0x190a579c7050e02 0x162c3294af58be2))) (q (q (w 0x184c32b4af78b1e 0x2bee21f846895f3 0x139c28c83f30ca5 0x2bfe06280ee95fb) (w 0x4aa580c04106d5 0x10941d44b0380f2 0x2c1e0328984960b 0x2b9a584c02903d5)) (q (w 0x1e744ea4ae7846a 0x138c41f49d58632 0x10fc08684689617 0x2c3e1948656961b) (w 0x11e2580c1831601 0x2c4e1c28b1189c6 0x195258ac4e70cad 0xf3c4214b178c26)))) (q (q (q (w 0x18343174b198796 0x2c7621f847a9637 0x1efa58fc43908a9 0x1912590c4df0996) (w 0x2a7423c4b238c32 0x2c9e1a1866a964b 0x2ca618b810d15b9 0x1efa595c1b503d5)) (q (w 0xe1423c4b2d8792 0x2cc604880bc965f 0x1c0a599c44708f5 0x1c1259ac4e709ca) (w 0x2a2259bc4e709ca 0x745524a898872 0x141c4074aa59062 0x10fc23f84649673))) (q (q (w 0x2cf633788829677 0x252a59fc3fd085d 0x281c50289bb04ea 0x165c3328830940b) (w 0x61c0c182bc9683 0x2d062c98b409687 0x11ea5a2c6fb0719 0x12d43f04b47870a)) (q (w 0x2d2e1ca84769693 0x1d125a6c3170589 0x2d3e3c38809140a 0x5625a1c3171685) (w 0x14142394b518286 0x61c48883c696a7 0x7625aac37106da 0x2d5e2b1855f04e2)))))) (q (q (q (q (q (w 0x172250fca1f057d 0x128c3104b5984ea 0x2d6e223836e8947 0x2da5aec09502c5) (w 0x10042e54b5f813a 0x2c1603a8b0496c3 0x10541cf83f50a31 0x2d9608682c296c7)) (q (w 0x1f92576c38715d9 0x141c3364b6795a2 0x299c0de82d496d3 0x2dae36886cd0d1e) (w 0x2db61b28363073d 0x15425b7c4fd08e5 0x18242ef866d0b5a 0x246c2b04b718c5e))) (q (q (w 0x2dce324891b8abe 0x24e25bac4870c05 0x9cc0534b7782e6 0x180a5bcc16d02d6) (w 0x1540ed4b7b8ce6 0x2dfe02b839696fb 0x286a5c0c4851101 0x19d43014a1b80aa)) (q (w 0x2e161c084669707 0x174138855d03b5 0x26263388988970f 0x180a5c4c09f02d1) (w 0x3f40b14b8b8cf6 0x2e3e4588476971b 0x28525c8c4e30a29 0x10141cb4b9386e6)))) (q (q (q (w 0x111c5cac47708ea 0x16c41c3854e972f 0x2e6e2b787ae9733 0xd525cec0a702e1) (w 0x6941624b9f851a 0x191429e84689743 0x2e8e15f85f10bee 0x2e9607880fd0e3d)) (q (w 0x2e9e2af82f30ac1 0x4ba5d4c5330a81 0x14fa5d5c0fd0106 0x11da5d6c57d0a66) (w 0x3dc38f4baf887e 0xc3453289369763 0xc7c26e88689767 0x2ede13d85d6976b))) (q (q (w 0x2ee62be8533174d 0x294a5ddc0e708ad 0x16d43294a538cf6 0x2efe35c8704977b) (w 0x24125d9cbb3140d 0x29941aa4905862a 0x2f0e33a86689783 0x27fa5e2c47d1131)) (q (w 0x1d44e14bc780ea 0x2ec60848bb09387 0x2f2624a849b08ad 0x2f2e0be817f05a1) (w 0xd8c1b380e708b1 0x1ffc30587fa979b 0x2f3e29386770cfa 0x149a5e8c5330bf1))))) (q (q (q (q (w 0xfc2324bd38cfe 0x12d45684bd588c6 0x2f6618f864297af 0xd825edc4590fc9) (w 0xa542f54bdd81a2 0x2f861b4836717bf 0x22525f1c5ad1771 0x9dc0b84be58cf6)) (q (w 0x2f725f4c66b17cf 0x6a41b04bdd820a 0x2fae15f82c50546 0xda41b38bcf0bd5) (w 0xd942ba88fa979f 0x21e43ff4bed86c6 0x42c1b048798c16 0x15bc5b64bef81a2))) (q (q (w 0x2fce0cf82c497e3 0x21d25fac2e91591 0x14925fbc43f0902 0x13c44d84bf98826) (w 0xe942bd87a69363 0xd8c1b28061010e 0x7c60f8856097f7 0xd8227bc4f70cd5)) (q (w 0x2b425fec01d0026 0x2ffe3f28ad18956 0x2b4656884d10fc9 0x10943d380890e81) (w 0x1fa41d283a10af6 0x4bc09980610916 0x2ffc5ee836306ca 0xd845fd81308743)))) (q (q (q (w 0x30062bd83a497f7 0x6aa601c36306ca 0xc7c3234c05848e 0x30265f687e8980f) (w 0x2f7444c4c0b890a 0x4fc5fd48999816 0xda41b28a9897bb 0x2fee3388bd89533)) (q (w 0x1f945438c0b17b9 0xe841b183671132 0x226603c8c028743 0x19aa5eec31717d5) (w 0x4241b04beb89f6 0x19025eecbdd01a2 0x30362d28615063a 0x3022607c6b90325))) (q (q (w 0x2fbc2328c1188fa 0x2f343f2843f09ba 0x19dc27988789827 0x182c3ff8bed0fd2) (w 0xda41b385eb0c12 0x1ef414a8c130ff6 0x1f441d0875f17ba 0x21e62d186448743)) (q (w 0x3f40b1802f0261 0x12ac26e8b6697bb 0xd64133889e9827 0x1fc43c08c13126e) (w 0xe843fb831f0cf6 0x11d420284769827 0x305e23f8474982b 0x119a60cc66f14c5))))))) (q (q (q (q (q (q (w 0x2e1260dc46507be 0x11fc21f836117de 0x2e1609f83a10fee 0x1f945f7cbd70fd1) (w 0x304c3fd8b85183b 0x304e5eb87e4970b 0x307e247867f0c0d 0x2e12610c57d0bfd)) (q (w 0xe861d087f7139a 0x1e9a5c2c5790f4d 0x1f442b385831532 0x23ea54cc57d0fda) (w 0x11e2611c36306ca 0x15ac2a74c258722 0x309e1b483650b5e 0x309c3ff866f0c01))) (q (q (w 0x305e21f8c169853 0x1fec302848317dd 0x2fbe60b87e51852 0x17fc33a8a210ffd) (w 0x120c23f8c1c9857 0x2fbe5f784e31856 0x2a645f78c290ff5 0x75420585ca97df)) (q (w 0x2e1260ec5630abe 0xe544e34b85839e 0x307423c4b85970a 0x28a61ca84831452) (w 0x28a4611cc230fd1 0x2fbc3f68b850a66 0x2a1a514c3a11532 0x2e163f2836306ce)))) (q (q (q (w 0x2d663328b590cd1 0x11ea5f7c0db0569 0x2fb43fb4c298722 0x4044514c2b9452) (w 0x4c2616c43f0902 0x2a1e1b18367150e 0x1d7a617c86706a9 0x17bc23a4c319132)) (q (w 0x30d627a899e9867 0xe542098bf10fd9 0x1f925f8c4790a4a 0x2a1e0988a870202) (w 0x1840408c030f4d 0x300c6058a869807 0x300e2d78a5c950f 0x13d461a8bff17e1))) (q (q (w 0x1fdc1d08c2b0fd2 0xc5c5f94bf19452 0x11643de80db17ff 0x11f43d387e5179a) (w 0x1d7c1b183671132 0x1fa45438bf10fee 0xe8451487f71856 0x226618b815c8743)) (q (w 0x28a606d810d17b5 0x12ac06d88990f79 0xd9c5b38459179a 0x11f444cc7e506c6) (w 0x302c3af4a878742 0x110c2324a87950e 0x1fc400c8bfc96cf 0x2fc612685aa97b7))))) (q (q (q (q (w 0x22ca5fec5330a85 0x134423248b389da 0xe8444c843f1817 0x18409b4899950e) (w 0x15d41b18365074a 0x4de44c875f150e 0xe9244ac67d1129 0x4da44cc36306ca)) (q (w 0x4de1b183671452 0x28a61b1836708b1 0xffc615c4ed17b5 0x149c29683dd186f) (w 0x2f8430587ff0cee 0x5740ad831f0ff6 0x4dc5c287bd0742 0xe8656887d1150e))) (q (q (w 0x134414a84f5179d 0x4dc3de87d1150e 0x13e461541378742 0x135433f852c8743) (w 0x2a1e2c185fe8fa3 0x1fda568c09502bd 0x176a3e8c1370fa2 0xe842954b85884e)) (q (w 0x92c2d543a18fa2 0x1fdc33f83a08fa3 0x111423a43a1826e 0x4dc5e987f6979f) (w 0x1dc1d14be1898a 0x10ac3a085790747 0xd8c1b28be117b6 0xe8461b83a10826)))) (q (q (q (w 0x4dc54387f697c3 0x1812615cbe10f4e 0x14845e94c378b02 0x1fdc2778c2b1873) (w 0x2a1a615c3a1026e 0x30ac5ed83ff1872 0x1e9c1d081370fee 0xd941d14bdb97c2)) (q (w 0x2a1c3d3857906c6 0x1d0420981370fee 0x19fc1d08bdb085a 0x1fdc24181370fee) (w 0x2a643004137826e 0xe8e2b38b6c8743 0x1fa41d1898d1825 0x4dc3f48423026e))) (q (q (w 0x1d0607f81328747 0xe0c31d803f0589 0x26342a1854111fa 0x138c32c463b833e) (w 0xe8c33d87fa950f 0x36c47843a18742 0x1fdc09b8c088747 0x138c28c41378742)) (q (w 0x20404383608743 0x111427f84749533 0xb7c15288a496db 0x734100820305ba) (w 0x15bc2bd87ed0f4e 0xb725edc1370fe2 0x73454c8be1854e 0x15bc2bd87ed0f4e)))))) (q (q (q (q (q (w 0x301429f4a99826e 0x1162602c5f30a86 0x1f941b18367133a 0x22640308134933b) (w 0x138c20985289827 0x30e606d812e9857 0xd9c44c806108b2 0x2a645ed489986c6)) (q (w 0x226644c87e49533 0xd961b483651559 0x118a556c5f705b5 0x73416e4bdb899e) (w 0x15402b8b8e9877 0x15d44cb87f6971f 0x4040994c3d8ace 0x304e61e8c12987f))) (q (q (w 0x12342458c090fed 0xa4c15a448b9826 0x159c54c4c0985b6 0x2676245899c9533) (w 0x123e4ce848f1845 0x121c24785670c09 0x2a642458898891f 0x1912245c48f0fee)) (q (w 0x3cc160448f8956 0x13cc3324899833e 0x2a6612281aa933b 0xbf2609c56f0a9d) (w 0x122c61841498292 0x308e230854285fb 0x28a409b829f1321 0x30443f28bcd0f7a)))) (q (q (q (w 0x1c824c8c48b0ebe 0x202400c8013003a 0x30461a38a6c9453 0x11e423a839516b5) (w 0x3c407e872096b7 0x30f613585ca9863 0x31060cf82a10579 0xeca443c285110d)) (q (w 0x223a621c3d5092a 0x6aa622c32b065a 0x14cc3e94c478082 0xb0608682c08fa7) (w 0x2c8a5ccc56b1731 0x1a42591c22d0626 0x256a624c0e101d2 0x74398495b896a))) (q (q (w 0x312e3b580130032 0x22ce26184451165 0x92c178c2f10459 0xb7a626c6430c7e) (w 0xc40fd4c4f934e 0x1e0c15a4c51807a 0x2dbe2228b6e8f07 0x29c1c7840d08f5)) (q (w 0x31562d3854498a7 0x15fc3e94c5786fe 0x316611c86308fa7 0x316e13b840f0b91) (w 0x31661818c590565 0x1c62501c5f11405 0x317609989f901e2 0x1c6262fc4870265))))) (q (q (q (q (w 0x1f9e04080870fce 0x282a630c0db18bd 0x1e45724a0b834a 0x31961b9854698c7) (w 0x28dc3c881791295 0x1e440bc8a0a98cf 0x28dc14f8c67057a 0x16bc2a84a0b907a)) (q (w 0x1e340c0c18102fa 0x12ac45e4a378afa 0x31a619282bc98cf 0x31ae07981030e31) (w 0x11ea4f1c1d313c5 0x15ec3b94c6d89c6 0x31c607f812e98df 0x4d2639c0730255))) (q (q (w 0x5f416a4c75971e 0x7438c4c7782fe 0x180263cc0130032 0x6944ba4c7b8b06) (w 0xca418c835898fb 0x31fe505877b1796 0x172a640c3291795 0x320e0b88277081e)) (q (w 0x1c22642c3d3073d 0x29bc4434c878e02 0xc643c8817906aa 0x322613d835494df) (w 0x29bc3b98c8b94ea 0x1dec18c8bcb0652 0x15d43cb4a6f9416 0x29bc63f867b191b)))) (q (q (q (w 0x31fe24389fa94df 0xe0a647c5830c09 0x150c01a8c9187c2 0x67c29986930a82) (w 0x15e42b587730f1a 0x29bc3c88567131a 0x19b42f7847a9927 0x160c6318772992b)) (q (w 0x2dd43008755192f 0x325a649cc930cea 0x15e46314c978ace 0xc5c51288f89933) (w 0x325c64c8773033e 0x11fc3aa8785096a 0x324c3cf860b090e 0x1e7a64bca6f0f36))) (q (q (w 0x18142b38c93146e 0x141463c4a37992e 0x271263cc79109fe 0x27343c44c9389c6) (w 0x19d43004a37946e 0x326e2b88550992f 0x1f9c10081c91295 0x5e42bf8bf3033e)) (q (w 0x1f9e1ca8c6b0f22 0x31bc64ec9a515c9 0xe5463587e70ee6 0x32723f3ca370f2e) (w 0x1e5c2bd8c6b81fe 0x12d44844c6f946e 0x29bc3cd8785193b 0x2ffe0838bfe993f))))))))) (q (q (q (q (q (q (q (q (w 0x31bc3b984e3193e 0x2e043c487e708f6 0x31be2fb884a8fcf 0x28dc64647e78fce) (w 0xd45e0808a993f 0x238410f83151436 0x15042a183e10b56 0x5e4299857f033e)) (q (w 0x1dcc5e583290f22 0x282c3bd8a6f18c6 0x22e64f87e70eaa 0xd523f3c30b1881) (w 0x1dec6408a1b862e 0x5e43f388871416 0x15c46454a6f8f22 0x28dc3cb808b0f1a))) (q (q (w 0x2fc1ee8c789883 0x1cdc04f8171016e 0x2b9413d806100e6 0x5e4620894b14ea) (w 0x22c3c685710f22 0x29bc3b98a370f2e 0x1dcc2b88c6a94eb 0x1e5c045878d14de)) (q (w 0x320453a408b946e 0x282c3bd808b0eaa 0x282e21c85ea8117 0x1c6251bc081025d) (w 0x4bc16e8087054e 0x7aa38cc1cd146e 0x1c6403087730af6 0x1c660bd817d025e)))) (q (q (q (w 0x325a537c57b18c5 0x260c3bb4a758b06 0x247c4434ae58116 0x2ac62598ab0923f) (w 0x1ddc0bd817f056d 0x31843aa4c418116 0x5ec0bf8983056e 0x11a2630c08b0eee)) (q (w 0xffc2964c638bde 0x6062b4818098d7 0x228a506c2a51419 0x160c4c648a381b6) (w 0x317a63ccc990ee6 0x31e43aa8c5f8202 0x320625a88ca98f3 0x1e12645c6f3166d))) (q (q (w 0x1e5a630cc7918c2 0x18fa0c0cc610302 0x1041c14c7989be 0x13744c187849933) (w 0x294264fc08b0eee 0x247a528c43f08fa 0x5e452389e913b2 0xbfc1ac41798f22)) (q (w 0x2f2c51782b28f23 0x5ec0bf81790ef6 0xd7a0bcc08b0eee 0xacc13d891f85fe) (w 0x5fc0be857703d2 0x1e5c045877702f6 0x5e43b9417d98c2 0xf942d5417982fa))))) (q (q (q (q (w 0x50c31085f882fb 0x328617d80d7145f 0xd52646cc611919 0x329617f8ca38686) (w 0x1ddc0bd817f0566 0x18a44994ca78116 0x9ec14785dd0e6e 0xacc3cd8ca70846)) (q (w 0x31843cb8a6f0ee6 0x22c3bb817b02fe 0x1cde0bc86710f12 0x1be40918b630719) (w 0xdcc36e839f0752 0x188c26e8afb060e 0x1cdc3cf86810302 0x11f43c48c8d0846))) (q (q (w 0xacc15b878501b6 0x5ec003817f1306 0x1ddc63082150412 0x31da3b9c1790116) (w 0x1e260048007022e 0x1e343c487190ef5 0x1e7c36e81810d3a 0x8541048671060e)) (q (w 0x1e5c31181790eaa 0xacc15b80db18c2 0x22c3bb817b02fe 0x1a02104c7730303) (w 0x1e260bc8c610c92 0xb7c132885316f9 0xcf45608719025e 0xadc06d82b305fe)))) (q (q (q (w 0x5ec045877702fe 0xcc238ccc610f2e 0x31dc5e581170dce 0x2400387190ef6) (w 0x1e7c3aa8215041e 0x824004c789000f 0x8263b98755090a 0x82409a8b8f18b9)) (q (w 0x8246058680841f 0x2b943c2843f0c92 0x1d540bc8c4101b6 0x119210acc61041e) (w 0x310406d8215193e 0x1d545728785087e 0x2202107c209041e 0x2b943c2843f0412))) (q (q (w 0x1a044518c40842b 0x2b943c2843f042a 0x3184324820902f2 0x1b9e06d8888842b) (w 0x83c3bd817b1111 0x1d52107c08b0eee 0x36c1048133042a 0x19dc0bc420f841e)) (q (w 0x2b94311800882f3 0x26107879f02f2 0x2b9400481810f35 0x5fc45182b68013) (w 0x22c3bb820902f6 0x260048785087e 0x1a045c4e31231 0x1e7c00485750e6e)))))) (q (q (q (q (q (w 0x5e46308797041e 0x1d7a003c20f0f3e 0xda438840098916 0x5ee1b4870a82f3) (w 0x14c20bfc3690e19 0xda4387418186d2 0x83e1f48bf08413 0x303210acbcd0011)) (q (w 0x162462143698ce2 0x14c600a8b968917 0x18ea385c5890e51 0xed4219463b8b06) (w 0xa8c44c4433886a 0x1c3625c8b18886b 0x23646248a7908a9 0xe9420e841500d2))) (q (q (w 0x1c3e00380e9073e 0x1c4625684b30765 0x235a38cc57b1735 0x5fc2f5472980f2) (w 0x1d561f086468e6f 0x1d7e17282e705a1 0x9543b9c93f0aa1 0x19c4603477784ae)) (q (w 0x1e162f284568ef7 0x1e2625c894708a9 0x1c341869701d5 0x1e5e11881948f1b) (w 0x17e23cdc0f30265 0x1704336465b8cb6 0x15942c989c88f3f 0x11740be853e90a7)))) (q (q (q (w 0x4c00e801e82fb 0x149a440c74d0032 0x19bc46a489998d6 0x235e25a85149147) (w 0x115c22d837711b1 0x24fe00386290b36 0x14524c1c4f308f5 0x176a4e4c4970936)) (q (w 0x2ef2537c25304ba 0x11f45ed4a798bc2 0x274e1a189d29583 0x17542ed82350e15) (w 0x2c6624d870895cb 0x574139824905e1 0x9260b6816b02b6 0xb4c168804d022d))) (q (q (w 0x2df602b847885e3 0x6c00784f516b5 0x217642e8654971f 0x4a423c297108d) (w 0x11a25cbc42d0856 0x1c5514b9b8be6 0x1ea600387a89547 0x2a341c0070d05)) (q (w 0x1c343400b800e 0x236600388d88d0f 0x1a22348c0070d21 0x1c3474689800e) (w 0x1b4600386d08d1f 0x1b32369c0070da5 0x1c34646cd800e 0x1b2600386c88d1b))))) (q (q (q (q (w 0x2afa10cc0070431 0x1c53e4abf800e 0x223e003888e94fb 0x3ba579c00715e5) (w 0x1c57f40ef800e 0x2b0e0038ac295ff 0x2daa533c00714cd 0x1c6224b6b800e)) (q (w 0x1e0038782977b 0x1e0e23f84810ed9 0x1fe25e5c4870ec5 0x7025e6c0f101fa) (w 0x1c525edc68f0d8a 0x1a3c3684bf18e02 0x17ec3c18bca981b 0x310642b82dc9797))) (q (q (w 0x14cc0e6857f0ac1 0x311604481fa9887 0x1aea624c4250ea1 0x4d262ec1930d1e) (w 0x1b0c0df4c618112 0x108c2ed4c6b8d9a 0x4c00c873298ef 0xeca646c815003a)) (q (w 0x132c6254c9f8d22 0x102c6254ca789be 0x19c44c48a630942 0xc6456a886f07ca) (w 0xb542f3855095ab 0x16645db4ca9836a 0x2b541b48336976f 0x234a56ac7570ed6)))) (q (q (q (w 0x11d2655c1bb065a 0xf7c3aa4cad888e 0x93412581628eab 0x25460c28950995f) (w 0x12ea658cb7d0261 0x11e2659c6cb0e26 0x317265acb5b072e 0x32de15982b50052)) (q (w 0x223c52e825d11a5 0xc0425c84b1177a 0xfc42ea4cb98606 0x158a65dc5b50ca6) (w 0x1e3265ec1cf072a 0x714477478d818a 0x1492477c2df05b6 0x327a65fc3e507b6))) (q (q (w 0x6b44f94cc186ea 0x331619d87dc9987 0x2052663c5931771 0x331e4fd8cc70906) (w 0x1902664c1d90ac9 0x20c2665c5910b2e 0x14ac271883f09e6 0xf041dd8431199b)) (q (w 0x14fc64c8540999f 0x20b41948cce9933 0x333e1a8834f1996 0x16542c883bb1931) (w 0x334e0d6856499a3 0x164c4a78cc31269 0x4d43b54cd58b2a 0x2d43d98cd519af))))))) (q (q (q (q (q (q (w 0x15ec666827b0826 0x20b4667828f0f66 0xd3c1a883291996 0x223a05accc71052) (w 0x16dc45e84e50602 0x2d041fc87f10b0e 0x166c2ce851509c6 0x6b42b04ccd896a)) (q (w 0x3334665882c999f 0x9ec2118c770bba 0xf04646834f06a2 0x20c2666c3c50776) (w 0x15d46664cd9867a 0x2d4666ccc71052 0x10fc4868474816b 0x42c07c86ee99b7))) (q (q (w 0x6b42b2839508ca 0x1f7466d84ab11a6 0x16542c9843f0676 0x323405a88090652) (w 0x336e1e283bb0782 0x33761158b8f0555 0x337e4188b0b08e9 0x10fc2fc8cdd067a)) (q (w 0xab419485950b2e 0x2024665882d19b6 0x2d61a8834f016a 0x310c0d688d30fb9) (w 0x16542c9857f0ac2 0xdcc4714cdb8652 0xd3c1a88cca91c7 0x2d062388b4099bb)))) (q (q (q (w 0x138c2e689a10a51 0x2d04305883f14ba 0x15941c283a70826 0x268619485950b26) (w 0x4ba5a0c1ed035a 0x234c373c1e30dce 0x1e43b58cc500c2 0xca413d8ccd1682)) (q (w 0x1ecc1a880b50aea 0x20b4663882919b6 0x2c2c4184b4199ba 0xe1440a88530a52) (w 0xea41d284130846 0x62c2a2837308ba 0x24d403c81ad03de 0x1e5411084811896))) (q (q (w 0xf141e083bb0456 0x202419485950b22 0x1ecc66e882d1682 0x9ec05a857519b6) (w 0x2d6663882906a2 0x1ecc0cf857f0a81 0x9ec625842319aa 0x11f464685950b22)) (q (w 0x1f241e283bb0782 0x331c4148575016a 0x62c4d281ee9617 0x41c5ff82c50f66) (w 0x2d43e4827b1616 0x331c4148575069e 0x164c0fb81f09617 0x1742af41f18b2a))))) (q (q (q (q (w 0x2c0429d8b418ac2 0xafc2fb82a308ce 0x14ee2ca8593058a 0x33162ca85931681) (w 0xe542b283291119 0x22362ca85930526 0x16542cb843f0bf1 0x3ec08786ef111a)) (q (w 0x1f241a78b0b0a76 0x27742b2488d816a 0x22343ee829f03ae 0x14ec08780fb0dde) (w 0xd3c2ca85931616 0xaf229dc0b50f92 0x7d43d981e90316 0x159c3e4827b035a))) (q (q (w 0x22341ca8564911b 0x22362ca8593198a 0xafc2fc80d50ddd 0x22342ca8597143e) (w 0x223605a87c9069e 0x11ea4eec17b0e09 0x20fc2718a1f872a 0xd0c4184b0b8652)) (q (w 0x190441685f71616 0x16441a88597069e 0x40c0974b0b911a 0x1e44d04cc59422) (w 0x2974248825d0382 0x1a3c1a186c51062 0xb4c54181ad009a 0xca43f8857505a2)))) (q (q (q (w 0x190441682930a92 0x16441a88597069e 0xa8c58586ef0042 0xf041e28c4b0a76) (w 0x1f7466388290776 0x2d43e4888d053e 0xca41a18cde8a77 0x20b42fb8cc50a76)) (q (w 0xd442cb834f0c82 0xa8c58586ef0b22 0x2d605a87c9111a 0xd3e14a81b505a1) (w 0xca41a18c031061 0x337441680b5103e 0x14ee0c589da816b 0x16542c881ef0752))) (q (q (w 0x223616f87dc8d8b 0x49a4d0c1ad036a 0x24343364b0b81ce 0x33166468681096a) (w 0x331e2a485fb0b09 0x20a449a85fd19ad 0x62c0308541198e 0x16542c881e903da)) (q (w 0x9ec4d087b30ada 0x33424d0c7b3016a 0x1e4445e4cc7931a 0x333633388308f23) (w 0x164c2cb84b50f22 0xc7c6654cd19012 0x3346668882d19ab 0x333266bc59317d5)))))) (q (q (q (q (q (w 0x165c255862f0c16 0x20b41ac82ff0b26 0x176c615865299b7 0x335c41885af0c16) (w 0xd6418f882d19b6 0x9ec2b68cd1102a 0x30ae4d087b3016a 0x16542c885850a81)) (q (w 0x164c2cb866699a3 0x176c286879099af 0x182c2d7856d0ca6 0x14a42c2817c8f23) (w 0x176c27184130a56 0x182c2ca82210ca6 0x1e44646417d905a 0x16bc66a882d02fa))) (q (q (w 0x9ec6158cd71062 0x2d41e283c10776 0x26843d9856d0a92 0x1e4613d8c7682fb) (w 0x1e42615c59d111d 0x335e2d787b30ada 0x205266dc1b5125d 0x268466b89bf937e)) (q (w 0x165c4d08ccd02fa 0x7b20bec0b50b26 0x19ec66549a1836a 0x27543388cca999b) (w 0x23c266bc227105a 0x165c5b44cdd8602 0x338605a8cdf8b26 0x3332671c67119a9)))) (q (q (q (w 0x9ec4e04ccd863e 0xf141e0828f1102 0x3384418817d0776 0x5f42be881e82fb) (w 0x19fc241860699c3 0x164c6708ba7102a 0x33960be881f0b2a 0x1ecc03a828f0e99)) (q (w 0x20a42ba894f074e 0x26cc3d94ce799ca 0x31960c58c6499d3 0x1ecc03c81ef074a) (w 0x339c213874d051e 0x15d41c2859104f6 0x16542af8ce51052 0x312c2c9817d103e))) (q (q (w 0x33961dd83c1078a 0x15940d681f519d1 0x5f440f859504f6 0x312c67285670b26) (w 0x33a61dd83c1078a 0x1e40f7853b0749 0x1d3414787b30a77 0x33a41c28ce7084e)) (q (w 0x159c2ca859104f6 0xf041e28c4b19ca 0x1e43624ce58776 0x16542c8853a8d8b) (w 0xe0a29dc7b30ace 0xb142a28ce7807e 0x33a62ca85910776 0x157a29dc9f30a75))))) (q (q (q (q (w 0x2e9c64649f3870a 0x7c42a34c1f983e 0x165c31f41f18b22 0x27546654ceb8b22) (w 0x14fa665c82d044e 0x20a2623c541188e 0x339460f8ced8aea 0xf142ca817d103e)) (q (w 0x307e2c983bb0782 0xdcc21389f3073d 0x207c2ca859303e2 0xf04147888102fa) (w 0x7c660f83bb078a 0x6b40f4818b0a81 0x15842ca87b30b22 0x164c13d8c1f03e2))) (q (q (w 0x7c60be881f0b2a 0x33c440c17b0bd5 0xcb419588510d9a 0xb440c6819100d2) (w 0xa540f481ed05aa 0x121463b8c8c93e7 0x18409a89f30c9a 0xf041dd81ed05a2)) (q (w 0x159c3f88587078a 0x5f4373864d852a 0x7c43d9806104f6 0x265464646e799ca) (w 0xeec2c984850aca 0x207c2ca83c50782 0x339409a817d19ca 0x1c141ba83a493e7)))) (q (q (q (w 0x17ac24d8b19071a 0x2c5c30986570b6a 0x21440bc86ff0656 0x1a2434786910016) (w 0x1f404186ee9633 0x64458c80c313e6 0x6cc37381ef031a 0x1fc42c3827b0c9a)) (q (w 0xa4414a856702fa 0x89c11081f10f66 0xe8c09746e799ca 0x177428a80610c52) (w 0x20b464684231252 0x262433b84e3070a 0x20c4333866d10a6 0x165c110827b0dce))) (q (q (w 0xeec11587950b26 0x2d42ca83c50782 0x159c672817d103e 0x2d444687b303e2) (w 0x8ae07e812e8443 0x33921d1c89d0ddd 0x159c0f680610456 0xe8c13d81ad0f66)) (q (w 0x5f440f822103ae 0x2022373c0b503e2 0x19dc4168cc50202 0x4bc41886671312) (w 0xeec2c985970c9a 0x76402a83c50782 0x6b467086e70fba 0x89c13d87b30442)))))))) (q (q (q (q (q (q (q (w 0x7c4672817d016a 0x5f440f81f10afe 0x7c441e87c883e3 0x40c3774221816a) (w 0x16c0b843c581e6 0x29c0598c708c9b 0x2d41e0822702e2 0x1e6c1b640b399ca)) (q (w 0x1e54059847113f2 0x10fc5c040b399ca 0x2cc0f887c8816b 0x2ce0be881f072a) (w 0x33940f880ff0f91 0x7d40ec8055025e 0x164c11085650abe 0x207c6728595044e))) (q (q (w 0x1fca059c0b302fa 0xb420bec5950b26 0x10fc56041f192ee 0x886458847483eb) (w 0x165c373c4f30cd9 0x165c4ce47958b26 0xdc0ae47f38b26 0x33ac416403782be)) (q (w 0x223634886fe90a7 0x214a442c6871109 0x1bba429c4ab096a 0x12c4315489d81e2) (w 0x2b7c168499d8c1a 0x1e40f749f3836a 0x11dc5bf81309583 0x2c6602e847695bf)))) (q (q (q (w 0x223a60fc05d072d 0x182c3164cc58b66 0x339621b845699c3 0x33c62718cef88ea) (w 0x300a679c92d08e5 0xc5c1af4cf58652 0x232a67cc0b319ef 0x33e43e480e7123e)) (q (w 0x11fc3b5880910a6 0x333441680b316ea 0x305a429c9bf0c06 0x26fe305891f9926) (w 0x207c42986751062 0x331c666882d0afa 0x33ee27189ec99f3 0x27e43778cfd96fa))) (q (q (w 0x16bc2fe81350a62 0x207c42986751062 0x331c666882d0afa 0xc5c56d8ce899ff) (w 0xca459a865695b7 0xbfc18083550da2 0x1f240738cab1196 0x33fc3b5807915b6)) (q (w 0x2cc3f88587036a 0x166c30585830f66 0x159c25a8ab70b3a 0x15f440f86751062) (w 0x20542118cf91012 0x333441688530cfe 0x2c640ed4adb998e 0xcec16d82df0bee))))) (q (q (q (q (w 0x214c2fe8adb0fba 0x331c11385830afa 0x2b6e172888e90a7 0x2d6a2a6c54d18ed) (w 0x1f409a4cc793f2 0x33a617f88ca999b 0x5c467cc05b072d 0x25fa680c47919ff)) (q (w 0x11e24bfc5930b2e 0xf40d54d0388fa 0xad411b86cc9a0b 0x1bc08f8a671112) (w 0x341e14a87f10b0e 0x341a684c1130249 0x2b6266ec11f19ba 0x37464f4d0780f2))) (q (q (w 0x343614b82b29a17 0x194a687c6fd0719 0x2bfa688c4e70b76 0x11f42924d138056) (w 0x345e2688d1589ea 0x1c9a68cc4b1163d 0xa6453e47278d1a 0x110c15389609a37)) (q (w 0x347606f812692c3 0x10741d483d10a35 0x348653381249a3f 0x297266ac67d19a9) (w 0x25f2691c88f05ca 0x211c3ee87c9062e 0x161c258888f177a 0x18bc692c0b30fe2)))) (q (q (q (w 0x16d42db860b0ed6 0x15dc362876a9a4f 0x2b02694c8531052 0x161c258888f046e) (w 0x5da695c3cd0fe2 0x34be3688d2d8d62 0x34c6367871709d1 0x34d63158d33892a)) (q (w 0x150269bc29d0bd5 0x6b40f7818b0a76 0x164c40f893500f2 0x20a42bb85950b22) (w 0x14ee3b587b310a6 0x1524668818b1581 0x214c41485770a76 0x2b6a29dc76b0f66))) (q (q (w 0x18ac31684b10972 0x20fc32985b50b9e 0x34e630587f10b0e 0x18b424586b302ed) (w 0x34e430587f1117a 0x161c1728d2e9a77 0x34fe1fa894e9a7b 0x35062cd84b90c55)) (q (w 0x15140c58cd303d5 0x253c1d4838506e6 0x164c6a1c81f00f2 0x20a42bb85950b22) (w 0x34ea6a2c76b10a6 0x205466a882d1a7a 0x34ee13f827d0502 0x259c3ee8a850f91)))))) (q (q (q (q (q (w 0x15542f381e1036a 0x16bc69d83f50a9e 0x20b430589c51806 0x1dac2bb881519aa) (w 0x32ca69dc8531052 0x161c45e8d47892a 0x6d45784d498fe2 0x1b24372832f15e3)) (q (w 0x62c2c38d4905ca 0x34ec6688d3f0f66 0x271460185d50b36 0x182c6a285490b5e) (w 0x15dc40a8cd5105a 0x9f43b588531052 0x33463d9853b04fe 0x174c52e8d3d0c59))) (q (q (w 0x9f413f8cd10ba2 0x20b4305853b0502 0x14ee3d9881519aa 0x182c3298d27107d) (w 0x127a668ccd5105a 0x1b4421c86a9018e 0x334431482e5111e 0x20fc3f885870b3a)) (q (w 0x182c32985b50b6e 0x34aa063ccd5105a 0x18ac31685dd05ca 0x214c41485770ed6) (w 0x1aa42cd80c68d53 0x20fc32985b70b6a 0x31e66a882d0c16 0x1fc42c38d331179)))) (q (q (q (w 0x205466a882d0d53 0x1b74073830499a3 0x161c447868d1792 0x2c1c3ee4d278fe2) (w 0x37c4be81790d1e 0x1fc424d8bc90bd6 0xb9c6988aeb0166 0x182c3f885871a4e)) (q (w 0x16dc6688d2b85fe 0x17742ed859d0b5e 0x1dac2bb8cd5105a 0x205406388531052) (w 0x34ce12c893499a3 0x29742ce88bd1a4a 0x205466a882d0b9a 0x25f43ee4d3b8ed6))) (q (q (w 0xbfc1728d27065a 0x16742e68a5d1a76 0x205466a882d0166 0x161c6688d350ed6) (w 0x3354416860b0fe2 0x176a668c815018e 0x34ee1f88d358b6a 0x31c69d8d4119a1)) (q (w 0x205466a882d0c16 0x31e42988290aee 0x15dc3b585cd0d89 0x2bfa668c8531052) (w 0x7bc02680290562 0x24d403c81290256 0x1fc43298cd10c5a 0x15dc66a882d0c16))))) (q (q (q (q (w 0x1dac3d988531052 0x1fc42c38d469a7b 0xcbc03c8a709a8b 0x34cc2c386c90dca) (w 0x29746a288bd05ca 0x20b42ce859b19a2 0x31c69e8d3b19aa 0x15dc3b588150a76)) (q (w 0x29c642988290f66 0x177424a83cd1965 0x34f469d8a710c56 0x182c3f88587018e) (w 0x15dc40a8cd5105a 0x14ec3d988531052 0x29c669288bc818f 0x29c653882e51a4d))) (q (q (w 0x174c2cd8a5d1a7e 0x9fc13e8d390b9e 0x15dc3b58cd5105a 0x34aa692c8531052) (w 0x18b425c8a711806 0x34e46928cbb0c56 0x15dc66a882d0c16 0x9f43b588531052)) (q (w 0x1aa2538c81504fe 0x31c2e786530b36 0x205466a882d0c16 0x297419480b311ce) (w 0x335441680c70b9e 0x174c3298d3f102a 0x3354416860b0b9e 0x214c4148577102a)))) (q (q (q (w 0x1aa63d980c70ed6 0x20fa692c0790751 0x18b417f80b314d2 0x349e66a882d0c16) (w 0x34ae3f885871965 0x34ac1e883cd1a49 0x32ec3158d27092a 0x14ec0638a710d52)) (q (w 0x15dc66a882d0c16 0x214c414876b0f66 0x144436240c7902a 0xc7c32284ab1212) (w 0x15dc3b585910b2e 0x7b229dc8531052 0xc7c32246a984b2 0x165c18f888a8d8b))) (q (q (w 0x20b42bb853b0846 0x2a8a29dc8531052 0x2cc3f8858714d2 0x1a22445c0c7063e) (w 0xb54534c6cd0366 0x195445387dd0656 0x3942f485e10f92 0x36c08e80df01ce)) (q (w 0x161c287845b08aa 0xf5428d48a78fe2 0x139c57283d3114e 0x173c2e9888b09ca) (w 0x1fc429d827d04fe 0x1ecc2bb876b018e 0x14ee41688531052 0x16442cb831f1071))))))) (q (q (q (q (q (q (w 0x14ec404882d1117 0x145425586c48a77 0x17542d78d42914f 0x1dac2ca85910b26) (w 0x29c642988290aee 0x1ecc063853b0846 0x17345628a5c8a77 0x188c34080b31a52)) (q (w 0x22f417f850b0c92 0x348a693c853096a 0x139c693827d0b9e 0x12d445e890909ca) (w 0x166c2ce87f10b0e 0x194c2e78cd09a47 0x334463b4d278c16 0x334642988290aee))) (q (q (w 0x174c683cd0708f5 0x349c271843f19a2 0x15dc3b58d231012 0x20fa668c8531052) (w 0x188c34080b3158a 0x18b417f850b0c92 0x348e429860b19a2 0x18ac691850d14e1)) (q (w 0x31c29d860b19a2 0xd2c37340c78f66 0x20c433b87f28a77 0x183424a862a8dcf) (w 0x334619e8b6894e3 0x348e418834319bd 0xd0c33640c7818e 0x183c180862c9a4f)))) (q (q (q (w 0x207a695c88f1a53 0x5f62b3856902fa 0x207a267c4cf19d5 0x5f44144ceb9886) (w 0xd5a0bec0c710a6 0x19f40598357863e 0x191a699c82d0652 0x115c15a84ab05fe)) (q (w 0x2024073884512ee 0x332c26788310f92 0x1644699867d0fe6 0x133e41688150ed6) (w 0x14ea3f9c233111d 0x14ee41885930b2e 0x31c2c989c519d5 0xca43ca88310c16))) (q (q (w 0x14ea665c4cf102a 0x332c2678815107e 0x12c42ce8bbc8a77 0x161c45e862d0972) (w 0x2cc473860b0fe2 0x267c4044ccb8652 0x16d427a8ccb1a67 0x133c40a860b0ca6)) (q (w 0x1e54418853b0fba 0x151229dc8150652 0x20fc3734795833e 0x133e29d84cf102a) (w 0x14ee06385931885 0x34e62ed82350ba9 0x31ac0df86c70832 0x15442a7825900a2))))) (q (q (q (q (w 0x16bc2ef86110c26 0x161c29d881f138a 0xb1c06381df0fe2 0x20220bec4cf02fa) (w 0x108c45341bf9116 0x20b426785910b2e 0x229e338897e9117 0x20c24bfcce31061)) (q (w 0xca40be8b6996d2 0x20c20bec5930b2e 0x165c0be883f19a2 0x24c20bec88b0b26) (w 0x12dc1ad8bbd05fe 0x16d42118515095e 0x192430586810ca6 0x142c05987f10b0e))) (q (q (w 0x214c267888b0c46 0x2da40be87dd0652 0x5f62c985970652 0x222c0be883f1a45) (w 0x1c0438a84bc82fb 0x133e19d835c897b 0x1c5640a8cd51059 0x6b42fb8b470aa9)) (q (w 0x296c2d782db1117 0x20c429d881f0676 0x14ee0be84e3114e 0x1fc05b815502d5) (w 0x19140ce86ef013a 0x2cc2c8859714ee 0xc7c0be84e3018e 0x2ef453382d282ab)))) (q (q (q (w 0x1dac3f88587166e 0x15120cec17d09ce 0x62c1b985950b22 0x1f24073888908b6) (w 0x5cc287874d02aa 0x14ec3ee876b02fa 0x1d32453c82d0e2a 0x12ac28d842902aa)) (q (w 0x89c2cb89d50c8a 0x25fa0aac82d0b22 0x4ac11b8025033a 0x212444482951792) (w 0x2ac40aa87c901ce 0x5f429d87dd114e 0x6fc38a876b105a 0x214c4148575105a))) (q (q (w 0x6761b9879482ab 0x16542c88495163e 0x1b020dfc17d018e 0xf342ea453b8d92) (w 0x1b3a38ac59b0c56 0x16d427487171a82 0xc5c1aa83290caa 0x2cc3f88587037e)) (q (w 0x6fe0aa860b02fa 0x34ca3cac3f5073d 0x20540be84e3037e 0x1e520dfc8150dce) (w 0xbfc604479587e2 0x229e059832906aa 0x39c4538c0319d5 0x1f24063876b0b26)))))) (q (q (q (q (q (w 0x64a453c155037e 0x32ec35a8629151a 0x161c1968ccb0d1a 0x55430580c703be) (w 0x14ee29d81c09263 0x300c169804d0b6e 0xc0449888d30caa 0x21244ab80e70606)) (q (w 0x31c0ef876b0b0e 0x1f7414a81550c16 0x34cc0df87c9114e 0x1b9c40a817d09c6) (w 0x1a0467b40c7902a 0x142c31180b30c92 0x6fe4298155018e 0x6fc373cd271061))) (q (q (w 0x5f427185930b2e 0x1924340835c837f 0x214c0aa86230166 0x20c2453c3290a16) (w 0x165c19488a70cda 0x31c0be84e30b26 0x337456c8564914f 0xa5446982d3035a)) (q (w 0x207c21184cf0fba 0x195460186810b6e 0x16542c986490c16 0x229c28586230166) (w 0x214c0aa81bf0f92 0x165c373876b018e 0x15d40be84e30b26 0x3fc063c8531052)))) (q (q (q (w 0x27e45be86ee82ab 0x31a0bec0c7026a 0x21620dfc6ef01e2 0x2040df44cf8c26) (w 0x19f426b8c06837f 0x1dae08588d08dcf 0x13d409980f102f9 0x5f640a80c7090a)) (q (w 0x20404384350ddd 0xec0b14815818e 0xa7c42580c69053 0x23462ef8550914f) (w 0xe8a498c5af138a 0xb7c62780591756 0x31c1e0833b02e2 0x1a3436e830692ff))) (q (q (w 0x2da6043822a951b 0x1b32603c2610bb5 0x9842a84c09981e 0x2c3514c4f84b2) (w 0x314014800b85e2 0x217c46982b3009a 0xe0a351c29511e2 0x4cc0978481006a)) (q (w 0x15141ddc0c70776 0xad415980db0316 0xa4c635c5950b22 0x332e41e82db0f92) (w 0x1bba50dc0b31435 0x1b224cdc0a71336 0x3346356832b065a 0x161c66f81751062))))) (q (q (q (q (w 0x335619480c70236 0x109403b89db0751 0x5f42ca859119aa 0x6340be89190f66) (w 0x1f2414a82b30316 0xca466587dd1436 0x6744ad49db8f66 0x2ffc404835513aa)) (q (w 0x2cc2ca8591044e 0x31c4ed832902fa 0x21c61c82b4833b 0xb6c0e582930746) (w 0x31c4ed832905be 0x266a4eac19d0f92 0x4bc04380890102 0x36c06383c1044e))) (q (q (w 0x27543ee88f1044f 0x6743e489db0652 0x207c4ca8564833b 0x16542c981ad036a) (w 0x12d431743c182fa 0x178c4188cd7132b 0x266e0be82d103e2 0x15941ca83c5025d)) (q (w 0x6d41e0881f00c2 0x16542c9899b035a 0x229c3ee80c7033a 0xbe408383ba878b) (w 0xf1440442f9818e 0x31c217cc7b305f2 0xbe41ddc0c7102a 0x15941c2892685f3)))) (q (q (q (w 0xacc0d6881f03c6 0x164c14a88d3069e 0x31aa1e2c17d0b2a 0x332c19e883112ee) (w 0x1ecc0ce83c50fba 0xb6a1e2c2f90f92 0x2056149897719b2 0x1512113c33b044d)) (q (w 0xb7c0e583a3007e 0x229e19d85950b22 0x72c1d18087025d 0x229c19d80c705be) (w 0x205411382b90316 0xe8c35187dc8747 0x1f240ce811b0fe2 0x67606383c505f2))) (q (q (w 0x3a417cc37708b5 0x1a7c0ae86870956 0x46c3f88117027e 0x1f721d1c0c3018e) (w 0x1840f583c115ba 0xb140c587b3025e 0x5540ce82ff018e 0x2cc4be41558776)) (q (w 0x1a321ddc19d05fe 0x19c436e8831065a 0xf162c3882d060e 0x9fc351c23b0bb9) (w 0xd6c1728423078a 0x67417f80b30652 0xf160be8c9d02fa 0x1c3c229839d0a29)))))))))) (q (q (q (w 0x78c2b28889070a 0xd3c0d683c1103e 0x161c2c983c511a6 0xeec3ee87f10b2a) (w 0xe760aa87c902fa 0x12040998101018d 0x1ecc1ce83bb9012 0x123c22b439d818e)) (q (w 0x20c441f8845105a 0x89c1aa8329067a 0xbfc05985910b2e 0x7ea113c39d033a) (w 0x3144444818b037e 0x6fe06380b301b6 0x21c04083a30ddd 0x6b402681bf025e))) (w 0xd5419488d305a6 0x1f7414a80c70166 0x1f240ce82ff044e 0xaac39d02aa)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2150098844208105591415719610859524),(4,548888),(5,163426825565241264323659087876),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(27,120958896783493),(69,14966071328),(89,1925297),(90,15101239449),(99,1925272),(107,100067639189659),(119,25389877416323669033009156),(155,1491011),(157,69827377856604),(164,9224227824150620029075),(170,129199596355669),(188,27112816739),(189,26643054691),(190,1925216),(191,27381252195),(192,26106183779),(201,1315075283132653572),(202,1315079681447600132),(213,810742502202318980),(224,10847144907794660253702),(225,10847144912193109417990),(236,819750800968704134),(237,1035923583082487942),(238,1035927981531652230),(248,572008833883758630),(250,139103322153156),(260,26374619235),(263,16913375373),(266,5704802357),(268,1806001728584532012),(272,122060287697062),(277,10268770437),(292,8634076146570498359444),(301,30239925592079),(303,990904630581239962),(341,837769598330101906),(352,117110136520868),(376,10256668958399333072914),(377,1121523314164293729),(380,50583239294981),(381,124258908332187),(382,8120721449),(392,9335106447525834768546),(393,1139539361270186146),(401,1153060604975915181),(411,1148546560659128482),(423,463904850171043881),(427,140754468454576),(432,80273342496835),(434,69825968529475),(436,17114833069),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,124804368744580),(444,1459212463857246212),(449,116561924366468),(454,1468229558850871302),(459,126457663250566),(464,122602056712224),(473,15053020595190753755202),(475,923326993851793540),(477,15771836500),(478,932334193106534532),(480,1058376151753613320),(481,986377388634980484),(483,119860593524899),(524,15053020599039849799746),(537,15034097808),(538,99517144965267),(542,1751949738708197394),(548,1126021967399051411),(581,15053034108739421585474),(593,1144052860663341242),(606,307041169819187842248950251586),(615,69825901084731),(635,9445881514501254799550),(664,15436808339),(669,262474118076930293647676858374),(678,3837386691424284966951),(685,120958896734355),(720,1639378441399271468),(725,138554371571884),(739,139654017630382),(740,131407076245678),(741,139654017433774),(783,124259512311986),(784,1144052860663316666),(797,9482766001496800010409),(806,122059146903687),(813,9482775003198496850098),(833,1751936540138848260),(834,936845491127328910),(835,1769950938648330244),(836,1787965337157812228),(837,140750106255527),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,76171514168236915129917576),(844,3252501),(845,14899937363),(846,3186967),(848,3252503),(849,468418345805676589),(850,3350807),(852,3837206520499544596488),(856,3318049),(857,3350817),(859,3219749),(860,3252517),(862,3350821),(863,3186983),(865,3252519),(866,139105000063196),(867,3350823),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(877,3350833),(881,3350845),(883,16980476129),(886,3350847),(887,129202415255684),(889,3252549),(890,3318085),(892,3187015),(894,3252551),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,1787978535727161362),(900,1801489334609272850),(901,37480722203628425615786028),(902,68725181653069),(904,123314344747336099095494722),(906,563017031013433421),(908,126455112474729),(910,80273342496875),(911,756685010740740136),(912,954843394345042004),(913,1134987379439861884),(914,1143994578694602878),(915,1643872141999194156),(916,83572547723273),(918,819735405523927094),(919,1035908187637710950),(920,684627416702812184),(921,1008886589873487968),(923,1837535725022232626),(924,1053969319149887660),(928,14496997529),(929,810728206269186100),(938,1153060606586691772),(943,33539064520742),(944,4563738641),(949,120960776315013),(953,4058752127206357917734),(955,3837386668333064380454),(957,140204713017564),(959,65289853454961072554352700),(961,119311306784792),(962,54432000286740),(964,563017029335531597),(966,19949194593124084025966596),(968,97314161885281),(970,57180980633668),(971,1315079681783144452),(973,118759403757715),(975,9408965504507206680751),(980,2150098844208105591415721020260358),(991,1117012568181407864),(1000,138554371571901),(1001,127006882062505),(1011,12550840489),(1013,1035926878865449012),(1015,66527701630993),(1017,2150158270771006118243477641109550),(1018,633902378396380561943999946914),(1020,1116972980930379896),(1022,140754602934434),(1024,17181958306),(1044,990900232534524037),(1052,1139548160517644476),(1053,12148121733),(1054,12752183477),(1055,69827377741886),(1056,95118830026900),(1057,563009333223923780),(1058,69825297276990),(1059,382838957635182617),(1060,382838957366747161),(1061,12148162713),(1062,1148536666329833670),(1063,3837386676579804168214),(1064,172881056005563541084852520398541734068228),(1065,2040043),(1066,131401304367238),(1067,1071984270166614182),(1068,69827176489022),(1069,1153061708313116883),(1070,572017629976780822),(1071,34088551882774),(1072,1153061709319864540),(1073,71334740735372763992096820),(1074,141303955292256),(1075,128655679652002),(1076,140204712886460),(1077,141303955308668),(1078,38085074455495893286748226),(1079,140204712886453),(1080,1148541614937571544),(1081,140202833838296),(1082,17114530002),(1083,544996034964226096),(1084,1139548159443837116),(1085,141295700902008),(1086,17114259622),(1087,17114259634),(1088,1787996129121157170),(1089,1153061709319864508),(1090,2435078316766309433348),(1091,1053944579265732770),(1092,30240126828564),(1093,8191160604876943982695),(1094,1472713363241877508),(1095,262470492037476332793191841836),(1096,100617260703879),(1097,12617949331),(1098,1139548159779504309),(1099,17181958320),(1100,1153045214430691535),(1101,12282306695),(1102,1058430035071910020),(1103,633901773306272447823716139170),(1104,84122639433780),(1105,1148557009912447198),(1106,1053947328648847525),(1108,104465886994601),(1109,9297843613625530097688),(1110,15101264070),(1111,69825498669118),(1112,14161469606),(1113,139103322202266),(1114,382843355748802580),(1115,69825901346878),(1116,1335350),(1117,127558516768877),(1118,69827377725500),(1119,127558517137613),(1120,1044959373397991630),(1121,9482765988852080984242),(1122,12617900199),(1123,1157562007659987028),(1124,6493952053811352813704),(1125,563000534983155732),(1126,45633759518740),(1127,108308875313222),(1128,554003234286264358),(1129,34088551882790),(1130,1153061709319880926),(1131,563003286044188752),(1132,262468981064678267941168398340),(1133,9445786911418470383761),(1134,262470492258846274375257702404),(1135,9298212983020935807172),(1136,9298226493818341236872),(1137,109414628261968),(1138,3837233538248413872133),(1139,12752126013),(1140,91812912316438),(1141,32989040255012),(1142,414377898519330841),(1143,8633932011042128601250),(1144,32989040254996),(1145,108308070047826),(1146,1126021967399051474),(1147,2072795),(1148,8560307153885360767068),(1149,57181114777668),(1150,1139538264241840292),(1151,130300651741276),(1152,1126024165750956215),(1153,936861432166858888),(1154,12148162733),(1155,14899601575),(1156,6510329948),(1157,1499314),(1158,14966071388),(1159,127558517030949),(1160,1139534965237235890),(1161,69822679752751),(1162,572025878663045180),(1163,90713266470932),(1164,6510329888),(1165,9187550532977523703934),(1166,563017030879158357),(1167,1121513413727436903),(1168,6510313504),(1169,140754200363221),(1170,1148555905367113890),(1172,53331011903496),(1173,53331011903513),(1174,109407916859417),(1175,30240126844950),(1176,572014334193680422),(1177,53332488167441),(1178,26391030841369),(1179,140753193271458),(1180,53332622442513),(1181,50583239548948),(1182,414377898519330836),(1183,2535571103424693533490597085741062),(1184,563009333223923732),(1185,14899724475),(1186,184665178586136593),(1187,563017029805252677),(1188,9261305965378909757502),(1189,1053946228801650850),(1190,103366375415981),(1191,468418346409599001),(1192,8634116660276118233255),(1193,120958897053836),(1194,105011884277870),(1195,382836208453320729),(1196,68725651431484),(1197,563003285440069692),(1198,140202498285778),(1199,1044959372122628260),(1200,14295687315),(1201,382843355278901268),(1202,382843355278901273),(1203,382835108740366361),(1204,16980582632),(1205,8707709976289488437393),(1206,8265069183311872639112),(1207,990895282047819909),(1208,1139548159443697837),(1209,92368640614409),(1210,1139538264241578148),(1211,69825297104947),(1212,436895898602676292),(1213,14899724435),(1215,15772401847),(1216,563003286044188704),(1217,140202833756358),(1218,247715573369208839),(1219,1765445692438265902),(1220,140204713033918),(1221,238708374114467845),(1222,16712007893),(1223,1044959372659425413),(1224,14563614787),(1225,22542538711057),(1226,563017030140862524),(1227,136904768659609),(1228,120960977436820),(1230,68726725238869),(1231,15101313237),(1232,3837386668332997222408),(1233,68727664451629),(1234,10268868617),(1235,113260906021007),(1236,68725986992160),(1237,563003285440167968),(1238,1044959372122824868),(1239,127558517104804),(1240,1013430876934627527),(1241,468400752277372953),(1242,22541666271252),(1243,465520164715451854924640624661),(1244,118761551593620),(1245,9445786912517847793809),(1246,9445881512299748147345),(1247,1121513413727461479),(1248,69825900970001),(1249,57179302469649),(1250,69827176489054),(1251,136904701427878),(1252,53332421533776),(1253,1153052908998426768),(1254,2040033),(1255,1013428677508718790),(1256,123709756735686),(1257,140754603163873),(1259,17181909223),(1260,128655545450658),(1262,32040297801484556246286402),(1263,139654017376430),(1264,990895283725705364),(1265,1071984270166646959),(1266,4058752127206894788649),(1267,118758464233607),(1268,1153050159749660834),(1269,554003234286264390),(1270,69827377872990),(1271,140752589619408),(1272,8597155632980245651604),(1273,3837386676580274069545),(1274,1040455769877504071),(1275,105011884302430),(1276,14496768133),(1277,16711999704),(1278,103366241058969),(1279,57179168186376),(1280,860283745827127432),(1281,140754334179503),(1282,1153050159615328401),(1283,1153050160085090449),(1284,16711999713),(1285,549493036716564530),(1286,1126004373065261239),(1287,140200014921894),(1288,103366240837765),(1289,120958897053844),(1290,124257968619629),(1291,1035944471051493460),(1292,103366241058837),(1294,1153060604975792276),(1295,127008492896391),(1296,69827377815646),(1297,130857387475110),(1298,124807187701924),(1299,108308875313160),(1300,981901280825409620),(1301,1017921279804940452),(1302,468418346275381265),(1303,76776087722471079198212251),(1304,127005875388551),(1305,1143993478645424169),(1306,122058542801041),(1307,92919001415815),(1308,57181114761224),(1309,140202833805522),(1310,12282282047),(1311,12281438247),(1312,572016533284118576),(1313,1148555358832672879),(1314,14899667119),(1315,17181368495),(1316,76472675504764283819761758),(1317,684626311486185496),(1318,1134986279256465449),(1319,792725353370058887),(1320,139103322153108),(1321,16980582613),(1322,130857454854342),(1323,1040455772025438319),(1324,7969952822021810364549),(1325,1499302),(1326,69827377872958),(1327,138004548583588),(1328,77380661348778229326250146),(1329,1153061709319749822),(1330,1053944579265675409),(1331,14647012062339038109700),(1332,17613609726801645310645872814238875652),(1333,16846094534),(1334,1126004373065261237),(1335,57179973738535),(1336,68726725271643),(1337,7181500464),(1338,17114800297),(1339,1482899),(1340,69825297277007),(1341,1116994974048518160),(1342,2435213424755130548228),(1343,2287643990609495269397),(1344,50583642480660),(1345,34088551653395),(1346,1499317),(1347,122604070223934),(1348,53332421550148),(1349,572010485097603104),(1350,4575269945379467411500),(1351,12818825270),(1352,1153060607593251003),(1353,122058542555271),(1354,17114833118),(1355,2089213),(1356,810740302977540228),(1357,990910679573217461),(1358,136354408792184),(1359,626464157735029013051152777296),(1360,936845489248206981),(1361,21103644608692307073844409395480739884),(1362,1144034165945630846),(1363,140204712902846),(1364,130299510718544),(1365,140754602655920),(1366,14161526967),(1367,792728651904958600),(1368,53332018831392),(1369,7181500496),(1370,22542136057878),(1371,572016533284118608),(1372,98531217785703121776091175),(1373,16912310332),(1374,1747430194417139756),(1375,4612172457768168833068),(1376,468400752277356569),(1377,4649056922774018572332),(1378,140750106263615),(1379,8389484636),(1380,549493036112371767),(1381,14497210566),(1382,68725651243067),(1383,69827176046639),(1384,990904630581084305),(1385,69825296998447),(1386,1148557005348339736),(1387,9445876983410548113534),(1388,109408386940936),(1389,2150158270771006118244577354039340),(1390,103366375415956),(1391,8486475166888452366484),(1392,30239858483222),(1393,549493036112388155),(1394,307042379040141845761037533250),(1395,68725651152941),(1396,468430992672219143),(1397,382828510462550021),(1398,468430992672809039),(1399,138553431408764),(1400,3837386668332527419417),(1401,168797668150216573936684183442075429158916),(1402,1153060607593250995),(1403,8523702366),(1404,69825297104955),(1405,120960574849172),(1406,572024229395554336),(1407,25389877416324768745963524),(1408,108312969494662),(1409,22542136057876),(1410,468427692124086289),(1411,247720521641435143),(1412,3837107435808439205893),(1413,382835107062530056),(1414,120960574849205),(1415,105011884277854),(1416,14497136735),(1417,14496292935),(1418,572024229395554366),(1419,69826370846779),(1420,118761350029447),(1421,68725651497020),(1422,14899912902),(1423,50583642480708),(1424,1139547059999326328),(1425,76473266007791356970631330),(1426,1117011468535513208),(1427,140754603065566),(1428,14295687349),(1429,3837386668332527419400),(1430,1117012568180719693),(1431,14899937351),(1432,936845489248256133),(1433,14899789971),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1436,122609774608468),(1437,136903963353236),(1438,1148557009912430780),(1439,123159329734855),(1440,1071984270166999175),(1441,1482915),(1442,1765467134257324038),(1443,14899888199),(1444,9297978721614351212598),(1445,127008090243207),(1446,12148048020),(1447,1153038064986783760),(1448,120409140920460),(1449,118761350357190),(1450,626461136084909589234153734276),(1451,70126220951332925597876358),(1452,9445881521098660233422),(1453,1040453574210109572),(1454,990904630581035153),(1455,792713258406576263),(1456,139654017458350),(1457,468427692862636064),(1458,959370086871089316),(1459,990910679572709523),(1460,11342651525),(1461,144296838723706290810476723457673614475268),(1462,1794264),(1463,140202431152326),(1464,5172564151737207253092909745405990),(1465,9408961004756541432034),(1466,17181909145),(1467,53332622385169),(1468,999912377309855878),(1469,140204444491992),(1470,122060287320199),(1471,126457663250569),(1472,15101214873),(1473,17114800344),(1474,60480119242769),(1475,131404995559591),(1476,104465349951633),(1477,16980582616),(1478,990895282383323269),(1479,127008694272147),(1480,122602056810576),(1481,124255820685381),(1482,126458334429318),(1483,8634089656273022886021),(1484,6913015887),(1485,1022438075987951764),(1486,8191282214715562000518),(1487,104466222522513),(1488,103366241132692),(1489,76472675617387814373859476),(1490,756688860038086696),(1491,9187550532977523703905),(1492,129757943226532),(1493,10268844165),(1494,136905037242564),(1495,14497259718),(1496,815243901531111464),(1497,140753193156753),(1498,17114833109),(1499,130304007061608),(1500,136905171460193),(1501,414377900465627161),(1502,2576128490155799620174094440783916),(1503,10810269458237556883522),(1504,8633932013791847137425),(1505,1148555360644874430),(1506,123709823819924),(1507,57179168251921),(1508,52232909922324),(1509,136903760969752),(1510,1116976830227726456),(1511,14899962072),(1512,137454457340082),(1513,1121520017173348568),(1514,990910679573217413),(1515,68725986992195),(1516,140754468946140),(1517,252559716987521837668862312452),(1518,990910677895028869),(1519,549493036112338997),(1520,12282282131),(1521,136904700715105),(1522,1139548161390117045),(1523,131406539243695),(1524,1153061707239112879),(1525,1153061708313141438),(1526,8120967235),(1527,81917643235378),(1528,12876304794493026664514),(1529,103366241099924),(1530,441397847553171511),(1531,17114505369),(1532,1013431976714764369),(1533,140204713132252),(1534,127558852575396),(1536,544974042382540808),(1537,69827377815614),(1538,8560239617486827618436),(1539,468418345939894319),(1540,32038674249289998237212676),(1541,1013428677710069908),(1542,262463237744553761983627837444),(1543,1787953244006555652),(1544,1148555356550946997),(1545,544996034964373574),(1546,14497235151),(1547,16711925973),(1548,1148557009912316094),(1549,972894631594926228),(1550,76775349875234927529214087),(1551,126457663250599),(1552,140754200355032),(1553,8560307183028324827285),(1554,122060287893639),(1555,8523669571),(1556,122059885240455),(1557,2535571103424878000936832075251758),(1558,16980287641),(1559,1053945678710276258),(1560,954847243642388564),(1561,16846143704),(1562,1843413),(1563,136904701575337),(1564,10268770325),(1565,127005875388585),(1566,139654017433777),(1567,14497259673),(1568,1071984270166646950),(1569,130857387352233),(1570,6494015113553259995281),(1571,8707908162161353261224),(1572,1134986279256858705),(1573,981897982155882520),(1574,633901773896631326170330546338),(1575,468430992672546863),(1577,8523341613642737115270),(1578,1017926228882333860),(1579,1017926227338756229),(1580,563000534513369133),(1581,16040902799),(1582,19948899517284195091136516),(1583,16711852185),(1584,118758598451345),(1585,1130524467044843668),(1586,129757941899301),(1587,121504558719036),(1588,139100369076388),(1590,14094483551),(1591,14161453209),(1592,12147957896),(1593,184665178586120209),(1594,118759537975431),(1595,60480119644208),(1596,1153060609606910157),(1597,17181909161),(1598,1139538264241643693),(1599,16711999641),(1600,4612122914324513988628),(1601,139654017564862),(1602,490949539357368390),(1603,262470492258868793473375944722),(1604,12752224305),(1605,98229908794118235862171714),(1606,1008926177124515936),(1607,16711876777),(1608,130306356584580),(1609,122604070322279),(1610,1148548761762971838),(1611,17114800360),(1612,1062977070576599244),(1613,4464607518428148080678),(1614,68725987065941),(1615,262470492037476332790507159556),(1616,76776087722471078929793179),(1617,17114300592),(1618,17114202173),(1619,1139532215585275928),(1620,4058752127205888040982),(1621,572013781216305199),(1622,14899937427),(1623,130306893258900),(1624,999917874800918663),(1625,262472305979671137239970709570),(1626,8191327259507123339396),(1627,163426221028544491710826299398),(1628,21104029996757394931255398484823957557),(1629,572024230133956687),(1630,1044962122310951047),(1631,1067476821644869837),(1632,2150158272886700103058918511525892),(1633,1071983720074371111),(1634,2251609940426824538008949281472556),(1635,1040453574210109593),(1636,589329282504743889796995547270),(1638,118757524643975),(1639,1071984270166999079),(1640,10662790090035141468204),(1641,1071983720075411495),(1645,463901001746030614),(1648,69827377856572),(1650,116004651442196),(1651,116561924366485),(1652,851249055224209428),(1654,16644923497),(1655,999917870706761748),(1656,972829752489058324),(1657,8191327261701783756825),(1658,105011884302439),(1660,126457663250575),(1661,122604070346862),(1662,7969610507217034780782),(1663,1035949973911953598),(1664,1035949974583099582),(1665,123709958037702),(1666,810742502202318997),(1667,8191300181828762411033),(1668,247715573369307155),(1669,17614096554156082120614521895129235460),(1670,32989308690468),(1671,1787985132394176518),(1672,572024229798355023),(1673,25389988159855548839403526),(1674,123709823819984),(1675,15101239504),(1676,68725584339012),(1677,19949268510720161354924036),(1678,382819713698390024),(1679,468427692728123400),(1680,119988322814685248619708420),(1682,468418346275381273),(1684,68726724976693),(1685,20771378196846996932004104412875571244),(1686,222657547345936),(1687,32040076255883895471611920),(1688,32040076422541273222185026),(1690,572014332650053680),(1691,549493036112338963),(1692,60480119504941),(1695,3837350653281953980441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612479,get4 s2612479 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612479 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea0cec481187d 0x11ea0aac0c702aa 0x3f444e41bf8bee 0x15c23d4227818e) (w 0xafc53b85f70dde 0xc5c07f812f1422 0xe76063815509c6 0x138c2c985970cd9)) (q (w 0x138c4bf43a382aa 0xf1605983548777 0x78c15b80e10015 0x234c0d983c100e2) (w 0x31c08d87f10652 0x245441643c1852a 0xf1441882ff063e 0x5f43d983c10746))) (q (q (w 0xeec3ee839d0f92 0x120423a43a382aa 0xe8c404843f018e 0x234a1d1c15509c6) (w 0xd540fd8329035a 0xad444482ff0316 0x20444d87dd052a 0x31c05980db044e)) (q (w 0x89e5a383a68167 0x1bbc21283bb888e 0x21c04480810e9a 0x1f24059812f00c2) (w 0x5f40aa84e3073a 0x1a22059c3a3018e 0x214c67640c781d2 0xfc42ed40b38166)))) (q (q (q (w 0xb40f7415587f2 0xe7624c85ea82fb 0x2c6a1d1c3f713d9 0x94c0e143c18962) (w 0x49a0e1c1eb03de 0x1824329406580ca 0x16bc57243c58c8a 0x26843cb81ea891f)) (q (w 0x8cc2ee4499836a 0x1f8443787e28b0f 0x7ac3cb81ec8b23 0x165611b81ee8b27) (w 0xcc22cbc14102d1 0x1b943708305040e 0xaea377c6870d1e 0x984197470f8c52))) (q (q (w 0x1d364f6883f05ca 0x11621abc67d06ad 0xb823d9c0e506ee 0x19f41ad889f0d16) (w 0x1af40bf47c98166 0x9fc2d085d48fbb 0x5f6013817c8fe3 0x20261f783f71551)) (q (w 0x1d6c3b78ad50ee1 0x207e30a8bfa902b 0x20b64988a3f116d 0xb6a418c1d70ac5) (w 0x8b2429c609161e 0xb741998339030a 0x176a437c0b305b6 0x2c223f8c3f70fe2))))) (q (q (q (q (w 0xa40f7489d8046 0x16342f548a78046 0xfdc2ea49158b1e 0x1aec2c9492787de) (w 0x162409d882a92fb 0x1e36004878c92ff 0xd623e4caf50f91 0xcac57c499b8676)) (q (w 0xa540c6885093ab 0x286e2d2854493b7 0x195a51fc09d00bd 0xc1a56ac61305ca) (w 0x176257ac7110dc6 0x176613e81ed04ba 0x1b3257cc1790bd5 0x1c12584c27f04fa))) (q (q (w 0x3432587c4b90962 0x6444444bfb8602 0x178c3154bff81d2 0x314602383a6987f) (w 0x2a62635c3d30bb9 0x332e2a28a998072 0x31ae20c8c6b0765 0x2a9a66ac3d30e15)) (q (w 0x19f440d4aa7867a 0xcf43344cd78ce2 0x16462c887ba99b3 0x2be632585af15f1) (w 0x33763e78aa70f75 0xcda66fc5a50355 0x2cc11643378166 0x219e0598866845b)))) (q (q (q (w 0x24da39cc0b30e71 0x2cc34949378166 0xc4e05983128d27 0x237a4a5c0b31295) (w 0x2cc4ec48df8166 0x27a605989e893b3 0x281a452c0b31149 0x2cc1884a078166)) (q (w 0x29860598a608623 0x4a4ddc0b31375 0x2cc46d40138166 0x26f605989bc91b7) (w 0x299244fc0b3113d 0x2cc00c4a658166 0x76059801c8033 0x2f02502c0b31409))) (q (q (w 0x2cc5d94bc18166 0x31360598c4c9767 0x2c8a443c0b3110d 0x2cc5cb4b238166) (w 0x9260598248972f 0x23ba617c0b3185d 0x2cc4a848ef8166 0x2546563882a8167)) (q (w 0x6560f482390329 0x1d0a564c60f1591 0x283c3964ce38026 0x33b602381ec99d7) (w 0x1f3255ec68d1579 0x743964cdd99ba 0x743914cf78026 0x7400c872e9a1b)))))) (q (q (q (q (q (w 0xc5419b4d238026 0x34ce3078abc9a4f 0x74671c01919c5 0xd7c14483369a77) (w 0x18c1d34d3d86b2 0x350613d815480c7 0xbfc6a1c34306b1 0x221c19f835c9a8b)) (q (w 0x351e3f38bf31296 0x33aa6a4c27b126d 0x61c0088017030a 0x221c1aa4ceb8036) (w 0x221a6a6c8671a97 0x353e44b8d3d061e 0x3546009801d0e3d 0x354e19b888706b9))) (q (q (w 0x221a6a7c6711a9d 0xccc4434d558fce 0x1d72199c35f06b2 0x10a6abc7bb01ce) (w 0x178c15940438122 0x2ff62bf8bfc9ab3 0x343600980191a19 0x356e3b280e70f85)) (q (w 0x5c26accd590c5d 0x2fa26aec66b18b6 0xd343cf4be9869a 0x357e0cf8bfc8f3f) (w 0x34f4186831b1aa5 0x27c05b430d8cee 0x3c407e87329a7b 0x35860a0822c9aa7)))) (q (q (q (w 0xc4c0b1815d0126 0x359635a81929ac7 0xd161a483450459 0x1cf26b3c3d108b1) (w 0x7044694d69813a 0x35b612186469ad7 0x1cc2124c13f0491 0x127a6b7c0f70212)) (q (w 0x10b46864d718c1a 0x646a84d0d8856 0x33de00c8cf69aa3 0x8b22d9c5b30bb5) (w 0x702509c3131426 0x5046a64d7384b2 0x35d6433816c9a9b 0x35340ae4d779a9a))) (q (q (w 0xf9c147809a9af3 0x219c6bc815906aa 0x3440b643e79a9a 0xd7c14488669a9b) (w 0x10d43914d7986b2 0x7ea21ac081010e 0x33026bdc1c70102 0x1b1c0e04cc186ee)) (q (w 0x37c07286909afb 0x36062db86549aff 0x310a124c01b0491 0xea26c1c7d313be) (w 0x250c1164d85934a 0x1b244c34d87868a 0x1bb414b832e930f 0x362e11b81929b13))))) (q (q (q (q (w 0x176c6c6c3291911 0x36461e6839e9b1f 0x6b40e685511039 0x27626c9c58d0b16) (w 0xcce19989e9050a 0x2af26cac9df0ac1 0x36661308d978476 0x115a6cdc4e31485)) (q (w 0x16043004d9d896a 0x2f8e5f187c49b3f 0x1efa6d0c19b12e9 0x30426d1c42b085a) (w 0x1c42608c22d124a 0x16bc4f54d7d9afa 0x3696136822c93d7 0x8b24fec32513f9))) (q (q (w 0x32442a04da78b4a 0x3fc4a582c49b53 0x150401f8c909b57 0x19d4412403f8a86) (w 0x30ae2cd8c2a9923 0x36b626284d50039 0x367a6d7c3431785 0x29bc5ed4db18cf6)) (q (w 0x36d61c188de9b67 0x36de5f98a25007d 0x338e2628dad19c5 0x36e626184d31a75) (w 0x19b26ddc067024d 0x23ba62dc17118b6 0x197c42b48ef868a 0x16040e68c3b05be)))) (q (q (q (w 0xa244ec83548cbf 0x22a619d88ef1152 0x223a61dc27b0bb5 0x2b0a6dec4b90962) (w 0x1c9a6dfc2d504b2 0x2952393c5a10c26 0xd1c4a14a558afe 0xd261a482e0868f)) (q (w 0x21224a1c1cd1b06 0x16043034dc185fe 0x370e0a1815a8c0f 0x8b26e2c4290bb5) (w 0xbfc0b14dc7813e 0x372e11b8a8c9b93 0x10941d34dcd85ca 0x37464ef8bb89b9f))) (q (q (w 0x276a25ec41f0979 0x99c44f49db8322 0x7ba6e9c93706b2 0x10945164dd584f6) (w 0x266e18f899a9baf 0x19a41b4c369066d 0x376e194834e9bb3 0x1854333840b14c5)) (q (w 0x25160b9894494c7 0x2c22639c17318e5 0x37760e181ef0d86 0x33026efc0e71369) (w 0x28c1164cc186c6 0x378e1b98a389bc3 0x337e29f8cdf0a85 0xda418985c11311))))))) (q (q (q (q (q (q (w 0x379e2bb87a29bcb 0x29b26cacd950ac5 0x168c4414a6d866a 0x255c6c588489107) (w 0x36de0cf8db69b17 0x58c0a180990f7d 0x51c2544de982ba 0x37b6506822c9bd7)) (q (w 0x37be623823d0a81 0x1ce2126c24d02b1 0x106c28c4df1868a 0x369e30c8da68837) (w 0x19142d283451bd9 0x31e62d18c789bdb 0x37ce31f85ed188d 0x2d5a6fac56d1481))) (q (q (w 0x369c3234df7870a 0xd226d3c3130c86 0xe0c66f4df983a6 0x25d26fdc00d19bf) (w 0x24a24bac5a51ada 0x15e463b4d6d80d2 0x33162d88cc49bfb 0x25ba6ffc18d0565)) (q (w 0x17c4429496f81fa 0x30c60808c3090a7 0x23624e9c67713a5 0x15a452048d986ce) (w 0x38062b889a09483 0x331a608c94b1821 0x16246154cc789ea 0x33162c58cc49857)))) (q (q (q (w 0x2c5a3bbc1bb0eed 0x5c6bb4e038656 0x31ae1b18c6a9aef 0x224a377c2e50ddd) (w 0x13745d14e05864a 0xc96192810d058a 0x9225d1c485198d 0xc4c6f6424981e2)) (q (w 0x31ae5398c6a998f 0x191a49fc589127d 0xff42af4ded8a72 0x107c0388c9e9c0f) (w 0x382603a812a993f 0x175a705c5f105c1 0x28d46c34e0d8476 0x327c1d24a35868a))) (q (q (w 0x5b264fc579073e 0x64415b4e0f8286 0x384e0a781689c23 0x2dca70ac0830261) (w 0x2dce299857d0b7e 0xb6a70bc3d70705 0x15bc3e24e198bea 0xc44548822c9c37)) (q (w 0x2a4614c82b68623 0x387626384d91aa1 0x21a270fc57d12d1 0xf42354e219bca) (w 0x227a711c381131e 0x281a712c35b050e 0x389e3be873f063e 0x38a60c3818505b9))))) (q (q (q (q (w 0x3774715c297056d 0x38b67148df09bbb 0x38be048810b02c5 0x13e4718c0a102e1) (w 0x5c41ff80be89f3 0xdec2a24e338142 0x8c42ee4e358b46 0xc7c6e94e378472)) (q (w 0x159271dc67d1c73 0x34ea71ecb6107fa 0x6844c74e3f8a02 0xa5c15a4e418a66) (w 0x391607c87429c87 0x28a22adc0f90ab5 0x25d46f94e478856 0x37ce200856492eb))) (q (q (w 0xdaa724c5750ba9 0xdec1e38019003a 0x4fc3904e4b8702 0x39360ae81630122) (w 0x374a077c1b301dd 0x135c71d4e4f8cfa 0x39462bc8d249c77 0x18a0a5c14b0e85)) (q (w 0x1a5c0764063884e 0x7a2076c0090d06 0x3140764697831a 0xcb40d788d29ca7) (w 0x1594207805e9cab 0x27405c4e578726 0xda61b48a629cb3 0xaf2531c5f705b1)))) (q (q (q (w 0x34142344e5b832e 0xd0427b4d058a8a 0x60c0c38c688683 0x303614d8c0c89ef) (w 0x15921a0c5c50681 0x7562e181d50726 0x1cea1c9c0770e8d 0x15ac3d740bb8176)) (q (w 0xcac3684c698af2 0x397e06d8c729cbb 0x2b12730c1d705b1 0x6d44984ac584f6) (w 0x399656286549cc7 0x378a654c5af1951 0x2fc425f4e6780c2 0x39a610f8bc097e3))) (q (q (w 0x262a735c07d025d 0x2bdc4174e6d80da 0xcec734873895ef 0x151c29985849cd3) (w 0xdcc2cc818b0a8a 0x1dc51685dd03de 0x1aac0ba4a2d8502 0x311400f4e6f8d96)) (q (w 0x4400b8183030a 0x9c1bc4c458036 0x1592738c3a7073e 0xa40c94e738bda) (w 0x38c06e86909ceb 0x39e62b788249cef 0x1de24aec44112b9 0x43c39844f789ee)))))) (q (q (q (q (q (w 0x39ee1188a40821f 0x138273ec68d0da9 0xf6428f84a5894a 0x39fe060816302b2) (w 0x2a9c1ad82ff1575 0x108c40984f30cee 0x29cc559827b067a 0x2a9e3ed882f0aea)) (q (w 0x1802740c4231565 0x175232fc5810cbe 0x159c64b4e838846 0x2dea742c82f1d02) (w 0x3a144094b7b8906 0x20bc553882716f6 0x2dee5858806954f 0x3a02742caad08e9))) (q (q (w 0xb7c0e687b10af6 0x3a2620481709d0f 0x204c7438e8b983e 0x138c23a847b090a) (w 0x2bdc16d85f705be 0x162c2c789550c92 0xca45434e878fb6 0x2072110c2df0442)) (q (w 0x16342b3855113f6 0x6b424386050b16 0x8862c584870442 0x2a1e2c6858b1935) (w 0x1f6c1108e87104d 0xcbc376871a8443 0x84c10b83af09d2 0x163c32a8af70762)))) (q (q (q (w 0x2a9c28586490b16 0x85e72584628427 0x163c32a832905b5 0x20721d7c29f0b16) (w 0xec60e68d930ade 0x1c6e2c6858b1825 0x2bea1d8c3b114b5 0x36c073880709ba)) (q (w 0x14341b98b0312fe 0x2bdc4a783a50a22 0x25fe03c857b0c92 0x11e423d843f0921) (w 0x1ec44bf83851827 0x17ec57b84e30762 0x1f1c40987690c92 0x2a9c1108213075e))) (q (q (w 0x11fc23b43b18fb6 0x39c581497f887e 0x320264dc7c70f62 0x19ec5e0882b05fe) (w 0xcec16d8bb3054a 0x1e4c64d81730e96 0x201c3e380e7104e 0x22a23a5c82712fe)) (q (w 0x20723a5c74b0f26 0xb7c0d682f30aae 0xe142c6858b0676 0x22a646684568aaf) (w 0xec441385570e95 0x1da41098813075e 0x84e3ed8aa70442 0x29a2110c0e30d11))))) (q (q (q (q (w 0x130429243af835e 0x14bc2a043b189de 0xebc53382d489df 0x155e14a80dd01c6) (w 0x4cc0fc86051799 0x121c3cc41f9826a 0x2f321f3c12d07ce 0x7e41f3812f090e)) (q (w 0xca41aa828916d2 0xdbc1b6847683f3 0x1034053822307cf 0x3c40a7816d02d2) (w 0x27e4099832903f2 0x22609a80810112 0x15842af805d03b1 0x1d2e27d87fc83f3))) (q (q (w 0x346a466c4c30a4d 0xad4023806f052a 0x17e2023c1250256 0x2f624bfc1870312) (w 0x130e33e86170986 0x2162534c4d717b1 0x14a2553c6090652 0xd143e44b6989ea)) (q (w 0x16942d184c3078e 0x130e33e831f0dce 0x13c429483fd08f5 0xc7c32185ef0986) (w 0x11ca261c4d70cfa 0xe5a3e4c5430be6 0x149a5ecc3fd0032 0x19f424284d709ea)))) (q (q (q (w 0xf1c1b581f49937 0x2e5c5148019003a 0x13b446641f5885a 0x139c2da8658919b) (w 0x19b4200842e9a37 0x2576264895c9b27 0x3a1e2df838f0abd 0x7fa746c59d196d)) (q (w 0x7fe0d08543006a 0x52630c830f0291 0xc3e72584cd08c5 0xeca6ffc3031bfd) (w 0x4345e24e8f895e 0x3a462fb8472978b 0x34ce3188d330c55 0x1682749c4271459))) (q (q (w 0x150a74ac6d30e56 0x27640b14e978afa 0x1ce413a8c409d33 0xb6a74dc21b03a6) (w 0x183461549f793ee 0x27641ac4e9d8c1e 0x238601a88e09d3f 0x176c750c4270e8d)) (q (w 0x35566aa81fa9d47 0x3a960c281890ac5 0xf1a71fc5031c7d 0x16bc3974ea7898a) (w 0x6240c285649d53 0x3ab62438c8e9d57 0x88c0c28dd1138d 0x374621f897e938f)))))))) (q (q (q (q (q (q (q (w 0x3a9a757c4850a55 0x13442924ea789aa 0x36461e88d909d63 0x15126e8c6151ba1) (w 0x32fc75385251c2e 0xf641e34cbf878e 0xf1a759c52b0a4e 0x3a40054eb5888a)) (q (w 0x3252005c29501c2 0x32560b88409081e 0x1a22063c0e1018d 0xe7c07080e90716) (w 0x145459a837508b6 0x1b3436886d30e22 0x1d5a75bc7930f02 0x155275cc4251b0a))) (q (q (w 0x3ae275dc1bd0716 0x115a75ec45b01b6 0x3b060708ebf8876 0x139475d8ebd1982) (w 0x10943c985150ca2 0x23c411b82b69d7b 0x1e7418f816301b6 0x3adc75e84ab096a)) (q (w 0x7c04d856f084a 0x1e84050832b065a 0x8742828c9502e2 0xa5400b80110036) (w 0x13fc7074ec38652 0x3b0e1948ec3078e 0x179421c8c4f111d 0x2bd2762c7930f02)))) (q (q (q (w 0x8dc7628457096a 0x1e0447882b705ca 0x7a57ac2950f26 0x1e7475c831f16ba) (w 0x6c25584b508a6 0x3b1606d80170022 0x7c3bd8ebd0f41 0x137c0b1809507d2)) (q (w 0x5c008801b063e 0x2e440b8477b8ade 0x6c00f80a7084a 0x3af611180170022) (w 0x145c3d08cd102e9 0x33463c984e30a0e 0x1ab436784391ae1 0x1e4c3c0851702ea))) (q (q (w 0xe2c62882d49d8f 0x14443568687037a 0x4e4763892102ea 0x3af40548cd102da) (w 0x3b143bd879d18b2 0xed419482950f02 0x2bd407480e101b6 0x1dee76183c90ade)) (q (w 0x5c423c8409072d 0x2bd600b848509ea 0x31461aa827b03d9 0x15cc67481b500c2) (w 0x4d400b8c610e3e 0x6c3ab813301b6 0x14140534c618022 0x88c00b816902da))))) (q (q (q (q (w 0xd54044829099a3 0x12d46308cd1029e 0x121c5c581330f3a 0x2bd43c5877b0f32) (w 0x1524111821d0652 0x15341d340898eae 0x1e2c13d84250ad6 0x1842a48af506aa)) (q (w 0xe9a2a6c757026a 0x323c3cc477b8ade 0x26c43c584250ef6 0x59c23c8385072e) (w 0x15240a8814f0a9a 0x1d5c09a8061002e 0x1a7c75f811682a3 0x232c18183010d92))) (q (q (w 0x15360dd81bd096a 0x153434fc9cd0f15 0x15363c98b8b0f3a 0x11e45bc840902d5) (w 0x10944ea8eb69363 0x26c427184f50f16 0x15bc47882b7046e 0xd0c3d0854d0ff2)) (q (w 0x6ec14a815119a2 0x4400d8017003e 0x1e741a1898882a3 0x16b42d7893f0e4a) (w 0x9ec63b87ef11e2 0x1fe43c581fb0ade 0x5442438485025a 0x6f43c081850306)))) (q (q (q (w 0x4400d801f0eae 0x2fd43464151802e 0xdd40c988d90d6a 0xadc75c823706ee) (w 0x10943bd854b11e2 0x1843fc878b0ade 0x4cc0978487090a 0xa543c9801f02a2)) (q (w 0x1d5c3ba81bb037a 0x7e00d80170022 0x7c054828f1889 0x234c3ba81bd0016) (w 0x1e04044834f05a6 0x1d5a00fc2950eae 0x6c00f8721033a 0x1dd200fc0170022))) (q (q (w 0x138c23940898b06 0xff41cb41518a2a 0x7c52d872c833b 0x61400b80110036) (w 0x61c4258756803f 0x2a5200fc01f0ef2 0x9ec44b454b89c6 0x19d400f85b11bfa)) (q (w 0x262663d87748a9b 0x21da2a6c6750a9a 0x60c0fd827b0b62 0x16c44f249b1830a) (w 0x1dec03089b10e3e 0x6c2a687f90ade 0xe1c20a80170022 0x27122a6cceb003e)))))) (q (q (q (q (q (w 0x139c2b5854f0bbe 0xe1c2a687a10b76 0x2794044454d803e 0x2dbc759477b8ace) (w 0x1e2c33b848509e6 0xfb41cb87570a9a 0x26c62a48017003e 0x326c58889ed0f39)) (q (w 0x26c43d085bb090a 0x5c2a6878b072e 0x7c1f685490eae 0x19dc2798eae803f) (w 0x6240c189ae8a9b 0x26c62a085ab135f 0x2a560c481831429 0x15941c78eb516a9))) (q (q (w 0x1e842d7878f15eb 0x4400d85ad1146 0x138c0c48185002e 0x4400d8af496ab) (w 0x2bd60c48185002e 0x61c5d3865b1245 0x3a944ef843f0312 0x196e1118189174e)) (q (w 0x26c25b7caa90a89 0x26c60c48183043a 0x14542558c3108c9 0x1c8421f84230902) (w 0x30c600b801b0022 0x964561832b0d19 0x64c16a82d30d6a 0x349451c806f0242)))) (q (q (q (w 0x311611b85750846 0x1af43af81e10325 0x1bc437b82570d1a 0x2a541bc85dd0baa) (w 0x31141b983d1005a 0x1e4c4788889046e 0x22e414a85750846 0x48c5138afa952b)) (q (w 0xb043bc4a2781b6 0x14542558a27152a 0x1c8461887311232 0x442118183030e) (w 0xb062ba80170036 0x233e1c288cf0a89 0x2bd47558a958b46 0x2a7c2d785ad0f1e))) (q (q (w 0x1e7418f88690f42 0xb0428a84ab096a 0x15d421181890306 0x30c673e82828583) (w 0x1cba622cb430ef1 0x1e844e38609138a 0x6c33d88690c86 0x118a4e3c0170022)) (q (w 0x318621f80791bc6 0x160c390871f08fe 0x271c3ce89b1096a 0x1e6400b801b0022) (w 0x2cea4e3c4ab0582 0x1e7425a872117de 0xa5400b801b0022 0x311445c82c10f32))))) (q (q (q (q (w 0x271c17f831f0956 0x1e3a4e3c4230a2a 0x1d5c00f848713f6 0x1e3c32d838297df) (w 0x159c2b589af0a86 0x196e0c481830022 0xb043cc8bef138e 0x19ec18f87548583)) (q (w 0x34a45b287788eab 0x18ac17f84b7111e 0x1e040c181870c5a 0x166c43649af8f26) (w 0x26ba4e3c7930f02 0x108c4e3862d0b0e 0x18244d885670582 0x26be3ce843f12fe))) (q (q (w 0xfb41fc8e4b16dd 0xb4a5b2c1890306 0x19c0908a83181a 0xdcc39883a900de) (w 0x1674561854517ee 0x29c428d862f0b32 0x6240c189af095e 0x182432487930f02)) (q (w 0x25fc30d88b916ca 0x5c00d8011087e 0xb043ce89b10ace 0xa7437749af8846) (w 0x48416a82d7052a 0x1cc41d4806f00ce 0x16642a28bf706e6 0x12bc538851b0c5e)))) (q (q (q (w 0x60c00b80110036 0x182432487810312 0x1752377c43f12fe 0x1bbc4e385dd04ae) (w 0x108c5b289af14de 0x159c3ce82c11172 0x25fc30d86491362 0x30ac72446ef887e)) (q (w 0x1fe452e832b065a 0x6c39785af182e 0x1e743c080170022 0x233c2b249af8f42) (w 0xefc1dc85cb0b56 0x10fc4d7897f0c42 0x1bbc3d084e509ce 0x60c10e89b10ace))) (q (q (w 0x8a41118189030a 0xb0427188b90846 0x2bd44ef847a8453 0x60c71a84e30446) (w 0xb0421f82290312 0x1b5c17286c88ddf 0xa0c27b88f110ba 0xea469281230242)) (q (w 0x167c1e989211266 0x2b94724877707aa 0x108c3c9878110ee 0x139411486231172) (w 0x7c2b582c109ce 0x6c377872f0b5e 0x167e3d080170022 0x248c23983850ef5))))))) (q (q (q (q (q (q (w 0x167c3cc847f0cf6 0x10fc377872f0b5e 0x5c008801b0f42 0x8a416084e31172) (w 0x2b92114c2291ba2 0x26222cfc57515f2 0x1bbe5f7867b00f2 0x1dee2b28a9515e9)) (q (w 0x2b942d685af0f1e 0x139c37787f90aea 0x1e7418f88690f42 0x12ac24a84b3096a) (w 0x60c00b80110036 0x108c3c08189030a 0x21a611487870582 0x6240c281830ef5))) (q (q (w 0x1cbc2d784ea8ef7 0x1b3c2d687170ef6 0x108c3c9878115ca 0x5c00d80110582) (w 0x7c5a244eb8f3a 0x10ec09180230d0e 0xe7c22a845b0096 0x146c3c084eb06ea)) (q (w 0x1e1c2ba842310d2 0x152c3d044eb8452 0x2a5c3d0454b89ce 0x152c275477b89ca) (w 0x13ae160879d0ef6 0x10ec0348cc1073d 0x1594564871f070a 0x16b461585610afe)))) (q (q (q (w 0x19546c0878f02f6 0x166c3828bbd1806 0x6c09d860b0b3a 0x6240c280170022) (w 0x152e2ba87930f02 0x210e1ba859b1085 0x1e4c3c0854b10d9 0x2e4c2ea454b9086)) (q (w 0x248e1fc8795119f 0xb0421181890306 0x6c00887f90aea 0x2e4c544497f802e) (w 0x13ac4bf854b14e2 0x5c008801b0ff2 0x22e421181890306 0x21a411487870582))) (q (q (w 0x26c403c808889d7 0x22627586ef17de 0x1e0409d8a7110d9 0x60c25a8a150f26) (w 0xea41ba83730312 0x8a43c383a707ea 0x443fc85750112 0xb0421180170036)) (q (w 0x77c6c584f689d7 0x3aac3978585003e 0x1c1457286b90b5a 0x13ac3ce877b0a86) (w 0xdd41bb838507ea 0x15d41d483a706e6 0x1e040c481830ff2 0xb0445c84230f26))))) (q (q (q (q (w 0x4404482290f0e 0x49a275c0170036 0x1d541c1454b8226 0x8a600884eb0452) (w 0x2d542cc865b1d05 0x8a416085450b46 0x8a627581890306 0x1e842e48675164d)) (q (w 0x16642d58ab7076a 0x6c3978223043a 0x151210ec0170022 0x26c42be821d1bc6) (w 0x224275865b0452 0x6240c182c109c6 0x189c15a40898846 0x6744f7421d8bc6))) (q (q (w 0x22434f422988e6 0xb042ba87f88583 0xb0600b801b0022 0xb62275c4d11789) (w 0x13041e342d98676 0xff46f943c7899a 0x149c7538189030a 0x19dc27984850a9a)) (q (w 0x1d0c6a288488b93 0x5c00d80110e62 0x196e16e872c8c4f 0x6140c385c90c4e) (w 0x5c00d80111686 0x1726044878b0cee 0x1e2c33b8d4511e1 0x445a187430112)))) (q (q (q (w 0x39c67580170036 0x1d0c2e4872f003e 0x6c00880171686 0x13cc11445c98f0e) (w 0xf1c43942298cee 0x10fc23e8229071e 0x5c2e484f31a06 0x32fa114c0890f16)) (q (w 0x60c23c8bcf071e 0x2d400884850312 0x1d5c00f878f09ea 0x32e200fc0890f16) (w 0x1e4c3c086291976 0x441608b430e86 0x1e8430580170036 0x12409340b58452))) (q (q (w 0xb4428811505aa 0x2d422b845b0876 0x21244ab80e70602 0x268c14a87930f02) (w 0x2d0c3a187a10c16 0x5c00d80110452 0xf1e1c28d02816b 0xb042318373073e)) (q (w 0x134421f847d09ea 0x2243c58d170826 0x7c05a87210b93 0x2d600b801b0022) (w 0x191c2a284d30705 0x175457a8ea889a7 0x135c294841316c2 0xbfc26985990b46)))))) (q (q (q (q (q (w 0x6240c187871092 0x8a43d084f50446 0x6c00887430582 0x2243c58b43002e) (w 0x2d43ce867d0b92 0x7e00f80890f16 0x16641078dc90c59 0x61400f865a8113)) (q (w 0x4400d8017030e 0x6e24184728023 0x7e1b7836d08f5 0x121445640b58022) (w 0x61e283847a830b 0x3a7444784b10c5d 0x22c23d41898b3a 0x88e008836f06da))) (q (q (w 0x223a114c4b91085 0x177c17682351732 0x21dc4e285d504b2 0xb062ba85af1262) (w 0x1fe42ba8e930e3d 0x269c0b481411a96 0xecc35981750152 0x176c2d685b50aca)) (q (w 0xc7c160872f1912 0x12d425984ad0e46 0x15d421189190a2a 0x120464687f90e42) (w 0x1c741b88485090e 0xf0c1de836d06c2 0x46c1948011076e 0x441f340a989c6)))) (q (q (q (w 0xdbc1b6847b0152 0x1d414140a98022 0x107c20b8d308583 0x37c072868e85db) (w 0x24cc273848a87cf 0x239453344d396ee 0x32a40da80791a4a 0x1b4c36b84d30506)) (q (w 0x175411a86cd0d92 0x134e2d7842318ee 0x32342e4c4f508f5 0xd8438e84d30c4f) (w 0xf0c1de836f06da 0x2a43988011076e 0x164a32dc32d0656 0x12440a8469f8366))) (q (q (w 0x546285844b08a6 0x13942738c2b0c55 0x137428a87230c9e 0x5443908a270956) (w 0xdb41b081270252 0x28e4211801106de 0xcb419580a90e62 0x9fc01688508ddf)) (q (w 0x454089893503d6 0xcac37782cb059e 0x1e451c83610e3a 0xe32377c0a90e62) (w 0x166437889270df2 0x62c016854506f2 0x145408e83d11bba 0x138c3a1844b0446))))) (q (q (q (q (w 0x11dc23d883d0922 0xdac38e8371009e 0x1e4008836f06da 0x1cb4211850b0e62) (w 0x12ac5c8847a8447 0x4a40a88721144e 0x28e43778223024e 0xdbc1b684231256)) (q (w 0x1cc403c83290022 0x15fc38f86270152 0xdbc1b685670afa 0x441db83c3077a) (w 0x9c42e540a98a92 0x119a0a8c5630abe 0x2a40a8422388fe 0x441de836d06e2))) (q (q (w 0x196c39640a98c92 0x138c49881ad14b6 0x2a43978569016a 0x189e2b68e6284e3) (w 0x1c8c33d8c7b0e3e 0x2a439784e31442 0xf0c1de82710f7e 0x196e3968011076e)) (q (w 0x31ec2c1867b11bd 0x196c23d46ef8e3e 0x196e008836f06da 0x15b449881ad05bd) (w 0x196c054872f0652 0x1efc1b583710dde 0xf0c1db83bd04e2 0xdbc1b68c6d0022)))) (q (q (q (w 0x27c4ec40a98022 0x196e23e846284e3 0x195c377c4e30169 0x7c439647318152) (w 0x15942fc81ad053e 0x22dc32c872f0b5a 0xdc439886090dde 0x44054836f06da)) (q (w 0xdbc1b685c883e3 0x8bc55145c98022 0x108c39785b70e72 0x138c45b86590676) (w 0xdb41b0871d08f6 0xef464680a906de 0xd8600883c3076e 0x22dc32c8a570e5d))) (q (q (w 0x234c0d6847b09c6 0x1d0c2e483610e5a 0xdbc1b6837103e2 0x20e21b0c0a90022) (w 0x74c39c83130b4a 0x6b4469872d0676 0x182439785ad0aca 0x195c45b86590e86)) (q (w 0x138c41f872303e2 0xd84390836d06e2 0x2a605a80110152 0x1c9205ac5071b5d) (w 0xdb423d80a90a0e 0xb6a054c01106de 0x90c4f041f185ee 0x28aa17bccaf0a8a))))))))) (q (q (q (q (q (q (q (q (w 0x95c6994361847a 0x18942ea85dd15ce 0x4a4689812a86e3 0x17262da89ec8787) (w 0x374343462582aa 0x1c764f882c48ddf 0xae2397c5831b6d 0x12d441b42b99276)) (q (w 0x17c431b82be8e63 0x17dc38e86048c6f 0x1dee3d088ee8eab 0x1e0620e84b70a35) (w 0x11fc0868755057d 0x203c41a87cf062e 0x19fc24486028eab 0x1e4e26e88368913))) (q (q (w 0x14d410f84a30bf1 0xf415b81ab0526 0x2e2c30289f101b6 0x128e41a82ad0316) (w 0x17dc1638a8f05b5 0xebc0f544a38946 0xadc18080dd01c6 0xa5403c8d5918b2)) (q (w 0x1ffc41787930af2 0x62c25187e30956 0x3182251c7710f72 0x122440d84a30af2) (w 0x12263b887b9106a 0x128e0608403016d 0x122229ac28713b1 0x2632244c83508fe)))) (q (q (q (w 0x404246843f13e2 0x2632244c8350912 0x66c43341f783ee 0x210e3d083550f27) (w 0x90c475877b0fc5 0x62c0fb884305fe 0x88a0fbc8350912 0x136c2314223887e)) (q (w 0x141472542439c96 0x203c0fb87548913 0x1d5610d85ca83ef 0x1dee43782a50459) (w 0x2eba421c10d101d 0x13243928aa50722 0x117e22f80f909b6 0xe442fc84a71549))) (q (q (w 0x11d45d7853706f6 0xb82434c43f08c6 0x1f8c02e8873951e 0x9145278872915b) (w 0x1f8c01e81ab047a 0x1f3c06d818b1112 0x138c5bb87531122 0x22243f188ad08f6)) (q (w 0x206c3e780db0316 0x10fc392886908fa 0xadc149803d08be 0x1dc40c580db0f9e) (w 0x404407884301f2 0x1204605423d901e 0x916407843f047a 0x203c11e84810261))))) (q (q (q (q (w 0x12046f1846688bf 0x206c407823d087e 0x91622f8061048a 0x11dc25084051c95) (w 0x91473c840596b6 0x120423384650082 0x203c21f81f70f42 0x10fc2024245847a)) (q (w 0x157c2058472880b 0x101c205847888bf 0xe7c58985149087 0x15d425583730846) (w 0x10fc233846503ee 0x206a434c80f047a 0x10fc232886909a2 0x23ea434c23d101e))) (q (q (w 0xdcc23d881b070a 0x203c21f886908fa 0x191430b848890e7 0x203c22e853d063e) (w 0xccc650448990d2 0x34943dc815d1a8e 0x17ec3d086810846 0xcce40d83730a6e)) (q (w 0x48c18b82bb0f9d 0xccc17f89191472 0x62c43984e30912 0x9143b8823d087e) (w 0xdcc23e881b03ee 0xcce434880f08ba 0x11240a285f101b1 0x7dc2ba833281b3)))) (q (q (q (w 0x88606e8220828b 0x1374199c6811765 0x2bec25589330ea6 0x8f42fd87a1028a) (w 0x206c0fb82450ee2 0x516407886908fa 0x4a0fbc4e31a0d 0x273a11ec4db0992)) (q (w 0x19c4c24245871e 0x14de18083ae8913 0xb4a29ec57b1581 0x1a041ac47a19b7e) (w 0xf2e1e5837890d3 0x12f2439c1011815 0x13b45e744bd882e 0x22b62998e969123))) (q (q (w 0x1192472c4ff1c95 0x3ec23248ef8992 0xc643e844438886 0x8cc11882ba924f) (w 0x246e299891a9277 0x25fe01e80d306d9 0x146a4c2c4f51969 0x34ea386c4b50e1a)) (q (w 0x12841ff898987b2 0x10b42158d3a87ff 0x199e4e58666935f 0x228a4d8c5b51b79) (w 0x132c69d85030b8a 0x218c59e8c790626 0x185432487790bf6 0x29822e2c7cd0cde)))))) (q (q (q (q (q (w 0x38fc60c88a304ea 0x19bc3bc85a30b4a 0x34ea2e2c5c50f9a 0x100429548638996) (w 0x1f3433d8c7a9147 0x272e1c78b52938f 0x31024e7c487186d 0x2cda4f0ce9b13be)) (q (w 0x1f324f7c5191562 0x15cc55449f19c3e 0x1fac4e387a30f8a 0x108c4f885c50f9e) (w 0x18244aa8358938f 0x1f3c3f589c70c82 0x19ec18f89f10b8a 0x13d45e945c58f9a))) (q (q (w 0x1f0c24187cd1b72 0x135c44c49c78b8a 0x19e424189c71133 0x17163e685c50f86) (w 0x14ac5e983fd1311 0x199442d861b0036 0x30ca00dc67f09e6 0x2d62332c4f30906)) (q (w 0x120c33f86651146 0x19fc00d8c2109e6 0x102467c401b8906 0x19961fa8d308813) (w 0x15042a183e111c1 0x235c2e248a38342 0xe545d748d78846 0x1e463c8835a91c3)))) (q (q (q (w 0x3a7a4c4c29b075d 0x271e3e586750ef2 0x271c13585070cd5 0x271e1a187cb0cea) (w 0x55c59d89950f81 0x276413b816f029e 0x19ac1ad860905fe 0x1de41a185070cd2)) (q (w 0x171400d87c30cea 0x2af200dc9c70f96 0x23924e3c32b065a 0x27c660b88e58a0a) (w 0x12d43e0843f08c6 0x311a515c5c50956 0x295e2ea821b0b32 0x30ac54ac423156d))) (q (q (w 0xcac3de84e509ce 0x17143058655065a 0x1f3c3e58a2b1212 0x1f3c2a487eb0036) (w 0x27ec3e24a2b8036 0x28ae3e58a2b1547 0x2b06271833b1d09 0x1f12564c8d70f81)) (q (w 0x181423b85591442 0xcec48582df0bee 0x6c3e785c51582 0x18163e58a2b0f76) (w 0x1f2c302856d1545 0x1e8c64787ca8c0b 0x8ec4e346058c0a 0x2a8e0a18d3a9457))))) (q (q (q (q (w 0x182c6018be30ca9 0x166c2ce8bbd0b8a 0x182c3e387bd0c56 0x139c27285c5096a) (w 0x9fc2ee45c591ae 0x17143e048d78af2 0x6c3e7860508fe 0xbcc745401b8f96)) (q (w 0xcec2fb82df08f6 0x11fc56484e31216 0x1f2c00d87bb0c0a 0x27a429a88da8037) (w 0x1f0c4e687ca85e7 0xbec517401b8036 0xc3e1878d3a85f7 0x34c23a84a70bf1))) (q (q (w 0x1194202846681a7 0x34e299843f01a6 0x117472584ff01b1 0x34a06cc43f08c2) (w 0x13245ea4405801e 0x1de420288e10e86 0x90c69d4405887e 0x10fc4e5843f080a)) (q (w 0x15943aa8d048487 0x14cc05e8a4f07b6 0x30f46698934880b 0x1d0c04e840504f6) (w 0x25423480f90216 0x141c28a8d3b0956 0x11ec27184ff0a0a 0x28e439e838506e6)))) (q (q (q (w 0x1e8c03c8a2d1256 0x14cc2ba843f0bf6 0x1f0c21184810eb6 0x172a202c24308fa) (w 0x157c0e4840b0a0e 0x15fc29984710ac6 0xf2430f8d3a88c3 0x1bc40598e710552)) (q (w 0x19c2d686830ac2 0x1ef41d38e4900de 0x30c21185750896 0x16645fe819b070a) (w 0x11ec1c780d90a7e 0x11f43e18461087e 0x39043a184810eb6 0x15fc2998243197a))) (q (q (w 0x19c34440d9880a 0x19c446a424380de 0x167a202c40107fe 0x2cd434c80eb0192) (w 0x115c1ba8377166e 0x10dc21f87c108aa 0x1f1c3de811b08f6 0xfb41ff84ab0826)) (q (w 0x11e2064c4e507fa 0x18f406488390922 0x17ec1ff86350c72 0x10143e783fd0c46) (w 0x1f0c25584130a2a 0x16946d285648193 0x1de42ba85d50fd6 0x17bc2f986410b32))))))) (q (q (q (q (q (q (w 0x5c423d815705ea 0x10041ff841302d6 0x1f3c064840307fa 0x1f0a064c50b080a) (w 0xf6443180c909ae 0xd54138816e8193 0xefc06c84e081d7 0xbd606483d9085e)) (q (w 0x11e2202c24519c5 0x10142228d3b07fa 0xf641ff82f50a3e 0x7b40d68a2285eb) (w 0x1e8c1408077080b 0x119e1ba845a88c3 0x2132253c3871981 0x2b142ed453590b6))) (q (q (w 0x22f43f58c0305fe 0x2f6420085350f9e 0x104c29084c51a76 0x15d41ec83ff0956) (w 0x3243e682f50f8a 0x148621f847285eb 0x10bc59f83bf09c2 0x3241ec83ff05ea)) (q (w 0x2adc5158c0285eb 0x2c7427045c5917a 0x147c2178b3f077e 0x3241ec83ff05ea) (w 0xff429a40c98036 0x30845ac42f58802 0x147e23f852087ff 0x148627f85051a75)))) (q (q (q (w 0x1f3a29ac6711bb1 0x19c41b44605952e 0x11cc1c2854e86d3 0x1ce230fc4370bca) (w 0x139c5794635973e 0x1a6604b83ea8c7b 0xe7a39cc37512f1 0x139c20a865307ee)) (q (w 0x20e603e8e588eab 0xe7c1d4804b0719 0x139c20a8514909b 0x18ac6cc89ec882b) (w 0x182c41f88bd05ca 0x218e0428aa090b7 0x236e3e1848513cd 0x25e63bc89d91af1))) (q (q (w 0x154c21d8439094d 0x129e3c2845708b6 0x24c43f584e715c9 0x1f346a787cf0846) (w 0x129c25a84b3095a 0x4bc06d88a11c36 0x1143bc87c70f7a 0x73c3e281ad0102)) (q (w 0x24da253c8db0036 0x154e3bc8979050a 0xcfc0518e13185d 0x1de410d8285146e) (w 0x168c26f8b228147 0x35dc28385210d02 0xd54144801b0bf6 0x154c285877913b2))))) (q (q (q (q (w 0x1e4c0fd40a38146 0x129c04080a306a2 0x32f2051c7790aa6 0x2362253c5330afe) (w 0x121409a45538eaa 0x28e04080a30f86 0x1d5629580c90a4d 0x11523c9c5750035)) (q (w 0x321a46dc0e511b2 0x2c124bcc49b0196 0x1d402287bd0786 0x9e449243c38896) (w 0x10bc19b84011b26 0x2fc05b83dd0126 0x9e402d847a84f3 0xf0c39e828f00fe))) (q (q (w 0x1de421f891909c6 0x1e4c051875b0a16 0x6c28585fb0922 0xd0c54942798146) (w 0xf760b9873d0a0e 0x10fc4e5c64d08f5 0x15ec25387a293cf 0x24c43349e99c36)) (q (w 0x134a511c0b702e2 0x1eec2aa8e0314de 0x1ef43f584231136 0x1f141c289e90f8e) (w 0x24ac3d144d3872a 0x2962269c38509a6 0x148423a49e9820a 0x28ae26d8481087e)))) (q (q (q (w 0x11dc517c3850749 0x11d251bc46b06e6 0x10fc51b43a18742 0x112c2ba8a2b1142) (w 0x392a515c0610902 0x3d459d82230942 0x11dc60a80570e86 0x28ac3e58c1713d2)) (q (w 0x1f12111c481087e 0x19dc3aa49e981b2 0x2284098475589e6 0x88e24082230896) (w 0x3912450c5fb0035 0x3643e54a2b8216 0x296626e87cc946f 0x166c272825515b5))) (q (q (w 0x1fac5108c771806 0x296445e813b0476 0x1ef406c87c5082a 0x22843e585750f8e) (w 0x10fc23287c30956 0x296621f846509a2 0x1bae38186eb0e99 0x10fc23b84d31455)) (q (w 0x1f0c111875b14b2 0x10fc18788a10f96 0x23d2187c3b9076a 0x30cc1c88d3b0992) (w 0x10fc515852108f2 0x2c72187c30f14b2 0x1f2c2ba839f070a 0xde2269c30f08fe)))))) (q (q (q (q (q (w 0x13246e1474d8de6 0x2e41fe8b1c91eb 0x18447a8d3b0142 0x88c3ad80750e7a) (w 0x1d0c1c88b1c87fb 0x244050816b027e 0x88c3ad80750e7a 0x34ec2648afa91eb)) (q (w 0x134c1b983fd11ea 0xe44551816a87fb 0xff45158b1d013a 0x88c3ad80750e7a) (w 0x1f2c2ba843f044e 0x1f0c211830f08fe 0xe5a1fec30f08fa 0xcec44d81cd1d12))) (q (q (w 0x28455144d394b6 0x2f244dc17102da 0x5640b181650192 0x219c53280930636) (w 0x23d63bc889b066a 0xf2e1d383cb0749 0x28de187847f146d 0x29660b5814114c9)) (q (w 0xe5c02d8057016e 0x2541da8779146e 0x346c57243fd87fa 0x1ef43f584231806) (w 0x2c7251bc8af0f8a 0x109411343fd87fa 0x10fc1fe873d00ea 0x1f0c2ba82230eb6)))) (q (q (q (w 0xc3c23f87cb08fa 0x2a8604e80bc87fb 0xc3c23e84230f85 0x29944ec89529547) (w 0x59c1aa4953850e 0x1de4560c95302be 0x1f3451089e89593 0x12ac04a8ac9063e)) (q (w 0x1cf42908aa30a2a 0x1f0c1fe84e316ee 0xc3c23f847d0f96 0x2bea187c2230eb6) (w 0x27c3a180b7006a 0x58c0ad89d9027e 0x1d521feca2b0ef2 0x148618787cf08fa))) (q (q (w 0xf743bc895307f9 0x14843e1830f0f9e 0x23d21fec2230eb6 0x28ac28383fd012a) (w 0x1d6c29087c307ba 0x1cf418787cf0446 0x1d6c29087c302e6 0x186c5ac43fd8446)) (q (w 0x23d61c08afa8eab 0xdcc57d49e98e86 0xfb43828243074a 0x1d6c2ba87c70f7a) (w 0x2a8e1c2801b0446 0x2a8c69d861b0891 0x1f3c23d8a2b0186 0x28ac4f4843f061e))))) (q (q (q (q (w 0x104c53280be8893 0xf0c0a382270e7a 0x1e8c30d84a900f2 0xe4402b82791a76) (w 0x11d423d805d00b6 0x15d421f87790892 0x1f3c111875b07fa 0x14843e1801b061e)) (q (w 0x1cf42098902817f 0x1e8c03c83c3044e 0x17402d805704f2 0x15d421f847508f6) (w 0xc3c3e782230eb6 0x3641cb42798036 0x9e423d83b50036 0x1f0c1fe843f017e))) (q (q (w 0x12dc25785070a42 0x14843e18bb50f9a 0x6e255830f0f9e 0x19a4626827511a9) (w 0x90c38240bf8c2a 0x24d403b817481b3 0x11c4336427983da 0x11263c184648787)) (q (w 0x3682290c2750b95 0xe0a481c5330afe 0x1bba4f4c03b07c6 0x2dfc23b46ef81c6) (w 0x944444a2b982a 0x165a551c98b01c6 0x10122cbca65066a 0x34941d285d1070a)))) (q (q (q (w 0x194a202c0790af2 0x5a2393c9ed0e4e 0x332c1f54ac9934e 0xa7e14f82dc87d7) (w 0x20c256dc0791801 0x11144884831872a 0x6a41bf85449223 0x2bd60d28c5495cf)) (q (w 0xd161a2894b1299 0x253607b81090151 0x286a593c9e90a89 0x28fc3a34a1b834a) (w 0x15d42bc87b49677 0xfa41f18bac967b 0x277c112862087d3 0x10e42588d709687))) (q (q (w 0x2d5615288a496a7 0x365a087c0fb021d 0x15f448d4b6585ca 0xafc15180a89237) (w 0xb525b7c2c50352 0x1e8a5bfc2d31ae6 0xe9c2e88c431366 0x39453e804d009e)) (q (w 0x15d43de812b01be 0x18b22e8c5ad058e 0xe9c1ba85cd0dd6 0x24d2375c5b5074a) (w 0x6b43d1899d0b9e 0x1e242b28d831a62 0x17dc21b85f31bf2 0x142c3de87c708f6)))))))) (q (q (q (q (q (q (q (w 0x4a23c4c4e30b5a 0x116a2e8c7eb0ba2 0x34c44e248db91b6 0x1ef43e389830f9e) (w 0x178421b84970f86 0x107c1c3838508b2 0x1a225cfc4230732 0x2e7c58780df01ca)) (q (w 0x1f1c20f839911b6 0xe1c1c5875b0f7a 0x36e41c78184973f 0x22445cb4bc58a4a) (w 0x13d42428b5b178a 0xf3c64248918ef2 0x3025e2cd910276 0x19dc1a04bd392a6))) (q (q (w 0x2f6633d8b748683 0x43a0c1c18312fd 0xc5472d410f820e 0x52619a8148862b) (w 0xd1217ac50305e9 0x142464a43458672 0x7d621581f48a13 0x117a4bfc5891d29)) (q (w 0xa940f8445f871e 0x2f8e19d816c83e3 0x27925b2c58916c9 0x15cc57845718ae2) (w 0x2a4606e8a908ae7 0x2b7a00fc4e3003d 0x15b46544adf982a 0x2e004800a95e3)))) (q (q (q (w 0x3a4a1b8cab306e1 0x15e45164bef83be 0x1dbc07387cc945b 0x303600980a89803) (w 0x17aa60cc143027e 0x36a248ac91513ba 0x27762998d5f033e 0x1e8a620c57b0f6d)) (q (w 0x31162bd87a5150a 0xc0c670823911d5 0x30ac25d813a989b 0x18ba62ac6cb0e26) (w 0x35fa306c60d092a 0x31860958129022a 0x19c3488d7f1a11 0xb4a630cc6100de))) (q (q (w 0xb12636c2e705ca 0x24c0af4c858206 0xcfc43389d9190f 0x2d9e07c8b66992b) (w 0x1b603680e5024d 0x27e409a80571309 0x348a4c2c185090a 0x34c2654c42b085a)) (q (w 0x19f45b44caf9792 0x9d42e34b6989ae 0xe461c881710822 0x104647b8ca916d1) (w 0x18fc2e3c4f51865 0x120c33c84d707b6 0x120c26b852c8c7f 0x2264691452d8cf2))))) (q (q (q (q (w 0x2334296863f1133 0x31e2296c4830cf2 0x19f446688990b8e 0xd5c19f8da68b8f) (w 0x1b9c2cc87ef04f6 0x1d2426b878f0a46 0x171c29688210822 0x13d433e84d70a52)) (q (w 0xe8e1fa83a28823 0xfce1f983f113d9 0x14b612c82610aa9 0x14aa2e3c5011c1d) (w 0x346fb452b85ea 0x1704492463f874a 0x120c43286028cf3 0x5cc3a8478f8a16))) (q (q (w 0x40c079872290cb 0xed40068db49133 0x2336299815116ae 0x8fc3338a030521) (w 0x8fe19e835d06b2 0xa46041807d0e45 0x11ec2fc86631839 0x198e00a88310556)) (q (w 0x2fc2333c1070265 0x2da61fa8a03892a 0x4ba333c4810ccd 0x10ec6604435886a) (w 0x3fc21a4c1d8872 0x116c60e8456886b 0xb140d28866983b 0x1454271831702e2)))) (q (q (q (w 0x4bc14880531892 0x20ac20a8c1d01b6 0x11400a88370f3a 0x2df2654c667101a) (w 0x32d6242813509ea 0x31da654cca91032 0xe3265cc3f7149a 0x1c1435e86fd0932)) (q (w 0xe9c1bb8cb90e22 0x12b42598c491bae 0x12663a887fb1056 0x1f8424c81851031) (w 0xa4402b8055053e 0xab46548c7100c2 0x5421a8c410f6e 0xa7e333880d008a))) (q (q (w 0x29dc09780330e45 0xa7c44c8317058a 0xa4422381868067 0x24a41c28a2d0ea2) (w 0x108c21a87b700c2 0x206401985fb18e2 0x12146378a3a853f 0x1d02019c033053e)) (q (w 0xce0198833090e 0xbc214fc4dd1619 0x10ec1d98bbd0d4a 0xf0a21ac5e90872) (w 0x29945984499970e 0x141c1a1889a8ccf 0xff40b984db0e7a 0xc3c3e782230eb6)))))) (q (q (q (q (q (w 0xff400d892087fb 0xff601e85448037 0x1a9628a8d9b0bb5 0x11aa44cc4ab0275) (w 0xf6c2a3489b86fa 0x28ee1f284e0945b 0x18ba620c56b074d 0x3126305813b16ca)) (q (w 0x1aea4a7c57b129d 0x7fc3a14c6f9a5a 0x129c4a1826b054e 0x14cc6218d830afe) (w 0x2c4439341ff839a 0xe141ba827d04fe 0x24ac51c8c770baa 0x1f1c3e184910846))) (q (q (w 0x228418787c10236 0x138c641472780f2 0x1f3452e89ed0652 0x16b46f387270986) (w 0x7fc3d187cb0f9e 0x13541f549439142 0x124c4ce8d3b0b32 0xdcc20984171a62)) (q (w 0xe141c78adb129e 0x14cc3de87c70aca 0x142c3d188a10f96 0x174c4ce8d3087d7) (w 0x233c6924493882e 0x24d40f5818b0926 0x27b428583eb035a 0x14cc3de87c70e4e)))) (q (q (q (w 0x311411487a300f2 0x1f2c18787c1058e 0x17344a743eb9142 0x34c43c4899d070a) (w 0x182c3d187bd0f8e 0x1f2c18787c10452 0x250c1f585b51142 0x124e28587cf03fe)) (q (w 0xe14359846102ed 0x4e45a986eb0766 0x20fc19484f502da 0x1f1c28585d10926) (w 0x8a430580790f7a 0x31143d183eb0b6a 0xc3c3e08943058e 0x22840ff87cb0f9e))) (q (q (w 0x24ac589885a87d7 0xfac3e18491096a 0xc3c3e087a30f8e 0x46c45081ff0f9e) (w 0x164c35e871087d7 0x159458881ad0a2a 0x28e42da838506ee 0x124439384231256)) (q (w 0xfac3e684c30f86 0x1e429987bd0f8e 0xb1c4a18c450f46 0x1f2c3e7830f0f82) (w 0xfae08d88a103fe 0x15ec5f788910e79 0xfac3ad88a10f96 0xa9c27189f688c3))))) (q (q (q (q (w 0x31d44fc874316b6 0x1d6c24287cf0ef2 0x11843e687c307d6 0x75c3a144618f86) (w 0x6b435b81948927 0xe141c685650df6 0x28e41cf807100d2 0x25c20cac4230a92)) (q (w 0x12d43e685d1863e 0x174e42985150956 0x39a40d3824b0a81 0x75c629801f0ab2) (w 0xb7c0b882a708f6 0x138c19d890b155a 0x1de46f8821b0a66 0x7c21185d2803f))) (q (q (w 0x11843bc87c11be2 0x88c3ad401f8f9e 0x1e8a00fc01f07d6 0x240200fc01f03fe) (w 0x19b20ebc22d124a 0x38fa0ffc47b0aba 0x17c40d381ff18ae 0x21fc556887d1be2)) (q (w 0xfae299801f0ef2 0x21fc43e82a70925 0x7c1a583eb003e 0xd2e4f4824e803f) (w 0x12dc28a83cf0c55 0x11d42f88498879f 0x2ab443f887d08f6 0x322463b43eb867a)))) (q (q (q (w 0x337418f87eb08c3 0x6c3e084b50f9a 0x1f2c2b7833b058e 0x22c00f87c51142) (w 0x1266556847a8927 0x5c4050809d072e 0x146c27184250e7a 0xcec00f84930a2e)) (q (w 0x16426981da8927 0x2ab416f8a4508f6 0x1bae19d85d382e2 0x1e264868727803e) (w 0x1c9c283882d0f9d 0x1f1445087cb0ade 0x124c3c4850f003e 0x2e406489528927))) (q (q (w 0x28aa05cc779016e 0x4d44fc874301aa 0x3562428c750266 0x283a393c3751a49) (w 0x16b42f88555035a 0xcf43358cd9078e 0x1f0c00f87c51c36 0x19dc45087cb0926)) (q (w 0x1f0c18787cf09f6 0x3543e143c78926 0x2faa06ac01f0926 0x1fac3e7833d0cee) (w 0x7c24987c30b5a 0xc34179823e8f13 0x28f4601423f8cee 0x15540d6823f0f9e))))))) (q (q (q (q (w 0x1f0c26187cd0ef2 0x7c3e28e1b0926 0x8fe3c488a10f96 0x22f451084b11a61) (w 0xd5433b82ff0f9e 0x8a43de87c706ba 0x2e7c2ed827b070e 0x1f0c26187cd047e)) (q (w 0xf1c3e080d50926 0x7c70d87890f8a 0x1f3a00fc8a10f96 0x7c194833d14ba) (w 0x124c3e184c30f9a 0x2e5c333401f8f12 0x8fe20e872681ab 0xc140b9843517e9))) (q (q (w 0x8ec0bd86e10e7a 0x145459b8b351766 0x171409d8415117a 0x188c25a82290d02) (w 0x1eec3de87c70ef2 0x108c32488a1003e 0xddc34f430d8f86 0x24ac03c8d25071a)) (q (w 0x1bf435585af02ea 0x2cdc3658ae50d72 0x10543dd87bd0f8e 0x7c211851509ca) (w 0x1d6c06d89a4878f 0xdd411f845b1472 0x2e343ad43c7878e 0x151429e8a990356)))) (q (q (q (w 0x6542cc823906e6 0x223c117827f11ae 0x16b42db85b50a66 0x189c4ea8a9f0f8a) (w 0x12ac25984ad0a1e 0x1f3418f8bef078e 0x1eec3de87c7061a 0x1f2c00f8de70f82)) (q (w 0x1f0c3d184231142 0x17a421d82f0832b 0x6cc0348592845f 0x1eec3de86b90d12) (w 0xe3464f430d803e 0xa74186800106ee 0x1944325822f122a 0x1c445728c610b5e))) (q (q (w 0x139c25a86a10dfa 0x2a2c558851b13de 0x1f1c21181951232 0x379c3e087bb0f7a) (w 0x1f2c00f87a30f86 0x1ac413c41959142 0x2af4182827d0dc2 0x7c3dd87c70ebe)) (q (w 0x31b408e878c845f 0x8bc0d981af157a 0x2c7c3068bc906ee 0x145428d87bb0f8e) (w 0x9e600f8423096a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,2150098844208105591415719610859524),(4,548888),(5,25691961310803128121204742),(8,163),(9,119860593524869),(12,119860593524871),(13,117110068748340),(14,119860593524883),(15,12282396724),(25,138550613057660),(27,120958896783493),(31,1044959372592316565),(33,7231862348606625349765),(35,2435240462846508867604),(49,57179302404103),(50,184661330094096391),(54,382828509992763397),(68,9298226487217513013370),(69,14966071328),(81,810740851927998516),(84,9798992004),(89,1040433780048076967),(90,17114808569),(92,6641480966556129230900),(93,515036255277526834930159779856),(95,9445881522747390787746),(99,14647097636781151133702),(100,121510062096436),(105,69823546729543747996115076),(106,68010120971497629306437765),(107,100067639189659),(108,262470492037476332790977019913),(117,8191210149424137453713),(118,3099161102320341663748),(119,1703885831416574651561699346366468),(135,959366236432547864),(155,1491011),(157,69827377856604),(162,139649050722388),(164,139100771729555),(165,8080484637438855118900),(168,9371990951566763475142),(170,57180980633648),(188,27112816739),(189,26643054691),(190,468412297619251205),(191,27381252195),(192,26106183779),(193,896314743211597958),(194,15101116569),(195,17114480838),(196,20771398479255089426400010074128334894),(201,1315075283132653572),(202,8265096207110203498548),(206,126457864577158),(213,810742502202318980),(223,14899790003),(224,10847144907794660253702),(225,727940178934492589958258294790),(234,1040455772629491847),(235,77077359874610465344946338),(236,819750800968704134),(237,1035923583082487942),(238,1035927981531652230),(248,16845856951),(250,9335065931073985847380),(251,7748100937551429574681),(252,71939646596776408078729384),(255,77078245412923038471012519),(260,26374619235),(263,16913375373),(265,876598),(266,5704802357),(267,8117549295912521187534),(268,1806001728584532012),(270,563017579627978772),(272,14647012061239526465542),(273,117110069207092),(275,999914572977143816),(276,8389304397),(277,10268770437),(278,102266259734690),(279,445689848464783867687423229985),(286,121510330744965),(287,3837359663229853573145),(289,1787965337627672585),(290,1040455223477944527),(292,122060555886739),(294,1067456477390913684),(301,30239925592079),(303,990904630581239962),(312,103914721648783),(316,3651143245102772409584187032829993),(328,9297848144166682435708),(335,139102516707509),(341,837769598330101906),(348,3394583748519789887508),(352,91880170278820815613141001),(364,12282380454),(374,3911142141423495290946),(376,10256668958399333072914),(377,140749770604689),(378,1153061706836615375),(379,1017934475219542164),(380,50583239294981),(381,9372081020809457844379),(382,8120721449),(390,119992528893021432328634372),(391,117110068994100),(392,77380587498728999716487330),(393,139100905914530),(394,99517749108905),(401,1153060604975915181),(402,16980287669),(409,9372081032905025142929),(411,140200551743650),(416,140202833731759),(418,105015642857634),(419,17114579131),(420,100617260753062),(421,71334445664062866655125668),(423,463904850171043881),(427,139103321964720),(432,124257968726189),(434,69825968529475),(436,140204712779938),(437,887298196832829572),(438,896305396087570564),(439,950348591616016516),(440,37783470230424238409883700),(444,1459212463857246212),(449,116561924366468),(454,1468229558850871302),(456,76775276047716339365822599),(457,1008885487810977801),(459,126457663250566),(462,441403896880578610),(464,972892974743158816),(465,69827377619015),(471,2150098843603716459575852614696964),(472,1013430327178862800),(473,15053020595190753755202),(475,923326993851793540),(477,999879938360868872),(478,932334193106534532),(480,68725584339004),(481,9408965508355161907390),(482,76473265944723366846775390),(485,11953958580309222031364),(487,563017030140936269),(494,77075662436338424824995865),(499,14942245541958624911366),(500,136904701485197),(501,140202632208552),(505,69827377635407),(510,1062973770027933829),(511,77380661420850669992739022),(514,8781690571627128234009),(516,15436669071),(520,139103657795686),(522,69825498677327),(524,15053020599039849799746),(525,436900846203306001),(537,15034097808),(538,21103644578978421326718911136758333464),(542,1751949738708197394),(545,990910679572979859),(548,8117526774611486638104),(559,8560329705974465708239),(560,855787290676232289),(563,50583239761940),(580,30238717452295),(581,15053034108739421585474),(583,2576173060229376662776970769694786),(588,122059079794871),(593,932341889620869256),(594,9298167940976408625307),(595,15503532167),(606,37480611550193828399554626),(609,16980385975),(615,69825901084731),(617,122059146846377),(629,15101239477),(631,129757942677603),(635,16979877940),(636,123708951216273),(644,17114456254),(655,136904097571014),(656,139654017433791),(661,9445881507354227966159),(662,468430990793498671),(664,15436808339),(666,1148557009979424930),(667,170158797070203461017491916287379673071620),(669,262474118076930293647676858374),(670,544961945942655001),(677,247711724743057416),(678,140202833739929),(681,172883715272965398241291953656438368288772),(683,65965089389670053909351535265074847765),(685,120960574783635),(696,4464607518426269147177),(697,463901000940683289),(707,486445939729866797),(712,8117387116841938632756),(713,88255421988844984502124548),(714,3837197513300155637768),(715,97317651882126),(719,4504923414151070052793703688295791746085306418),(720,1639378441399271468),(725,138554371571884),(729,468430991464464431),(739,17114554558),(740,69827377741903),(741,139654017433774),(744,139104999932077),(745,126458736918711),(748,3984965138266129244168),(770,139100301541428),(771,1153058409308422313),(774,68725852823612),(783,8191327206726672638035),(784,1144052860663316666),(786,572025879132758064),(787,572013783833567273),(794,1040435980145189009),(795,1157564209300938900),(797,9482766001496800010409),(798,11602052036812193202862520585499107564409059328004),(799,4706091024656361563790006242803720),(806,122059146903687),(813,1013430876733325508),(815,1148554809680781481),(817,4848070369274782604701883690287239),(818,32040076422541273087926338),(828,9408970012505484394658),(833,1751936540138848260),(834,936845491127328910),(835,1769950938648330244),(836,1787965337157812228),(837,140750106255527),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,9298280533713791295624),(843,3837161484503136673830),(844,8707854109071898083461),(845,14899937363),(846,3186967),(848,3252503),(849,468418345805676589),(850,631424984909501030225337253936),(852,3837206520499544596488),(856,3318049),(857,3350817),(859,3219749),(860,3252517),(862,3350821),(863,3186983),(865,3252519),(866,139105000063196),(867,3350823),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(877,3350833),(881,3350845),(883,16980476129),(885,15436857527),(886,3350847),(887,14499438108649850052614),(889,3252549),(890,3318085),(892,3187015),(894,3252551),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,1787978535727161362),(900,1801489334609272850),(901,37480722203628425615786028),(902,563003285440143392),(903,4612176961917619044372),(904,123314344747336099095494722),(906,563017031013433421),(908,126455112474729),(909,66527634972742),(910,70427898945374173921714324),(911,756685010740740136),(912,954843394345042004),(913,1134987379439861884),(914,1143994578694602878),(916,83572547723273),(918,819735405523927094),(919,1121512868065747113),(920,9372080965826292457557),(921,1008886589873487968),(923,1837535725022232626),(924,53332018872397),(928,14496997529),(929,810728206269186100),(933,140754602959010),(934,1787975236655292420),(938,9445881510103007060174),(943,33539064520742),(944,4563738641),(949,120960776315013),(953,4058752127206357917734),(955,468430989786751023),(957,100616992293026),(959,65289853454961072554352700),(960,68725986926624),(961,119311306784792),(962,54432000286740),(966,1918569482702643314692),(967,16711950460),(968,9445588753029966659681),(969,12080455732),(970,57180980633668),(971,1315079681783144452),(973,118759403757715),(975,1148555359436914863),(976,38085074302354262623354902),(980,2150098844208105591415721020260358),(985,46734747312133),(991,1117012568181407864),(996,8560289168079053160612),(1000,138554371571901),(1001,127006882062505),(1006,19663732835),(1011,12550840489),(1013,1035926878865449012),(1015,66527701630993),(1016,901257829137447992368564854825),(1017,2150158270771006118243477641109550),(1018,633902378396380561943999946914),(1020,1116972980930379896),(1022,140754602934434),(1024,17181958306),(1028,130299107860551),(1034,684616420914790424),(1039,17114833116),(1044,990900232534524037),(1046,824228557777330270),(1048,1044962122311065735),(1052,936832844864520327),(1053,12148121733),(1054,12752183477),(1055,69827377741886),(1056,95118830026900),(1057,16040788175),(1058,69825297276990),(1059,382838957635182617),(1060,382838957366747161),(1061,12148162713),(1062,12027745566500336549956),(1063,3837386676579804168214),(1064,172881056005563541084852520398541734068228),(1065,138000991248478),(1066,131401304367238),(1067,1071984270166614182),(1068,69827176489022),(1069,4686036002956072681524),(1070,572017629976780822),(1071,34088551882774),(1072,1153061709319864540),(1073,936845490858893445),(1074,9297807599672186118169),(1075,12819202210),(1076,9372081032905025372348),(1077,141303955308668),(1078,38085074455495893286748226),(1079,12282380460),(1080,1148541614937571544),(1081,1013428677710069913),(1082,17114530002),(1083,544996034964226096),(1084,1139548159443837116),(1085,141295700902008),(1086,17114259622),(1087,17114259634),(1088,1787996129121157170),(1089,1153061709319610556),(1090,2435078316766309433348),(1091,102266461036706),(1092,30240126828564),(1093,8191160604876943982695),(1094,1472713363241877508),(1095,262470492037476332793191841836),(1097,12617949331),(1098,1139548159779504309),(1099,17181958320),(1100,121504558719084),(1101,8117540287063461625989),(1102,468396903785209861),(1103,77380587498732848208527522),(1104,16711581748),(1105,1135034664614174853),(1106,105015844151461),(1107,468400752277233669),(1108,414377898989232148),(1109,9297843613625530097688),(1110,136904701411492),(1111,69825498669118),(1112,14161469606),(1113,139103322202266),(1114,382843355748802580),(1115,69825901346878),(1116,1335350),(1117,127558516768877),(1118,69827377725500),(1119,127558517137613),(1120,1044959373397991630),(1121,9482765988852080984242),(1122,12617900199),(1123,1157562007659987028),(1124,6493952053811352813704),(1125,563000534983155732),(1126,628949710843938599563437719720),(1128,554003234286264358),(1129,34088551882790),(1130,1153061709319880926),(1131,59378996977705),(1132,32039670540121858879045636),(1133,262471096758649569837196713990),(1134,262470492258846274375257702404),(1135,1135034664614461636),(1136,127008090267783),(1137,109414628261968),(1138,14967021765),(1139,12752126013),(1140,91812912316438),(1141,32989040255012),(1142,414377898519330841),(1143,986407079945846932),(1144,32989040254996),(1145,108308070047826),(1146,120960574455941),(1147,2072795),(1148,8560307153885360767068),(1149,57181114777668),(1150,1139538264241840292),(1151,130300651741276),(1153,139103724478633),(1154,12148162733),(1155,14899601575),(1156,6510329948),(1157,1499314),(1159,127558517030949),(1160,139103389311154),(1161,69822679752751),(1162,302088200514816231442559287346),(1163,90713266470932),(1164,6510329888),(1165,136905171460222),(1166,563017030879158357),(1167,1121513413727436903),(1168,6510313504),(1169,8338666968836586733647),(1170,1148555905367113890),(1171,130305819648181),(1172,53331011903496),(1173,53331011903513),(1174,109407916859417),(1175,30240126844950),(1176,572014334193680422),(1177,53332488167441),(1178,26391030841369),(1179,17181311138),(1180,53332622442513),(1181,29140346839060),(1182,414377898519330836),(1183,309517956186227376959327993862),(1184,563009333223923732),(1186,436871705521209361),(1187,563017029805252677),(1188,9261305965378909757502),(1189,103915996954786),(1190,12147925126),(1191,544979540074897433),(1192,16912310364),(1193,990889235673391244),(1194,105011884277870),(1195,382836208453320729),(1196,68725651431484),(1197,563003285440069692),(1198,17114554581),(1199,1044959372122628260),(1200,14295687315),(1201,382843355278901268),(1202,382843355278901273),(1203,382835108740366361),(1204,16980582632),(1205,8707709976289488437393),(1206,8265069183311872639112),(1207,990895282383364229),(1208,1139548159443697837),(1209,92368640614409),(1210,633901773380113488207689449640),(1211,69825297104947),(1212,262472003416143311759844327445),(1213,14899724435),(1214,122105344938054601393897476),(1215,4575283464424686731308),(1216,563003286044188704),(1217,140202833756358),(1218,123708883878041),(1219,3910993502292410744876),(1220,2150098842696874520912291057254404),(1221,238708374114467845),(1222,16712007893),(1223,1044959372659425413),(1224,14563614787),(1225,22542538711057),(1226,563017030140862524),(1227,136904768659609),(1228,120960977436820),(1229,17181941943),(1230,68726725238869),(1231,15101313237),(1232,3837386668332997222408),(1233,68727664451629),(1235,113260906021007),(1236,68725986992160),(1237,563003285440167968),(1238,1044959372122824868),(1239,8302016732799110881332),(1240,21104030009140724628202379155176013868),(1241,468400752277372953),(1242,22541666271252),(1243,465520164715451854924640624661),(1244,118761551593620),(1245,1153025970359517329),(1246,1153061704957182097),(1247,1121513413727461479),(1248,69825900970001),(1249,57179302469649),(1250,69827176489054),(1251,38387305766268418042265644),(1252,53332421533776),(1253,122059885101191),(1254,2040033),(1255,136904701190297),(1256,123709756735686),(1257,17114808545),(1258,69825297080375),(1259,17181909223),(1260,12685000866),(1261,21103644531929143198848045331077283846),(1262,8560329698275535167620),(1263,139654017376430),(1264,9371990951564951347366),(1265,1071984270166646959),(1266,4058752127206894788649),(1267,122060086427783),(1268,14228693133),(1269,572024779621326918),(1270,69827377872990),(1272,16711852229),(1273,3837386676580274069545),(1274,1040455769877504071),(1276,14496768133),(1277,16711999704),(1278,139100368961689),(1279,57179168186376),(1280,860283745827127432),(1281,307041169782294350802996265026),(1282,140749636386961),(1283,140750106149009),(1284,16711999713),(1285,549493036716564530),(1286,1126004373065261239),(1287,140200014921894),(1288,103366240837765),(1289,9335043388884110295188),(1290,124257968619629),(1291,1035944471051493460),(1292,103366241058837),(1293,1139534963693494445),(1294,1153060604975792276),(1295,127008492896391),(1296,69827377815646),(1297,8191147091331631923336),(1298,124807187701924),(1299,66498778860198348804268053),(1300,981901280825409620),(1301,126458334429321),(1302,1044950026273980580),(1303,109408386842632),(1304,127005875388551),(1305,1143993478645424169),(1306,999899734134243473),(1307,569506824419099007181346291764),(1308,57181114761224),(1309,9298226489421435977940),(1311,891803995416363143),(1312,572023680378134576),(1313,1148555358832672879),(1314,14899667119),(1315,17181368495),(1316,76472675504764283819761758),(1317,684626311486185496),(1318,1134986279256465449),(1319,792725353370058887),(1320,139103322153108),(1321,16980582613),(1322,130857387475113),(1323,574472489178840762938152517712),(1324,999896434928132238),(1325,1499302),(1326,69827377872958),(1327,138004548583588),(1328,9445881505701738938530),(1329,116011228913830),(1330,102266460979345),(1331,14647012062339038109700),(1332,140754468946145),(1333,16846094534),(1334,137451571470517),(1335,57179973738535),(1336,68726725271643),(1337,7181500464),(1338,17114800297),(1339,1482899),(1340,69825297277007),(1341,1116994974048518160),(1342,2435213424755130548228),(1343,2287643990609495269397),(1344,50583642480660),(1345,34088551653395),(1346,1499317),(1347,544994385696464934),(1348,53332421550148),(1350,4575269945379467411500),(1351,12818825270),(1352,29139474259987),(1353,122058542555271),(1354,572016533284118625),(1355,2089213),(1357,990910679573217461),(1358,136354408792184),(1360,936845489248239751),(1361,247727118711201797),(1362,1144034165945630846),(1363,138001528119399),(1364,130299510718544),(1365,140754602655920),(1366,14161526967),(1367,792728651904958600),(1368,53332018831392),(1369,7181500496),(1370,22542136057878),(1371,572016533284118608),(1372,98531217785703121776091175),(1373,16912310332),(1374,3910984495093021786156),(1375,4612172457768168833068),(1376,8228238752157447364748),(1377,4649056922774018572332),(1378,140750105337905),(1379,8389484636),(1380,927845988051402896),(1381,14497210566),(1382,68725651243067),(1383,69827176046639),(1384,990904630581084305),(1385,69825296998447),(1386,69825297096763),(1387,9445876983410548113534),(1388,109408386940936),(1389,544974042382540825),(1390,103366375415956),(1391,1035946675645128852),(1392,30239858483222),(1393,549493036112388155),(1394,307042379040141845761037533250),(1395,1062973770632175749),(1396,468430992672219143),(1397,382828510462550021),(1398,468430992672809039),(1399,138553431408764),(1400,572013781216206870),(1401,168797668150216573936684183442075429158916),(1402,1017926228882399405),(1403,17046528094),(1404,14905541229739265114162),(1405,120960574849172),(1406,572024229395554336),(1407,25389877416324768745963524),(1408,108312969494662),(1409,22542136057876),(1410,468427692124086289),(1411,247720521641435143),(1412,1783483730447704105),(1413,382835107062530056),(1414,120960574849205),(1415,119688268305299409180672066),(1417,14496292935),(1418,572024229395554366),(1419,69826370846779),(1420,118761350029447),(1421,68725651497020),(1422,14899912902),(1423,50583642480708),(1424,1139547059999326328),(1425,9335115471767049961634),(1426,1117011468535513208),(1427,1062973771101798541),(1428,14295687349),(1429,3837386668332527419400),(1430,1117012568180719693),(1431,14899937351),(1432,936845489248256133),(1433,14899789971),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1436,122609774608468),(1437,67707151556744736760659984),(1438,16644374633),(1439,123159329734855),(1440,1071984270166999175),(1441,9372081034555299676359),(1442,1765467134257324038),(1443,14899888199),(1444,9297978721614351212598),(1445,127008090243207),(1446,12148048020),(1447,1153038064986783760),(1448,120409140920460),(1450,860288146155643045),(1451,70126220951332925597876358),(1452,9445881521098660233422),(1453,1040453574210109572),(1454,990904630581035153),(1455,792713258406576263),(1456,139654017458350),(1457,468427692862636064),(1458,490926998093725742),(1459,120960776315027),(1460,307041169782294350802862006338),(1461,144296838723706290810476723457673614475268),(1462,1794264),(1463,103366240927878),(1464,5172564151737207253092909745405990),(1465,140204444541135),(1466,17181909145),(1467,53332622385169),(1468,999912377309855878),(1469,7821901401551714566152),(1470,122060287320199),(1471,88859811125191751070040070),(1472,15101214873),(1473,17114800344),(1474,60480119242769),(1475,131404995559591),(1476,104465349951633),(1477,16980582616),(1479,127008694272147),(1480,122602056810576),(1481,124255820685381),(1482,126458334429318),(1484,6913015887),(1485,1022438075987951764),(1486,8191282214715562000518),(1488,103366241132692),(1489,127008693829785),(1490,756688860038086696),(1491,9187550532977523703905),(1492,129757943226532),(1493,10268844165),(1494,136905037242564),(1495,14497259718),(1496,815243901531111464),(1497,17181196433),(1498,17114833109),(1499,130304007061608),(1500,136905171460193),(1501,414377900465627161),(1502,2576128490155799620174094440783916),(1503,10810269458237556883522),(1504,855787295776981137),(1505,1148555360644874430),(1506,572025879132741702),(1507,57179168251921),(1508,52232909922324),(1509,136903760969752),(1510,1116976830227726456),(1511,14899962072),(1512,137454457340082),(1513,8117504230224869556360),(1514,990910679573217413),(1515,68725986992195),(1516,16980582553),(1517,252559716987521837668862312452),(1518,990910677895028869),(1519,549493036112338997),(1520,12282282131),(1521,14899667098),(1522,1139548161390117045),(1523,131406539243695),(1524,140754602934447),(1526,8120967235),(1527,136346421501969),(1528,307041169708493863709275947074),(1529,103366241099924),(1530,441397847553171511),(1531,17114505369),(1532,1013431976714764369),(1533,68723436593188),(1534,127006747730084),(1535,382836208453361669),(1536,9297969744653746610197),(1537,69827377815614),(1538,8560239617486827618436),(1539,468418345939894319),(1540,32038674249289998237212676),(1541,1013428677710069908),(1542,981897982155833478),(1543,1787953244006555652),(1544,1148517422460141730),(1545,1117015867789983896),(1546,14497235151),(1547,16711925973),(1548,113263389139078),(1549,972894631594926228),(1550,3911124121526621863942),(1551,126457663250599),(1552,140754200355032),(1553,8560307183028324827285),(1554,122060287893639),(1555,8523669571),(1556,122059885240455),(1557,37782953658532082238308398),(1558,16980287641),(1559,103365905580194),(1560,32038674262801896899411984),(1561,16846143704),(1562,1843413),(1563,136904701575337),(1564,10268770325),(1565,97314161885264),(1566,139654017433777),(1567,68726725247027),(1568,56630218113032),(1571,8707908162161353261224),(1572,4686035995257410584622),(1573,981897982155882520),(1574,572025875844210733),(1575,468430992672546863),(1576,7010609481916931686408),(1577,8523341613642737115270),(1578,172884213733444008428458626167940841947182),(1580,563000534513369133),(1581,1148555359369806014),(1582,19948899517284195091136516),(1583,16711852185),(1584,15089819494550314680345),(1585,1130524467044843668),(1586,129757941899301),(1587,121504558719036),(1588,15436415081),(1589,123314270960358154520010800),(1590,33539064520726),(1591,161084896190480),(1593,436871705521192977),(1594,118759537975431),(1595,60480119644208),(1596,140754468946125),(1597,17181909161),(1598,1139538264241643693),(1599,16711999641),(1600,4612122914324513988628),(1602,846776246755074181),(1603,990895283725615249),(1604,12752224305),(1605,98229908794118235862171714),(1606,1008926177124515936),(1607,16711876777),(1608,1157562008867946598),(1609,122604070322279),(1610,990896932254859409),(1611,17114800360),(1612,1062977070576599244),(1613,16980385945),(1614,68725987065941),(1616,76776087722471078929793179),(1617,17114300592),(1618,17114202173),(1619,1139532215585275928),(1621,572013781216305199),(1622,14899937427),(1623,262472306053435592238002880532),(1624,999917874800918663),(1625,262472305979671137239970709570),(1626,15100747911),(1627,163426221028544491710826299398),(1629,572024230133956687),(1632,32039855016569794759639046),(1633,1071983720074371111),(1634,33551491928950896100589612),(1635,9335178522162437144738),(1636,589329282504743889796995547270),(1638,118757524643975),(1639,1071984270166999079),(1642,37480722203628425146023980),(1643,141304223744096),(1645,463901001746030614),(1647,626467785914823264191076696196),(1648,69827377856572),(1650,116004651442196),(1651,116561924366485),(1654,3837138962656239214599),(1655,999917870706761748),(1656,972829752489058324),(1657,8191327261701783756825),(1658,105011884302439),(1659,981897982156128310),(1661,122604070346862),(1662,7969610507217034780782),(1663,1035949973911953598),(1664,1035949974583099582),(1665,123709958037702),(1669,17614096554156082120614521895129235460),(1670,9298172442926566744188),(1671,1787985132394176518),(1672,572024229798355023),(1674,123709823819984),(1675,15101239504),(1676,68725584339012),(1677,69825498570814),(1678,382819713698390024),(1679,468427692728123400),(1680,119988322814685248619708420),(1682,468418346275381273),(1683,1148522921024987298),(1684,68726724976693),(1685,20771378196846996932004104412875571244),(1686,222657547345936),(1687,32040076255883895471611920),(1688,32040076422541273222185026),(1690,572014332650053680),(1691,549493036112338963),(1692,60480119504941),(1693,981897982156111924),(1694,792729751416569992),(1695,3837350653281953980441),(1696,97313759158351),(1697,17181958332),(1698,17181958205),(1700,17181196337),(1702,122058542588051),(1704,981897982156013608),(1705,1008890439170834528),(1706,6678482554290355585160),(1707,6715425574331791884309),(1709,8264952076524132671509),(1710,1153061707776245950),(1711,127006747828393),(1712,95669055668379),(1713,9335043388883439091857),(1714,1747420847360221188),(1715,418881500093194260),(1716,810726557068197904),(1717,727939572995847766944275300358),(1718,53331011903495),(1719,815235105438089240),(1722,122057334735002),(1725,6494042136800291659911),(1726,144296673199048180279921125094338419023878),(1727,15089819494548301324294),(1728,69827176153135),(1730,689132113828118596),(1731,999899734268543138),(1732,15089720408761308700718),(1733,88254721026087579625398276),(1734,12616982577),(1735,846737210065158207),(1736,57180846399558),(1738,9371990951566763212966),(1742,563003285440184340),(1743,140754200354985),(1745,9150598490336890331256),(1747,1153060607593136290),(1749,815247201072857241),(1750,123709890871443),(1752,139104932913321),(1753,2109623162728739484342333489594372),(1754,9298203972522206658692),(1755,1044951674400448681),(1756,9335065932723052249140),(1757,13745371906055),(1758,2535563671855448907461402672087084),(1760,851227062508625945),(1762,495453140125351953),(1763,837764099563724943),(1765,4575269945379467411493),(1766,4575269946479180365861),(1767,468427692258238472),(1769,1153060607593250978),(1770,797194311400980488),(1773,860244157368016937),(1775,382835108136296470),(1776,837764099563708551),(1778,1148557008704086178),(1779,810740300024455220),(1780,74961518311344329976873080),(1781,9224371956933029675195),(1782,9445872504552885289125),(1783,8707908162161353302184),(1784,127005875339426),(1786,572016533216559145),(1788,127005875388591),(1789,626467785914823264191076696199),(1790,60479649480745),(1791,562979093835259945),(1792,4464575966839121977352),(1793,69826370822199),(1794,16980025491),(1795,8781695141208057848015),(1796,17593863929873),(1797,138001461469350),(1798,495453137709432877),(1799,14899962046),(1800,238718270792957957),(1802,972861642084851845),(1803,116562259910788),(1804,15235268791),(1805,1035926878462746676),(1806,9335047913926496157736),(1807,16980582631),(1808,1148557008704340130),(1809,8560307184677793996933),(1810,77380587498733948458254481),(1811,1153060605042016272),(1812,1499299),(1813,32439150084116),(1814,15503646892),(1815,990909028627521669),(1816,122059683774609),(1817,932349588282679432),(1818,1139534964834541732),(1819,57179973722149),(1820,140754468700322),(1821,16980385954),(1822,76775312959219435050483878),(1825,32989308690452),(1827,68010121088617062100770900),(1828,66527836340304),(1829,119861063303365),(1830,66498742345049960996716628),(1831,1139534415548350626),(1832,43985028849689),(1833,3099161103420054618116),(1834,571987392802971689),(1835,8523413689380193239175),(1838,122106193731488467680346156),(1839,671089673543819281),(1840,1040435979809603719),(1842,9445579712296412626993),(1843,108311090102369),(1844,1040434880297844881),(1845,84122572824711),(1846,238713322386694149),(1847,262470492037476332791513939984),(1848,11953958580309893677126),(1849,1130534363857469606),(1850,1315075283132653589),(1851,15089733919008555704326),(1853,4686017989657678422053),(1855,5111704550177276009935982604419208),(1856,7181500513),(1859,1148545463832297679),(1862,2535571091334512887541831674511366),(1863,1010196854899879905402200621122),(1864,122060287819955),(1868,990887586405974156),(1871,140750240465058),(1872,123154966773841),(1873,8264789923848340111408),(1875,123709890871459),(1878,16711491737),(1880,1013431976446304464),(1885,495453140528062471),(1887,50583239294995),(1888,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612479 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14543de87c710d9 0x1ab430786c8878f 0x1f1c1178175132a 0x79421184b50a36) (w 0xa0413e892b074e 0x9e41e3815507ea 0x8be21184b50a2a 0x8bc13cc59d11ad)) (q (w 0x2a5c3e682290846 0x1f046f381950f9e 0x22843d187cb0f86 0x31220cac7c30036) (w 0x7c3dd84b5065a 0x15fc667875e845f 0x1fac2db8c2b0a66 0x18bc09d8a5d0b5a))) (q (q (w 0x10540ca87bd0c16 0x7c3dd87c3115e 0x157c471853e878f 0x124e2d687eb0a66) (w 0x171632a85e10e71 0x1f043de849315ca 0x192e21188af061e 0x15fc3f585c5146d)) (q (w 0x1f040ca85750c96 0x22843e5830f082a 0x17162cc83c70f86 0x34ec16882931221) (w 0x15842d1838f035a 0x14cc2bf864b0abe 0x108c72485ad0fd6 0xf1c3e685c50aea)))) (q (q (q (w 0x10540ca801f0f76 0xf1e3e188a10f96 0x1b5c51c80ab0505 0x8d44bf86c906ea) (w 0x14543288c771c92 0x77c3e384230a36 0xcac45087cb032a 0x8bc00f87bb065a)) (q (w 0x1f041e385750f86 0x8be45087cb061e 0x25fa1e3c4e51855 0x380c724832d046a) (w 0x17163f58a3710ee 0x1e4c259857f0f8a 0x65411787c1096a 0x1f2c187801f0f76))) (q (q (w 0x199e3e184231142 0x7c3dd85490b89 0x171621188a10f96 0x25fc249823518ed) (w 0xcb419584230b32 0x34ea34fc01f0f76 0x124c2af85a3071e 0x23dc34f8e490b5a)) (q (w 0x1f1429987cd0846 0x124e45087cb0b8a 0x51c5fe818302b9 0x34ec18983731222) (w 0xe3c0e480b3073e 0x16b42af8561070a 0x346c3258ae50b46 0x129c29989030926))))) (q (q (q (q (w 0x1ef43bc85c50f8a 0x1e4c3e684ad0966 0x8bc25587c1096a 0x1f0c211830f032a) (w 0x161c67040b38cce 0x1d0a0a3cc2b177a 0x3534097418392f6 0x32743e6422f8e86)) (q (w 0x2cc3e787c3152e 0x1812111c2230f82 0x218c0c144938166 0x104c39e8343051e) (w 0x141c28a817307ba 0x124c3e684b51302 0x6543e1801b0f82 0x88c3ad80b30f9e))) (q (q (w 0x124c4d487cc8447 0x161e3e1801b0f82 0x18ac318857506e1 0x1f0424987cd096a) (w 0x144445087cb0036 0xdc63e182230b0e 0x60e11184e30305 0x27641278d6102bd)) (q (w 0x24406480b9013e 0x60c04281a110c6 0xf741a183710b32 0x24cc39e828f0b0e) (w 0x2cc3e781950ef2 0x124c3e684b50eb6 0x6e3e1801b0f82 0x8ba05cc3430a11)))) (q (q (q (w 0x138c1a1812f01fa 0x1f3c00d80a30446 0x2cca059c1950166 0x21c1d38743070a) (w 0x1e4c05180b300c2 0x144400d84e3032a 0x6e3e182230b0e 0x1bc1d440a3890a)) (q (w 0x32618787c08167 0x30740c1c1151b75 0x1b7c6368304832b 0x37c229830d0c5e) (w 0x1b413c8d25024e 0x1b600f87bb00f2 0x1f3a111c3bf0ea9 0x16c053422f8686))) (q (q (w 0x2fa42948171135e 0x11ec2038d3b09aa 0x19a433585ef0c36 0x1f3c00d84f3045e) (w 0x29e00d87cf0cee 0x17542ed82351861 0x1b9c5db8356845f 0x29c00d885d0652)) (q (w 0x1f2c2ba801f0f76 0x35242ee430d9142 0x166427a85290826 0x15d426b867d0dce) (w 0x1f2c00d87790f9a 0x173c4ce43719142 0x1e8c20289351982 0x157c2b281ad0afe)))))) (q (q (q (q (q (w 0x454089847b0be6 0x1eec2da85ad0f8e 0xc3c3e08371003e 0x114c09d43dd814e) (w 0x101403681270b9a 0x1f042d6860b00f2 0x1e8a036c0a7061e 0xdc41ee806d14aa)) (q (w 0x61400d406d8b5a 0xf74036875a87bb 0x1b600d879309ea 0x28404f85cb1991) (w 0x19245f781710e7a 0x2284053801f0f26 0x35a21eec1df0a66 0xca40b883dd17de))) (q (q (w 0x1b452e89ed09c6 0xdc43c980a71142 0x10162588c4887bb 0x15fc0a883ed1a62) (w 0x1f1c29983dd0f46 0x1c54324850b0f7a 0x6c52e832d0c16 0xdc4053879313da)) (q (w 0x32400f87bb00da 0x324053406d814e 0x1eec196840487bb 0x492203c0a7003e) (w 0xf9c14181270156 0x6f436486d10dae 0x15c42aa859d059e 0x34c41d18cbb02aa)))) (q (q (q (w 0xf740c2875b080e 0x1c54195832d13da 0x1f143f58e1b14ba 0x1eec3de87c700da) (w 0x1f2c00d850b003e 0x29c1b8860b1142 0xdc614d891480db 0x1b32203c0a30261)) (q (w 0x2a0c121811f18da 0x124c203875a8927 0x173406d83a700c2 0x26745e4860d0b3a) (w 0x142c3de87c71a62 0x1eec2da85b70036 0x1f045e2883f003e 0x1b41c280a7061e))) (q (q (w 0x173444c85248927 0x36f442d45878826 0x16dc3de87c70b3a 0x1d6a2e2c0a70b6a) (w 0x5dc2c38c61090a 0x1acc11987ef0bba 0x33844ce83b3111e 0x1ef43e384f50b8a)) (q (w 0x1eec2da85b70a16 0x1f2c5e2801b003e 0x1b41c280a71142 0x194419580a70192) (w 0x29c00f87bb0926 0x32645087cb0aea 0x2974196840507b9 0x324053801f0f76))))) (q (q (q (q (w 0x101c1fe8b5a87bb 0x166427187790146 0xe9c03083731976 0x1e54299838507e6) (w 0x6c28583dd1a62 0x1c544f687bd0f8e 0x1e4c06480a70c16 0x1e416043fd80da)) (q (w 0x1b2436b83fd0eb6 0x32ec0aa83a70b3a 0x27b41ee8d3107e6 0x297438a832b065a) (w 0x1ef43e3860b0192 0x6c285801f0f76 0x1e4c0368385014e 0x6840a588b28193))) (q (q (w 0x1e8c39e8bfd135e 0xe7c4a7807506e6 0x13d42948413074e 0xe3c6dc8395070a) (w 0x22843e5879300da 0x3243e6801b0cfa 0xe3c6dc8bf88297 0x1d6c27a80a300da)) (q (w 0x6c06487cd0296 0x1e8c2bf853e8583 0x1cf42188bef07b6 0xb041cf853306e6) (w 0x1e4c27a8525070a 0x1b4450838f1b72 0x28c00d80c90f9a 0x2442160c14b0eb6)))) (q (q (q (w 0xb044d788b301ae 0x28c27a85330a4a 0xe3c6dc814b0eb6 0x6c00f80c90f9a) (w 0x6ec62440a380da 0x153c2ef86550aaa 0x1f143f5806d070a 0x22843e580a31c36)) (q (w 0x326053801f0f76 0x12c469883ed19fd 0x1ef43e38bc50192 0x271427183290a16) (w 0x195418787c10036 0x1b41c2854f0bbe 0x28c70d87c50fd6 0x6e05388a10f96))) (q (q (w 0xb3c00d830d0f99 0x15542a785df0caa 0x28c3e287eb1c36 0x1eec053806d070a) (w 0x6e45087cb003e 0x7e0ac81411781 0x1b618c867b06b1 0x6a051c94b0035)) (q (w 0xc6400d40a78fce 0x52e1e889468193 0xcfc433894b1741 0xc3630d86688583) (w 0x184c14d832b05dd 0x289461182c4861f 0x27644a98d3c87bb 0x1016264899887fb))))))) (q (q (q (q (q (q (w 0x101e0a98b8913b1 0x223a249c14b111d 0x20fc32a83f91b02 0x171619f89d88b0f) (w 0x18164228a791779 0x6a30dc9910fed 0x27ac4e24631950a 0x199e14e89888c97)) (q (w 0x2a2111c4fd0445 0x320234fc10b01f2 0x299c59b46df81ce 0x77613681dc8dcf) (w 0x276c444811f03d5 0x336c1958113022a 0x2ef2136c1b511a6 0x182c626883f079e))) (q (q (w 0x6ec3bb8262879f 0x6ee196825b0b7a 0x2b3212dcaa314cd 0x9646e542638602) (w 0x1c9e16a82d318da 0x11ea39eca471d3d 0x10340b447438a0a 0x36f422b440d82da)) (q (w 0x1dc4585880e8eab 0x1de62cc8c648eb7 0x6a3c4c05505bd 0x8e415d47939652) (w 0x1dba3d1c30319c2 0x68c64247bb8066 0x1f06425801a8f7b 0x16aa3e1c6750b95)))) (q (q (q (w 0x22b42a087c586f6 0x6ac3e3c57d0a66 0x172c20786848f97 0x932207c21b16c2) (w 0x92e42085410496 0x2442126c21b0355 0x132c67b42ab8556 0x27ec24187d68f9b)) (q (w 0x1f9e2be89dc8f9f 0x12d422d84871aad 0x1f843e787e706e6 0x387c3ea89fb1146) (w 0x2eb23f3c57d0a66 0x19d43f387e311fe 0x1f843ea84b51b3e 0x27ec23f87cf1c3e))) (q (q (w 0x1fae0718d0a8fcf 0x86c1c183b50b95 0x1fbe29f8c470082 0x11c44ef852117cd) (w 0x325c420c8cd071e 0x14cc3e78ba71c3e 0x1f9c4fd847f0afa 0xad406e8cb68f9f)) (q (w 0x21162d58c468fcf 0x7343e9865f13c1 0x2e1c4f0465f8afa 0x21761fa886c8fa7) (w 0x6fa431c5790ba9 0x242c3e981510816 0x2e9c4eb86750cbe 0x1f4e3e7857d0a66))))) (q (q (q (q (w 0x170c67384e11d31 0x21de4f483b5077e 0x19fc4fd84870ec9 0x15e4517489193ae) (w 0x21dc0a8489986e6 0x4429988990abe 0x1eb403c86750cf6 0x19fc448857d131a)) (q (w 0x91c6f8487793ae 0x4443b8bad115a 0x22661bf801290ef 0x1f3a3c7c78f1031) (w 0x1f3c32f87d310ee 0x38bc2ad80a88cbf 0x1f4e33a8d9e8f9f 0x1d0a43bcb4b0e59))) (q (q (w 0x131400948a1871e 0x137c51448cf89aa 0x8f45ea48e38996 0x181e33f86069203) (w 0x36d2252c4a502b1 0x15041b983e10c7e 0x1e44ab818b115a 0x197c0ef844b058e)) (q (w 0x18fe2be85330c46 0x18fa481cc7f0ee1 0xaaa31fc9030af2 0x168c66f8aa5001e) (w 0x86c11285c3188e 0xed46fd400f8a66 0x14cc4ef85cb16ae 0x15f448d800f0557)))) (q (q (q (w 0x20dc225865f058e 0x3e15681df0c7e 0xed42908c3d06a9 0x14cc48d88a31b6a) (w 0x18fe17f85810896 0x1b7a303c4830c0d 0x27ec24387710c7e 0x36c441b86071036)) (q (w 0x2dba007c00f0f72 0x23341ca863f929a 0x15f430083170cf6 0x112c32f82c703be) (w 0x1cba481c00f0036 0x3c00d844b062e 0x1a4a007c9030f72 0x27746af863b006a))) (q (q (w 0x18ee2be85330c02 0x3ee15180fb0585 0x1f0a349c1010ee1 0x246c3e3845f0436) (w 0x10fc0a285330afa 0x19ec007880f08fe 0x11fc231400f93ae 0x4345a6472f887e)) (q (w 0x1f441ee47c78036 0x14cc2a088ad06f6 0x4c11e889a87bb 0x240e0508aae9137) (w 0x26321eec19f07b9 0x2d6a486c7630b02 0x265c486491b8a0e 0x250e4d18d2a921b)))))) (q (q (q (q (q (w 0x160448689cf0ec5 0x251e026800a921b 0xb424a5c6871689 0x251e14a82d3128e) (w 0x2f9a4c0c5991751 0x5443e1852108e2 0x228c3e98db5076a 0x16042998c7b1772)) (q (w 0x243430387650896 0x181e63f89fb1b62 0xb5a486cac50bb9 0xb1c09b82d30cce) (w 0x4dc18185368ccf 0x26261598537858e 0x26464de8d271375 0x147a4cbc6751841))) (q (q (w 0xaaa28fc38f0a0a 0x197c1638b730b86 0x86c3e542ab8afa 0x10fc22f85ca8f97) (w 0x260462387ef0436 0x17fc33a85d50b32 0x181c3ac85790846 0x2ee42d6857d0a66)) (q (w 0x21022ffcc7f1122 0x15f4303865f058e 0x11fc70f88911772 0xa3442a48418bfe) (w 0xd0c0b88a6106b6 0x17041ca898193b2 0xf7c60249998eae 0x2d5c006847b1b6a)))) (q (q (q (w 0x311a4ccc5331332 0x198c625821f07ca 0x11c423684fd16ae 0x210433a85bf1332) (w 0x197c16385ff08fe 0x2ee42be85330c0e 0xf9670f889118fe 0x23341ca83170c7d)) (q (w 0xf94236cc97131a 0x181c32f82c71c3e 0x25a423643e58afa 0x11b62be865f058e) (w 0x14cc4668a5713bd 0x4c66f45ff8b5a 0xaac32185a30c2e 0x17fc33d831f12ea))) (q (q (w 0x14cc303865f058e 0x4e4488bb90afa 0x388c5b38b4b06d5 0x17ec3c1843f0e5e) (w 0x2602155c57d0a66 0x1d5c1b5cb5708e2 0x4440b145ff8b82 0x36d41f485ff002a)) (q (w 0x19d4610865f058e 0x17044ec857d0a66 0x11b40098e211772 0x108c30387590af2) (w 0x31fc3ab83e50556 0x341b540159122 0x19d42e08c21002a 0xb1c23682ab0026))))) (q (q (q (q (w 0x15e421187570cbe 0x15f429986070eb2 0xf944488c7f1772 0x5622088ee8027) (w 0x22b2120c2411bdd 0x280c28c42ab935a 0x2fe33780be86d7 0xd3604f834d02dd)) (q (w 0xd340ac80931821 0x233c6d6836c87cb 0x172c13b80bc86db 0x646064441987a) (w 0x13546d684c50033 0x6600e801888db 0x2d0c310822503f1 0x36d415183b917a2))) (q (q (w 0xb1c46685330152 0x184469845ff8cbe 0x15f429982aa8c0f 0x16fc28188d48557) (w 0x6c1ee89fa8b7f 0x15043e882c487bb 0x17fc0d4803f0556 0xb1c466846f072a)) (q (w 0x325c29989fb0cbe 0x6c4eb867b0afa 0x6a2ffc9fb08fe 0x16046d883dd0c76) (w 0x167461f43dd8bfe 0x30aa2c0c2d30cce 0x35fc69045ff8b6a 0xb1c09b8b0715d6)))) (q (q (q (w 0x18862738b370e22 0x18ee26584df0031 0x131e26384d90031 0xb5226cc27702d1) (w 0x265a31fc2951312 0x147c480466388fe 0x1f2a28fc43f08fe 0x117c33185cb186e)) (q (w 0x147c299857d1772 0xf74156847f087e 0x93415546639c3e 0xf741568db50f86) (w 0x9362be85331c3e 0x15f4299845f186e 0x932333cc211772 0x111c1b784a71086))) (q (q (w 0x2ee470f879d0cce 0x24b45ab424d9842 0x387c32f82c70f6e 0x342be85330026) (w 0x1362126c24d186e 0x4fc1da87c30a42 0x129c45187231b6a 0x14cc70f8c7b14ea)) (q (w 0x32840b644d98afa 0xe3c23784710a42 0xd6a237c533119a 0xd0c53089d90482) (w 0x90633a85c10a0e 0x197c16384d908de 0x387c3ce83dd055a 0x198c126857d0a66)))))))) (q (q (q (q (q (q (q (w 0x2304220424d9772 0x182c48b88f888df 0x136c00e44d9801e 0x393200ec0d316ce) (w 0xab412040d381b6 0x9062be853307ba 0xf7415687ef0a81 0x11ba290c57d0a66)) (q (w 0xb1c466820f071e 0x15f42998e1f0cbe 0x218a237c2410a42 0x16642378745084a) (w 0x16b428582410a42 0x198c3c381df1772 0x3c47f852088df 0x902007c4b51772))) (q (q (w 0x77c237800f0022 0x3e5dc8663049a 0x445dc87d30481 0xa5407384b509b2) (w 0x4c1ee824d0cbe 0x2de2120c57d0a66 0x23040a8844108e2 0x36d41da83e9027e)) (q (w 0x30dc3e988a30152 0x387c12087ab094e 0x15f429986630a16 0xaaa007c00f1772) (w 0xa544518db5122e 0x39c2258e1f0cbe 0x15f4299801307ba 0xe3c5a88c8c8483)))) (q (q (q (w 0x27a46da800d16ae 0xbfc01f88ad0556 0xb1c4ab88490316 0x4c2258e1f0cbe) (w 0x9042be853307ba 0x7439940139412 0x10fc28f8b4b08be 0x28243c5880308fe)) (q (w 0x4e00985330afa 0x4a00ec17718c1 0xcb46c0400f801e 0x23c42ab86cc8027) (w 0xa5416381371bfe 0x17741e68cc48483 0x25cc6e7424d8bae 0x13fc6f542ab8e76))) (q (q (w 0x31a454a43cd888a 0xc5c00d43dd8f5e 0x9ec4e087b887d3 0x2ecc49b874b0e76) (w 0x19fc00787af0eea 0xbfc46281da8883 0xb7c36f847b00ba 0x2a14485801b0bee)) (q (w 0x300c1948bbd0f4a 0x288427184e709ca 0x1d6455b859d0b36 0x108c23f84870f56) (w 0x1ebc3d887a70ad6 0x11be22087ad001e 0x11043d6831f0f21 0x3c3d7856b0cf6))))) (q (q (q (q (w 0x16bc32a83290f6e 0x11bc238c00f0f5e 0x19042cc83dc894f 0x11043d6867b0632) (w 0x2eec00d4319801e 0x129c30485e10632 0x11fc3d5846f0f6e 0x191a18cc4870eb2)) (q (w 0xc64255831f1552 0x11bc3db867b0b5e 0x11043d684230ad6 0x39c218cc00f0f5e) (w 0x2ecc39d446f8b36 0x1ee433a877516ee 0x1eb424687590632 0x1ff2246c7ab0882))) (q (q (w 0x19d43ba848d09c6 0xd72246c3190f72 0x17c4482892504d6 0xd0c33a866b1786) (w 0x1dd418c87b90a0e 0x6c6a286de84d7 0x1d64246867504d6 0x1eb418c87b9090e)) (q (w 0x2a5c3db426b8882 0x9ae18c87b904d6 0x1a3c18cc6bb1b15 0x2d430e8a64891b) (w 0x2882253c6751556 0x1b4448e859b166a 0x129c3dc860b1956 0x1ebc3ba87b10f4e)))) (q (q (q (w 0xc0c17f873b001e 0x11043d686df0602 0x2f040f88a0c894f 0xbfc25387a50676) (w 0x11043d687750dbe 0xc5c53641f18e76 0xc5c67a8bc0894f 0x1ee400787af0eea)) (q (w 0x1366135801b1706 0xd545d8809d0b2d 0x13641508335057e 0x1cec0f8801b062e) (w 0x11043d6877502e6 0xcd613589f883e3 0x36c25a8ce508ed 0x4cc07880a900ae))) (q (q (w 0x1d641358335026a 0x7c622087ad03e2 0x7c422089a90f59 0xcd626d872e83e3) (w 0x1eba135c26b1705 0x1ee4305800f123e 0x7c60f887ab04d6 0x1664320860908e1)) (q (w 0x1ee400783dd063e 0x19ec22087ad04d6 0x2b920f8c1f10f6e 0x108c20a851509ca) (w 0xf761c089b884d7 0x11061a1850712f5 0x1eac238c10b11e9 0x11c226cc4ab096a)))))) (q (q (q (q (q (w 0x212400d451f89b6 0xd5218bc2ff062e 0x3504436452192a6 0x36c0188bc90182) (w 0xc5c29083d9003e 0x1ec43d3851f0f56 0x136428a80970eea 0xf24220871f0686)) (q (w 0x108c54b87b70aea 0x7e0f887b50f72 0x136400f89330e75 0x110438f8a970f6e) (w 0x16c609401f8f72 0x7c1a1850702e2 0x46c3dc850b03e2 0x136605c8d50803f))) (q (q (w 0x7c26c83430b8d 0x15d4230401f8f72 0x19b42d6827713b2 0x141c1a181710eea) (w 0x9de0f887b50f72 0x8b44a382511585 0x15140c581a71112 0x8ec2cc871f1132)) (q (w 0x2654315801b0c9a 0x17c4304884b08f6 0x12d413b85ed0bde 0x11043d58e0f068e) (w 0xd0c5fb85070172 0x2a5c3db87750f62 0x7e00f87590f72 0xfaa13bcae1180d)))) (q (q (q (w 0x1f3a1f5c7a50a0e 0x118626d8095149e 0x7e3dc801f07d5 0xfae03780e3024d) (w 0x16b42ba8c3b06b9 0x13ec33b83430cd6 0x1ed43dc801f0f5a 0x27646a1435d83e2)) (q (w 0x104c294846d0682 0x19dc3ba84fb06ba 0x7e3dc801f0f5a 0x14521a0ca190035) (w 0x13661f9835d89ce 0x176a28fc9610e3d 0x39c22abc5b715a6 0x1eac21f847b070a))) (q (q (w 0x108c28d859f096a 0x139427384e30aea 0x33406786f3166a 0x1ec459b812b0486) (w 0x672066c1250f4e 0x24c34280b700ae 0x10240b8457d8812 0xca432584e30b3f)) (q (w 0xe142a785df0caa 0x177e00f87af0b5e 0x57c068803d0e3d 0x168c04a854502c6) (w 0x1edc47b831f1aa2 0x108c28a84ab096a 0x115c28780cc81a3 0x139c1d988d91afe))))) (q (q (q (q (w 0x19c29980d109ca 0xe9c1b9837506ee 0x1ec41558423073e 0x7c43da801f0f4e) (w 0xe142ef838f072a 0x11bc645851481a3 0x1e9c5e2813b0846 0x34400f83850f62)) (q (w 0x192e18f87ce8c83 0x1edc1c783951c3a 0xe142ef82ab0c82 0x192a320c0d10f56) (w 0x177c15587b7072a 0x12ac06887ab070a 0x1dd419940d18c82 0xe1415586490a16))) (q (q (w 0x34431181f1003e 0x8f611e88f481a3 0x6a155c4eb0035 0x3fc00d410d821a) (w 0xcce27e8bce81ff 0x1284275c5051aa1 0xa8e151801a8943 0x44228bc4af0a2d)) (q (w 0x177e26888cf1b5a 0x19062db8acf0bb5 0xc04325c2970fcd 0x2902326c60b1346) (w 0x59464a465f8472 0x198e433828d0d0a 0x23dc0fa867d0a51 0x391a0fac4d709ea)))) (q (q (q (w 0x15fc6db4667885a 0x52c20f83a88e47 0x153433b82f48297 0xc86190801a85eb) (w 0x6a0d1c1a30035 0xaf400d4197832e 0x1d2e41d801a857b 0x6a15fc2bf0035)) (q (w 0x41c00d430b8616 0xb0e161801a820f 0x442162c2c50035 0x42400d4111855a) (w 0x3de07b801a8213 0x6a079c0f30035 0xa8400d41038206 0x67e0cf801a8543))) (q (q (w 0x6a0d2c1a50035 0xab40d541a98352 0x35e15680d68357 0x6a3abca110035) (w 0x289400d43238646 0x1e7653b801a8f23 0x6a3e1ca1d0035 0x20f400d47cb936e)) (q (w 0x1fbe586801a8fa7 0x6a41dcadd0035 0x281400d483d969e 0x210e5d8801a9083) (w 0x6a425cbf30035 0x225400d486397ca 0x1e6e3cd801a9123 0x6a44ac2ad1ab5))))))) (q (q (q (q (q (q (w 0x357c00d48a39ade 0x2306608801a915b 0x6a449c8930035 0x27f400d48cf9b56) (w 0xc96192801a91ab 0x6a477cc7d0035 0xc4400d48ff9c0a 0xc5618a801a8623)) (q (w 0x6a480cd550035 0x1c7400d44438886 0x2416493801a8e3b 0x6a31bc6370035) (w 0xab46004345868a 0x2476573801a922f 0x6a48fcaf50035 0x253400d410f821e))) (q (q (w 0x25365b7801a924f 0x6a4b4ca1b0035 0xa7c00d40338066 0x25d6642801a853f) (w 0x6a3ddc7bb0035 0x1b400d42c18582 0x3ee07d801a80db 0x21123dec7bd0035)) (q (w 0x1d0400d4845855a 0x25ee4c8801a8e83 0x6a1f2c3e50035 0x129c00d49819536) (w 0xab615685de894f 0x259a00dc7230035 0x942efc4590bd2 0x3c4024027804e)))) (q (q (q (w 0x121419947239016 0x19608a80648667 0x212e07f83e91095 0x20fc4c4c3f91a61) (w 0x221a4c8c60b0caa 0xe8c1d34887814e 0x299c093499787e6 0x269618b83589333)) (q (w 0x37c418d836106a9 0x17ec5f749ad8a66 0x330c1d349af8aea 0x3f402149b783da) (w 0x267465d89429377 0xfa41aa49bd8c16 0x63415d49c184f6 0x132426d8018939f))) (q (q (w 0x277619589da93af 0x1fca4efc0e31c21 0x175c53882e5159e 0x27b452e8ce11976) (w 0xb0a2ebc60b0e2a 0x85a3f9c2a10616 0x28a10bc47d087e 0x2062051c3e5069a)) (q (w 0x6fa1a6c80d186a 0xf9627a890b09a6 0x2ab45c089b30edd 0x1f842ba83e50f6e) (w 0x15ec4d943e59032 0x130c64d87a50eba 0x2f0410f877a89a7 0x15ec0f680770e8e))))) (q (q (q (q (w 0x1f5c3d683130f16 0xd52269c4d30f16 0x1f5c189877b0512 0x15d45c249b38f16) (w 0xc4c1ad828f0e7e 0x26cc261867d0efa 0x96413083e509a6 0xca4128832d04aa)) (q (w 0x10ec20b80d884b3 0x11641d2839f0962 0x1abc0bb40d988b6 0x13cc29543e58d12) (w 0x1d3c53d8aae89a7 0x147423d421f843e 0xf64438451d88ee 0xeda295c4f30a9a))) (q (q (w 0x358a1dbc0fd01e2 0xf1a2a6c09f0c76 0x105428a88718c82 0x15d445e83010276) (w 0x300a4d9c60b0846 0x3fc15f49e1977a 0x98446949eb8192 0x183c604425d84ba)) (q (w 0xcc24f7c62f18b2 0x176a10cc2190dd2 0xcc62bb827d04ba 0x16ca374c2a3057d) (w 0x21943b745b384fa 0x27de340835a90cb 0x302a439c43f10e5 0x1a424fdc43f08fa)))) (q (q (q (w 0x68c16149fd8096 0x69416141a38642 0x2816324801e9407 0x16c204809318a5) (w 0x361c06d817102c6 0x27b427180cd08f6 0xca45de82610f4a 0x12dc25587a70f62)) (q (w 0x1dd412889d9095e 0xecc369858704a3 0x1e9c3058afd096e 0x147a2c3c7b1095e) (w 0x37434888f5008a 0x1e8c3d280db01c6 0x12bc1d98587189a 0x10fc31784ab096e))) (q (q (w 0x182c57e87b10f4e 0x147e00f8c350f5a 0x25e42de82af1229 0x94441f8655019a) (w 0x182c57e87a70f62 0x1ec444789210606 0x2bf421f844b0f4e 0xc0c61a87ad0c16)) (q (w 0x9462728516819b 0x147c12887810199 0x33661a87ad003e 0x1e9c00f84b71365) (w 0x1952128cc350f5a 0x32ec44742af84ba 0x108c32084af0c52 0x1eb43d387b11366)))))) (q (q (q (q (q (w 0x15d4181860b186a 0x13aa128c01f04a2 0x9842ff44eb89fe 0x12bc28789ed107e) (w 0x3341288ce10c5e 0x30d43d6801f0c16 0x108c51340cd8f4e 0xa5c15a85751232)) (q (w 0x94661a87ad0602 0x38c1288c0f166d 0x18bc15a84ab096e 0x82c180829717f6) (w 0x1eb43d387b1019a 0x33600f860b186a 0x136c2648c151aa1 0x1d64240810108ca))) (q (q (w 0x4ca066c43f019a 0x334083c481020e 0x98626d8b5c84a3 0x138c2ba80d108f5) (w 0x18bc11d89c7107e 0x182c21f87b10276 0x1d6400f87930f4a 0x33461a87ad04a2)) (q (w 0x1c7c2758c2884a3 0x1fbc01d83e31c96 0x101412884ab02c6 0x10fc08683e90f3a) (w 0x2ed43db403b819a 0xc7c71740cd8076 0x1374238425189ba 0x1eda1f1c03b0f6e)))) (q (q (q (w 0x2b02264c03b064a 0x1dd458e84eb012a 0x15d4068831f09ba 0x30b43ac8c350f5a) (w 0x18f228bc03b0f6e 0x38244c58d1f09ca 0x25cc0b98b771266 0x15d43d387b10e76)) (q (w 0x156c38f80450a2e 0x1d6426e8c350f5a 0x1edc18f83e3185a 0x132406687b90076) (w 0xec0f887b48077 0x190c6e087a48077 0x19f426188910eb2 0x33601d87ab1936))) (q (q (w 0x1b121f1c5691529 0x3343d683e30b32 0x7c43da89c50c12 0xf8e00f8a210f6e) (w 0x2c6a264c5a31aa1 0x211c28bc88f1b7a 0x18a454085fe8a3f 0x16d44de851f15aa)) (q (w 0x27b411487a30b6e 0x130c3db451f81ce 0x1e9c3d886310a3e 0x15a601d87ab0eb2) (w 0x147c17f8e4f0f6d 0x1e9c3ba87b11092 0xec3d585690f4a 0x104c486451f8eb2))))) (q (q (q (q (w 0x191c29486570b32 0x161e066867d0c12 0x4ec2ee82331b79 0x109c359801c8b7b) (w 0x2d944ce85bd0766 0x27b4114832d0b6a 0x1ec42c387b7107e 0x13d44ea850b0f4e)) (q (w 0x7617f803b0f56 0x195c3db86090199 0x3343db45bd907e 0x161a31ec6090c16) (w 0x62467045878192 0x161c3db82290313 0xcb431e86530b6a 0x13d428f801d0b7a))) (q (q (w 0x1ee42b487a513aa 0x1d643d387b1140a 0x3c01d87ab167a 0x58a00ec3e30f5e) (w 0x21e228fc0910212 0xc7c23c84eb14d6 0x34428a84b50f6e 0x743d684910846)) (q (w 0xf8c3d7800f167a 0x763ac803b0f56 0x1dd464e8ba30f59 0x1ebc01d87ab003a) (w 0x16d448a44eb87c6 0x15a632283c50c12 0x223c119823111d5 0x17542ee85b504ba)))) (q (q (q (w 0x12b418f85690b32 0x1eb421187390a2a 0x1ec400f8c9b13aa 0xa5401d87ab0f4e) (w 0x222411b88b48ad3 0x12cc226844f0c0a 0x1eb421c84230a2a 0x1ec400f8c9b0ad2)) (q (w 0x1eac59e801d0f4e 0xf8c3d7800f0076 0x5422b4c4eb0f6e 0xe54116853903aa) (w 0x253415081a50c8a 0x3fc3e088d50c6e 0x1dd471080c91ba6 0xf8c3d7801d0a66))) (q (q (w 0x762b484eb0f6e 0x7c6f888530ba1 0x13ac3db801d0f4a 0x761f187af0eea) (w 0x12d43d389b30c61 0x1eac00787b5003e 0x241c0fc43e38076 0x7e61f185330ac2)) (q (w 0x2974701832d1855 0xf8c3d281f90b5a 0x7c27284e70276 0x138c3d387b7096a) (w 0x7e601d87ab003a 0x2b942cc83c91931 0x139c59e84231c92 0x743d3801f09ca))))))))) (q (q (q (q (q (q (q (q (w 0xf8e311803b0f6a 0x1c2c11a857518ed 0x150402083830792 0x3922275c5990a7e) (w 0x16b41f145698846 0xf8e0fc800f0a66 0x2c045ad82490921 0x1dd429f85410082)) (q (w 0x742998b4109c6 0xec007850b07c6 0x278c16887a48b0f 0x15a4149822d0ca2) (w 0x35444888617079a 0x161c2cc85a50b46 0x15841c781ad003e 0x1dd40fc83e30abe))) (q (q (w 0x3c3da8533003a 0x354430b80cc83f3 0x26744c443cd8b46 0xf343db8bc50bae) (w 0x1eb400e87a70f62 0xec3d58b3d0b32 0x26f21e6c01f001e 0xf8e5e285d70b6e)) (q (w 0xf322c3c4170ba9 0x157c1c7838503f2 0x18405d43cd8a66 0x2cf41cf83a5084e) (w 0x3c0ec826504de 0x157c1c285611682 0x12144b287588177 0x385c05d8631195a)))) (q (q (q (w 0x27a40c580411602 0xf3429f854106e6 0xec3d5801d09c6 0x14cc5a081f90f5a) (w 0x39c38788ec8177 0x9943bc80d884cb 0x8a450287b907c6 0x3c3d387b1167a)) (q (w 0xec3d5875901ce 0x172c10d884481b3 0x12142928401117e 0x364114866484cb) (w 0x39c5e487a70f62 0xec3d5801d0eb2 0x188c00f864904ca 0x1eb4299801d09c6))) (q (q (w 0x177a06cc0bb03f2 0x14fc2a083730316 0xbb42ea426581ce 0x39c5e482650b32) (w 0xec3d587a70f62 0xbb464d875885db 0x7406c87b7167a 0x7e43d6800f0a66)) (q (w 0x132206cc0bb0b5a 0xc4432386170b86 0x23bc064867d019a 0x7e43d685330eea) (w 0x23320fcc0d90176 0x2f9c2e542ed871e 0x1edc2d68a5d0652 0x138c01d864905da))))) (q (q (q (q (w 0x36431880bb003a 0x126205dc01f03f2 0x138c19d82df0ab2 0x7e605d801d01b3) (w 0x4240b18089164d 0xec3d581a9062e 0x2642176c7b70eb2 0x16744ce813b096a)) (q (w 0x8a43d387b1157a 0xec3d5860b1b02 0x1e9414d81890536 0x7452e83f903f2) (w 0x7c114860b1b02 0x1ec43d3803b0f56 0x82450586ce8623 0xb4c02681c10d82))) (q (q (w 0xa5418843a585a2 0x29746c083f9074a 0x1e9c3d882290c16 0xec3d58549003a) (w 0xc460fc87a5003e 0x1eb4161867d1bd9 0x1eac5e484e501b6 0xf36064801d0076)) (q (w 0x249a1f1c0c9057d 0x36c22c8cc1008a 0x19541fc83cd07c6 0xa4c2f185e9053a) (w 0x1eac05d801d0f62 0x7e43d2801f0076 0x30721e6c3110f6e 0x108c2738a6f1afa)))) (q (q (q (w 0x168c1c78d508933 0x19f406686471292 0xf8c06d84990f5a 0x743d387b11222) (w 0x1edc06485330a92 0xb4c02681ad0622 0x1e9400f83cd05a2 0x1eac05d856703f2)) (q (w 0x25d438f43cd8076 0x11d429c83950922 0xa8c448864508f6 0x3241e685f10bee) (w 0x3c00e84e30076 0xf3618887b70176 0x1264264c0e7128d 0xf241d2449991a6))) (q (q (w 0x36041c783f91aa2 0x18f430b89490caa 0x6b424c87ad019a 0xa5442f88d3009a) (w 0x1ec418887b7079a 0x159c2a4801d0f4e 0x7c01d87ab0176 0x1d62066c1f90f4a)) (q (w 0x1eac33e8c9b134a 0x1e52188c7a50076 0x222449f885106ee 0x313414a80c711e2) (w 0x1d640738182874b 0x10dc21d8b81074a 0x3134366817b17be 0x1ec418887b70bae)))))) (q (q (q (q (q (w 0x1e9401d87ab0f4e 0x189403182828623 0x10e423d8c2b070a 0xbb21d2c59d086e) (w 0xdbc1f481a912ea 0x17ac14982fb088e 0x14cc3ba8045074a 0x5b4324803b0f56)) (q (w 0xca4327831109c6 0x1b340bd86c90dae 0x159c3d385d70b3a 0x2ec3db801d0ca2) (w 0x334195832d0f62 0x152400f81f90f4a 0x1e5468c8bbc85db 0xf3621d8d36874b))) (q (q (w 0xbb41d283770d12 0x175c2ce86cd02f6 0x1e9c3d887b70452 0x1eac05d85670a92) (w 0x7432786510076 0x1e94066832b065a 0x227a176c01f03f2 0x19f4064835b04d2)) (q (w 0x1dd40b8831105da 0x2ec2b3854909c6 0x7432786510652 0x7c066832b065a) (w 0x2132176c1f90f4a 0x2b9436483750df6 0x15a463b8c2b046a 0x1eb421184e509ce)))) (q (q (q (w 0x1944196832b05da 0x7c0fc87a5019a 0x15243da80bb0ace 0x1eac3d387b1001e) (w 0x1ea05dc01d0076 0x48c01180ab0716 0x1a5422d8a39073e 0x1b2425983751562)) (q (w 0x31dc615823515ca 0x139c0f887b50ad2 0x1e9c3d8842309ca 0x16bc2b5803b0f56) (w 0x8d4364407b8f5e 0x107c38b85db0baa 0x1e9c3d88d3109d2 0x1eda066c5af0ad6))) (q (q (w 0x29044ce827b06ae 0x153c297853f0b32 0xdcc2c2856b0732 0x19541948495163e) (w 0x1eac3da801d093a 0x2ec3d785af0076 0x25fc473851683f3 0x176c2ea827b046a)) (q (w 0x127432a832903f2 0x1e9c3d880cd075a 0x1ec3d685af0ad6 0x1eac05d87af003a) (w 0x166429f407b8076 0x105c1b9852f0baa 0x161403d879515da 0x1ebc2d7856b003a))))) (q (q (q (q (w 0x1eba03dc1f10176 0x1bac3d240cd899e 0x33627180cd0656 0x8d63208a6f11a1) (w 0x1ebc2d7856b0846 0x8d62d7823485db 0xfc420f81f91a61 0x15ac3d387b1046a)) (q (w 0x1ec17687ad0f5e 0x7c400e80bb019a 0xdd420e839e803b 0x2b3c12988d080f7) (w 0x14fc58085408177 0x12b4259886c819b 0x7600e801e83f3 0x3072129c1a90585))) (q (q (w 0x36c42182ed808a 0xc4601d87ab0f62 0xd5e00e84ab1076 0x64c21c8375177d) (w 0x23b422b845b005a 0x6e455e439981ce 0x6e608a8c6d05ae 0x8443af8c0317b5)) (q (w 0x6e41f386e1060a 0x271c541819501ca 0x1ec41cc83570f4a 0x18bc11d82ff0f4e) (w 0x74255813b0c16 0x84601d87ab003e 0xd5e469804d10bd 0x12146128ba50265)))) (q (q (q (w 0xfb427882110eb2 0x135426287b71aa2 0x7a108c01d09ae 0x7425587a71366) (w 0x8443d681f10f6a 0x27a41ef84a4874b 0x6944338868875b 0x7c1f482c50c92)) (q (w 0x1dd43ac83a501fe 0xe96108862303e2 0x236c2f48a7f0e19 0x6e44578cc108aa) (w 0x1e940ca89c701be 0x8ec17f87b11076 0x1eac20a813b117a 0x10541cc83110076))) (q (q (w 0x1ec445e813b0476 0x743d584ab0f4e 0xe9410887ad0076 0x17cc5a3401f803e) (w 0x392413584eb00f6 0x1e9c3d785850b5e 0x7c28a84e509c6 0x1ee4211801d0956)) (q (w 0x1eb43da8b3d140a 0x65601d87ab0422 0x10ec02580e91119 0x1ec22d8a39109a) (w 0x1ee21183750e72 0x6b446980d90f49 0x16b4328855f0aca 0x14cc1c7807b04d6))))))) (q (q (q (q (q (q (w 0x7c459e81950a92 0x12ac3d384230a2a 0xec3d582110f5a 0x35441f68a050f72) (w 0x1edc00e84cb09be 0x31c60e40d9803e 0x8b40ea8584832b 0xa844a683830a7e)) (q (w 0x18e40d481a50bea 0x1dd43e182c50f82 0x105406c83110192 0x1ee401d82110f5a) (w 0x137c6a884ab140a 0x7c3db801d0996 0x3441c7871884d7 0x1c7c0d482c31d22))) (q (q (w 0x12443ce84a1184a 0x36418880c90eb2 0x8443d687b5082a 0x12ac50287b90076) (w 0x7426584df1aa2 0x7c4135801f0f6e 0x1784649861e803b 0x1864253401f8b5e)) (q (w 0x34621184bc8077 0x14a206ccb2f0aa9 0x1e1c71d41f189ae 0x9ae0088e3a8423) (w 0xc4645980d71221 0x621d2c4011c0d 0x7d43a243df8b46 0xabe19682ae83eb)))) (q (q (q (w 0x10c211ec10b0479 0xd221dcc3bf0772 0x32743b141d183a2 0xe7c01189fc8693) (w 0x249435243f18752 0x1cd45258dc48803 0x126625a8940883b 0x127608981150d05)) (q (w 0x24bc585804916fd 0x362c35a86bf093a 0xcb46268e5c8093 0x12965a487d48943) (w 0x12225ec3ad02c5 0x10345644049852a 0x13160cf801c881b 0x72265c67516e9))) (q (q (w 0x6a41624205840a 0x135608183e9099f 0x2a2081c103099d 0xb12267c4850f36) (w 0x3cc37444e987d2 0x1354267873309d7 0x33f409a44cf87d2 0x204440d85af09ab)) (q (w 0x121c5ec878f0996 0x15bc4f9454f801e 0x16f600d801c8ab3 0x170e2b7857b1022) (w 0xafa1a2c3450fad 0x62c6ea45cb8bea 0x15ec1f482c506aa 0x4bc0308081003a))))) (q (q (q (q (w 0x62c15e45d1902e 0x745a581ef0bee 0x177e0308081025a 0x30f432e81bf0579) (w 0x1e441ca8e570aca 0x7b453283928c2f 0x185c15e81ad0542 0xe4e00e827b002e)) (q (w 0x7bc0d680771675 0x741c9818b03d2 0x177c00d827b072a 0x170c1ac835504f6) (w 0xfa42a785d1102e 0xe4e15082bc8037 0x1dc0c5874714ca 0x9ec0da8e0103d2))) (q (q (w 0x221c00e41e98ade 0x20441f4835503d2 0x5c3e987d70036 0x206a00dc54f102e) (w 0x11ec27186611262 0x24042fb81ad00ba 0x29c1168197062a 0x5c040888706be)) (q (w 0xb4414987c080bb 0xca402e801d036a 0x18414081ee80bb 0x39ac097818b0e8e) (w 0x170c00b80ff119e 0x20442de854f102e 0x205c2e1801b00ba 0x4b423b405d8a9e)))) (q (q (q (w 0x159402f85f30b96 0x2cac00e40a7872a 0x13120f4c0610102 0x7a402f83850ab2) (w 0xa4c15e405f8316 0x35ec00e81b505a2 0x99c053881100be 0x174462827504e6)) (q (w 0x205c2e1801b0652 0x6c00b83450a9e 0x32d41f48107099e 0xfa43ab401b899e) (w 0x1c9415187c080bb 0xbfc340835e80bf 0x188c2fd850b117a 0x1e7439040a784f6))) (q (q (w 0x17402f80a7096a 0xd5202ec7410902 0x17400b83e90582 0x5e13d8741025a) (w 0x9ec00b83e91945 0x3fc27440178036 0x5c0f7818b00bb 0x742bd801d00c2)) (q (w 0x17e19087bc802f 0x29e00484d90869 0x5e00b80ff025d 0x19140b185a30135) (w 0x11ec27185150956 0x108c054812f00ae 0x18dc2fb81a9034a 0x23fc4f588d50f86)))))) (q (q (q (q (q (w 0xcc27b80c901fe 0xf8a083c01b002e 0x8b2079c0f30546 0x17c01c83551402) (w 0xa840548a650eae 0x3fc4f588d51cd6 0x3cc27b80c9020e 0x5e42580170066)) (q (w 0xce4078a1718ed 0x141454e8b2110f1 0x1f0c31b805302e2 0x1fe407f82c1025e) (w 0x5c081879901e6 0xd6415088a480a7 0x1a0402e87c106be 0xfa400d80530a16))) (q (q (w 0x6c24387408037 0x4bc02b81868037 0x1fe407f82bf0bee 0x6c265810309d6) (w 0x7200bc3e9002e 0x20400e401b991e 0x17653a801c80a7 0x14c402fc9f90151)) (q (w 0x26843f1408198ea 0x202079c0770ad6 0x3ca040c487001e 0x2094756801d1466) (w 0x3c0408b830ea6 0x33340544081890e 0x121c007853113f2 0x14c2040c08101e7)))) (q (q (q (w 0x339207fc487001e 0x4d40998a2b01b6 0x40e25a8487001e 0x4d44fc8b7d0119) (w 0x3c4e68810820f 0x16bc26a805e830f 0x20407f8103030e 0x29342ed405f890e)) (q (w 0x108c75680f3003a 0x3c41185af0f1e 0x208c2b5805f17b2 0x20602f800f17b2) (w 0x121c0408b83106d 0x203202fc05f17b2 0x20602f8bd918be 0x2f2c0798cfb020d))) (q (q (w 0x20408d88c70b5e 0x17c2fd87231d5a 0x7202fcc5f16ea 0x80400e40818b06) (w 0x3fe1728b1681e7 0x40e28284ff1919 0x3602083c48505e9 0x166c55b418784b2)) (q (w 0x15ac2ba882083d3 0x94e08482528403 0x3de09f80f702b9 0x99e27e85030031) (w 0x30741218ae9024d 0x2e6421d83750e0a 0x1e1422b845b1792 0x2cbc1d342738aea))))) (q (q (q (q (w 0x14542718cef0246 0x15d421187d50a36 0x8ec14b8a8c84eb 0x19040c582bb12ce) (w 0xdcc322860914be 0x166418f80e70fb6 0x19c0378552857f 0x15d422c8a390bc2)) (q (w 0x211c1748ae285eb 0x24ec382888f02f6 0x17742da85af0b6e 0xbd422682bf0ad2) (w 0x4dc0738a970fc6 0x12d425584230fb6 0xafe2ba84ad0966 0x24ac0e180510b25))) (q (q (w 0x22b43cb801d00f2 0x1bf4426837306ee 0x1c143ec86bd0d8e 0x17742da85af0e22) (w 0x108c3ed81370ad2 0x70e25684b30aea 0x67c0d488770b09 0x17b41b98a5f0a7e)) (q (w 0x70a0cfc6450bde 0x12ac3ef819f0b32 0x48c5b18af2833f 0x28e417a806700de) (w 0x3242c8879d033e 0x12cc25684a5057e 0x124413a84ab096a 0x142c3ed81370236)))) (q (q (q (w 0x67e3ea87df0aea 0x1f404e85971445 0x1df418f896f0e5a 0x1f450041c38492) (w 0x57c0ad8313076e 0x191213ac09502ce 0xc7c29042bf94be 0x141467b809504ea)) (q (w 0x70e0e188f70efa 0x9d60e184df0f99 0xba64a383571839 0x27ca17ac4dd11c5) (w 0x27a425e4315870a 0x256c22d82ff01b6 0xf8e0078c90868b 0x30920a4c2a90291))) (q (q (w 0x13d408142a98a0a 0x10d6085889a8207 0x26ea1b6cea706d9 0x121429544878106) (w 0x132e0078b58897b 0x1dea267c6150a69 0x445ad44d59c52 0x13a62b685b289b3)) (q (w 0x2ea203c5c5080d 0x16dc2ff40bb84ae 0xe46052839084af 0x2212013c0e5004d) (w 0x39c00544eb8012 0x22631180888017 0x721b3c3670c09 0xa2c00e42898512)))))))) (q (q (q (q (q (q (w 0x6660cc801c8517 0x720cbc1970039 0xa3c00e4285850a 0x13de2bf801c851f) (w 0x720f9c1f30039 0x21400e4087810e 0x1fe03f801c810b 0x720e2c1c50039)) (q (w 0x72400e41c7838e 0x73e0e7801c8393 0x720e6c1cd0039 0x68400e419b8336) (w 0x72e0e5801c8343 0x720fec1fd0039 0x80c00e41fb83f6 0x7660ef81d8803b))) (q (q (w 0x6aa0edc1df03b5 0x77c2c241ab83be 0x2360ef808c8407 0x6aa0efc5071639) (w 0x91e29f8543048e 0x3b2281c1cd0ac5 0x7144ec40cb8196 0xcec45c82df06aa)) (q (w 0x285409d4521858e 0x229c07781ec8a57 0xada077c2c7026e 0x14c60718127004a) (w 0x14d60438be10151 0x1c9a2a7c28f0a41 0x17c40ff4553893a 0x7fe556887d10fe)))) (q (q (q (w 0x68e2f881090345 0x146c28c84e70e21 0x1434320888e8aff 0x160e30584b709ce) (w 0x1616007805f0ecd 0x17bc2c8c40908f5 0x141c62d85b382e2 0x170e0e68a0e8b7b)) (q (w 0x2a822e5c43f0cb5 0x16c42c345d192a6 0x1bdc20b8e708b0f 0x19c12186910e0a) (w 0x19e433445b180de 0x174405445df8cd6 0xe40d545ff92c2 0x181627a8d748073))) (q (q (w 0x1f1a30bc29b15f1 0x1e24054461f898a 0x1ea43264637826a 0x18e6180800101c6) (w 0xad231ec4af079d 0xc0414b8bfb1cea 0x7f2327c6b70d92 0x3c4054465b8342)) (q (w 0x197609989f918ea 0x312a330cb191729 0x4d2260c4c1099a 0x72c16f466580a6) (w 0x12c02781268397 0x14cc0d0898e8cf3 0xdec19a468389ee 0x141471843358206))))) (q (q (q (q (w 0x1afe2cf84788d2b 0x7229ac1cd0a69 0x7616f82dd16aa 0x2a2360c0810c01) (w 0x5c409f81411bc2 0xac44446c582da 0xc04721402b805a 0x1b5e03f8b5e8d9f)) (q (w 0x323200ec01d01e5 0x16fc267888309fa 0x72a079c78b1bca 0xddc62e46e9867a) (w 0x8b40cb82048def 0x21820cbc1c700aa 0x133c26384fd07be 0x6d43b944c786d2))) (q (q (w 0x30742f28ae8899f 0x1e409384fd88ae 0x1704144822c8e1b 0x19a4335835b0c3a) (w 0x8b40cd895e8e1f 0x19ac30e80190b82 0x14cc0088669061a 0x41c1998018861b)) (q (w 0x65c0fe4107897a 0x24c145824e832f 0x66c2a043338336 0x21c05444bd8b4a) (w 0x67c3ae405380a6 0xfc2043c5fb0fae 0x1a8a1f8c0e108a6 0xca4264461d8466)))) (q (q (q (w 0x10e406883a88cd7 0x222422d8459004a 0xb1c09b80e90056 0x3a626281fa81a3) (w 0x1a8e6c585530d69 0x1cfa334cc330cd1 0x171c00c427584ea 0xdcc1a245098a12)) (q (w 0x125c1ce4345896a 0x138c5978dce873b 0x208a2e3cb7700ea 0x18a43c244118822) (w 0x260a38bcb990b0e 0x316c0b885ef0812 0x6f4427471989e6 0xa241428400837b))) (q (q (w 0x16f2200c35504f6 0xa1446045bd8686 0xfa41a183550512 0x4dc351471f8022) (w 0x255c4248295058e 0x2002390c0d10d47 0x1cce33b872d8022 0x290a035c06b13fd)) (q (w 0xa241428c77124a 0x222239cc35504f6 0xac51c80250046 0x9604280a88047) (w 0x55c0a986d707fa 0x3ae147835501d6 0x4920a9c49d1ac9 0x96e163813704b6)))))) (q (q (q (q (q (w 0x932199c5a50665 0x3672126c4b10c52 0x22ea39dc4b512b2 0x329447547418a5e) (w 0x623abc2050316 0x19c41b482231106 0xa3c1aa42238022 0x88e064822286d3)) (q (w 0x1d6604a83430a11 0x222436783031811 0xf6c217477391e2 0x24c06084a3049e) (w 0x124010891a8eeb 0x73429a801c8ef3 0x7627b85331062 0xb7a29aca970fc1))) (q (q (w 0x14d43bdc33d039a 0xf0c09a45358b7a 0xd5414481f3124a 0x15842af81c913b2) (w 0x17044ec84008393 0x14cc27b83430392 0x442ba80870846 0x7ce29a84b50b7a)) (q (w 0x75c144819903f9 0x2a427b88570b82 0x1ba45f08a630bea 0x7cc19e81cd0b86) (w 0x1f5a0ccc5bd0022 0x6662de81990ef6 0x4dc01184231b65 0x13dc2de41d7858e)))) (q (q (q (w 0x1d5c220805283e7 0xd0c39c435386a6 0x7cc283880106a6 0xd4e00881990aea) (w 0x16fc008863b1c41 0x1a8c3b743c38ce2 0x15d40118e81152e 0x1a921a9c3530332)) (q (w 0x182426489ef04aa 0xbfc4ca873b11d6 0x188c4a882950e72 0x108c64e84e30046) (w 0x75a200c4b50aea 0x234c1ab800b1d7e 0xca420045358aea 0x16f42a480110a6a))) (q (q (w 0xd4e1a98199096a 0xd541b4827b1d45 0x7242d685c113b2 0x15d41a184f70a66) (w 0x12443bc87648393 0xb1c09b83530392 0x152400885fb0332 0x15d439041998b7a)) (q (w 0xc320e4c76f1056 0x13cc2998e870686 0x7cc2de81990cee 0xf8448282c48333) (w 0x13142a08543007e 0x6640f9c53309ee 0x1fc51f41998b7a 0x21320e7c395039e))))) (q (q (w 0x1c1437986fd06f2 0x14c0a7812e861b 0xd0c220873902da 0xd4e00886491672) (w 0x200a186c4230619 0xd4e0cc857506a6 0xf40a087750459 0xf644ec8e4d02be)) (q (w 0x30405b842f013e 0x246c04880850946 0x171c3a2828f039e 0x16f400885fb0922) (w 0x66440183530ec6 0xb78aea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,2150098844208105591415719610859524),(4,548888),(5,3136225745947647451142),(7,2040039),(8,163),(9,69827176095791),(10,120411020501140),(11,1253428),(12,14631420108),(13,16711876648),(14,127005875183656),(15,972847345480556627),(17,468427691251900421),(18,657605269384118312),(19,382835107062423557),(21,37936842579973),(25,76775276002623161105023024),(27,120958896783493),(28,774709855079800873),(29,16980074548),(31,1044959372592316565),(33,7231862348606625349765),(35,2435240462846508867604),(36,252565460123102331798292733956),(41,84122438541352),(46,17114800168),(47,2039961),(49,57179302404103),(50,247720521171632135),(53,57179168186373),(54,139104932577332),(61,2109623167867633651079768047108149),(63,79723788034088),(64,16712015912),(66,79723788017704),(67,8265096208208641335350),(68,1067474067898998906),(69,14966071328),(70,648593671881523241),(81,77077212084469148891095092),(83,172884213733446484913037022741950045192216),(84,9798992004),(89,468418346275250181),(90,17114808569),(91,1148541064509857832),(92,2089167),(93,572014334193311791),(95,9408979025201693687970),(99,14647097636781151133702),(100,16980090932),(101,3099426816347825291268),(102,1062977070576058502),(104,37480611586218225022967813),(105,66498742345048310990667797),(106,68010120971497629306437765),(107,100067571884085),(108,8191327206726672637990),(116,792724803009544232),(117,8191210141726482243624),(118,3099161102320341663748),(119,2109578589331022365256837643780104),(121,9445881522747994800224),(123,120958896726068),(125,959370085729984564),(127,69826370838587),(129,14966947936),(131,17114603673),(132,10000310324),(134,14295408692),(135,959348643239198744),(136,7822104116319625445429),(155,1491011),(157,69827377856604),(162,139649050722388),(163,11602063187185955441226165068689803889889604198446),(164,16980074643),(165,563017030610558984),(168,9371990951566763475142),(169,163424709539183540252014993412),(170,57180980633648),(188,27112816739),(189,26643054691),(190,468412297619251205),(191,27381252195),(192,26106183779),(193,30238247649287),(194,15101116569),(195,4686031508154350305327),(196,21104029996754976821352744995218997294),(201,1315075283132653572),(202,982956431121395484359301439494),(203,574460399773021121163970379816),(205,11611185192),(206,126457864577158),(207,9150539923743008276505),(208,11074052136),(209,138000320208948),(210,11611185204),(212,11074052148),(213,774709854475821097),(220,262462028929455148593148272647),(221,4685941425712012869679),(222,3837386676579804037127),(223,14899790003),(224,10847144907794660253702),(225,9335043393280881598518),(226,100617059360808),(227,96218475716648),(228,623967723556314527025613676584),(229,104465886666792),(230,127005875298344),(231,127003324899368),(232,100617260753031),(234,1040455772629491847),(235,2109623167866268447882232192974854),(236,819750800901324841),(237,1035923583015108649),(238,1035932929870848134),(239,17114505414),(244,4686036001857164935245),(248,1153060607929073872),(249,127007820513320),(250,1139534415010627600),(251,7748100937551429574681),(252,311992930013231860344957812802),(253,792724804889280552),(254,1044931881714614312),(255,1148544913472209079),(256,16644882537),(257,136355080093737),(258,1044931881580167208),(260,26374619235),(263,16913375373),(264,139103322144852),(265,876598),(266,5704802357),(267,1013430877068894414),(268,4649056922773817245740),(270,563017579627978772),(271,9150364261369926058000),(272,14647012061239526465542),(273,140204712968244),(275,999914572977143816),(276,8389304397),(277,10268770437),(278,102266259734690),(279,272378849014286535341637959696),(282,572014334193565743),(286,14295875717),(287,3837359663229853573145),(288,2535563661880814667870792604524569),(289,1787965337627672585),(290,1040455223477944527),(291,8560307171478016008233),(292,122060555886739),(293,1044959369974988948),(294,20771297059781849042184216233573220396),(296,139102516289669),(297,103366039478324),(299,38388006958742391747002426),(300,4686031507602916499503),(301,14646962521644095184916),(302,61026586763311),(303,990904630581239962),(304,959379433189441681),(305,68725651234869),(306,8707908162154976944153),(307,17114587340),(309,2072801),(310,2576128494387962280986937770975257),(312,103914721648783),(313,2454434036463525772744501475090452),(314,9334980342886097666064),(315,3837283089940084023318),(316,68724845813801),(322,11879702568),(324,11879686184),(325,97318390079528),(327,11879456808),(328,9297848144166682435708),(335,139102516707380),(336,12550823988),(337,12013690932),(340,14497210503),(341,15101239348),(342,8302030241946846535733),(343,572024226576769071),(348,3394583748519789887508),(350,103366039732276),(351,9335115471768526487716),(352,105014233301044),(353,846774597487591476),(354,103365100077108),(364,12282380454),(372,262471096758649562139743133720),(374,4981098332045319979028),(376,10256668958399333072914),(377,140749770604689),(378,139103053660244),(379,1017934475219542164),(380,50583239294981),(381,9372081020809457844379),(382,8120721449),(389,12685107252),(390,17614380567318002875835043422228987908),(391,571990141984759834),(392,9335070438522575306805),(393,139100905914530),(394,7342272572326658105385),(395,103909553528857),(396,122104643975297196517171204),(400,12684992564),(401,1153060604707446836),(402,16980287540),(408,4464472384048028049449),(409,1139514071428767784),(410,136904164679776),(411,140200551743650),(416,103365099290645),(418,76170591731938091172896853),(419,17114579131),(420,7822104103122197266456),(421,71334445664062866655125668),(422,138546787385428),(423,463904850171043881),(427,34088551882759),(430,572010485164671055),(432,124257968726189),(434,69825968529475),(435,314468809981099632956199591980),(436,104466222293032),(437,20605184110272661353157096541172285472),(438,1013431426019287174),(439,950348591616016516),(440,2474706538617374567977445682012215),(444,1459212463857246212),(449,116561924366468),(454,1468229558850871302),(456,9371981939418498457735),(457,103366643712052),(459,126457663250566),(460,2150163224646857231062074145439769),(462,53882311630898),(464,972892974743158816),(465,69827377619015),(466,1044962122311278799),(470,76170591772478738989023380),(471,2150098843603716459575852614696964),(472,1013430327178862800),(473,15053020595190753755202),(475,923326994321678470),(476,14698553488),(477,999879938360868872),(478,932334193106534532),(480,68725584339004),(481,17114833127),(482,76473265944723366846775390),(483,2576175537620391169643820341477422),(485,11953958580309222031364),(486,549493036313665555),(487,21104029996758604189170456233704349749),(494,118761551200389),(495,139104127500494),(497,141303955308646),(498,29016654789597514235428868),(499,14942245541958624911366),(500,1548340),(501,29138736037893),(504,1012666387638228292889223798805),(505,69827377635407),(510,8117418661831949516936),(511,77380661420850669992739022),(514,120410818969748),(515,103914721648781),(516,15436669071),(518,104464813080720),(519,1144045708804202641),(520,126458937704550),(522,69825498677327),(524,15053020599039849799746),(525,436900846203306001),(526,45944494303102277114994712),(537,15034097808),(538,981903480318443653),(542,1751949738708197394),(544,2089107),(545,990910679572701236),(548,8117526774611486638104),(559,8560329705974465708239),(560,7859236316689785479313),(563,50583239761940),(566,15101305038),(567,97927603565752930164932678),(568,14765695109),(579,882795697186939013),(580,30238717452295),(581,15053034108739421585474),(582,1724168241020263210962497606565892),(583,2576173060229376662776970769694786),(585,20771662150581448055358514477337526316),(588,563009333559468052),(590,14351864157159685283844),(592,122106193817080500637327413),(593,932341889620869256),(594,9298113876332685008950),(595,16778747956),(606,1139538264241578024),(608,8302030245798761136152),(609,16980385975),(610,11073388584),(611,1153061709319676066),(612,382840056878374933),(613,9445881521099935301838),(615,4058752127206357917737),(617,1153061707440652495),(618,12282347692),(620,127008492945540),(628,56630217924649),(629,108099036648620036),(631,129757942677603),(635,15638257704),(636,123708951216273),(638,262474724200254255721521274900),(641,8560329705973257527336),(644,17114431678),(651,20771337580030681127386425495774412844),(654,141302345384134),(655,990895281846394932),(656,12282363944),(661,8338811117012159275100),(662,468430990793498671),(664,238718269719232517),(667,2535563662182935433296210846433284),(669,262474118076930293647676858374),(670,544961945942655001),(677,247711724743057416),(678,9334980331890646589583),(679,12282109992),(681,64636226576295624982354949887632809988),(683,572014333589585967),(684,4464575975086398824489),(685,120960574783635),(692,66527836340321),(696,4464607518426269147177),(697,463901000940683289),(702,1035937327514755217),(703,1010197459362789708318875598880),(704,309517049750045019376686645252),(705,172884213733463817585113272509252885757996),(706,16710942744),(707,59380608065615),(712,126458737082511),(713,88255421988844984502124548),(714,3837197513300155637768),(715,97317651882126),(719,126458736992446),(720,1639378441399271468),(725,138554371571884),(728,17614380537603512407500278220688867337),(729,138004146143422),(734,2089190),(738,12819341474),(739,972834700626436113),(740,69827377741903),(741,123709823819972),(744,8117504230224869556359),(745,126458736918711),(747,38388006954238243437871170),(748,3984965138266129244168),(751,77380661335267431517880482),(767,544758000260131582424323817604),(770,123706602176666),(771,314473948358581881094189711426),(774,68725852823612),(779,122106193754024059815288887),(781,16644776003),(782,57179973853229),(783,14294614056),(784,1416241615949085555483018233745566639902162969),(786,572025879132758064),(787,572013783833567273),(792,1499188),(794,1040435980145189009),(795,7969849224387309486212),(796,21104029996749233722629706918056370181),(797,16980353230),(798,21104029996758604189183967032586461237),(799,2535563660369472862852026797801476),(800,572024229865324591),(805,163426221249918931394223087622),(806,314474551345585506233505488902),(807,118781573940566444449562664),(813,1044931881714360360),(814,14497013913),(815,4686017986905208365093),(816,126458334429351),(817,990906280049918097),(818,118757524561960),(819,8302016734450324480084),(820,1153061707239325886),(821,860234261763366933),(828,39034340671495),(833,127007888285736),(834,936845491127328910),(835,1769950938648330244),(836,1787965337157812228),(837,140750106255527),(838,1751958533056086060),(839,1823994134176776196),(840,1842008532686258180),(841,1144031413340717080),(842,13893091473),(843,3837161484503136673830),(844,8707854109071898083461),(845,14899937363),(846,3186967),(847,14295408774),(848,3252503),(849,307041169413188315497984368644),(852,3837206520499544596488),(856,3318049),(857,3350817),(859,3219749),(860,3252517),(862,3350821),(863,126458737131710),(864,17181909032),(865,3252519),(866,999903582424940676),(867,3350823),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,68723436593172),(872,1819512527466643500),(873,1842030525603495980),(875,792713258406567976),(877,3350833),(879,4612122914324513988633),(881,3350845),(883,21103644608692608973194863281422131204),(885,15436857527),(886,3350847),(887,14499438108649850052614),(889,3252549),(890,3318085),(891,210470663084071397192095645702),(892,3187015),(894,3252551),(896,14794766178158820032578),(897,14942340130748496445506),(898,14610298737421724516418),(899,1787978535727161362),(900,1801489334609272850),(901,37480722203628425615786028),(902,2150192940648482862870703491981332),(903,633902377658510798995550650408),(904,123314344747336099095494722),(906,563017031013433421),(907,37782769249641989461745684),(908,140203169423550),(909,66527634972742),(910,70427898945374173921443892),(911,17113186344),(913,116556286443604),(914,1143994578694602878),(915,37480611392546948035944470),(916,83572547723273),(918,2097407),(919,136903963353284),(920,9372080965826292457557),(921,2089185),(923,1837535725022232626),(926,140750240538786),(928,127554355568739),(929,14094557382),(933,11610923060),(934,1787975236655292420),(938,20771337580031890126993015319470374932),(940,17113948301),(941,76774611649632621593542664),(943,33539064520742),(944,4563738641),(949,120960776315013),(953,309517048384945420577664040964),(954,67706782666919601755005064),(955,468430989786751023),(959,65289853454961072554352700),(960,68725986926624),(961,119311306784792),(966,1918569482702643314692),(967,138555176222816),(968,124807187562548),(969,14295687220),(970,57180980633668),(974,1204276),(975,1148555359436914863),(976,38085074302354262623354902),(977,572025875709927444),(980,2150098844208105591415721020260358),(985,46734747312133),(989,138546787024920),(991,1117012568181407864),(994,1135037412521058476),(996,8560289168079053160612),(997,465515023017551174867240558613),(999,990909028627521670),(1000,138554371571901),(1006,19663732835),(1011,163426221028544491710826356742),(1013,2150158270771006118239077379776518),(1015,120960574849076),(1016,901257829137447992368564854825),(1017,102815344263220),(1018,633902378396380561943999946914),(1022,140754602934434),(1028,130299107860551),(1034,684616420914790424),(1039,17114833116),(1044,990900232534524037),(1046,824228557777330270),(1048,1044962122311065735),(1052,936832844864520327),(1054,1153038058476961808),(1055,69827377741886),(1056,140748361179188),(1059,382838957635182617),(1060,382838957366747161),(1062,12027745566500336549956),(1064,172881056005563541084852520398541734068228),(1066,131401304367238),(1068,69827176489022),(1069,4686036002956072681524),(1070,38085074455495893152489538),(1071,34088551882774),(1073,1139548161390116916),(1074,9297843639466133823521),(1075,12819202210),(1077,141303955308668),(1078,38085074455495893286748226),(1079,12282380460),(1080,172884214057994752759626833398756293492794),(1081,123709555384473),(1082,17114530002),(1084,1139548159443837116),(1085,141295700902008),(1088,1787996129121157170),(1092,30240126828564),(1093,8191160604876943982695),(1095,262470492037476332793191841836),(1097,12617670708),(1098,8264825944947502260245),(1099,17181958320),(1100,119860593467525),(1102,468396903785209861),(1104,15503868111),(1105,684629065969598488),(1107,468400752277233669),(1108,414377898989232148),(1109,9297843613625530097688),(1111,69825498669118),(1112,14161469606),(1115,69825901346878),(1118,69827377725500),(1119,127558517137613),(1120,1148513574035144756),(1121,9482765988852080984242),(1122,12617900199),(1123,1157562007659987028),(1124,6493952053811352813704),(1125,563000534983155732),(1129,34088551882790),(1131,59378996977705),(1132,32039670540121858879045636),(1133,262471096758649569837196713990),(1134,262470492258846274375257702404),(1135,1135034664614461636),(1136,127008090267783),(1138,14967021765),(1139,12752126013),(1140,91812912316438),(1141,32989040255012),(1142,414377898519330841),(1144,32989040254996),(1145,108308070047826),(1146,120960574455941),(1147,2072795),(1148,8560307153885360767068),(1149,57181114777668),(1150,1139538264241840292),(1153,932341891499958408),(1154,130305819648052),(1156,6510329948),(1157,1499314),(1159,127558517030949),(1161,69822679752751),(1162,302088200514816231442559287346),(1163,9297843628468399939605),(1164,6510329888),(1165,1148544913069326468),(1166,1062973770631782452),(1167,1017926228882333748),(1168,6510313504),(1169,8338666968836586733647),(1171,10000318516),(1172,53331011903496),(1173,53331011903513),(1174,109407916859417),(1175,30240126844950),(1176,572014334193680422),(1177,53332488167441),(1178,26391030841369),(1179,17181311138),(1180,53332622442513),(1181,29140346839060),(1182,414377898519330836),(1185,20771662155538044358540889757403488302),(1186,436871705521209361),(1189,30830486412040401280090116),(1190,103364026220596),(1191,544979540074897433),(1192,16912310364),(1193,990889235673391244),(1194,105011884277870),(1195,382836208453320729),(1198,17114554581),(1200,14295687315),(1201,382843355278901268),(1203,382835108740366361),(1204,1139534963693428788),(1205,8707709976289488437393),(1206,8265069183311872639112),(1208,1139548159443697837),(1211,69825297104947),(1213,1153061703212212276),(1214,122105344938054601393897476),(1215,4575283464424686731308),(1216,990910679573217332),(1217,140202833756358),(1218,123708883878041),(1219,3910993502292410744876),(1222,16712007893),(1223,1044959372659425413),(1224,314474552821491685659863695422),(1225,22542538711057),(1226,563017030140862524),(1227,572025879132758024),(1228,119988322814681399993368580),(1229,17181941943),(1230,68726725238869),(1231,15101313237),(1233,68727664451629),(1235,113260906021007),(1236,68725986992160),(1237,563003285440167968),(1238,1040439278814290082),(1239,8120508433),(1240,21104030009140724628202379155176013868),(1242,22541666271252),(1243,589329282504320495348472946696),(1244,118761551593620),(1247,1121513413727461479),(1248,12751110193),(1249,57179302469649),(1250,69827176489054),(1251,38387305766268418042265644),(1252,53332421533776),(1253,122059885101191),(1254,2040033),(1255,270245117720600596),(1256,123709756735686),(1257,17114808545),(1258,69825297080375),(1259,14832804046),(1260,12685000866),(1261,21103644531929143198848045331077283846),(1262,21103644531930654356122563617545666566),(1263,238718270792998917),(1264,21104029996760417430271881292749922348),(1266,4058752127206894788649),(1267,122060086427783),(1268,14228693133),(1270,69827377872990),(1272,16711852229),(1274,1040455769877504071),(1275,76776087821557967850274992),(1276,14496768133),(1277,15101239444),(1281,846774598091571252),(1283,140750106149009),(1289,9335043388884110295188),(1291,1035944471051493460),(1295,127008492896391),(1296,69827377815646),(1299,66498778860198348804268053),(1301,126458334429321),(1302,1044950026273980580),(1304,127005875388551),(1305,1143993478645424169),(1306,999899734134243473),(1308,57181114761224),(1309,9298226489421435977940),(1314,14899667119),(1316,76472675504764283819761758),(1319,792725353370058887),(1320,139103322153108),(1321,16980582613),(1324,999896434928132238),(1325,1499302),(1326,69827377872958),(1330,102266460979345),(1331,14647012062339038109700),(1332,140754468946145),(1333,16846094534),(1335,57179973738535),(1336,68726725271643),(1337,7181500464),(1341,1116994974048518160),(1342,2435213424755130548228),(1345,34088551653395),(1347,544994385696464934),(1348,53332421550148),(1350,4575269945379467411500),(1351,12818825270),(1352,29139474259987),(1353,122058542555271),(1355,2089213),(1358,136354408792184),(1361,247727118711201797),(1363,138001528119399),(1366,14161526967),(1368,53332018831392),(1369,7181500496),(1370,22542136057878),(1371,572016533284118608),(1372,98531217785703121776091175),(1373,16912310332),(1374,3910984495093021786156),(1375,4612172457768168833068),(1377,4649056922774018572332),(1379,8389484636),(1381,14497210566),(1383,69827176046639),(1384,990904630581084305),(1386,69825297096763),(1387,9445876983410548113534),(1388,109408386940936),(1389,544974042382540825),(1391,1035946675645128852),(1394,307042379040141845761037533250),(1397,382828510462550021),(1399,138553431408764),(1400,572013781216206870),(1401,168797668150216573936684183442075429158916),(1403,17046528094),(1404,14905541229739265114162),(1405,120960574849172),(1406,572024229395554336),(1407,25389877416324768745963524),(1409,22542136057876),(1410,468427692124086289),(1411,247720521641435143),(1412,1783483730447704105),(1415,119688268305299409180672066),(1417,14496292935),(1418,572024229395554366),(1419,69826370846779),(1422,14899912902),(1424,1139547059999326328),(1425,9335115471767049961634),(1426,1117011468535513208),(1430,1117012568180719693),(1431,14899937351),(1432,936845489248256133),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1436,122609774608468),(1439,123159329734855),(1440,1071984270166999175),(1445,127008090243207),(1448,120409140920460),(1453,1040453574210109572),(1454,990904630581035153),(1455,792713258406576263),(1456,139654017458350),(1457,468427692862636064),(1460,307041169782294350802862006338),(1461,144296838723706290810476723457673614475268),(1462,1794264),(1464,5172564151737207253092909745405990),(1467,53332622385169),(1468,999912377309855878),(1469,7821901401551714566152),(1470,122060287320199),(1471,88859811125191751070040070),(1472,15101214873),(1473,17114800344),(1477,16980582616),(1479,127008694272147),(1480,122602056810576),(1481,124255820685381),(1484,6913015887),(1485,1022438075987951764),(1486,8191282214715562000518),(1489,127008693829785),(1493,10268844165),(1495,14497259718),(1497,17181196433),(1502,2576128490155799620174094440783916),(1504,855787295776981137),(1507,57179168251921),(1508,52232909922324),(1510,1116976830227726456),(1513,8117504230224869556360),(1514,990910679573217413),(1515,68725986992195),(1517,252559716987521837668862312452),(1518,990910677895028869),(1519,549493036112338997),(1520,12282282131),(1521,14899667098),(1526,8120967235),(1527,136346421501969),(1528,307041169708493863709275947074),(1530,441397847553171511),(1533,68723436593188),(1535,382836208453361669),(1537,69827377815614),(1540,32038674249289998237212676),(1545,1117015867789983896),(1546,14497235151),(1547,16711925973),(1548,113263389139078),(1549,972894631594926228),(1550,3911124121526621863942),(1551,126457663250599),(1554,122060287893639),(1555,8523669571),(1556,122059885240455),(1557,37782953658532082238308398),(1558,16980287641),(1559,103365905580194),(1561,16846143704),(1562,1843413),(1564,10268770325),(1566,139654017433777),(1568,56630218113032),(1572,4686035995257410584622),(1574,572025875844210733),(1575,468430992672546863),(1576,7010609481916931686408),(1577,8523341613642737115270),(1578,172884213733444008428458626167940841947182),(1580,563000534513369133),(1581,1148555359369806014),(1584,15089819494550314680345),(1585,1130524467044843668),(1587,121504558719036),(1589,123314270960358154520010800),(1591,161084896190480),(1593,436871705521192977),(1594,118759537975431),(1595,60480119644208),(1596,140754468946125),(1603,990895283725615249),(1604,12752224305),(1613,16980385945),(1614,68725987065941),(1619,1139532215585275928),(1621,572013781216305199),(1622,14899937427),(1623,262472306053435592238002880532),(1624,999917874800918663),(1625,262472305979671137239970709570),(1627,163426221028544491710826299398),(1632,32039855016569794759639046),(1635,9335178522162437144738),(1642,37480722203628425146023980),(1643,141304223744096),(1645,463901001746030614),(1648,69827377856572),(1654,3837138962656239214599),(1656,972829752489058324),(1657,8191327261701783756825),(1658,105011884302439),(1661,122604070346862),(1664,1035949974583099582),(1665,123709958037702),(1670,9298172442926566744188),(1671,1787985132394176518),(1672,572024229798355023),(1674,123709823819984),(1675,15101239504),(1676,68725584339012),(1677,69825498570814),(1678,382819713698390024),(1679,468427692728123400),(1682,468418346275381273),(1684,68726724976693),(1686,222657547345936),(1687,32040076255883895471611920),(1688,32040076422541273222185026),(1690,572014332650053680),(1692,60480119504941),(1695,3837350653281953980441),(1700,17181196337),(1705,1008890439170834528),(1710,1153061707776245950),(1713,9335043388883439091857),(1715,418881500093194260),(1717,727939572995847766944275300358),(1718,53331011903495),(1727,15089819494548301324294),(1728,69827176153135),(1730,689132113828118596),(1731,999899734268543138),(1732,15089720408761308700718),(1733,88254721026087579625398276),(1734,12616982577),(1735,846737210065158207),(1736,57180846399558),(1738,9371990951566763212966),(1745,9150598490336890331256),(1747,1153060607593136290),(1754,9298203972522206658692),(1758,2535563671855448907461402672087084),(1760,851227062508625945),(1763,837764099563724943),(1765,4575269945379467411493),(1766,4575269946479180365861),(1769,1153060607593250978),(1773,860244157368016937),(1775,382835108136296470),(1780,74961518311344329976873080),(1784,127005875339426),(1786,572016533216559145),(1788,127005875388591),(1790,60479649480745),(1791,562979093835259945),(1792,4464575966839121977352),(1793,69826370822199),(1796,17593863929873),(1797,138001461469350),(1798,495453137709432877),(1799,14899962046),(1802,972861642084851845),(1804,15235268791),(1810,77380587498733948458254481),(1811,1153060605042016272),(1813,32439150084116),(1814,15503646892),(1816,122059683774609),(1817,932349588282679432),(1818,1139534964834541732),(1819,57179973722149),(1820,140754468700322),(1822,76775312959219435050483878),(1828,66527836340304),(1829,119861063303365),(1830,66498742345049960996716628),(1832,43985028849689),(1833,3099161103420054618116),(1834,571987392802971689),(1839,671089673543819281),(1840,1040435979809603719),(1842,9445579712296412626993),(1843,108311090102369),(1844,1040434880297844881),(1845,84122572824711),(1846,238713322386694149),(1847,262470492037476332791513939984),(1849,1130534363857469606),(1851,15089733919008555704326),(1853,4686017989657678422053),(1855,5111704550177276009935982604419208),(1856,7181500513),(1862,2535571091334512887541831674511366),(1863,1010196854899879905402200621122),(1864,122060287819955),(1872,123154966773841),(1880,1013431976446304464),(1885,495453140528062471),(1888,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612479 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274c44b87f50e1d 0x4433b84fb0686 0x2dc1a9c5bd0333 0x10061c58d6c816f) (w 0x336c200802309d5 0x9bc0ed44fb8aee 0x2a40d3848684df 0x5c404f809d045a)) (q (w 0x1cfc5478441068e 0x443248345135e 0x2dc54b87e10fae 0xd142718c9c868b) (w 0xd163eb8a970fc2 0x121e31d8d531ac5 0xe9a0ffc33d03fd 0xcf620b80690712))) (q (q (w 0xd140ffc50703fd 0x276473f43458b7a 0xa44532809f0262 0x36c4d787510eb2) (w 0x110405b801111e2 0x24a429989f48523 0x22240f081e31bfa 0x234c1ab800b035a)) (q (w 0xe2630e8ac28017 0x2c1c483470521 0xd0c0b884230662 0x16f43248a971056) (w 0x2e1a280b70aee 0xa46180860f1329 0x864275827d19d9 0xa441d788d3125e)))) (q (q (q (w 0x37fc25a8ac71d82 0x15dc10a86490016 0xd145ff82950236 0x335c079400b816e) (w 0x98c36640f38c92 0xd1610a8ec10d12 0xdfc04181a70085 0x2741168d530152)) (q (w 0x14244d78747013e 0xd0c1a381710882 0x141c05b80110016 0x19b42ae82d88017) (w 0x11e423a85ef0bee 0x141c2fd8491010e 0x2c2de8649151e 0xd0c1a38bc08087))) (q (q (w 0x212463982ff0ea2 0x2a5c3b7891715de 0x2c02180110c92 0x9f46fe437f816e) (w 0x234c10c825d0a13 0x37fc5638ec1075e 0x19241bf84b50522 0x10c5ff8295042a)) (q (w 0x44c29b437f816e 0x9ec29acddf126a 0x3cc40c834306aa 0x204c3b2884905fe) (w 0x2c0218bff06fe 0x1a6a005c5bd016e 0x1ccc00540438a0e 0x14d45338b088017))))) (q (q (q (q (w 0x3ce16381371bbe 0x88a1bfc00b002d 0x124467945358016 0x316c2f785379032) (w 0x192440a85fb0686 0x14d405b837f0016 0x14d6324853515de 0x17dc12943c38786)) (q (w 0x4424885371236 0x1f8418b85070ede 0x14d41e1876f0c62 0x2dc00585fb06fe) (w 0x2c318808684a7 0x187455e43c386fe 0x13a41a18b710ebe 0x15dc3b381b50846))) (q (q (w 0x21b229ac4b5158e 0x12645e4859b1a7e 0x2b1c16381370aee 0x217224cc4b50a2a) (w 0xe24114892b0782 0x474072858104ee 0x15dc32485150932 0x12d456382c7026e)) (q (w 0xdfc4d483c30a6a 0x108c05b800b04a6 0x2e4c4ce42778a0e 0x248c43643c39a32) (w 0x124448d81a90786 0x4432485fb0452 0x2f5c29980b70aee 0x9dc1bf8515158e)))) (q (q (q (w 0x108c12984b50016 0x1266248847484ef 0x17ec1a18c5b0bde 0x230229ac00b002e) (w 0x2994598874b013e 0x50c0a084e107b2 0x4243a380a30a3e 0x17ec248891b135e)) (q (w 0xfa431180b70022 0x9dc29a837f0016 0x249c0ac425384a6 0x94e283825284ef) (w 0x280a1bfc79f1739 0xd0c2ef43218642 0x14d63c8803e87b3 0x14de41180791c01))) (q (q (w 0x94c2aec3430e31 0x1706493894c8b7f 0x68c05483951305 0xf643ce89d30bde) (w 0x94c2df84f30cee 0x25aa005c0110016 0x94e06481a50b4a 0x16fe58383e71605)) (q (w 0x24aa2e0c3e90b81 0x1d8c4018491165e 0x69c04187748b87 0x2764532822d0152) (w 0x27404f83470882 0x1d140d3c34302e2 0x192459c8011135e 0x170a1a3c0b70016)))))) (q (q (q (q (q (w 0x2dc1a38b390bf6 0x164a005c6490016 0x227424e811f0d6a 0x2e399800a816f) (w 0x28a08fc9f90c6d 0x9ba051c5010286 0x1640ed434780b2 0x140600b875c80b3)) (q (w 0x177e14e80c505a9 0x234c1488ec1075d 0x12d44a882c7026e 0xa546ff46378c46) (w 0x18bc11d862a8cdb 0x19c64cc86cc8477 0x1b5a012c07f0049 0x8f400c80a9012a))) (q (q (w 0xd0c2cf81de847b 0x15c07441df8016 0x2a2074c397183e 0xd5c0eb439788e2) (w 0x11ea34dca8311a6 0x1a96005843f071e 0x2a4085837d18c5 0x1e7c4ec437d8882)) (q (w 0x42c04b837d02c6 0x257422080190152 0x10fc3528a1f13ae 0x77e008800b03be) (w 0xdf613d806103f5 0x24ba1b5c36b0a35 0x287c1cb46a594ce 0x166427785ea8dd3)))) (q (q (q (w 0x34a40c581910196 0x2fec367860f052e 0x77e28381de8197 0x2bea082c1050151) (w 0x2a9c25444ef9c96 0x50c70788371046 0x146c27184ab11ee 0x77c22284231232)) (q (w 0x12d46a480328953 0x188c34084230a36 0x183e008850b0bf6 0x2de2254c1df0952) (w 0x50c50f8e0f0cc6 0x246428d84e30956 0x4422283bf0846 0x142c1df842f0952))) (q (q (w 0x3c407e8724877f 0x1841dd8052885f 0x165c464816a8777 0x2a41c880a50866) (w 0x924029812f01fa 0x146c25584e30a16 0x440ef89190846 0x24640fc851a8953)) (q (w 0x7e60ef882f0846 0x17d423d840b0ac9 0xe3c0e682dd1162 0x77c0fc880e8817) (w 0x16b427b855e83f3 0x12cc23d8ae50be6 0x12542718423096a 0x19443638d6a8abf))))) (q (q (q (q (w 0x12c2b486ff0b6e 0x364468f83d5109a 0x2452387c42307a2 0x10dc3878bf10c16) (w 0x157c3ea829508f6 0x138c24a8e8103f2 0xe3c20589190a36 0xfb400484a90a92)) (q (w 0x123c3b341f98846 0x77c3b884230012 0x13dc0d087c88817 0xe3c5ad884d06e6) (w 0x2cdc37e840b0a92 0x138c24a84b50966 0x1dc424889190a36 0x108c0fc87630ed2))) (q (q (w 0x2428581df0bf6 0xefc00c801107da 0xfb447b801883f3 0x26ac256886d106e) (w 0x108c49089191562 0x3a040ef87ff101e 0x90c0c98a90877f 0x2cdc35e80270c3a)) (q (w 0x2ac42bf812b008e 0x24645f6842301ce 0x89c033864c804f 0x203430589a30b06) (w 0x2fb4211844511ee 0x248448c849509c6 0x171c1414445804e 0x15a469c848b0db6)))) (q (q (q (w 0xcc4028a170176 0x24845f6842303be 0xce013891909ce 0x64019838f08f1) (w 0x124448c84e3088a 0x3a0428585fb0236 0x1f8a0fcc1f9077e 0x1af40c988890a42)) (q (w 0x175469c85a10e56 0xfe413d837708a6 0xf24436815516c6 0x146c25a84ad105e) (w 0x203c48c81df0846 0xefe00481f903be 0x1f64222c33b0395 0x64a245c423091e))) (q (q (w 0x12a647888890c3a 0x4bc1db848b0046 0x92402984230792 0x1141db448b8022) (w 0x2be414c812f0d22 0x21341bb844d15ca 0x924029848b0a92 0x1ae459a84ab09c6)) (q (w 0xfc425a8b370dfa 0x13941d984230a36 0x2448c84e70792 0x14cc47e444d8022) (w 0x25c0b1803d09ee 0x1dbc205831f16b6 0x17ec25a844d0922 0x139427384e30a16))))))) (q (q (q (q (q (q (w 0x3a04211851b0956 0x7e41e483bf1232 0x23c43ea40978022 0x183c097801d01b6) (w 0x268c2c180530602 0x1d8c25f82490c16 0x3a043658713012e 0x138c27384e50956)) (q (w 0x108c1df89190a36 0x240fc83c903be 0x13dc29984bc803b 0x168c04f84091646) (w 0x5543a9827b12da 0x20dc030807508f2 0x39c4d5812b10da 0xf241da81df101e))) (q (q (w 0x17ec08d849103f2 0x2fb42118e810a16 0x248424a84ab09c6 0x186008801d1232) (w 0x15245ad80210619 0x184019802709ce 0x246449084e3092a 0x12440fc83c917da)) (q (w 0x3a0428585fb0236 0x2a200ec011003a 0x66c127402781fa 0x22246e588f08067) (w 0x4bc222842e80c3 0xbb421740978776 0x4fc029812f01b6 0x1f8c174832902da)))) (q (q (q (w 0x1dc4271882f012e 0xccc617409783be 0x2ac3408753063e 0xfd413d83a7126e) (w 0x142c2fd809702aa 0x44288850f03be 0xa142178a12812f 0x4429084450512)) (q (w 0x1af41f884a883f3 0x12d406884230e22 0x2642d4824e8493 0x266008831f185e) (w 0x8b42dc82e31519 0x9ec144828518ee 0x222430e818b0132 0xc36008842311e2))) (q (q (w 0xc3406d84531b09 0x1f8c12483ed0032 0x12d441b88f703f2 0x77c211882f0956) (w 0x1dc404b84230a2a 0x1cfa04bc00903be 0x2a20e1c7e10386 0xb6c15380530456)) (q (w 0x11405441cb8396 0x36c07880fd183a 0x13dc2d68b4083f3 0x123c3ec8ae50a66) (w 0x9e07880268457 0x574124c13f00a5 0x12d411542db825e 0x176a115c4b3095a))))) (q (q (q (q (w 0x16d46c7430d9912 0xb6c013822b1a36 0x12d425587e1063e 0x72e19d81ca804f) (w 0x25c2898009004e 0x8dc1834027803a 0x1b8c1f888f11112 0x2ac2298a388457)) (q (w 0xcb42ed822f00c2 0x12d42898d1b0b6a 0x19621dfc50f13aa 0x184205c32d04ba) (w 0x8ac1df8710888b 0x2401383bf93aa 0x143c57b84b50a26 0x9e00e809703be))) (q (q (w 0x138c28883bb025d 0x105410981f91212 0xdd451c43bb812e 0x176c1178bbd0156) (w 0x2ae195832d1a72 0xca4097824902d9 0x10540fc84e305d2 0x3a0404b83bb1212)) (q (w 0x1352013c01d004e 0xd540fcc289050a 0xefc124c75d0676 0x143c25a876f063e) (w 0xeee3b480090a26 0xbfc18f88bd0edd 0xba432880aa877f 0x24211851509ca)))) (q (q (q (w 0xeec1df8249082a 0x7404b80270ed2 0xc7c06d82da804f 0x1944186409780c2) (w 0x153c3f140ab8652 0x2b5442342498ea6 0x18744bb82b485d3 0x1c44376888f065e)) (q (w 0x12cc256821501ce 0x16d4186c55705d2 0xba42ab822f0777 0x22a411b839885d3) (w 0xba21ccc41511da 0x92410985130a1e 0x77c00e802702e6 0x77c10982490732))) (q (q (w 0x854073801d02e6 0xddc35142e9804e 0x12d439381210752 0x255c42482950a26) (w 0x3b0437b845a8733 0x2bdc1cc43bf842a 0x60c11b83bf0a1e 0x77c174884912ae)) (q (w 0x9e01380e7003a 0x143c25a89d50889 0x201c04b880c85d3 0x12bc2e483ce812f) (w 0x143c4ea840b012e 0x203c3f288070956 0x1b1c39b409783be 0x16bc0eb81c1019e)))))) (q (q (q (q (q (w 0x29bc14a86131c06 0x33c7298060819f 0xd5c42f88d314de 0x203418f80230156) (w 0xabc61540cf900e 0x33c305813b04c6 0x10543f2851109ca 0x72c3ea80971212)) (q (w 0x9c407801d0ec6 0xc7c069409783be 0x18f4403880d00c2 0x8bc50b85b5039e) (w 0x12ac3a287e5100e 0x77c407840b13aa 0x14843ea85130a1e 0x33e0b98745051e))) (q (q (w 0xcac069c5af0d35 0x194406941c19c06 0x176c489822e81a7 0x1444069c1c101a6) (w 0xa3c29087d5100e 0x77c40781730e8a 0x9c04b80cf1212 0x296a00ec575003a)) (q (w 0x5042064027839a 0xa3c1428d95045a 0xc7c25e8c2f10ce 0x28d204bc0110a66) (w 0xfc422c40cf8a0a 0x1c446c83b308aa 0xe7c1d483c9070e 0x72e1b983831512)))) (q (q (q (w 0xd440498a4f03b5 0x386443782dd0672 0x72c12381d78bea 0x76e00882f31756) (w 0x29f42f9890f1521 0xe141b9837708ee 0x377c4958e51045f 0x142c0ed87710922)) (q (w 0x108c2fd820305fa 0x26bc3a988250802 0x77c00e82130fc6 0x14fc02081ca83b7) (w 0x12b424f40418a82 0x184c58b82eb09ca 0xddc4bf870b11b2 0x15440f283a906ea))) (q (q (w 0x1664020852f1732 0x13a46fe85691a72 0x108c17e84010b5e 0x62c06d89628083) (w 0xe0c26f88fd16ba 0x2eac0eb824706e6 0x72e008831f05e6 0x24ac728804f045d)) (q (w 0x72c24887671bbe 0x2fbc02087490fb2 0xbf428585fb0846 0x62020c213003a) (w 0x168c2d288f7019e 0x741018040819f 0x33a020c1db0bf6 0xbcc3a840cf8022))))) (q (q (q (q (w 0x1f8434081cb935e 0x740ef850b0082 0x3272020c0110bf6 0x75e305842310e2) (w 0x12d4148813b082a 0xbf40ed804103cb 0x3fc5464041803a 0x58c518842e83b7)) (q (w 0x24f415b84ab0526 0x1694049824f0316 0x1d4c18f8df1051a 0x440ef85fb17de) (w 0x111c15388c2845f 0x39ac049872502c6 0xc7c6f882f31756 0x1d4c299822f01b6))) (q (q (w 0x440ef85fb17de 0x29f40c58a90845f 0xdcc1bb80cf0a8a 0x377c4958e51009e) (w 0x2fbc3a9822f0ee2 0x108c3f182fd0bf6 0x1cf2117c53303be 0x142c2fd8681151e)) (q (w 0x8bc00881df0fc6 0x15a2117c041003a 0x1acc1d942479492 0x1ec4578e6e849f) (w 0x38c425583290a36 0x9d40e183ed0a0a 0x17ec043819f0e7e 0x84c00e82fd0a16)))) (q (q (q (w 0x108c11780410a92 0x139473741c38c46 0x105428d851500f6 0x242a13ac4230a92) (w 0x37c4148c9710be2 0x9d4255831f05bb 0x70c10982fd0236 0x10400e822f135e)) (q (w 0x13c0ca42eb8022 0x9d459b8ddf1256 0x9d620a851500f6 0xbce19d831f0c69) (w 0x2c0c28783bb048d 0x12ac179873501ce 0x108c4d78213063e 0xbf40e182eb04ea))) (q (q (w 0x26bc02085490426 0x10600e822f0846 0x7943f080110395 0x77c2fd80410d02) (w 0x8bc00e82fd0a16 0x70e00882dc8083 0x27a417b8039057d 0xe632281630bda)) (q (w 0xad415b818d060d 0x17741fb870a8397 0x78c0f089291bfa 0x2224030861d0ebe) (w 0x786211833111e2 0xe447d88090e21 0x78406d845307e2 0x12cc25684ab05fa)))))))) (q (q (q (q (q (q (q (w 0x12d441b831f0846 0x74740804103be 0xd5c46c8914845f 0x184c1958afd069e) (w 0x2ffc14a806105d2 0x395425984ad096a 0x1cac3f8871084eb 0x12d421188fb0456)) (q (w 0x14140b8422b8966 0x358c04f8b5d0032 0xcac11542dd91ee 0x8bc13a84c908a6) (w 0x10400e82fd1d02 0x2f241ba81e08457 0x786211851508b6 0xca40b88e310a99))) (q (q (w 0x20dc0f080db0992 0x138c4d78753105e 0x440ef84230a2a 0x19b410c8636845f) (w 0x108c198822f04c6 0x8be0ef882f17fe 0x194457284fb00f5 0x3b040f080e70992)) (q (w 0x108c28a84e5082a 0x4ec13181d680f7 0xb7203dc41500f6 0x1a5431d41d78022) (w 0x3a0403d41d783ae 0x8ac03dc2fd045e 0x75a020c041003a 0x16dc28441e1863e)))) (q (q (q (w 0xad46e682b68457 0x6b413f8696845f 0xa4c14b82d9130e 0x8ac3ea8807045e) (w 0x740ef8041101e 0x79c7158a8c84eb 0x17740348071000e 0xf441ea8a3911ae)) (q (w 0x9d44578d1b17e2 0x108c40382fd0c46 0x77c020880f0456 0x17244474007803a) (w 0x12dc25786cf0b06 0xbf4003880d0f46 0x104407822b100e 0x1d12003c01d03be))) (q (q (w 0x1f544d78039019e 0x12ac020831f003a 0x1cf2003c00701b6 0x1c34081e78676) (w 0x1f540ef850b0bf6 0x99a003c0110082 0x2fc337861518f2 0x99e61387ec817f)) (q (w 0x9d62738c610e21 0x2fa16ec5f10c89 0x24e43a740bf8022 0xe3437786fa85d3) (w 0xbde2b5876685d7 0x10fc07a8b4b0151 0x1e0c08084648663 0xe7e21f876d0733))))) (q (q (q (q (w 0x1cba1d4c4f70a81 0x1d9a1ddc4ab13e2 0x4fc05443bf8202 0xcce1938332879f) (w 0x94054803d0ee9 0x358c0af86d7027e 0x24c14583270436 0x554698403d8022)) (q (w 0x10ac21680188517 0xfc61c38ae4864f 0x12ac1fbc0111c71 0x1a2c705440b8cf6) (w 0xc7c6d383390c86 0x2ef413f8df48673 0x19ec19c440d869e 0x440f343398022))) (q (q (w 0x208c25a880483cf 0x30ac403840c8857 0xcb419584b5096e 0xfc4620440d869e) (w 0x12b4259842300f2 0x15b42d7880d0ff6 0x1640b843f19442 0xcec02cc2df148a)) (q (w 0xfc4215442d89c6 0x8ba1f8c00f085a 0x1034406882b01ce 0xcb431384e509ce) (w 0x4dc2528295069e 0xfc6007842b07e2 0x1462206c8ab0ec5 0x108c290828f10ca)))) (q (q (q (w 0x10be2a78864885b 0x3c2158a210859 0x29141448d86885b 0x10b427184458a42) (w 0x1fc0ee442d8022 0x62c1b481fd040a 0xa3c424895705fe 0x108c28c886500ff)) (q (w 0x1294406800f0102 0x3c2158a21081a 0x12cc2b58ae483bb 0x3c21585af101a) (w 0x7f6273850d09ca 0x23c43678303111d 0x143c2448e77040b 0x139425b83b31956))) (q (q (w 0x12d4403844d89ce 0x4dc25281dd03fa 0x10ac20683f1085a 0x288440841dd801e) (w 0xc0c4e741fd801e 0x138c00786ea87e3 0x18a42c341fd83fa 0x20442b587d71092)) (q (w 0x1fa44098a211a62 0x3c40884b90962 0x1d94401878f03fa 0x77620583bb03ba) (w 0xc7c3a98a6515ad 0x20920fec9930022 0x8943f181fd036a 0x2fc6d383390436)))))) (q (q (q (q (q (w 0x21ec008800f0956 0x188c43d86c10c46 0x2fc40f8770817f 0x1cc440740bf8956) (w 0xce61a18d5c83fb 0xe2c3f5440b9672 0x102c0fe442d870e 0x12d457783388817)) (q (w 0x7f433a81fd0816 0x1ff219cc00f0776 0x1ff21ddc0111672 0xce2205c01115de) (w 0x16ca05fc1dd017e 0x3c05a85070686 0x2fc19cc81b016b 0x87c59140bf83ba))) (q (q (w 0xb8404e81d100aa 0x1d3c06787cf05ba 0x12ac19d8b0302e6 0x2a20e8c011063e) (w 0x239427781dd9852 0x23d447b896108ab 0x12ac0e880db15f6 0x15473941d1887e)) (q (w 0x87c4b8882100ae 0x198c433834f16c2 0x165c1aa8329067e 0x5cc3a787cf013a) (w 0xc7c32484ab1606 0x15e00881d10fbe 0x23d447b855b08a9 0x12ac02b80db15f6)))) (q (q (q (w 0x2b4202bc31f087e 0x15c40b41d182ce 0xd6a02bc0bf0eda 0x2cb45f84455867e) (w 0x138c27284e71852 0x10fc22587f7104e 0x219c719823c88cb 0xccc1478025047b)) (q (w 0xba2245c01111ee 0x11963a7817308ca 0x123e4338a9d0d89 0x156c1cb848b08c9) (w 0xc7c31184ab11ee 0xf411e4465902e 0x156c47b828f004a 0xba2012c011063e))) (q (q (w 0x20a457d423d82e6 0xde2174c69f0152 0xc4c4b8448b805a 0x17c415281c5045a) (w 0x4419d890b05be 0x1db402b8464838b 0x21ec2634057817e 0x188c05f8057106a)) (q (w 0x9d428c40578022 0x9d621187f7104e 0x1d3c199828f185d 0x1db418f827502e6) (w 0x2fc40b80571016 0x7143ef42758022 0x71605f84ab04ea 0x9d6259850f0c41))))) (q (q (q (q (w 0x254c6b180910221 0x2f041aa82250292 0x87a0a4c011063e 0x4fc0b281110062) (w 0x219c6b1809302be 0x2ddc3a78149067e 0x1fdc41384ab04ea 0x44405831f0eda)) (q (w 0x143c581876c82cb 0x714405876d01ce 0x87e05f881700ae 0xcec54e8e310f7d) (w 0xbcc330427591ee 0x191416c85ef0922 0x1d3c18f80cf05ba 0x87c40b876d16ee))) (q (q (w 0x12ac0e281650fbe 0x15e05f881700ae 0x12ac02b881f1069 0x17140b64057817e) (w 0x596008813f0ab6 0x209c22686e91041 0x5943b6843f0fee 0x20cc25a880b09c6)) (q (w 0x12ac05f881700ae 0x5c402d8396838b 0x7143ef833b08f6 0x10fc25584e302ca) (w 0x15c41984b51016 0x1d3a02dc0bf102e 0x1db45bb81659766 0x1924340805b0022)))) (q (q (q (w 0x16e05f881700ae 0x10fc50f86830151 0x156c203815a838b 0x3e600880f9027e) (w 0x1d3a0adc31b190d 0x11c4405421f847a 0x205c02b8833096a 0x2a211ec4ab017e)) (q (w 0x141c1a1844113ce 0x122c07182b68627 0x8f4189433386f2 0x12d4405805b106a) (w 0x2fc40b80571066 0x16e238831280af 0x2fe27684f1042d 0xda10bc4ab133e))) (q (q (w 0x18a4424423d9b82 0x20cc203c5af0baa 0x299c474444d84d6 0xfb41c78b0f0ac6) (w 0x26c42ea4465852a 0x18b400983010606 0x50c44c85470b32 0x14cc27b8465047a)) (q (w 0x840d0844d1042 0x182c3fb88270956 0x85c405826b1066 0x16440b54013906a) (w 0x14cc1da8db4889b 0x18140ad8b78876b 0xe54054813f08e3 0x13dc0a8c3b502a2))))))) (q (q (q (q (q (q (w 0x4c20388210a66 0x202c13588330956 0x4e0088835042e 0x299c0b68021079d) (w 0x5dc4108125039e 0x34c433186b31442 0x105c3a78b0f0766 0x12ac0098413084e)) (q (w 0x39c3fb88270a16 0x85c40584b90962 0x441358833106a 0x4c22287de8027) (w 0x226451640138022 0x57a0e7c3b90862 0x244042814307fa 0x440d081cf1b46))) (q (q (w 0x686142835482bf 0x18b4433822d05fe 0x226434c85990b4e 0x340a081431832) (w 0x11940af84710022 0x20cc30587f7104e 0x159c41a82171016 0x12ac13582010a66)) (q (w 0x44010800d0026 0x14cc01387df02a2 0x85c13584ab0402 0x15c3b680130ace) (w 0x30f432d40138022 0x2f842b0838f0152 0x14cc0e685031062 0x15c27a801282a3)))) (q (q (q (w 0x2ce1bb80b28027 0x4a0a8c4f702a1 0x336a009c05706a6 0x277c19586cd14ce) (w 0xa54655834f0cda 0x17dc13782d882bf 0x7360b884090a3a 0x17dc20189a705b1)) (q (w 0x50c23d81711b46 0x14a4204833b17c6 0x73619d81cd02e2 0x37a20e7c4ab001a) (w 0x44618d80a50222 0x7343628171027e 0x73c008833b17c6 0x12ac0af87df133e))) (q (q (w 0x20cc3b687f7104e 0x2084009805704d6 0x16dc2da820482bf 0x73625c84b101ce) (w 0x15e4140828b13d9 0xd5413880bc839f 0x81600889530cc6 0x8146d181430479)) (q (w 0x7340e7874f0122 0x1fdc413850b0956 0x9ac41984b90962 0x12c40e681ce842f) (w 0x24c36241cd8972 0x2ecc29182050cc6 0x85c5ad81cd0e9e 0x1fdc413850b0956))))) (q (q (q (q (w 0x4c13588330eda 0x26da0e6c01100ae 0x1d3c42a8281084e 0x2f4a102c57900f2) (w 0x368c18d8de90062 0x81451a809109f2 0xcec0b884ab001a 0x443ef8be30286)) (q (w 0x1b1408880a88063 0x2f8c0b8813f0062 0x15c00984ab0676 0x202c3b681cd0fbe) (w 0xd44d640138022 0xa3426a40318022 0x24401880c1050e 0x14cc4cf8012806b))) (q (q (w 0x13d402b883502be 0x4e02b873300ae 0x149a088c67f0d81 0x4c255867f0906) (w 0x4e02b84f500ae 0x207c02bc4f7012d 0xd4436240978956 0xe4400c80990512)) (q (w 0x2c8a0afc01111ee 0x168c04c8289050a 0x53436b40998022 0x100c219816b14b2) (w 0x26454e87bf02be 0x23dc18f8dd3103e 0x2660088bcd01fa 0x2c8c0afc5a31539)))) (q (q (q (w 0x30bc43382850d8a 0xb6c07e80990336 0x4400984ab063e 0x167a04bc833012e) (w 0x20844728b251bb6 0x46c3c18c750fbe 0x3d419880a906f6 0x1e0c2248bd508c6)) (q (w 0x46c255880b087e 0x9ec6fe41cd8026 0x16bc1a7832906aa 0x17c44628cc6840b) (w 0x1f7c19d890b05be 0x207c41a831f040a 0x205c2558833012e 0x1d843a742058022))) (q (q (w 0x1b140af82be842f 0x57e00883610356 0xe0c1eb8839042d 0xd540af837313d2) (w 0x3f429984ab063e 0x97a0afc013179a 0x17bc50f8a9d02ce 0x2f340af886712e2)) (q (w 0x44009831f0956 0x168c2d2848e82bf 0x4bc0b18039005e 0x44009831f0956) (w 0x112c102882102be 0xbe4198097039a 0xe6204bc1330025 0xbc25a880b087e)))))) (q (q (q (q (q (w 0x4c08d84ab102e 0x25c3328bcc805f 0x25e009802f090a 0x138c1948c251a01) (w 0x208441a8a21069e 0x1f7c64d8833020e 0xbc5e684850cba 0x61204bc0970026)) (q (w 0x2f340178097072a 0x32c40ce40978026 0x12ac27a81850a4a 0x4c0178097090a) (w 0x41e0088ba2812f 0x17c009802f012e 0x24cc3a740138026 0x205c26e8013004a))) (q (q (w 0x24404284a2805f 0x219c5c886be812f 0x146c0b9874f007a 0x4440b84230026) (w 0x57e3b6802f0922 0x1a1459f84911649 0xa3c0508e3110ce 0x141428d81730e9e)) (q (w 0x205c01780130846 0x57c26f8b210eda 0x5046e3415f8022 0x38c401b808512da) (w 0x44433828f16b6 0x146c0b9874f007a 0x138c0af831f0922 0x1db401784230a2a)))) (q (q (q (w 0x25a01ec013102e 0x2c840b9874f051e 0x124401e851b16b6 0x4c211851509c6) (w 0x57c3b6802f102e 0x7e4290402f8022 0x592042c7df007b 0x25e340892102e6)) (q (w 0x205c01780130c92 0x2482017c0110eda 0x1104075415f8026 0x5cc3a785070686) (w 0x1db4017883502be 0x1b32017c011102e 0x2082075c3010606 0x56c0b38a1f069e))) (q (q (w 0x441aa832910ce 0x6161ed82dc82cf 0x118404a82d90bfe 0x165c0b387df04ea) (w 0x1d3c12887cf013a 0xc7c26e892102e6 0x10fc40b876d0026 0x254a0b3c011005e)) (q (w 0x165c05880a113ae 0x59c04b419d8022 0x443b688170026 0x29640ab8354812f) (w 0x16c4eb80a102de 0x5cc3a783430a0e 0x205c3b6809702be 0xe3c1ef405b8022))))) (q (q (q (q (w 0x208429984730a8a 0x1b8c0e582e510b2 0x105428a83b309c6 0x188c3fb88270026) (w 0xdd44b3818b0846 0x178421b843906e6 0x22a422b845b0bd2 0x202c07388f70922)) (q (w 0xbc02d88170026 0x31cc0b240978eda 0x1db4405802f01ce 0x25c3408011102e) (w 0x115a017c05b106a 0x39c00984910086 0x16c017876d1016 0x10e0088a06805f))) (q (q (w 0xba02dc051074d 0x31bc6c54097986a 0xa540738531024a 0x44c17c848c82af) (w 0x39c0c1815702bf 0x1d40af812682af 0x39c0c1850b02ae 0x1db400987f7005e)) (q (w 0x24c01941579016 0x25c0ab80848067 0x55e3998834810b 0x60c08989db12ad) (w 0x39c46583011bbe 0x17dc1a382e082bf 0x314a0b2c40908f6 0xd820b3c1711396)))) (q (q (q (w 0x361c0b3843711e6 0xcec0b88a6504d2 0x442998be30282 0x10e412b81ce82df) (w 0x6ae09d84570b36 0x368c05480310181 0x1d3c51a8093013a 0x50c0b2816f0356)) (q (w 0xcec5f18171027e 0x142c3fb882709ea 0x1f7c008826b1066 0xc043fb882702be) (w 0x4c3b680e71196 0x9ac41980971016 0x2140178157005e 0x216008822c805f))) (q (q (w 0x24da04bc01110cd 0x444ec40c18022 0x5960088a6482af 0xef20b7c01106dd) (w 0x445e041ab8022 0x7360088bb28397 0x30ba0e7c0111645 0x446c341f98022)) (q (w 0x85e0088a12840b 0x358a116c0111469 0x44712423d8022 0x9a60088e6884bf) (w 0x254a137c011066d 0x445e942718022 0xa1e008859684eb 0x246a145c0111309))))))))) (q (q (q (q (q (q (q (q (w 0x44160428d8022 0xb860088a588583 0x25ea17cc0111081 0x441db43318022) (w 0xd1e00886c4866f 0x65a1b0c011098d 0x442ff41978022 0xdde008860486df)) (q (w 0x3521c1c0110ba1 0x4424340d58022 0xed600883d88733 0x28a0d3c011034d) (w 0x16bc6fe40118022 0x111c09f844c8147 0xa1c0a684a2876f 0xe44052843302d6))) (q (q (w 0xedc029812f179a 0x7e2052c02f0a0a 0x168c0cd81cf050a 0x2c843df82db0132) (w 0x29447b831f005e 0x29604b83588133 0x304142828902ae 0x2640cdc68102d7)) (q (w 0x73e14080a28133 0x27da1c8c31f0395 0x29ec04f839102ae 0x5b40a081cf0e9e) (w 0x145419484e302e2 0x108c00987df069e 0x1621dcc817106a 0x4c1dc833b1722)))) (q (q (q (w 0x205c41080990846 0x36c1768bcc8133 0x3c402942ed904e 0x2621dcc1350266) (w 0xee401740998b7a 0xef60178099090a 0xd3c19484f50d7d 0x264242865d0fbe)) (q (w 0x26641083bd005e 0xd521dec19b00ae 0x3f40a783470512 0x11040b68053025e) (w 0xef401785070686 0x115c21b8b4a81fb 0xbb2097c0db179a 0xe3c3df414f86ba))) (q (q (w 0x10dc2a2847b0b46 0x115c271818b06e6 0x4c28a82b708b6 0xa5401784811016) (w 0x108c26480990a66 0xbb601784811016 0x108c28a86511bf9 0x75c1aec74f0502)) (q (w 0x202c2118013029e 0xca418f802f0902 0x53e41a88f705da 0x75e1318229111d) (w 0x395464e84e709ca 0x3272176c2951bfe 0xef63688229166a 0x4c0a782ed1065))))) (q (q (q (q (w 0x120440588270fee 0x2a720a7c835005e 0x70c1c8816709be 0x1a04152821b0636) (w 0xcec4858e2d155a 0x2640a787df03ce 0x554436414f902e 0x15e42648c9d1792)) (q (w 0x554131821882ab 0x7b40f781af031a 0x69c3a780770502 0x383c3df87df0792) (w 0x2e41a1883303fe 0x1fdc0098a970a0e 0x15e440b8099104e 0x192401784811016))) (q (q (w 0x30aa03bc0fd029e 0x30544eb414f8602 0x1dc21f811b073e 0x33c428a4155805e) (w 0x1f7c21180130992 0xd720d3c02f0cba 0x264009812f03c2 0xca40178a97106a)) (q (w 0x39541de41a7834e 0x3470a837e8387 0x141c05c83430bde 0x70c41a8875051a) (w 0x4c62c812f04c6 0x1f7c14a88270fee 0x20cc04c802f0cba 0x205c0aa880b034e)))) (q (q (q (w 0x26203bc0fd00ee 0xbe0178077020e 0x1b0203bc1ad06f9 0xa2405240998cf6) (w 0x2cd418c40a58182 0x108c059851508ce 0x26401740b981ce 0xf44f087d48133)) (q (w 0x2884688859d09ca 0x108c30581e9156e 0x1f94403880d0ad6 0xf43ec40c1900a) (w 0xf403f87d881fb 0x2044d481730e92 0x1f82097c00f1046 0x15ac415842f0172))) (q (q (w 0xcc04b40b9825e 0x166439f828f06d2 0xae417f8d8b007a 0x167459a86bb0326) (w 0x28840f48ab70b12 0x248405981730172 0x108c073812f0ad6 0xf44f0875c8067)) (q (w 0x2adc68884e50b3a 0x1dbc3058a2103d2 0xcc3b4876705ee 0x11fc060842304ce) (w 0x2640178013001e 0x2e601e87d68067 0x3aa060c0e711e2 0x2e46c58cab0d72)))))) (q (q (q (q (q (w 0x304409856b0166 0x1d1c67a83688173 0x30417f80b9084e 0x1d9440188111032) (w 0x120c23f800f0066 0x1fa019c099005e 0x5cc3a98249007a 0x206c40780811242)) (q (w 0x3c00980330ee2 0xce017848308fe 0x1d1403fc67b0399 0x30aa04cc92102e6) (w 0x344427284e904c6 0x20343058a21156e 0x20143f284230132 0x26600785790ec6))) (q (q (w 0x2e614a822f069d 0x1fe007807f0e91 0x2b92060c4e50e15 0xdd42f084391a22) (w 0x1fc2d7845b08ae 0x108c13385790c46 0x2640738c73001e 0xa940e5407f88fe)) (q (w 0xbfc19d812f9216 0x57c46587d902ab 0x3c40e88230e92 0x5543f041a781ce) (w 0x20ac3a880b91152 0x39c63981a709d2 0x13940a741558846 0x288455b88cb1a22)))) (q (q (q (w 0x69c27481550c16 0x15e40738c7300fe 0x108c133847f0132 0x266c3ae407f801e) (w 0x18ec05082e08387 0xca427183f706b6 0x73c1a785150e6a 0x19ec0e1831f0846)) (q (w 0x70e03f800f0ece 0x232c18084e9111d 0x7a43b482670846 0x1674272860b1a22) (w 0x1d9c2118a21156e 0x78420080c683c3 0x78651081e9166e 0x1da43b381c30ede))) (q (q (w 0x15e4211826700fe 0x1fe23f8099001e 0x2ee0d880bb03d9 0x19ec05c81e70fad) (w 0x188c27480e71026 0x11fc401800f1022 0x17844e241b18906 0x107c20b8caf08ae)) (q (w 0x39c40987e90362 0x204423f88030eca 0x6c6007848300fe 0x1620dbc1b70aa9) (w 0x70e2d7833b19f6 0x1fa40af87d71022 0x6c440c815f9026 0x11fc03f87651006))))) (q (q (q (q (w 0x13f203fc00f0906 0x19ec1fb863b07da 0x6c607385791bbe 0x299c3f18a8f025d) (w 0x13a436f82ff01d6 0x20bc3ff800f104a 0x31cc3a981b1106e 0x39c21180b31bbe)) (q (w 0x209440d882f101e 0xcc2bc807f0ee2 0x120c23f800f0026 0xce01780b5005e) (w 0x6e019801b005d 0x305a03fc10b07b9 0xaa40d5410b8a0e 0x6c60328c1c825f))) (q (q (w 0x2eba04cc099101d 0x69c41241ef925a 0xe1c49541a7801e 0x63421c8ac703ae) (w 0x39c22b85e9056e 0x6340aa8836831b 0x31cc1b181a709d2 0x2e2c04c80e708b6)) (q (w 0x2660f78b830846 0x1dc400789bf0ecd 0x42c04c8b8b0ede 0x1da400481e08217) (w 0x1dc20aac4230ece 0x1dbc00781551706 0x26408587631716 0xbc009801b0af2)))) (q (q (q (w 0xcd460b40998066 0x55626680188217 0x42e01780990215 0x200c5c5815f0f1d) (w 0x4c4e6800f1036 0xbc00d80990066 0x19fc30140138216 0xca435f401b8eca)) (q (w 0xcc009801a8217 0xba009c02f0132 0xbc02f8013016a 0x2cd420c81e88027) (w 0x35c17d401b89ca 0x182c4c38858805f 0x166429983a88067 0x57e285819a8133))) (q (q (w 0x1f603e808302dd 0x20e716831d0521 0xd1a0b7c61d1519 0x3d4082418d812e) (w 0x41604e828681eb 0x1dc20d3c05f0ed1 0x17c3b141d780be 0x250c0a788f080bf)) (q (w 0x15ac0f484e509ce 0x28843058cab0846 0x2adc379846e829f 0x7a42728b37085a) (w 0x53c51084230ad6 0x17602e881a829f 0x13944d1842d0f51 0xe2c21184e90c16))))))) (q (q (q (q (q (q (w 0x7be0c988ea83c3 0x1f120ffc4dd07ed 0xbc2a185410496 0x7fc41184f70a66) (w 0x7fe06d843f058e 0x12c11880c3196d 0x28e447d85dd038a 0x15041b9859911ca)) (q (w 0x7fc15a404b8a86 0x7fe475818b052a 0x108c0698a271231 0x15d440e8825160a) (w 0x36c23483730026 0x35c0ae40d3887e 0x14cc2a086330bf2 0xc7c26e80d309ee))) (q (q (w 0x17ec34080db058e 0x71206bc43f0026 0x13742a188e50ab6 0x204427b8533063e) (w 0x4c2fd868101ae 0x13dc299804a81af 0x15d43b387650846 0xad4163813701ae)) (q (w 0x4c475818b052a 0x209463380d28097 0x582069c295056a 0x11741bd820f0fa2) (w 0x14cc01785430a82 0x204206bc43f09ee 0x62c16380d701a6 0xa5415a80db11d6)))) (q (q (q (w 0xcb460440d78c46 0x1dc404c8ce082c3 0x14cc22f40998ece 0x10fc069820f89ee) (w 0x204421f820e81a7 0x1dfc00a8e4b01a6 0x35c14a82b501b6 0x7fc475818b0132)) (q (w 0x16c16a40158096 0x1b3453382430d12 0x704211869b065a 0x12e1638137052a) (w 0x1a6c01181c102c1 0xadc11b85751d02 0x12a02dc013052a 0x37407184230c3a))) (q (q (w 0x4c02d85751d02 0x166412a85dc8097 0x13dc29985410712 0x20bc0a284230d36) (w 0x16e0098575104a 0xb54069c0510795 0x1bcc3448a670486 0xb1c09b8e810d9a)) (q (w 0x112c025805a81af 0x1d1c22e80f88097 0x23945e381c509b2 0xadc0c5854306e6) (w 0x1a0c27b8575052a 0x16e00988110a66 0x156c27781d5072d 0x13dc25e84dd042e))))) (q (q (q (q (w 0xd6a0b0c4050a66 0x25c26d809b051e 0xbc125815d02b2 0x17ec21f81610d02) (w 0x14cc34184f70026 0x204402d802f81b6 0x12e17f82c70096 0x4dc366853b0d49)) (q (w 0x16d4426405b858e 0x16641b986f90ad2 0x64c2a085430d6a 0x4c211861d0316) (w 0x26e3b3853309ee 0xb1c04d802f1111 0x8c3b8876705fe 0x12c00985750eca))) (q (q (w 0x740094015802a 0x10e41b3402f802a 0x136422c841f09c6 0x124010802b0166) (w 0x15d44248967046e 0x206c44a88111026 0x4dc14a802f1006 0x17ec00a8491058e)) (q (w 0x1043b1402f8026 0xbc2ba87650097 0x2daa00ac013002a 0x108c0e085af1a72) (w 0x15bc0dd82c7026e 0xad406e88eb0052 0x1a9a017c013052a 0x139442f813d14ce)))) (q (q (q (w 0x184c4ea832b05de 0x23ac01482c7026e 0x26e14a82b501ba 0x4c2b78e81005d) (w 0x108c0e0816e805f 0x6ec1638137029e 0x4f600982950ade 0x53e5338d1f166d)) (q (w 0x3a04017844b0279 0x4c00e80130ade 0x289c2448cb6805f 0x15bc163813709ba) (w 0xad406e8849101e 0x6f209ec013052a 0x3a34257842d022a 0x20dc69482630b36))) (q (q (w 0xb1c09b8b6b027a 0x3742b780230846 0x4f60098295056a 0x15bc12e877718ed) (w 0x38dc09e41598026 0x108c009856f11d6 0x10b4704413d82b2 0x24cc68f83a7092a)) (q (w 0x1d4c03a8b7702e6 0x7441b84dd004a 0x18743d08a6701d6 0x108c0118159027a) (w 0xb1c09b8295005e 0x96009856f1d02 0x3745b582391cf5 0xa5447582b50052)))))) (q (q (q (q (q (w 0xbe16381370026 0xa542b781bb00c1 0x4f600985af1c06 0x18a45e382730665) (w 0x28842eb81770e2a 0x4dc12d813d0c16 0x1b34379802f058e 0x16bc70186d10d62)) (q (w 0x4c14a856f0376 0xb1c09b86cd0442 0x15bc75d82950376 0x4f600985af1c06) (w 0x4f40aec2331c19 0x16bc0dd8e03005e 0xa54012881b1026 0x9600980150ade))) (q (q (w 0x7ba017c01b1441 0x1b3435c8023151a 0x1da470184231a72 0x380c36886d3005e) (w 0x108c2d781591a72 0x943b487650ee2 0xb1c09b80150ade 0x19e408c40158026)) (q (w 0xa641218127074e 0x4c2118bed056a 0xa0c63540258d42 0x347c51c817302b3) (w 0x1c0c01280dd0486 0x261c36a88af1a36 0x1b3436886d30d1a 0x10f2012c01317da)))) (q (q (q (w 0x1ad40c085eb1392 0xa406e81618326 0xa5c42382b3056a 0xa621180250c26) (w 0x5be2da84e70ca5 0x1f9c0338cd51471 0x139427385e30c16 0x16dc2ab86410ad2)) (q (w 0x108c0098bed0052 0x48c6c889208053 0xe3445783a70766 0x1a4437286fb065e) (w 0x289a091c4230d0e 0x10bc3f0418189ba 0x6f6009801d0302 0x19c1d3804f0252))) (q (q (w 0x178c07189a30246 0x38dc54882b30576 0x82c1038d390b6a 0x4c2118bed0052) (w 0xe3437c86b48053 0xdac0378d910326 0x108c5f6812b1242 0x1bc0168a388247)) (q (w 0x5cc0ac884c805b 0x1ae409186f90db2 0x64c00286b50d7a 0x108c00e844b02c2) (w 0xadc01685b50b6e 0x19e41d340058026 0x22bc002412380ce 0x2a3430982e505ce))))) (q (q (q (q (w 0x16dc21180290c3a 0x22bc249884c800b 0xc0407589870dfa 0x16dc2da80050c16) (w 0x108c014861d17da 0x1be442640058026 0x1c2c0c983d30d6a 0x139c2f182b7005a)) (q (w 0x2a342ab864109ca 0x15a4211861d17da 0x261a0acc01301fe 0x5863058a5d0c82) (w 0x187400280ff02b2 0xa0a002c4230052 0x1d412185dd0db2 0x24841b58d1f07aa))) (q (q (w 0x18740de842317da 0x37407380130846 0x16d42db8029000a 0x22bc0a5888e82b3) (w 0xc0407589870486 0x16dc2da81590c16 0x108c014861d17da 0x1600280dd0026)) (q (w 0x2cd437c83d31099 0x155c36e86e109ce 0x18745f68a8d060e 0x3fc0b080130846) (w 0xa430e80050ad2 0x66a002c0130846 0x12014c5fb0c46 0x4c2ba8e81002a)))) (q (q (q (w 0x2ddc2718226800b 0x1f8c0a8882482b3 0xe9a002c005002a 0x920b0c38b00ce) (w 0x16bc69c82350c96 0x4c2b7842302c2 0x3fc0198a8c804b 0x16bc11a8d39004a)) (q (w 0x3a04009856f0846 0x96009856f06ca 0x14012803d0fc5 0x5444084005802a) (w 0x9600280150fae 0x20b416f84e31115 0xce2d7833b1216 0x206c01280130aea))) (q (q (w 0x1600a80050fae 0x5400280270eb9 0x1d72012c0050ece 0x15d43b880250066) (w 0x160098015000a 0x15ec55a814f1231 0x1d1200ac07905fa 0x138c287807b163a)) (q (w 0x540b9892b070a 0x4c2bd8e810046 0x39c0c08744804b 0x108c01289d500c2) (w 0x8c00a81730456 0x96009857b1d02 0x2ac1ab8a831295 0xcfc0a440ab89ce)))))))) (q (q (q (q (q (w 0x18406d8181047a 0x2ac48489d50956 0x108c4958025063e 0x8c00a82fd0456) (w 0x96009857b1d02 0x9434081cd10c9 0x3a0401180150bf6 0x9600980050af6)) (q (w 0x1d3204dc09b0481 0x26c18080eb01e6 0x8c012860b0296 0x1e42bd8a391d02) (w 0x9600980050456 0x108c2bd81f71231 0x640e883548137 0x1f3c50f8505033a))) (q (q (w 0x1cfc18f84dd11ee 0x17ec0cf843f135e 0x26bc39f40ab8026 0x1f640558681039a) (w 0x4c00285fb004a 0x13942738bf0804b 0x24644908d1f01ce 0x4c17e857b1606)) (q (w 0x362411740ab80f2 0x2fc41c688af0dfe 0x289c12381230b6a 0x18ec1e880070896) (w 0x304c27185051212 0x1e451c82fd0bf6 0x8ac211892b070a 0x15ec74080ab058e)))) (q (q (q (w 0xad207fc31f0026 0x55c6fc8293144e 0x1c0ce835b05fe 0x304c27189090956) (w 0xe14211857b0bf6 0xcec16380131256 0x1a044118865000f 0x3a042fd80ab01fe)) (q (w 0x9400980050af6 0x3fe31c88dc8157 0x242441f84af130e 0x9e41158a3905fa) (w 0x15ec03c814b0846 0x4c49583a30c16 0x139407f888e8293 0x7940a583a30292))) (q (q (w 0xb1c055860b04f2 0x24ac74082fd004a 0x1e42bd8a390846 0x9600980050456) (w 0x248468f80e716d1 0xbf42bd8b031232 0x2ae009892b00f2 0x143c03d8b1d101d)) (q (w 0x1ee009857b09c6 0x49c1bc849d0de1 0xbf42bd844b0302 0x203a07fc0790026) (w 0x24220a4c0130082 0x52407f83d100f6 0x108c74088370156 0x24ac1c280791472))))) (q (q (q (w 0x4c2bd87e30046 0x7344d7875280f7 0x1ec311868101ff 0x9400980050bf6) (w 0xb741ed838280f7 0x1f3c00c8e61012a 0xc7c47b850509ba 0x2a3c3a98c130292)) (q (w 0x17ec41b80ab02e6 0x4c49583850af6 0x1d4a0a7c2c7104a 0x138c28c8b77000e) (w 0xe1421185fb1826 0x1a0400980051256 0x209403d814f0c46 0x15ec74085fb004a))) (q (q (w 0xbaa003c013000a 0x18445f84025809e 0x108c4e28909061a 0xbf4136892b070e) (w 0x28e42d7856907a6 0x30400980790af6 0x16bc2b48d3907a6 0x1e42118a3905fa)) (w 0x4c49583870af6 0x9f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1144037460855398440),(3,76775054371477199436292121),(4,548888),(5,17114497145),(7,2040039),(8,1148538311436017716),(9,983093),(10,2576165633193382341726320925548548),(11,1253428),(12,14631420108),(13,67798842475394741266143580316186173506),(14,954829647966019624),(15,972847345480556627),(17,468427691251900421),(18,252563344687434986529226940437),(19,15503646760),(20,1144037459044016168),(21,37936842579973),(22,468427690043711493),(23,8276225888109709627214792519065666),(24,1040435979809267845),(25,100613837619303),(26,8523332615242192658565),(27,120958896783493),(28,626468994619281941137495334953),(29,16980074548),(30,1499176),(31,1044959372592316565),(32,7821964479988876615733),(33,17181409425),(35,2435240462846508867604),(36,252565460123102331798292733956),(37,64078676794766489989586968),(39,314474250590068311046708600857),(41,84122438541352),(43,139654957162536),(44,1035949972838080553),(45,144296672407940112621933042039261132537860),(46,1121519460974067752),(47,136903425425432),(48,37480611379036149355233300),(49,57179302404103),(50,247720521171632135),(53,57179168186373),(54,139104932577332),(59,738617279608315913),(62,950343643813781641),(63,14497259653),(64,16712015912),(65,139103724863671),(66,12483674284),(67,8265096208208641335350),(68,1067474067898998906),(69,14966071328),(70,648593671881523241),(75,1564844),(76,628923111523950583885162938392),(77,7748177499841989181465),(81,572013784034836521),(82,17181409320),(83,172884213733446484913037022741950045192216),(84,9798992004),(85,37480611554675434505633817),(89,468421095859625989),(90,2089209),(91,2109534023489608060040094884749333),(92,307041170077271102151931011092),(93,4685941425711475925000),(95,123710025203925),(99,14647097636781151133702),(100,16980090932),(101,574441960259598150615932534790),(102,1062977070576058502),(103,139104127213713),(104,37480611586218225022967813),(105,97926828689876104450727940),(106,8302016720152378327173),(107,141573583232425317281595116373974781673476),(108,8191327206726672637990),(116,8486430124842850615336),(117,14610384314609596538926),(118,3099161102320341663748),(119,2109578589331022365256837643780104),(121,20771337580025542528520733222905257988),(122,117108257235078),(123,120958896726068),(124,120960574447761),(125,959370085729984564),(126,126450682740776),(127,1153061151040282665),(129,14966947936),(130,11879456903),(131,15503990937),(132,10000310324),(133,126458737131583),(134,14295408692),(135,959348643239198744),(136,16711950376),(143,972881985398841490),(145,468418343389528071),(151,118761148530820),(155,1491011),(157,69827377856604),(158,314468810313168032486029361177),(162,139649050722388),(163,11602063187185955441226165068689803889889604198446),(164,9371900821841667432501),(165,563017030610558984),(168,139653480374312),(169,163424709539183540252014993412),(170,1013431426824708302),(172,63472442889428509256720392),(173,120957890150545),(174,60480119349293),(175,1144052860460998696),(178,12483698833),(179,8523395676632562122896),(181,2097192),(183,69827176439887),(188,27112816739),(189,26643054691),(190,468412297619251205),(191,27381252195),(192,76472416872019039495594005),(193,30238247649287),(194,9335043408127778586803),(195,4686031508154350305327),(196,21104029996754976821352744995218997294),(198,14899576964),(201,1315075283132653572),(202,982956431121395484359301439494),(203,70124560519167615516966952),(204,140203236532264),(205,1144052860462039080),(206,14295638161),(208,104466222538792),(209,138000320208948),(210,11611185204),(211,16710983704),(212,11074052148),(213,113809252466820),(216,262471096758649558290512683028),(219,4058752127206894673927),(220,262462028929455148593148272647),(221,4685941425712012869679),(223,14899790003),(225,8486326502465580359721),(226,1040453574008651816),(227,96218475716648),(228,623967723556314527025613676584),(229,104466222629009),(230,2097297),(231,572013784034779153),(235,139654687866904),(236,819750800901324841),(237,38387970060748993486766124),(238,999914579889897604),(239,2089081),(240,11602063187185789429740696776298568040183515914265),(243,2097335),(244,4686036001857164935245),(248,1153060607929073872),(249,127007820513320),(250,1139534415010627600),(252,12617908396),(253,792724804889280552),(254,9372081013107238641757),(256,16644882537),(257,136355080093737),(258,122058073030828),(260,26374619235),(264,139103322144852),(265,876598),(266,5704802357),(270,563017579627978772),(271,9150233644883486949401),(273,140204712968244),(276,8389304397),(277,69825498308649),(278,122058073014417),(282,572014334193565743),(285,68727664771117),(286,1139531663681945745),(287,3837359663229853573145),(290,1040455223477944527),(291,626464157735029019098869407838),(292,1143983578208862224),(294,20771297059781849042184216233573220396),(295,10662695505647880470594),(296,139102516289669),(297,1139507474359001140),(299,38388006958742391747002426),(300,4686031507602916499503),(303,9445872497404046442641),(304,959379433189441681),(305,68725651234869),(306,8707908162154976944153),(308,127006210973841),(309,2072801),(310,2576128494387962280986937770975257),(311,17114325164),(312,120958158512268),(314,990906276962730120),(315,846761401737330740),(316,68724845813801),(322,11879702568),(323,11879456910),(324,11879686184),(325,15101182105),(326,140203236458628),(335,139102516707380),(336,12550823988),(337,12013690932),(340,14497210503),(341,15101239348),(342,8302030241946846535733),(343,572024226576769071),(350,103366039732276),(351,9335115471768526487716),(352,12819005492),(353,846774597487591476),(354,103365100077108),(364,12282380454),(365,990895282383388712),(366,1139540462862303411),(368,122057670140046),(372,990909028627529862),(376,10256668958399333072914),(377,139103724560529),(378,139103053660244),(380,17181057076),(381,9372081020809457844379),(382,8120721449),(389,12685107252),(391,571990141984759834),(392,9335070438522575306805),(393,17114505348),(394,7342272572326658105385),(395,103909553528857),(400,97868145918004),(401,1153060604707446836),(402,16980287540),(403,123709689569425),(408,140754602303540),(411,112710210723974),(412,136904231075936),(414,57179906580487),(416,103365099290645),(418,2535563671553217339956758638018564),(419,122058542776452),(420,7822104103122197266456),(421,71334445664062866655125668),(422,138546787385428),(423,463904850171043881),(425,17114603560),(432,140754603188437),(434,69825968529475),(435,314468809981099632956199591980),(438,1013431426019287174),(439,66498779328629342416765060),(440,2474706538617374567977445682012215),(443,15100903578),(449,990906276962730119),(457,103366643712052),(460,626465367325143107158609543264),(462,53882311630898),(464,972892974743158816),(465,69827377619015),(466,1044962122311278799),(470,76170591772478738989023380),(471,2150098843603716459575852614696964),(472,1013430327178862800),(473,15053020595190753755202),(474,1153061707843354796),(475,15436857491),(476,14496768040),(477,1153061706567499860),(479,1035945022283628568),(480,68725584339004),(481,1017903684128563285),(482,76473265944723366846775390),(483,2576175537620391169643820341477422),(486,549493036313665555),(497,141303955308646),(498,29016654789597514235428868),(499,14942245541958624911366),(500,1548340),(501,29138736037893),(504,562979093499682836),(505,69827377635407),(511,77380661420850669992739022),(512,56631358726151),(514,120410818969748),(517,1153061709251854460),(518,9298113859840010592280),(519,1144045708804202641),(520,126458937704550),(522,69825498677327),(525,436900846203306001),(526,45944494303102277114994712),(533,9298194957618987671645),(534,2150190460838805019495259122638869),(538,981903480318443653),(545,990910679572701236),(554,140750106263727),(560,7859236316689785479313),(566,15101305038),(580,30238717452295),(581,1459212463857246245),(588,9150593988936488075416),(590,14351864157159685283844),(592,122106193817080500637327413),(594,9298113876332685008950),(595,16778747956),(608,8302030245798761136152),(609,16980385975),(610,11073388584),(612,382840056878374933),(613,9445881521099935301838),(615,4058752127206357917737),(617,1153061707440652495),(620,127008492945540),(628,56630217924649),(629,108099036648620036),(635,15638257704),(636,123708951216273),(637,299612622925833180645804933138),(640,100059182432280),(651,20771337580030681127386425495774412844),(654,141302345384134),(655,990895281846394932),(661,8338811117012159275100),(662,468430990793498671),(666,8560244116687334580276),(667,623991297609796995801376170009),(670,544961945942655001),(677,247711724743057416),(681,64636226576295624982354949887632809988),(683,572014333589585967),(684,4464575975086398824489),(685,120960574783635),(686,17114644705),(692,66527836340321),(696,4464607518426269147177),(697,463901000940683289),(702,1035937327514755217),(704,309517049750045019376686645252),(705,172884213733463817585113272509252885757996),(706,16710942744),(713,88255421988844984502124548),(714,3837197513300155637768),(725,138554371571884),(728,17614380537603512407500278220688867337),(735,122406875479741549290717209),(736,1097780),(737,74961665957367706420936745),(741,123709823819972),(745,126458736918711),(747,38388006954238243437871170),(748,3984965138266129244168),(751,30239120072723),(771,314473948358581881094189711426),(774,68725852823612),(779,122106193754024059815288887),(781,16644776003),(783,14294614056),(786,572025879132758064),(787,572013783833567273),(792,1499188),(797,16980353230),(799,2535563660369472862852026797801476),(800,572024229865324591),(806,314474551345585506233505488902),(807,118781573940566444449562664),(815,4686017986905208365093),(819,8302016734450324480084),(820,1153061707239325886),(821,860234261763366933),(822,562980193548214313),(824,17613609726801645310645864016870703108),(834,936845491127328910),(836,1787965337157812228),(839,1823994134176776196),(841,1144031413340717080),(842,13893091473),(846,3186967),(847,14295408774),(848,3252503),(852,3837206520499544596488),(856,3318049),(857,3350817),(859,3219749),(860,3252517),(863,126458737131710),(865,3252519),(868,1769972931565568044),(870,1783483730447679532),(871,68723436593172),(872,1819512527466643500),(873,1842030525603495980),(883,21103644608692608973194863281422131204),(887,14499438108649850052614),(889,3252549),(890,3318085),(894,3252551),(896,14794766178158820032578),(898,14610298737421724516418),(899,1787978535727161362),(900,1801489334609272850),(902,2150192940648482862870703491981332),(904,123314344747336099095494722),(906,563017031013433421),(907,37782769249641989461745684),(909,66527634972742),(910,70427898945374173921443892),(911,17113186344),(913,116556286443604),(916,83572547723273),(918,2097407),(921,2089185),(928,127554355568739),(929,14094557382),(938,20771337580031890126993015319470374932),(941,76774611649632621593542664),(949,120960776315013),(953,309517048384945420577664040964),(955,468430989786751023),(960,68725986926624),(966,1918569482702643314692),(967,138555176222816),(968,124807187562548),(969,14295687220),(970,57180980633668),(974,1204276),(976,38085074302354262623354902),(985,46734747312133),(989,138546787024920),(997,465515023017551174867240558613),(999,990909028627521670),(1006,19663732835),(1015,120960574849076),(1017,102815344263220),(1054,1153038058476961808),(1055,69827377741886),(1060,382838957366747161),(1062,12027745566500336549956),(1064,172881056005563541084852520398541734068228),(1068,69827176489022),(1069,4686036002956072681524),(1073,1139548161390116916),(1074,9297843639466133823521),(1077,141303955308668),(1078,38085074455495893286748226),(1081,123709555384473),(1084,1139548159443837116),(1085,141295700902008),(1088,1787996129121157170),(1092,30240126828564),(1095,262470492037476332793191841836),(1097,12617670708),(1102,468396903785209861),(1104,15503868111),(1105,684629065969598488),(1107,468400752277233669),(1111,69825498669118),(1115,69825901346878),(1118,69827377725500),(1119,127558517137613),(1123,1157562007659987028),(1129,34088551882790),(1132,32039670540121858879045636),(1133,262471096758649569837196713990),(1135,1135034664614461636),(1136,127008090267783),(1138,14967021765),(1139,12752126013),(1141,32989040255012),(1144,32989040254996),(1146,120960574455941),(1147,2072795),(1148,8560307153885360767068),(1149,57181114777668),(1153,932341891499958408),(1154,130305819648052),(1156,6510329948),(1157,1499314),(1164,6510329888),(1166,1062973770631782452),(1167,1017926228882333748),(1168,6510313504),(1171,10000318516),(1172,53331011903496),(1173,53331011903513),(1174,109407916859417),(1175,30240126844950),(1176,572014334193680422),(1177,53332488167441),(1178,26391030841369),(1181,29140346839060),(1186,436871705521209361),(1191,544979540074897433),(1192,16912310364),(1194,105011884277870),(1195,382836208453320729),(1200,14295687315),(1204,1139534963693428788),(1205,8707709976289488437393),(1206,8265069183311872639112),(1208,1139548159443697837),(1214,122105344938054601393897476),(1216,990910679573217332),(1219,3910993502292410744876),(1222,16712007893),(1223,1044959372659425413),(1224,314474552821491685659863695422),(1227,572025879132758024),(1231,15101313237),(1233,68727664451629),(1239,8120508433),(1242,22541666271252),(1243,589329282504320495348472946696),(1244,118761551593620),(1248,12751110193),(1249,57179302469649),(1250,69827176489054),(1251,38387305766268418042265644),(1254,2040033),(1256,123709756735686),(1257,17114808545),(1258,69825297080375),(1259,14832804046),(1262,21103644531930654356122563617545666566),(1263,238718270792998917),(1266,4058752127206894788649),(1268,14228693133),(1270,69827377872990),(1276,14496768133),(1277,15101239444),(1291,1035944471051493460),(1295,127008492896391),(1296,69827377815646),(1301,126458334429321),(1305,1143993478645424169),(1308,57181114761224),(1309,9298226489421435977940),(1319,792725353370058887),(1320,139103322153108),(1321,16980582613),(1325,1499302),(1326,69827377872958),(1331,14647012062339038109700),(1332,140754468946145),(1333,16846094534),(1335,57179973738535),(1336,68726725271643),(1337,7181500464),(1341,1116994974048518160),(1342,2435213424755130548228),(1345,34088551653395),(1347,544994385696464934),(1351,12818825270),(1352,29139474259987),(1353,122058542555271),(1358,136354408792184),(1361,247727118711201797),(1366,14161526967),(1369,7181500496),(1372,98531217785703121776091175),(1373,16912310332),(1375,4612172457768168833068),(1381,14497210566),(1383,69827176046639),(1388,109408386940936),(1389,544974042382540825),(1391,1035946675645128852),(1394,307042379040141845761037533250),(1397,382828510462550021),(1400,572013781216206870),(1401,168797668150216573936684183442075429158916),(1404,14905541229739265114162),(1405,120960574849172),(1407,25389877416324768745963524),(1409,22542136057876),(1411,247720521641435143),(1415,119688268305299409180672066),(1417,14496292935),(1418,572024229395554366),(1419,69826370846779),(1424,1139547059999326328),(1432,936845489248256133),(1434,122408425186410819356295234),(1435,119688342092277903713206338),(1439,123159329734855),(1445,127008090243207),(1448,120409140920460),(1455,792713258406576263),(1462,1794264),(1467,53332622385169),(1469,7821901401551714566152),(1470,122060287320199),(1471,88859811125191751070040070),(1472,15101214873),(1479,127008694272147),(1480,122602056810576),(1485,1022438075987951764),(1495,14497259718),(1502,2576128490155799620174094440783916),(1508,52232909922324),(1517,252559716987521837668862312452),(1518,990910677895028869),(1519,549493036112338997),(1521,14899667098),(1527,136346421501969),(1530,441397847553171511),(1533,68723436593188),(1535,382836208453361669),(1537,69827377815614),(1545,1117015867789983896),(1546,14497235151),(1548,113263389139078),(1549,972894631594926228),(1550,3911124121526621863942),(1556,122059885240455),(1557,37782953658532082238308398),(1558,16980287641),(1561,16846143704),(1562,1843413),(1564,10268770325),(1572,4686035995257410584622),(1574,572025875844210733),(1575,468430992672546863),(1576,7010609481916931686408),(1578,172884213733444008428458626167940841947182),(1593,436871705521192977),(1613,16980385945),(1619,1139532215585275928),(1622,14899937427),(1623,262472306053435592238002880532),(1625,262472305979671137239970709570),(1632,32039855016569794759639046),(1645,463901001746030614),(1665,123709958037702),(1670,9298172442926566744188),(1671,1787985132394176518),(1672,572024229798355023),(1674,123709823819984),(1675,15101239504),(1676,68725584339012),(1677,69825498570814),(1678,382819713698390024),(1682,468418346275381273),(1686,222657547345936),(1687,32040076255883895471611920),(1688,32040076422541273222185026),(1690,572014332650053680),(1692,60480119504941),(1705,1008890439170834528),(1715,418881500093194260),(1727,15089819494548301324294),(1728,69827176153135),(1734,12616982577),(1758,2535563671855448907461402672087084),(1790,60479649480745),(1792,4464575966839121977352),(1793,69826370822199),(1796,17593863929873),(1811,1153060605042016272),(1814,15503646892),(1816,122059683774609),(1818,1139534964834541732),(1819,57179973722149),(1822,76775312959219435050483878),(1828,66527836340304),(1829,119861063303365),(1830,66498742345049960996716628),(1832,43985028849689),(1834,571987392802971689),(1839,671089673543819281),(1840,1040435979809603719),(1842,9445579712296412626993),(1843,108311090102369),(1846,238713322386694149),(1851,15089733919008555704326),(1856,7181500513),(1863,1010196854899879905402200621122),(1864,122060287819955),(1872,123154966773841),(1880,1013431976446304464),(1885,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612479 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdbc03dc18505b1 0x5a400c814d08c2 0x2e43f18a8f0e86 0x2a457d819d013a) (w 0x13742ad843f0302 0x52418f88f704a2 0x5cc02788370ea6 0x108c2748e810156)) (q (w 0x28e41b9892b070a 0x13e00980790af6 0x7a44c382e503c1 0x24ac1368c031442) (w 0x108c13c857b09d2 0x1a0407f801305fa 0x15ec740804f0c46 0x4c2fd8005000e))) (q (q (w 0x15403d8382800f 0x27400c896d012a 0x67402c82e90a0a 0x23dc26e831f0676) (w 0xfbc012404f92c2 0x2bec1b98adb1a4a 0x36c073880309ba 0xbf42bd8b030252)) (q (w 0x32ba012c01300f2 0x2b6c4a78375082e 0x17ec2718c13070a 0x156009881305fa) (w 0x11424e86ef024d 0x5dc3e786ad0d56 0x1ee3a3829513be 0x33c19d82dd1cc1)))) (q (q (q (w 0x2ae26e831f0f9e 0xbf426e807b0fae 0x20444d7874700f2 0x1ee18f8013004a) (w 0x2ffc424855312ad 0x2e600982fd052a 0x1aac05c82f30fad 0x204c03d880302ee)) (q (w 0x9440889af0e8e 0x1c00280131032 0x13e2a4804e804b 0x9b43eb89af0e8e) (w 0x4c17e88130af6 0x1c40d8819004a 0xc7c1e2407b800a 0x115c25580cf00aa))) (q (q (w 0x1244401801f01ce 0x1f5c4d7874700f6 0x2064012826d0b5e 0x1417e857b0bf6) (w 0x4c003881b1026 0x1564d78746804b 0x7aa03dc013039a 0xac437a868f01a6)) (q (w 0x15ec131862f0da2 0x3602060c01305fa 0x34ba067c27d0d52 0x33c4d180e70d9e) (w 0x4c2bd80790c16 0x32cc1f9894e81a7 0x3740608495085a 0xbf47368b0301ce))))) (q (q (q (q (w 0x3fe305801300f2 0x94311868100f5 0x4c00285fb000e 0x960258012800f) (w 0x643e785051851 0x38d439a88f709ba 0xbfc0c58533135e 0x10fc3b388f11112)) (q (w 0x1dbc009857b004a 0xbfc0e5404b8eba 0x78c16988eb0652 0x8f42ef80c5044a) (w 0x28e4034872901da 0x36c26e8afb06e6 0x1dbc012844b0096 0x15ec3ae8023052a))) (q (q (w 0x2ac39a404b8026 0x1c3b28025135e 0x1dbc00980050af6 0x143b2804b000e) (w 0x2fea025c0070ece 0x1bf4368884d0916 0x2cdc59a84b50de6 0x108c3c089190a36)) (q (w 0x4c4d7873480f7 0x12c3118681039a 0x1c00980050bf6 0x177c47388f08097) (w 0xd3c0da84fb0652 0x16bc6fe827b0eba 0x13c01240ab8026 0x12c2d7841d0156)))) (q (q (q (w 0x142bd87650ee2 0x1c3b780070026 0x2cd406586d0809f 0x112c02781e91442) (w 0x16bc1018d39004a 0x8ac02585490802 0x1da43b287710846 0x142bd82fd000e)) (q (w 0xfaa002c0130bf6 0x12003c0030232 0x552002c01303be 0x914012cd150762) (w 0x10fc23e826b1046 0x2e3c27a81c48097 0x13e23e826b1046 0x2ae41181510fc1))) (q (q (w 0x842027c04f0009 0x15d410880d10092 0x72440640cb8026 0x32e00980050196) (w 0xc4445f83a50031 0x7c2068c53309ee 0xc442d1801909e2 0x14cc27b80d104ca)) (q (w 0x84433e84c30fb2 0x13c00280cb0156 0x2944470869e809f 0x186c10a87fb0fca) (w 0x142fd804f0fda 0x9ac415404f8026 0x19f44d78e268157 0x34613580048197)))))) (q (q (q (q (q (w 0x2742076c385175d 0x104c686894f070a 0x1d4423e804b0233 0x5da025c013135e) (w 0x39c58180b90d56 0xc9c01882748173 0x4fc0a180930152 0x27c04e846d040a)) (q (w 0xc627c816d02e2 0x13d405c87e10676 0x1d44285804b101a 0x2ac0278823135e) (w 0x12e0688013000a 0x2a8c157864d00b5 0x13e30589a30912 0x5da05cc1510fc5))) (q (q (w 0x16c358802b00d6 0x15d436781830da2 0x4c30582af189a 0x1440318d2c80b7) (w 0x24bc1698bdb0942 0x16c07180dd023a 0xa542ba860b055e 0x1f742f540518026)) (q (w 0xa64548843b0326 0x4ac033806f14fa 0x182c4d180e7024a 0x9e01387d480b7) (w 0x30d402780fd00b6 0x1f92027c04b000a 0x30d4027805b842a 0x12405c404f800a)))) (q (q (q (w 0x203c073812b00de 0x30d402d804f104a 0x36f41a2404f800a 0x2cc32081230746) (w 0x268c2ba84271386 0x4c07386cf0c16 0x189465789ec80c7 0x1ab43278acf0b6e)) (q (w 0x39c114806302ee 0x4c30589a30aea 0x16c02880fd004e 0x14285804f186a) (w 0x105c12740278096 0x1ac0598d1902ee 0x5443f180490056 0x9c412880f0452))) (q (q (w 0x16c2ba850b009e 0x4c002804b186a 0xdcc0768ada804f 0xae23e84d108d6) (w 0x1c4c0bf839d0975 0xa54244849d1cee 0xc6c726404981ce 0x29f427a8045045a)) (q (w 0x30425580490faa 0x33c4d1814b0e8a 0xac407860b135e 0x4a406d80e701ba) (w 0x15d42858e6d1606 0x12603c801305fa 0x2772027c6cf0ce1 0x24bc169863f0366))))) (q (q (q (q (w 0x277c02780dd023a 0xab405f404f852a 0x10fc015899f182a 0x4c013800508fa) (w 0x1dac05f84d88057 0xd2028c47d09a2 0x50c04e80a90cce 0x2f8c3a28171027e)) (q (w 0x1f5427a89af0676 0x34a01ac013100a 0x16e00982fd00c6 0x13c002850b006a) (w 0x15d430580cf1346 0xd600982fd00f2 0x1b3c5ff80f31091 0xa64440404f81ce))) (q (q (w 0x29f458788d9043a 0x29bc0268417183a 0x9f429e89350322 0xbf42ba89af1a5e) (w 0x39c36783f10452 0x203c3ad804f0026 0x142c024802b006a 0x9c03c804b000a)) (q (w 0x297417f8d8c804f 0x162c4178abb14e6 0x15d40258623004e 0x181c45b40278026) (w 0x9640c38417083e 0x2032015c575046a 0x197c15d40358422 0x3ac2024c0131276)))) (q (q (q (w 0x34e420984d1017e 0x11f42d780130aea 0xa5c4c386548097 0x4f40ed82b50bc6) (w 0x4c285802b0b5e 0xd4528834c8057 0xac06d80e70a16 0x39c0fa880c8057)) (q (w 0x57402584270092 0x4c2ba802b1a72 0x15d41b280050b5e 0x20da015c0270026) (w 0xae002802b04d6 0x261c11a839b0a59 0x15d4367812b027a 0x4c30589a31806))) (q (q (w 0xfcc2d883a68093 0x1c545108d31085a 0x4c2ba85af0c16 0x4a2025c0dd01ce) (w 0x14b41c5839b14fa 0x18341808987046a 0x38c06e813d0096 0x288460185750092)) (q (w 0x126009860b1346 0x1adc34e80070325 0x5dc15b86ad0d56 0x14b421385e70716) (w 0x4f44c38235189e 0x12430589a31806 0x1e00986cf0aea 0x14b4213838b07c9))))))) (q (q (q (q (q (q (w 0x18341808987046a 0x1c07180dd0096 0x182c4d18049027a 0x15d41b28c031442) (w 0x54c44440078026 0x11c03783030492 0x1ffc704812b024a 0x39c4fd880e808f)) (q (w 0x1c023804981b6 0x104c56c40478a16 0x13d423e8d1708f2 0x36f43bb824c809b) (w 0x1344078717183a 0x60c18187a10242 0x1ffc2ba829511e2 0x174a026c0130d9e))) (q (q (w 0x152402687e3151e 0x1c023804909ea 0x9c002850b0056 0x11e1c581b6800f) (w 0x302027c6cf130d 0x38c06e804b092a 0x1c5407f805b009e 0x182c2d789a3019e)) (q (w 0x15d46018a2104da 0x12e009807905fa 0x2a3c27a80590fc5 0x1245818549009a) (w 0x142c003802b0096 0x2dea003c027000a 0x104c1cd82cf1a2e 0x2acc38d86550aa2)))) (q (q (q (w 0x162c2c68213105e 0x1401380070b1e 0x1439980130aea 0x9e50f80a8800f) (w 0x2dfa015c26b0edd 0x1dcc0018001022e 0x3ac36186a1052a 0xabc003876911e2)) (q (w 0x1c002802b0c16 0x19240a8875c8003 0x1c3b380010007 0x40cc87708003) (w 0x600380050ece 0x77c475818b0131 0x1e541b340498026 0x8a421c8451111e))) (q (q (w 0x1440bd876317be 0x24024830101d6 0x268c00087690aea 0x182c3b38003055e) (w 0xac00981df0ee2 0x12000c005000e 0x1afa001c0070056 0x1c5c478402b88fa)) (q (w 0xac3b180c7195e 0x6ec7018ebb0d9a 0x1524002850b052a 0x268c51084e30e2a) (w 0x2460183290c16 0x1dc42d785750ed2 0xae003801303be 0xc015803d0eb9))))) (q (q (q (q (w 0x1d9a000c001000e 0xcf45de403d80a2 0x17ac42882f10872 0x3ac350817b079a) (w 0x2447888890d9e 0x395414a860b1346 0x145a024cbff0452 0x1a419e81eb0562)) (q (w 0x1284195868f075e 0x2ffc02480e10992 0x395401e87630452 0x1da42ba8009000a) (w 0x77c3b8860b1346 0x1c00980010006 0xcec27a8030807b 0x26bc39a803d0eba))) (q (q (w 0x1d9c0008013000a 0x70c3b84005800e 0x1c01581df0eba 0x4c00285490002) (w 0x10940ac40018006 0x4c00e88108007 0x1e0ef8824800b 0x2c40780411035)) (q (w 0x77c3f1402b8026 0xf60ef88368063 0x12e00980411009 0x13600980411019) (w 0xa027c0410fa9 0x77c40d400380ea 0x1660ef882e80a3 0x206a01ac0351005)))) (q (q (q (w 0x16e01e81df04d6 0x5cc1408429015d 0x23940ee406380e6 0x19e21f8e4b11ea) (w 0x2b2035c0ab1025 0x1cc0b982810852 0x95c2c1813a80df 0x1ce52e883f115e)) (q (w 0x3a3a03ac00b101d 0x2c4c4f24099896e 0x326c3f040ab8c4e 0x2be1dc8000815b) (w 0x405cc4850771 0x4c0ef8028817f 0xa402b88188053 0x4c05f881103be))) (q (q (w 0x424080ae80af 0x152402b801d803a 0x1a040f340bf8026 0x7600e80128183) (w 0x14c26f8103076d 0xc7c06d8c3905b6 0x204c40c80bf00c2 0x12142d78e030002)) (q (w 0xa540dd8001015e 0x1214014405380ae 0x15bc0008053015e 0x142014c01300ae) (w 0x400e80290172 0x2e43eb40298026 0xa60008029003a 0x4c00e856f00ad)))))) (q (q (q (q (q (w 0x14019802a803b 0x12142408029017e 0x1600e8001015e 0xa2c5be80f10355) (w 0x13d409a813313f2 0x2ac002401d890a 0x12c40840298b5e 0x1214026881880a7)) (q (w 0x2792026c0010902 0x15e00283a30b76 0xac72586931371 0x1afc27a850509fe) (w 0x400981df0236 0x1214240802a8157 0x20941a783290156 0x2044616804a8157))) (q (q (w 0x401488231936 0x26e47338810815f 0x46c1df88730262 0x19ac35f40b98002) (w 0x201440884f50092 0xa440e80b90096 0x14000811b015e 0x27406180cc8053)) (q (w 0x13ac0b885990a5e 0x138c2b485510e8a 0x16bc0e784010046 0x408d80411262) (w 0xd3c19481b519b6 0xe62011c0050026 0x1d1c718809f013a 0x24c42718bef02e2)))) (q (q (q (w 0x6d41a783290046 0x121400980050bf6 0x8e02680010902 0x4240848500a5) (w 0x2400d89c480a7 0x182c25080010236 0x6d4543866d0da6 0x39541a7832b0026)) (q (w 0x11c0ca401b800a 0x6c4018dbd0b5e 0xcac33680570d9a 0x6d41a78023150e) (w 0xa4242848100a6 0x408d80091caa 0x4c2fd80050406 0x140ef80010156))) (q (q (w 0x13c009401b8026 0x1f843eb8c2d0047 0xa6000801b015a 0x10fc000810115bd) (w 0x13d40858c02808f 0xa402380230fae 0x1f6400981df0fc6 0x8c3eb40298036)) (q (w 0x6c01484850902 0x306c00c401b8002 0x232014cb6d182a 0x10d44eb80a901f2) (w 0x2d2c07a8028808f 0x6c0008481087e 0x13e1c78aca8053 0x18406d85a30071))))) (q (q (q (q (w 0x2f7426c84e313aa 0x395418f82f500a7 0x2db40278019000a 0x40ef8149100e) (w 0x4c020880d0036 0x9c45af40578052 0xe404a812d066e 0x144d785a30e8a)) (q (w 0x6418f80010026 0x38f2030c2f511ee 0xb844698685035a 0x284194833f012e) (w 0x1843a285050d2a 0x15c00d8533135e 0x77c0148041101a 0x98a02bc013000a))) (q (q (w 0x1ab435986c90132 0x5bc4d7807b02ea 0x201c02b866d0c16 0x240a480411caa) (w 0x140ef80010236 0xa400d85490026 0x6c08388188083 0x14a02bc0010082)) (q (w 0x16c72a831f0c76 0x4c002806b0052 0x13c00c804100ae 0x14e00d800116da) (w 0x4b46a9816516bd 0x1d1c01c8619012a 0x144d785a30c8a 0xc7c0008c9b0026)))) (q (q (q (w 0x240a01cc63b0032 0x28403e809705c2 0x2fbc3a340619c62 0x141423d844700c2) (w 0x17ec47b8039071e 0xa400d8013000a 0x10402b80011936 0x10e45de403980a6)) (q (w 0x1a3c0bd833d17be 0x38419584a10d9a 0x13241fc8cae80a7 0x46c004883f14ba) (w 0x41c40140578002 0x14c02b40618002 0x182c5ff82290092 0x2440d88131caa))) (q (q (w 0x1842a480010236 0xa402080390cda 0x4c0ef80050036 0x2600d8001020e) (w 0x2d2c08080470261 0x120421f8b6d009e 0x2400d80050046 0x41c3eb40238002)) (q (w 0x400d80090046 0x242427181668013 0x20c18e84ab04d2 0xcc0258e2d03a6) (w 0x1204015804d14b6 0xa9c08f8aad1702 0x2419d80011216 0xc7413480548037)))))))) (q (q (q (q (q (q (q (w 0x6c01988111c5a 0x47c240804d0056 0x242c55682a71702 0x2400980050676) (w 0x17ec060401b8002 0x2e04009862303be 0x24000833b155a 0x4c002857b0036)) (q (w 0x101413080188003 0x260008016800b 0x12009c0010c3d 0xc1f48751021a) (w 0x35a001c001087e 0x20642b9827f005a 0xcb423c847d0a6e 0x44c16584e3070a))) (q (q (w 0x189c7018571099e 0x112c2a485af15e2 0x76471e401b8aee 0xb8405484551662) (w 0x1414050879d143e 0x142c001868107d2 0xb1c0ef843f0bf6 0x92001c0010aee)) (q (w 0x206423e82450232 0x14cc5f787510006 0x17ec2bb801b1046 0x2421f803d0ede) (w 0x18c43f040038026 0x419280010006 0x434033829e8007 0x407d88f709ba)))) (q (q (q (w 0x2bc437386268037 0x9a011c2c7026e 0x9621f838111ca 0x408686950009) (w 0xe14472847a8053 0xae21f837311f6 0x26341f4810d0e39 0xc419847f087e)) (q (w 0x131400d40338002 0xcc06480330002 0x25c014401b8002 0x73c13d874f04a6) (w 0x205c06488210146 0xc019801b04d6 0x1e74012401b8002 0xcc00d8001053e))) (q (q (w 0x21ec1b088348037 0x294c01980030036 0xca418a40038066 0xa615588108037) (w 0x312425580670fdd 0x10143ce8003065a 0x1d92019c001021a 0xe8c5de84e51a06)) (q (w 0x1c54271859d070a 0x16bc31385d713ca 0x182c16381371806 0x22844eb40398ed2) (w 0x287c0878afb007b 0x421f883f09c6 0x4ec1e389088083 0x10419586d30132))))) (q (q (q (q (w 0x8ac015816f04f2 0x182c16381370846 0xc01c87670ed2 0x172c22180248057) (w 0x1d9423e82450982 0x15ec01c87670056 0x400b8003087e 0x41f480048057)) (q (w 0x5c015876c800b 0x1dc2015c0010026 0xac004876d03be 0x2e6c26d85aa8057) (w 0xc311810d0642 0x8a01cc0010bea 0x8e2bb8573005a 0x2cdc297870717e9))) (q (q (w 0x22bc03988df117a 0x9842558a83107e 0x4341f487ef0066 0x9e41b980230e92) (w 0x112c74084231472 0x52c16381370c46 0xc2bb80790c16 0x1d042a8402d8002)) (q (w 0x16bc543818b0bae 0xb1c09b81b50ae6 0xb401440338aee 0x80c00080030066) (w 0xac009857717de 0x6e46878b368053 0x4dc45e885b1892 0x1b4a016c001058e)))) (q (q (q (w 0xb4287809913aa 0x26c211892b04f2 0x265c16381371d02 0x1e4305814b019e) (w 0x2284002402d8aee 0x10fc08682ab0e8e 0xc21f802d0002 0x173c077402d8a92)) (q (w 0x297441f899114e2 0x4a406280b7059e 0x52c16381371606 0x42bb80790c16) (w 0x2fbc01680288083 0xa601580130aee 0xdcc2a180390a8d 0xb622581451472))) (q (q (w 0x13d435f801b08f1 0x1c016805108fa 0x15dc0ef80790406 0x6e014802b0026) (w 0x12ac2cc85d9157d 0x9e41b987ef0a8a 0x1e400184231472 0xb6000844b028a)) (q (w 0x14cc0168c3500a1 0x4c2bb81df0036 0x399200dc0290056 0x182c05185af0d02) (w 0x41f486230c92 0x263c2fa82c28053 0xa441a83130352 0x4c00185490406)))))) (q (q (q (q (q (w 0xfa41558817021a 0x1fba015c0010036 0x10fc3ce8025007a 0x400d802b1042) (w 0x9600085010037 0x9601280010f25 0x25c2cc81a512d5 0xb84255835b0276)) (q (w 0x1405087ef0a0a 0x28e4340873f06e6 0x188c08683e917de 0xc42bd80790c92) (w 0xc01287d70026 0x415580010036 0x1f7a001c0010f26 0x400d80030f26))) (q (q (w 0x1e7409789d68007 0x1fc000843f1302 0x28a001c00308fe 0x1632a83291382) (w 0x4e00080170ee1 0x6e44e85df09d5 0x10040da8af1183a 0x57a012c4150aee)) (q (w 0x329c16e402b8016 0xbc15e82a90f76 0x1b442cc83e90b82 0x39247018d390da6) (w 0x108c3b385af046a 0x1314248857503e6 0x4c280850b026e 0xc00487690016)))) (q (q (q (w 0x1434572402d8002 0xbe2d7862709ce 0x139405383711855 0x4ec13c8025082a) (w 0x103430582290692 0x8ac21187690f76 0xe600080030ec6 0x1acc0ba808b09b1)) (q (w 0xf63b387690e22 0xf427385b5048d 0x12b4259802f0a3e 0x15dc00580130956) (w 0x188c39a80030ec6 0x3a4201ec0010192 0x147c161863b071e 0x6a4000800d1146))) (q (q (w 0x24243b384e309b2 0xe4064803d004a 0x15dc2488bef0e6a 0x243b18769005a) (w 0x4dc001800b0026 0x4e00085010a16 0x400980170ed9 0x2bcc59b841a8027)) (q (w 0x2c1c4a28c7314ce 0x25c0d08084802f 0x426282bd0542 0xa241a58968804b) (w 0x3243c880250b4a 0x400184c50056 0x25144538afe804b 0x20f4000828118e6))))) (q (q (q (q (w 0xb60008577160e 0x20fc4ea8557028d 0x12bc016850f0a26 0x182c0b78807096e) (w 0xb6005880f0aee 0x297403987090c2d 0x2cd43808bbd1506 0x8ec42d859b09ca)) (q (w 0x182c0b7802d0276 0x203c285880d0d02 0x942bb88070016 0x170a016c0010006) (w 0xe608d850b0116 0x1a5453588790031 0xa1c12980970922 0x27400188f7072a))) (q (q (w 0x32407b851f0152 0x189c40280198002 0xe40b9850f0e8a 0x2c407811b0a16) (w 0x12ac001802d004a 0xea016c1370026 0x138c2e140398002 0xc08d850b1212)) (q (w 0x960098025005a 0x5a015c0030055 0x46c3a8886515d6 0x12d441584b3095a) (w 0x24c5278564802f 0xa1c1ad8097081e 0x147c054809d072a 0xbc2158533002e)))) (q (q (q (w 0x12b425985770f3a 0xc00584ab096a 0x6c200bc00107d2 0xca404b81a50f96) (w 0x254449083e906b6 0x9da016c001002e 0xb840a0809d0162 0x1454271802d02ca)) (q (w 0x1d441f483ab0842 0xbe00080171266 0xd6c01683291a35 0x223a016c00107d2) (w 0x8ac29e84e51c6e 0x18240b784231212 0x9ec0b282e3094e 0x15dc3a8802f005a))) (q (q (w 0x1a0400b89511266 0x2c012802b0a16 0x409b80130006 0x236c0be8688805b) (w 0x15dc2cd85cf0e0a 0x22bc52e8b150372 0x4ec11d89c71506 0x2544016860b117a)) (q (w 0x942858681002e 0x4dc00980030016 0x1d4a00bc0010056 0x5c0fe893305f2) (w 0x4c005850b0d02 0x28aa00bc0010006 0x71c27b81fb0922 0xc08d850b032e))))))) (q (q (q (q (q (q (w 0xa144938001098a 0xa844b8802b810a 0xb1415e85f10bee 0x426284ab063e) (w 0xdcc4b4802a805b 0x36c2fb82a108b6 0x32416282bd0f22 0xae00084c5005a)) (q (w 0x44c12385b51981 0x5403281270a1e 0x108c72880b308a6 0x15dc25684ab00f2) (w 0x5618f85771d02 0x940158577047d 0x164a016c0170026 0x2cdc35c86fd1572))) (q (q (w 0x24a420a80230166 0xb403c84231212 0x5c01580150aee 0x409b8013004a) (w 0x5c01585771d02 0x21b200ac013004a 0x1bc5bb85db07f6 0x20bc3a98a330852)) (q (w 0x114c2a58cc08047 0x24a47288045070e 0x2a400380790846 0x12cc011851f0032) (w 0x46c28584ab095a 0x20bc3ce85770192 0x1e00080030016 0x242404f84e302e1)))) (q (q (q (w 0x5941298097010a 0xe400389330ea6 0x9400b802b002a 0xc0058013026e) (w 0x46c04340078002 0xc003850b0026 0x43c888f8800f 0x5e6bf8c1c802b)) (q (w 0x8e00185f30931 0x12ac0b1808f00c5 0x2a4082835a804b 0xfa40d281a9012e) (w 0x632015c0010f3a 0x254138402d8a0e 0x2a7459080e9043e 0x11d4154847709c6))) (q (q (w 0x142c08d84910b82 0xaf42fb800303e6 0x426288330192 0xafa017c0070026) (w 0x5c454e85a309be 0x29ec12981f88077 0x32401c8c730e9e 0x2a7435f403d8002)) (q (w 0x24c04a8019012e 0x12ac01281630e9e 0x20cc01e80db0192 0x142c08d80030922) (w 0x2cfc74840258002 0x58c05e84e309be 0x27c01d89e90a2a 0x29ec1298097010a))))) (q (q (q (q (w 0x17dc1d081730e9e 0x46c00184910586 0x401c80c90a16 0x25c5c883468073) (w 0x9401c81a50352 0x108c419803d01b6 0x1c009802f0002 0x1c7c34080a4804b)) (q (w 0x4311850b07d2 0xac299852a805f 0x192401486811042 0x31cc3a786230a16) (w 0x202c25a845b06e6 0x4451d40398006 0x80c14681090a3e 0x124401185450a86))) (q (q (w 0x4600085070006 0x8e0d281a90059 0xdcc01c88350022 0x142c639845b0e9e) (w 0xbc1f486230236 0x4001880b096a 0xeb448f80968023 0x147c1ad8b5109c2)) (q (w 0x2a43a78a7b0122 0x17dc1d08b4b02e6 0xc24887f30586 0x1e741f4850b0236) (w 0x2dda016c0010a66 0xac26c874f09c6 0x1a04410802d0352 0x46c24886490052)))) (q (q (q (w 0xc31184230a16 0x24b474840298002 0x46c00184910586 0x8c00085070a16) (w 0x4406d8029106a 0x9400083e9005e 0x17a003c013000e 0xc2c1c940118006)) (q (w 0x14d416240138002 0x25c2be84768047 0xaf40e581650bee 0x4e00083e90026) (w 0x25c054810506a9 0xfa444981a50352 0x17f400940258002 0x1a009c025002a))) (q (q (w 0xc01140118022 0x426280810002 0xaa461984ca802b 0x419840238a0e) (w 0xd7c1918096804b 0xa633d80c900da 0x3072015c0010f76 0x138c0c681a50682)) (q (w 0x12d43058a211a22 0x1704022800d07d2 0x2d40eb402d8002 0x161401581a7005a) (w 0x52008c0070022 0x20f2015c00107d2 0x19ec111880f039e 0xac2fd8723001e)))))) (q (q (q (q (q (w 0x12016c0010006 0x160008a170c16 0x1446383bb101d 0x1c8c015802d101a) (w 0x162fd800f0006 0x1a016c00107d1 0x43ce402f8056 0x2ef458b888e8073)) (q (w 0xe1c13f84ad0966 0x108c49584e90146 0xee2bc8e810b5e 0x30741aa80db0581) (w 0x24ac051838704f6 0xfa42e080450076 0x400285791d02 0xa600080288077))) (q (q (w 0xd643a48e5f0581 0x4a01ec0010086 0x4e00083e9001e 0xf400989330e91) (w 0xa4411842b0c16 0x3c001803b07d2 0x3944be40138002 0xe1c1c5870d07ce)) (q (w 0x403c81b51256 0xf620588368077 0x191c2f885390579 0x21ac300803d10c6) (w 0x41f484ab096a 0xf4740803a807b 0x160098579000a 0x141f1872d1049)))) (q (q (q (w 0x3c09b802f0026 0x1292002c011000e 0x1400380030052 0xee01487e08027) (w 0x344427280170765 0xec30581e91442 0x4dc2e080450026 0x3c3ec856d0fb6)) (q (w 0x1c00187d50846 0x4008802f000a 0x94499873e8027 0x4411184a50cea) (w 0x4c3f18007001e 0x160008003000a 0x1e000826b0f75 0xb0a008c0010579))) (q (q (w 0x416240138002 0x9600082a2802f 0xc22017c0010609 0x4150403b8002) (w 0x10e00081a4807b 0x322023c0010351 0x43c840498002 0x136000878c8097)) (q (w 0x2472027c0011209 0x44b440538002 0x15e0008c4880ab 0x249a02fc0010c61) (w 0x428f40618002 0x19600087f280c7 0x68a033c0010989 0x40f9406d8002))))) (q (q (q (q (w 0x1ce00080e880df 0x2da03dc0010b81 0x243b240018002 0x359c22b407d800a) (w 0xa6c000875480ff 0x20616882d70bd2 0x20e52e858b1321 0x6d42ac83870101)) (q (w 0x3804118857b0eee 0x4a040c57300f2 0x17dc50f4085808e 0x21e00b801100c2) (w 0x16640e58ea10ba9 0x12ac02a82bf012e 0x7c22c845706e6 0x204410084910b5e))) (q (q (w 0x36c01e806f002a 0x12402580170022 0x14001880300ce 0x34c200ac07d0236) (w 0x2f241fa85e500fe 0x16bc31385710aa2 0x2bc400080178aee 0x184042401f836a)) (q (w 0x141415484d91d22 0x12400c863b071e 0x2fbc3a3801f1022 0x200c09b85fb0922) (w 0x1f408d88130006 0x1440c80150af2 0x540148816802b 0x66a00ac0051032)))) (q (q (q (w 0x5431186490bf6 0x6401588168033 0x11c26c4019800a 0x195c4c884e30786) (w 0x204c0018803026e 0xa600285330c16 0xd6c6de827b0b29 0x624194802d00ae)) (q (w 0x33c4cb80290656 0x204424880790452 0x17ec2bb8681003e 0x46c4098649026e) (w 0xc00288030c46 0x1f400c80150c16 0x15b40168c508053 0x205c03c800f1022))) (q (q (w 0x16bc32a8329000a 0x205c0078811036a 0x5430580190052 0x1c00ac00500fa) (w 0xf0c17f804a800f 0xa240c640198782 0xb403d8355001a 0x14741a88072801b)) (q (w 0x13d40b5800d1852 0x3600885f700f6 0x1bc00a8067005a 0x7c20840118006) (w 0x15dc003803500d6 0x4400281370006 0x1e3c4194029802a 0x14014802b84d6))))))))) (q (q (q (q (q (q (w 0x105c69a4029802a 0x1ac40bb85be807b 0x9fc13e86d08097 0x17ac166812880ab) (w 0x1c14357861102ee 0x63c20f868911b2 0x6cc0d786d11c6e 0x15401e853d126a)) (q (w 0x1ce2bb804b00f2 0x22841b6815b06ed 0x10dc2b28139143e 0x17ac2d6830f035a) (w 0x184c701803b05a2 0x2a0c039820b0536 0x1ac02586e109ea 0x44c68e403b8ea2))) (q (q (w 0xcac135803a80f7 0x1524025817900e6 0x4dc03589af0a66 0xa4003807900f6) (w 0x440028003006a 0x54002802b002a 0x6d4543801e800f 0x16d4657401f8aee)) (q (w 0x2012014ca5d107e 0x80c00187630066 0x3aec00d402b8bf6 0x6d42d78af1002e) (w 0x5e2bb87690ece 0x160457c82cd0001 0x394258849b0096 0x297441f80290106)))) (q (q (q (w 0x1ca000c2290aee 0xcac00dc04b02f2 0x1e440e807b0002 0x2fbc0158017003e) (w 0x17ec00281370012 0x600880070aee 0xdc04480531831 0xe3c1b680610152)) (q (w 0xb401c8533072a 0x2a4c05440178aca 0x17342e789b6803f 0x20fc04185ad14e2) (w 0x15dc305814b14ba 0x17ac16481ec8057 0x1ab4358820900aa 0x33c02b8177092e))) (q (q (w 0x3154195860b0aee 0x52c4cb802b0656 0x2fbc03c8041019e 0xc40380090ec6) (w 0x17ec3058005026e 0x152400880070aee 0x1602019c0010a66 0x12540348071009a)) (q (w 0x20fc01480830056 0x18c05440298452 0x15c01680390956 0xca419680359526) (w 0x1da439a84f50052 0x1ec00d40298012 0x1b84017401b80f2 0x6c1068abb0096))))) (q (q (q (q (w 0xa403c802b0656 0x1524299803317de 0x4dc2fd85770002 0x188c00a8011000a) (w 0x27344054001800e 0xa64e688208037 0xbe0218047068d 0xf8402781bf0025)) (q (w 0xbc2a18541007e 0x15442aa852f070a 0x13d40da85790006 0x216419485af0406) (w 0x1c30580010052 0x362017c011002a 0x16bc017848309ea 0x400a8029036a))) (q (q (w 0x5a014c0110af2 0x543058a5d0b5a 0x6b40148533000e 0x17ac227862a802f) (w 0xf9c1d781790b3a 0x6cc4da80e501be 0x5c19582cf0592 0x1524003860b026e)) (q (w 0xc00a801b104e 0xa400780090eda 0x8ea00bc0110002 0x1a3c34486d1161e) (w 0x17a414d87b3005f 0xb5c16885b5022a 0x4dc5418a5d1b02 0x1db441380070c16)))) (q (q (q (w 0x6c014800f0012 0x5c00180150002 0xbec01280a88067 0x1ecc21b816d143e) (w 0x45401740218042 0x11c05440258226 0x36c01680390026 0xa740178045136a)) (q (w 0x4dc01282d50526 0x4e004876d104e 0x188c32485b50042 0x6c29980070c16) (w 0x44004876d0006 0x4014800f09ea 0xcac1948017002a 0x82012c033065a))) (q (q (w 0x6c29986230c92 0x13d4004876d0006 0x540008029001e 0x8600380330652) (w 0x4c20b83f5074d 0x5400d85790042 0x243b680790006 0x4014800f0022)) (q (w 0xcc196832b002e 0x1c30580250ca6 0x1e03a880a8003 0x1dc2008c051102d) (w 0x4001800b003a 0x19c18b800c8027 0x4c001806f000e 0x3600280010022)))))) (q (q (q (q (q (w 0x20d400283530021 0x172006c001001a 0x444002800d0002 0x2c3b8400d801a) (w 0x15e45f740118eda 0x400480108027 0x2c40b40098006 0x25c00f40119036)) (q (w 0x209200ac043008e 0x16c02c8081010e 0x13d401c8015005a 0x1d4c09b80050022) (w 0x3400480070026 0x1e001800b0002 0x2d4423680a101a9 0x184048806300ca))) (q (q (w 0x1c1948a930152 0x1d4c01c802d002a 0x1400884f50026 0xc0058001001a) (w 0x1c2ae8834800f 0xc00280010022 0x17bc03680268013 0x2433b89d3076a)) (q (w 0x1c41a84f30072 0xc00280010022 0x40028338800f 0x600389cd000e) (w 0x143eb801d0eb9 0x1dc2aa40078002 0x34c41d18997007a 0x288411480190b5e)))) (q (q (q (w 0x9ac03787e10fb2 0x4443ef80310aea 0xc3ea813700ce 0x1400087d70fb6) (w 0x97c30489548013 0x19f402484d714d2 0x2e00280010fae 0x34c44c382e50781)) (q (w 0x8a42eb859d132e 0x2c3f08c031442 0x17ec00980bb0e7e 0x1f5400287db026e) (w 0x2403c85790006 0xe2d78001000e 0x1f5c00189cd0fbd 0xffa001c0050002))) (q (q (w 0x9bc054806d09a6 0x19cc65686690046 0x1f8c01887df0906 0x43eb84f50006) (w 0x32c3ef4003800a 0x2400187d9001e 0x2e00280010fae 0xac06783290069)) (q (w 0x13d400587e10c16 0x1f7c01889af0e7e 0xc3ec800f0a66 0x1c004857900f2) (w 0x1400087d7026e 0xbe 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h56 h58 h59 h64 h75 h78 h79 h92 h96 h100 h107 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2612479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4102,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1039 u92 92),(R u101 Z1987 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z175,(R u56 Z1201 56),(R u107 Z2253 107),(R Z3311 u120 120)⟩,⟨(R u78 Z498 78),Z1507,(R u79 Z2424 79),Z3661⟩,⟨(R u21 (R u1 Z849 1) 21),(R u114 Z1758 114),Z2682,Z3991⟩⟩,⟨⟨⟨Z35,Z4151,Z35,Z35⟩,(R u85 Z1064 85),(R u56 Z2025 56),Z3155⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),(R u101 Z2304 101),Z3425⟩,⟨Z570,(R u78 Z1543 78),Z2475,Z3769⟩,⟨(R u114 Z925 114),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2778 u50 50),Z4016⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨(R Z405 u80 80),(R (R Z1338 u92 92) u122 122),Z2356,Z3500⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1588 96),(R (R u114 Z2589 114) u122 122),Z3904⟩,⟨Z959,(R u101 Z1896 101),Z2850,Z4039⟩⟩,⟨⟨Z141,(R u21 Z1144 21),Z2158,Z3247⟩,⟨Z469,(R (R Z1393 u75 75) u123 123),Z2376,Z3603⟩,⟨(R u78 Z722 78),Z1659,(R Z2642 u123 123),Z3927⟩,⟨Z990,(R u101 Z1937 101),(R u57 Z2924 57),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1045 21),(R u101 Z1997 101),Z3105⟩,⟨Z184,(R u96 Z1219 96),Z2261,Z3321⟩,⟨(R u78 Z502 78),(R (R Z1526 u14 14) u32 32),(R u79 Z2428 79),Z3668⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1772 36),(R u37 (R u21 Z2710 21) 37),Z3999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4157,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u56 Z2031 56),Z3178⟩,⟨Z353,(R u121 Z1280 121),Z2325,Z3447⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,(R Z2485 u80 80),Z3816⟩,⟨(R u114 Z929 114),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2799,Z4021⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),(R u121 Z2109 121),Z3211⟩,⟨(R u1 Z414 1),Z1352,(R u78 Z2362 78),Z3517⟩,⟨(R u79 Z656 79),(R u79 Z1596 79),Z2594,Z3911⟩,⟨Z969,Z1905,(R Z2855 u120 120),Z4045⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1158 85),(R Z2168 u122 122),(R Z3260 u123 123)⟩,⟨Z479,(R u21 Z1456 21),(R (R Z2404 u15 15) u43 43),Z3610⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u37 (R u1 Z1678 1) 37),(R u56 Z2652 56),Z3934⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1941 101),(R u57 Z2928 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),Z2009,(R u57 Z3117 57)⟩,⟨(R u78 Z284 78),(R Z1231 u120 120),(R Z2275 u100 100),Z3327⟩,⟨Z509,Z1533,Z2444,Z3703⟩,⟨Z897,(R u107 Z1809 107),(R u101 (R u85 Z2736 85) 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4161,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R (R Z2060 u100 100) u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z382,Z1305,Z2335,Z3473⟩,⟨(R (R Z613 u75 75) u80 80),(R (R Z1577 u15 15) u32 32),(R Z2511 u50 50),Z3866⟩,⟨Z943,(R u37 Z1885 37),(R u56 Z2812 56),Z4028⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2126,Z3231⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3524⟩,⟨(R u78 Z704 78),(R u96 Z1641 96),(R (R Z2616 u59 59) u179 179),Z3916⟩,⟨Z979,(R u37 Z1910 37),(R u56 Z2869 56),Z4051⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1168 85),(R u107 Z2201 107),(R u96 Z3294 96)⟩,⟨(R u78 Z486 78),(R u85 Z1475 85),(R u107 Z2413 107),Z3632⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u101 (R u65 Z1704 65) 101),Z2656,Z3939⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z2941 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4139,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u56 Z2019 56),(R u121 Z3138 121)⟩,⟨(R u78 Z293 78),(R u57 Z1245 57),(R u37 Z2284 37),Z3415⟩,⟨(R (R Z538 u15 15) u43 43),(R u96 Z1539 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z921,(R u36 Z1819 36),Z2753,Z4012⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),(R u57 Z2070 57),Z3198⟩,⟨(R Z401 u80 80),(R (R Z1313 u58 58) u154 154),Z2346,Z3491⟩,⟨Z618,(R u96 Z1584 96),(R u114 Z2580 114),Z3899⟩,⟨Z953,(R u101 Z1891 101),(R u56 Z2816 56),Z4033⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z455 u75 75),(R (R Z1389 u92 92) u123 123),Z2372,Z3547⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2630,Z3922⟩,⟨Z983,(R u101 Z1933 101),(R (R u56 Z2882 56) u184 184),Z4058⟩⟩,⟨⟨(R u36 Z161 36),Z1180,(R (R u107 (R Z2221 u75 75) 107) u123 123),Z3302⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),(R u79 Z2417 79),Z3642⟩,⟨Z830,(R Z1737 u50 50),(R u56 (R u36 Z2666 36) 56),Z3984⟩,⟨Z1034,(R u37 Z1972 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1040 u92 92),(R u101 Z1988 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z178,(R Z1203 u32 32),(R u107 Z2255 107),Z3317⟩,⟨Z499,Z1518,(R u107 Z2425 107),Z3663⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),(R u114 Z2688 114),Z3992⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u56 (R u36 Z2028 36) 56),Z3158⟩,⟨(R u79 Z343 79),(R u121 Z1271 121),(R u101 Z2310 101),Z3427⟩,⟨Z576,Z1544,Z2478,Z3773⟩,⟨Z926,(R (R u36 Z1841 36) u164 164),(R u114 Z2796 114),Z4017⟩⟩,⟨⟨Z87,(R u85 Z1107 85),(R u121 Z2100 121),(R Z3207 u122 122)⟩,⟨Z406,(R Z1339 u122 122),Z2358,Z3501⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R u79 Z1589 79) 96),(R (R u114 Z2591 114) u122 122),Z3905⟩,⟨Z962,(R u101 Z1898 101),Z2851,Z4041⟩⟩,⟨⟨(R u36 Z148 36),(R Z1154 u151 151),(R Z2164 u122 122),Z3251⟩,⟨Z473,Z1447,Z2382,Z3604⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3929⟩,⟨Z992,(R u101 Z1938 101),(R u57 Z2925 57),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4121,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1998 101),(R u57 Z3106 57)⟩,⟨(R Z189 u100 100),Z1220,Z2262,Z3322⟩,⟨(R u78 Z503 78),(R u96 Z1527 96),Z2435,Z3670⟩,⟨Z883,(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37),Z4000⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4158,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z370,Z1282,Z2329,Z3469⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1566,(R Z2486 u80 80),Z3817⟩,⟨Z930,(R u37 Z1873 37),(R Z2803 u120 120),Z4023⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),Z2117,Z3225⟩,⟨(R u1 Z415 1),Z1353,(R u78 Z2365 78),Z3519⟩,⟨(R u79 Z657 79),(R u79 Z1598 79),Z2610,Z3912⟩,⟨Z970,(R u37 Z1906 37),(R Z2856 u120 120),Z4047⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1159 85),(R Z2169 u122 122),(R Z3262 u123 123)⟩,⟨(R Z480 u14 14),(R u21 Z1461 21),(R (R Z2408 u15 15) u43 43),Z3611⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u101 (R u65 Z1692 65) 101),(R u56 (R u36 Z2653 36) 56),Z3935⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),Z2011,(R u57 Z3118 57)⟩,⟨(R u78 Z287 78),Z1235,Z2276,Z3328⟩,⟨Z515,(R u78 Z1536 78),Z2450,Z3742⟩,⟨(R Z906 u50 50),Z1810,(R u101 (R u85 Z2742 85) 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4165,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R (R Z2062 u100 100) u120 120),Z3186⟩,⟨Z385,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3475⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u96 Z1580 96),(R u121 (R u114 Z2516 114) 121),Z3868⟩,⟨Z944,(R u37 (R Z1888 u5 5) 37),(R u56 Z2813 56),Z4029⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),Z2135,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3525⟩,⟨(R u78 Z705 78),(R u96 Z1647 96),(R (R Z2618 u59 59) u179 179),Z3917⟩,⟨Z980,(R u37 Z1911 37),(R u56 Z2875 56),Z4052⟩⟩,⟨⟨Z158,(R u85 Z1169 85),(R (R u107 Z2217 107) u123 123),Z3296⟩,⟨Z488,(R u85 Z1482 85),(R u107 Z2414 107),Z3635⟩,⟨Z795,Z1712,(R u36 Z2657 36),Z3981⟩,⟨Z1021,(R u37 Z1961 37),(R u121 Z2942 121),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),Z2020,(R u121 Z3143 121)⟩,⟨(R Z296 u69 69),(R u57 Z1248 57),(R u37 Z2287 37),Z3417⟩,⟨Z565,(R u96 (R u78 Z1540 78) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u114 Z922 114),(R u36 Z1825 36),(R u56 Z2767 56),Z4013⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1085 21),(R u57 Z2074 57),Z3199⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3495⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R u79 Z1585 79) 96),(R u114 Z2583 114),Z3900⟩,⟨Z954,(R u101 Z1892 101),Z2823,Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3239⟩,⟨Z459,(R (R (R Z1390 u75 75) u92 92) u123 123),(R u78 Z2373 78),Z3551⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R Z1656 u80 80) 96),Z2636,Z3923⟩,⟨Z985,(R u101 Z1934 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4059⟩⟩,⟨⟨Z162,Z1182,(R (R u107 (R Z2222 u75 75) 107) u123 123),(R u96 Z3303 96)⟩,⟨Z495,(R u85 Z1493 85),(R u79 Z2418 79),Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R u114 Z1755 114),(R u36 Z2667 36),Z3985⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),Z3052,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4117,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u92 92),(R u101 Z1995 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z179,(R u96 Z1213 96),(R u107 Z2256 107),Z3318⟩,⟨Z500,(R (R Z1521 u14 14) u32 32),(R u107 (R u79 Z2426 79) 107),Z3665⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,(R (R Z2698 u100 100) u120 120),Z3995⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u36 Z2029 36),Z3167⟩,⟨(R u79 Z344 79),(R u121 Z1274 121),(R u101 Z2311 101),Z3430⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R Z2483 u80 80),Z3774⟩,⟨(R u114 Z927 114),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2797 114),Z4018⟩⟩,⟨⟨Z88,(R u85 Z1108 85),(R u121 (R u107 Z2102 107) 121),(R Z3209 u122 122)⟩,⟨(R u1 Z408 1),(R (R Z1340 u92 92) u122 122),(R u78 Z2359 78),Z3505⟩,⟨(R u78 Z651 78),(R u79 Z1591 79),(R (R u114 Z2592 114) u122 122),Z3907⟩,⟨Z967,(R u101 Z1901 101),Z2852,Z4043⟩⟩,⟨⟨Z149,(R u85 Z1156 85),(R Z2166 u122 122),(R Z3258 u123 123)⟩,⟨Z474,(R u21 Z1449 21),Z2385,Z3608⟩,⟨(R u79 Z764 79),(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3931⟩,⟨Z995,(R u101 Z1939 101),(R u57 Z2926 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1999 101),(R u57 Z3111 57)⟩,⟨(R Z190 u100 100),(R u96 Z1222 96),Z2265,Z3323⟩,⟨(R u78 Z504 78),(R u96 (R u78 Z1529 78) 96),Z2437,Z3697⟩,⟨Z894,(R Z1791 u43 43),(R u37 (R u21 Z2719 21) 37),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4159,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z378 u136 136),Z1288,Z2330,Z3470⟩,⟨Z606,Z1571,(R Z2487 u80 80),Z3823⟩,⟨Z936,(R u37 Z1875 37),Z2806,Z4025⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),Z2122,Z3226⟩,⟨(R u1 Z420 1),Z1355,Z2366,Z3521⟩,⟨(R u78 Z702 78),(R u79 Z1599 79),Z2613,Z3913⟩,⟨Z971,(R u37 Z1907 37),(R u56 Z2862 56),Z4048⟩⟩,⟨⟨Z155,(R u85 Z1166 85),(R u107 Z2197 107),(R Z3263 u123 123)⟩,⟨(R Z481 u14 14),(R u21 Z1462 21),(R u107 Z2409 107),Z3612⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u101 (R u65 Z1698 65) 101),(R u56 Z2654 56),Z3937⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R u121 Z2939 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1053 21),(R u36 Z2016 36),(R u121 Z3132 121)⟩,⟨(R u78 Z288 78),(R u57 Z1239 57),(R u37 Z2278 37),Z3352⟩,⟨Z520,(R u96 Z1537 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3746⟩,⟨(R Z908 u50 50),(R u107 Z1811 107),(R u101 (R u85 Z2745 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4166,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1080 21),(R (R Z2063 u100 100) u120 120),Z3187⟩,⟨Z398,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2341,Z3488⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),(R u96 (R u79 Z1582 79) 96),(R u114 Z2571 114),Z3895⟩,⟨Z945,(R u101 Z1889 101),(R u56 Z2814 56),Z4031⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3545⟩,⟨(R u78 Z706 78),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2619 u59 59) u179 179),Z3920⟩,⟨Z981,(R u37 Z1913 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4054⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1170 85),(R (R u107 (R Z2219 u75 75) 107) u123 123),(R u96 Z3297 96)⟩,⟨Z489,(R u85 Z1487 85),(R u107 (R u79 Z2415 79) 107),Z3639⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1723 36),(R u56 (R u36 Z2664 36) 56),Z3982⟩,⟨Z1022,(R u37 Z1969 37),(R u121 Z2943 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u36 Z2022 36),(R u121 Z3144 121)⟩,⟨(R u79 Z331 79),(R u57 Z1251 57),(R u37 Z2290 37),Z3422⟩,⟨Z566,(R u96 Z1541 96),Z2467,Z3765⟩,⟨Z923,(R u36 Z1831 36),(R u56 Z2768 56),Z4014⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R Z2086 u43 43),Z3200⟩,⟨(R Z403 u80 80),(R (R Z1336 u92 92) u122 122),(R Z2353 u14 14),Z3496⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1586 96),(R u114 Z2586 114),Z3901⟩,⟨Z956,(R u101 Z1894 101),Z2824,Z4036⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1142 21),Z2154,Z3245⟩,⟨Z462,(R (R (R Z1391 u75 75) u92 92) u123 123),(R u78 Z2374 78),Z3598⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2639,Z3924⟩,⟨Z988,(R u101 Z1935 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4060⟩⟩,⟨⟨Z172,(R u56 Z1189 56),(R u107 Z2250 107),(R u96 Z3306 96)⟩,⟨(R u78 Z496 78),Z1496,(R u107 Z2420 107),Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,(R u114 Z2675 114),Z3986⟩,⟨(R Z1037 u92 92),(R u101 Z1985 101),Z3095,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4118,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R (R Z3103 u92 92) u123 123)⟩,⟨Z181,(R u96 Z1216 96),(R u107 Z2259 107),Z3319⟩,⟨Z501,(R (R Z1524 u14 14) u32 32),(R u107 (R u79 Z2427 79) 107),Z3666⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1771 36),Z2700,Z3996⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u56 (R u36 Z2030 36) 56),Z3168⟩,⟨(R Z349 u69 69),(R u121 Z1277 121),(R u101 Z2316 101),Z3445⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R Z2484 u80 80),Z3810⟩,⟨(R u114 Z928 114),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u114 Z2798 114),Z4020⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),(R u121 (R u107 Z2106 107) 121),(R Z3210 u122 122)⟩,⟨(R u1 Z411 1),Z1341,Z2361,Z3506⟩,⟨(R u78 Z654 78),(R u79 Z1595 79),(R (R u114 Z2593 114) u122 122),Z3909⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),(R Z2854 u120 120),Z4044⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1157 85),(R Z2167 u122 122),(R Z3259 u123 123)⟩,⟨Z475,(R u21 Z1452 21),Z2390,Z3609⟩,⟨(R u79 Z766 79),(R u37 (R u1 Z1677 1) 37),Z2647,Z3933⟩,⟨Z1001,(R u101 Z1940 101),(R u57 Z2927 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4123,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨Z247,(R u96 Z1225 96),Z2268,Z3325⟩,⟨Z505,(R u96 Z1530 96),Z2439,Z3701⟩,⟨Z895,(R u107 Z1808 107),(R u37 (R u21 Z2720 21) 37),Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R (R Z2058 u100 100) u120 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z379 u136 136),Z1294,Z2332,Z3471⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R (R Z1574 u15 15) u32 32),Z2488,Z3854⟩,⟨Z941,(R u37 Z1880 37),(R u56 Z2811 56),Z4027⟩⟩,⟨⟨(R u1 Z103 1),Z1128,Z2124,Z3227⟩,⟨(R u1 Z421 1),Z1358,Z2367,Z3522⟩,⟨(R u78 Z703 78),(R u96 Z1634 96),(R (R Z2615 u59 59) u179 179),Z3915⟩,⟨Z972,(R u37 Z1908 37),(R u56 Z2863 56),Z4049⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1167 85),(R u107 Z2198 107),Z3291⟩,⟨(R Z484 u14 14),(R Z1470 u157 157),(R u79 Z2412 79),Z3613⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 (R u65 Z1703 65) 101),(R u36 Z2655 36),Z3938⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u121 Z2940 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1057 21),(R u56 (R u36 Z2017 36) 56),(R u121 Z3137 121)⟩,⟨(R u78 Z291 78),(R u57 Z1242 57),(R u37 Z2281 37),Z3412⟩,⟨(R (R Z534 u15 15) u43 43),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z920,(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z4011⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4167,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1081 21),Z2064,Z3188⟩,⟨(R Z400 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,Z3489⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 Z1583 96),(R u114 Z2577 114),Z3898⟩,⟨Z946,(R u101 Z1890 101),(R u56 Z2815 56),Z4032⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3546⟩,⟨(R u78 Z707 78),(R u96 (R Z1654 u92 92) 96),(R (R Z2620 u59 59) u179 179),Z3921⟩,⟨Z982,(R u101 Z1932 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4056⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1171 85),(R (R u107 (R Z2220 u75 75) 107) u123 123),(R u96 Z3300 96)⟩,⟨(R u78 Z491 78),(R u85 Z1488 85),Z2416,Z3641⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1727 36),(R u56 Z2665 56),Z3983⟩,⟨Z1028,(R u37 Z1970 37),(R u121 Z2944 121),Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z3150 121)⟩,⟨(R u79 Z334 79),(R u121 Z1265 121),(R Z2299 u173 173),Z3424⟩,⟨Z567,(R u96 (R u78 Z1542 78) 96),Z2472,Z3767⟩,⟨(R u114 Z924 114),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u56 Z2769 56),Z4015⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),(R u121 (R u107 Z2093 107) 121),(R Z3205 u122 122)⟩,⟨(R Z404 u80 80),(R (R Z1337 u92 92) u122 122),(R Z2354 u14 14),Z3498⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u79 Z1587 79) 96),(R (R u114 Z2588 114) u122 122),Z3902⟩,⟨Z957,(R u101 Z1895 101),Z2849,Z4037⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1143 21),Z2156,Z3246⟩,⟨Z463,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u78 Z2375 78),Z3601⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R Z2641 u123 123),Z3926⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2923 57),Z4062⟩⟩,⟨⟨Z173,(R u56 Z1195 56),(R u107 Z2252 107),(R u96 Z3309 96)⟩,⟨(R u78 Z497 78),Z1500,(R u107 (R u79 Z2421 79) 107),Z3651⟩,⟨(R u21 (R u1 Z847 1) 21),(R u114 Z1757 114),(R u114 Z2677 114),Z3990⟩,⟨Z1038,(R u101 Z1986 101),(R (R Z3099 u122 122) u123 123),Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
