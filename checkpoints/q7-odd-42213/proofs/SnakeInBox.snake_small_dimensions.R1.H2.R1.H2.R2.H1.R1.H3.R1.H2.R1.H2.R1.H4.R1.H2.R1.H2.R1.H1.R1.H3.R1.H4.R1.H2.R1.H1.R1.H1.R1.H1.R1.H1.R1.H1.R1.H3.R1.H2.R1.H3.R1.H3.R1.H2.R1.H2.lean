import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2693871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (lf 1417261) (lf 132506252353681) (lf 2056437)) (node (node (lf 92368641532038) (lf 125355600674856) (lf 92368641532038) (lf 92368641532038)) (lf 417811) (lf 6241869907) (lf 210014909087806)) (node (node (lf 188423) (lf 131956697071716) (lf 188423) (lf 188423)) (lf 516155) (lf 59930162274341) (lf 3244331)) (node (lf 55528357437477) (lf 1695949) (lf 110016382146554406048989228) (lf 3359067))) (node (node (node (lf 2483101701) (lf 117657408552976) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14430134419) (lf 16712114405)) (node (node (lf 96217938911367) (lf 131953475846196) (lf 96217938911367) (lf 96217938911367)) (lf 12148056213) (lf 68725987057741) (lf 3195139)) (node (node (lf 153933775536136) (lf 16913465468) (lf 153933775536136) (lf 153933775536136)) (lf 811075) (lf 61029808365607) (lf 3408183)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 9298226494919463764140) (lf 3195235))) (node (node (node (lf 1543577607) (lf 15436333158) (lf 1543577607) (lf 1543577607)) (lf 12819226767) (lf 1098997070630109332) (lf 16712114393)) (node (node (lf 1812111379) (lf 16107724912) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 123710025162911) (lf 3490065)) (node (lf 103364428988556) (lf 117111747289221) (lf 128108608659625) (lf 3342661)) (node (lf 1384489) (lf 7449862223) (lf 1080995317913600174) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849681) (lf 9076798002144061571270) (lf 68726792364093)) (node (node (lf 3556941829) (lf 126458199326806) (lf 3556941829) (lf 3556941829)) (lf 1423205656064114732) (lf 141302345490649) (lf 3293473)) (node (lf 999903581552459926) (lf 127008023044231) (lf 876643) (lf 3342667)) (node (lf 15637749897) (lf 7583965263) (lf 141303419347153) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1080987069898670224) (lf 2056439)) (node (node (lf 11611021453) (lf 131952670539816) (lf 11611021453) (lf 11611021453)) (lf 837768498751226002) (lf 104576584825608357357961242) (lf 141304224751841)) (node (node (lf 5838659591) (lf 15772467302) (lf 5838659591) (lf 5838659591)) (lf 105015844126878) (lf 1603340847750348836) (lf 3457327)) (node (lf 55528894341157) (lf 1695939) (lf 132507057823949) (lf 3178845))) (node (node (node (lf 4630814725) (lf 131951059927056) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 46734814781461) (lf 16980549845)) (node (node (lf 927837191354310790) (lf 14228676692) (lf 927837191354310790) (lf 927837191354310790)) (lf 3422871575) (lf 1826911) (lf 3293443)) (node (lf 10671579283) (lf 1859779) (lf 1612349146650951718) (lf 3522871)) (node (lf 2751782919) (lf 14027432077) (lf 62129856897071) (lf 3375461))) (node (node (node (lf 4764917767) (lf 2031774) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 1761367) (lf 9445854497302812360920)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 94905178124558541550665754) (lf 1008928926708973774) (lf 3375385)) (node (lf 12617678988) (lf 1026932878448541828) (lf 136905372803301) (lf 3342663)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 62129856946225) (lf 3342701))) (node (node (node (lf 73735) (lf 1925283) (lf 73735) (lf 73735)) (lf 11879686289) (lf 9076798002144061472918) (lf 14020088513050138345532)) (node (node (lf 10182981059645083369476) (lf 16644751446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16980091067) (lf 140752589668568) (lf 3309861)) (node (lf 6509830161) (lf 4765294601) (lf 1925347) (lf 3375445)) (node (lf 483375) (lf 7583965261) (lf 8892402629997261095088) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 6107603027) (lf 2056419)) (node (node (lf 13758734477) (lf 13087703092) (lf 13758734477) (lf 13758734477)) (lf 33538661720085) (lf 14698569883) (lf 17249050849)) (node (node (lf 117657878806662) (lf 16107044971) (lf 117657878806662) (lf 117657878806662)) (lf 1548465) (lf 130307497435301) (lf 3326257)) (node (lf 125905692598437) (lf 1925339) (lf 132507057627309) (lf 3318163))) (node (node (node (lf 10000375941) (lf 11275583528) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 1531270608053633044) (lf 16443416757)) (node (node (lf 82209907429036952849072136) (lf 15033983072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 170427658059798) (lf 6510338135) (lf 3449251)) (node (lf 102815008776339) (lf 5167947781) (lf 9076870068535266394310) (lf 3178813)) (node (lf 6912598055) (lf 1062963875027648652) (lf 7449927727) (lf 3506533))) (node (node (node (lf 11208302727) (lf 12080021539) (lf 11208302727) (lf 11208302727)) (lf 62125695672361) (lf 1540278906820018198) (lf 8389615675)) (node (node (lf 12013723795) (lf 126458065109076) (lf 12013723795) (lf 12013723795)) (lf 16845873339) (lf 53332690051105) (lf 3490073)) (node (lf 105014032031887) (lf 6912860231) (lf 1117024664621465828) (lf 3457353)) (node (lf 1333091880732491784) (lf 16040714439) (lf 1657386792662171696) (lf 3285391))) (node (node (node (lf 2751537157) (lf 16912449571) (lf 2751537157) (lf 2751537157)) (lf 16174686377) (lf 136904298930391) (lf 1153060609606975676)) (node (node (lf 12147925125) (lf 15033262176) (lf 12147925125) (lf 12147925125)) (lf 16980091061) (lf 1859683) (lf 3375401)) (node (lf 417827) (lf 1477224662940811272) (lf 62129722662989) (lf 3490133)) (node (lf 1532077) (lf 7583965201) (lf 1007715) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 14430150867) (lf 1859763)) (node (node (lf 87420906365063) (lf 125356405981236) (lf 87420906365063) (lf 87420906365063)) (lf 11363464594523139899412) (lf 68725987057755) (lf 17248952545)) (node (node (lf 2214764553) (lf 16912449643) (lf 2214764553) (lf 2214764553)) (lf 1597507) (lf 9003056068993060733092) (lf 3473717)) (node (lf 125906229436549) (lf 6241787981) (lf 139104127393965) (lf 3473761))) (node (node (node (lf 13221666949) (lf 14228373588) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 117112149942421) (lf 16712130793)) (node (node (lf 936845489248256140) (lf 15436636262) (lf 936845489248256140) (lf 936845489248256140)) (lf 2039989) (lf 12913153249393756520526) (lf 3383707)) (node (lf 10403094669) (lf 55531042086981) (lf 9076870068535266164902) (lf 3350935)) (node (lf 127004935774343) (lf 7449747535) (lf 132507192058031) (lf 3424615))) (node (node (node (lf 13355835527) (lf 14227767331) (lf 13355835527) (lf 13355835527)) (lf 11879702697) (lf 122610110881991) (lf 16980598971)) (node (node (lf 1220629) (lf 16644735060) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 12986944728738600452128) (lf 3293467)) (node (lf 122606218043535) (lf 98531217821735768159698950) (lf 1117024664621449384) (lf 3195211)) (node (lf 11342749833) (lf 16040714383) (lf 1657386792527724592) (lf 3408241))) (node (node (node (lf 335881) (lf 13087604776) (lf 335881) (lf 335881)) (lf 434227) (lf 136354476007638) (lf 8255299647)) (node (node (lf 954862087049461892) (lf 138553498501216) (lf 954862087049461892) (lf 954862087049461892)) (lf 12685058221) (lf 8634112179769926238370) (lf 3506473)) (node (lf 1466531) (lf 876621) (lf 62129722466349) (lf 3424599)) (node (lf 1925295) (lf 132505178595473) (lf 811059) (lf 3375485))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (lf 3288703013) (lf 1080987069898670284) (lf 2007267)) (node (node (lf 92368641532036) (lf 126455112319016) (lf 92368641532036) (lf 92368641532036)) (lf 12550840499) (lf 6241869851) (lf 210014908956734)) (node (node (lf 5838659591) (lf 16644866148) (lf 5838659591) (lf 5838659591)) (lf 516143) (lf 1603340847750594628) (lf 3260715)) (node (lf 29139809902597) (lf 1679555) (lf 110016824881924623630434348) (lf 3391835))) (node (node (node (lf 4630585349) (lf 123154966773776) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 8043744303020015894674) (lf 16712114389)) (node (node (lf 113810124955783) (lf 16644472884) (lf 113810124955783) (lf 113810124955783)) (lf 9002857884217955877012) (lf 68725718556749) (lf 3227907)) (node (lf 155035032051730) (lf 1614019) (lf 1612349146651181126) (lf 3424567)) (node (lf 1368103) (lf 100344827939109294114897932) (lf 1957999) (lf 3228003))) (node (node (node (lf 2617319431) (lf 1294443) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 9002984002601856041108) (lf 17249018089)) (node (node (lf 5570207763) (lf 2031683) (lf 5570207763) (lf 5570207763)) (lf 4228358203) (lf 123710025097375) (lf 3522833)) (node (lf 10335977612) (lf 125907840311429) (lf 136905372803303) (lf 3211591)) (node (lf 26940786663461) (lf 7449731087) (lf 1076488969238724782) (lf 3195245))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 8191327264458147414166) (lf 1711436586065690716)) (node (node (lf 5704425477) (lf 14362173526) (lf 5704425477) (lf 5704425477)) (lf 1423205656064065580) (lf 141302345441489) (lf 3326241)) (node (lf 999903581552459918) (lf 963883583311200390) (lf 1007723) (lf 3490125)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 141303419314385) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1080987069898653840) (lf 2023651)) (node (node (lf 13758505101) (lf 16644374568) (lf 13758505101) (lf 13758505101)) (lf 1482805) (lf 14967070931) (lf 17249050873)) (node (node (lf 118208171532435) (lf 131956831289446) (lf 118208171532435) (lf 118208171532435)) (lf 1564861) (lf 130307766132963) (lf 3178801)) (node (lf 55528894275589) (lf 1794255) (lf 132507057823917) (lf 3244381))) (node (node (node (lf 10000343173) (lf 16644177936) (lf 10000343173) (lf 10000343173)) (lf 3154436111) (lf 51132995510293) (lf 16980549813)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 4228177943) (lf 53332690034775) (lf 3326211)) (node (lf 12550660251) (lf 1613893) (lf 128108608413863) (lf 3391803)) (node (lf 6912548903) (lf 15906480325) (lf 7584211023) (lf 3391845))) (node (node (node (lf 4765048839) (lf 16912728188) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 52232641372183) (lf 2056315)) (node (node (lf 10403094675) (lf 117661971955796) (lf 10403094675) (lf 10403094675)) (lf 12819341499) (lf 1008928926708908190) (lf 3408153)) (node (lf 87421577519247) (lf 1026937276495052932) (lf 132506789388457) (lf 3375433)) (node (lf 1333091880732508196) (lf 16040730831) (lf 62129856716849) (lf 3162479))) (node (node (node (lf 2751537159) (lf 16107462768) (lf 2751537159) (lf 2751537159)) (lf 16174686381) (lf 9076798001593970114710) (lf 1711436585126035516)) (node (node (lf 12147925139) (lf 138552827412566) (lf 12147925139) (lf 12147925139)) (lf 16980091067) (lf 140752589668560) (lf 3211559)) (node (lf 158336117121040) (lf 5436383241) (lf 2056427) (lf 3391829)) (node (lf 10994736881380318609442) (lf 62128917192781) (lf 9445818464107209818288) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 5704933395) (lf 2056403)) (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 16846119067) (lf 141303956250849)) (node (node (lf 2214780949) (lf 16108052592) (lf 2214780949) (lf 2214780949)) (lf 2105533) (lf 9003074085041039229124) (lf 3375413)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 139104127590605) (lf 3375457))) (node (node (node (lf 11074117765) (lf 12080889908) (lf 11074117765) (lf 11074117765)) (lf 91277957943850287122137102) (lf 12544200348022960848916) (lf 16712130791)) (node (node (lf 82209907429036952849055752) (lf 15301640259) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170428463366166) (lf 6510338127) (lf 3482023)) (node (lf 120407194820755) (lf 6778691653) (lf 9076870068535266394278) (lf 3244349)) (node (lf 6912532487) (lf 1695823) (lf 7449731119) (lf 3539301))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 1540282755446259734) (lf 1007707)) (node (node (lf 12013756563) (lf 14227955796) (lf 12013756563) (lf 12013756563)) (lf 12550824091) (lf 53332689952801) (lf 3522841)) (node (lf 122606218076303) (lf 6912925767) (lf 1080992019110461608) (lf 3490121)) (node (lf 11342766245) (lf 13893165199) (lf 13577312605488510795824) (lf 3309935))) (node (node (node (lf 2751602697) (lf 16912769148) (lf 2751602697) (lf 2751602697)) (lf 132503030800529) (lf 136904298930389) (lf 1153060609606910140)) (node (node (lf 14295408773) (lf 15772418144) (lf 14295408773) (lf 14295408773)) (lf 1548461) (lf 6913040483) (lf 3408169)) (node (lf 811043) (lf 180324605132808) (lf 62129722662957) (lf 3539285)) (node (lf 1925293) (lf 62128917192721) (lf 1007699) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 14698586323) (lf 1728691)) (node (node (lf 113809185431687) (lf 126455917625396) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136010772) (lf 68725718605909) (lf 1157563659344281824)) (node (node (lf 153933775552532) (lf 16913358972) (lf 153933775552532) (lf 153933775552532)) (lf 565315) (lf 9003074083391570215076) (lf 3506485)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 9298240007368016167084) (lf 3490145))) (node (node (node (lf 13221798021) (lf 14362591318) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 119311307415701) (lf 16712130777)) (node (node (lf 936845489248256136) (lf 1925187) (lf 936845489248256136) (lf 936845489248256136)) (lf 16711590057) (lf 123710025195735) (lf 3211535)) (node (lf 12684845205) (lf 55531042021381) (lf 9076870067985174806694) (lf 3547567)) (node (lf 127005338427527) (lf 6375989319) (lf 132507191861423) (lf 3457383))) (node (node (node (lf 11208417415) (lf 14228414548) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 119311441649815) (lf 16846119099)) (node (node (lf 3556941843) (lf 138552693194836) (lf 3556941843) (lf 3556941843)) (lf 68723570860085) (lf 1585320401457348640) (lf 3326235)) (node (lf 122608365592727) (lf 127008023109831) (lf 1925227) (lf 3244363)) (node (lf 15637749925) (lf 8781650092566125265038) (lf 132507192107217) (lf 3441009))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 136354476007636) (lf 8255168575)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 16980091061) (lf 1876069) (lf 3522857)) (node (lf 1859747) (lf 876623) (lf 68726792429645) (lf 3473751)) (node (lf 1532067) (lf 132506252353741) (lf 679987) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (lf 4094042157) (lf 1008921229322190992) (lf 2007251)) (node (node (lf 1155085) (lf 11275165736) (lf 1155085) (lf 1155085)) (lf 12148170899) (lf 6376087635) (lf 210014103650366)) (node (node (lf 712727) (lf 138553766936676) (lf 712727) (lf 712727)) (lf 12819325087) (lf 1603340847750594596) (lf 3309867)) (node (lf 55528894308389) (lf 1794253) (lf 110016824868412175078228012) (lf 3440987))) (node (node (node (lf 2483200005) (lf 125353990062096) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 1744981) (lf 16712114357)) (node (node (lf 113811198828687) (lf 138550545711156) (lf 113811198828687) (lf 113811198828687)) (lf 4228276263) (lf 12839366271999406669900) (lf 3252619)) (node (lf 155037179535378) (lf 1630403) (lf 1612349146651181094) (lf 3473719)) (node (lf 3154452519) (lf 14027432133) (lf 7584211047) (lf 3309923))) (node (node (node (lf 4764803079) (lf 1925278) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 1098995421161226388) (lf 17249018073)) (node (node (lf 1812127763) (lf 2031811) (lf 1812127763) (lf 1812127763)) (lf 4094124083) (lf 122610245099679) (lf 3358995)) (node (lf 12617728148) (lf 125908377182341) (lf 132506789404841) (lf 3227975)) (node (lf 22542605918217) (lf 100949364644900102929432590) (lf 1974385) (lf 3244397))) (node (node (node (lf 1140924423) (lf 15436374118) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 9076798002144061571222) (lf 1711436586065690684)) (node (node (lf 5704687637) (lf 15772336214) (lf 5704687637) (lf 5704687637)) (lf 12685107381) (lf 1153045214564909264) (lf 3178789)) (node (lf 999903581552427150) (lf 1035941177349128326) (lf 1941739) (lf 3359055)) (node (lf 483373) (lf 53331750412305) (lf 9445818464107210014928) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 1728595) (lf 2023635)) (node (node (lf 11610988677) (lf 138549740404776) (lf 11610988677) (lf 11610988677)) (lf 33538661834773) (lf 16846151899) (lf 141304224686305)) (node (node (lf 118208171532423) (lf 16644882534) (lf 118208171532423) (lf 118208171532423)) (lf 1564849) (lf 130307766132933) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 139104396091597) (lf 3277149))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 1531274456545771588) (lf 16443547861)) (node (node (lf 26939175854089) (lf 14362894422) (lf 26939175854089) (lf 26939175854089)) (lf 170428463464486) (lf 6510338139) (lf 3350935)) (node (lf 14698143899) (lf 5704884293) (lf 127008828350631) (lf 3440955)) (node (lf 56627600613383) (lf 13758931085) (lf 7584210991) (lf 3424613))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (lf 62125695688745) (lf 1540282755446358086) (lf 1024123)) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (lf 12685107379) (lf 1843297) (lf 3424537)) (node (lf 105014032031895) (lf 1630279) (lf 136904835899561) (lf 3408201)) (node (lf 1333088032240467976) (lf 14027448463) (lf 62129722499121) (lf 3211631))) (node (node (node (lf 2751537157) (lf 2031651) (lf 2751537157) (lf 2751537157)) (lf 132503030833297) (lf 123709622509781) (lf 1153060609606975724)) (node (node (lf 14295408787) (lf 125359358771296) (lf 14295408787) (lf 14295408787)) (lf 12685058221) (lf 1153045214564909264) (lf 3227943)) (node (lf 303139) (lf 180325276237892) (lf 1941613) (lf 3424597)) (node (lf 1433773) (lf 7584096337) (lf 9445818464106941382832) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 6107619411) (lf 2056371)) (node (node (lf 1171471) (lf 117659824472116) (lf 1171471) (lf 1171471)) (lf 1387141674136125460) (lf 1126021967331868826) (lf 17249018097)) (node (node (lf 1543675913) (lf 2031723) (lf 1543675913) (lf 1543675913)) (lf 2105521) (lf 9003074085041039229092) (lf 3391797)) (node (lf 125905424130181) (lf 1679437) (lf 139104127590573) (lf 3408225))) (node (node (node (lf 13221601413) (lf 1294403) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 1531274456545656852) (lf 16712130775)) (node (node (lf 792713258540826760) (lf 15302418532) (lf 792713258540826760) (lf 792713258540826760)) (lf 1396149972701069334) (lf 6376087639) (lf 3514795)) (node (lf 120409073901723) (lf 5704818693) (lf 8781695141208057757862) (lf 3309885)) (node (lf 88859811084653856798556166) (lf 5436465223) (lf 110620845065368920025317422) (lf 3359079))) (node (node (node (lf 10134610055) (lf 1335363) (lf 10134610055) (lf 10134610055)) (lf 11215841098488869093392) (lf 122610110882003) (lf 1007675)) (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 16845856923) (lf 53332555735073) (lf 3244315)) (node (lf 122608365592731) (lf 5839052807) (lf 1117020816129425576) (lf 3539273)) (node (lf 11879653543) (lf 16040845519) (lf 13577312605488510795824) (lf 3342703))) (node (node (node (lf 139273) (lf 98967321215016) (lf 139273) (lf 139273)) (lf 16174686353) (lf 123159866687700) (lf 1139548161054703804)) (node (node (lf 14295670933) (lf 131956428636256) (lf 14295670933) (lf 14295670933)) (lf 16980091053) (lf 106993846205060452603936802) (lf 3424553)) (node (lf 1351843) (lf 180325276237832) (lf 68727060930637) (lf 3359063)) (node (lf 1433763) (lf 132506252353743) (lf 1007667) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14295916691) (lf 9224480056518695862450)) (node (node (lf 96217938927759) (lf 12080472116) (lf 96217938927759) (lf 96217938927759)) (lf 12148170917) (lf 53332555767885) (lf 3162371)) (node (node (lf 153933104447496) (lf 16644964464) (lf 153933104447496) (lf 153933104447496)) (lf 581699) (lf 9003074085041038983332) (lf 3522869)) (node (lf 8412526040113757855906) (lf 6241755205) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 15033679968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 1098997070630109380) (lf 17249018101)) (node (node (lf 936845489248239752) (lf 1597547) (lf 936845489248239752) (lf 936845489248239752)) (lf 2039977) (lf 123710025195679) (lf 3440913)) (node (lf 12684845197) (lf 97926681115943859833552900) (lf 132506789404901) (lf 3178821)) (node (lf 783718705347707014) (lf 7449731143) (lf 131407143362735) (lf 3506535))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 11879702673) (lf 135804250415255) (lf 1135045110511911098)) (node (node (lf 5704425491) (lf 123159664394326) (lf 5704425491) (lf 5704425491)) (lf 68723570810925) (lf 1585320401457250336) (lf 3244321)) (node (lf 855771350710796430) (lf 118211393151111) (lf 893035) (lf 3260747)) (node (lf 128104447385737) (lf 1712209) (lf 132507192107185) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 3557187603) (lf 1794139) (lf 7449862207)) (node (node (lf 188435) (lf 15301697636) (lf 188435) (lf 188435)) (lf 16980091053) (lf 59930162520101) (lf 3162411)) (node (lf 1351717) (lf 876635) (lf 68726792429613) (lf 3490135)) (node (lf 1925307) (lf 123709085556881) (lf 1666398938913718322) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288702989) (lf 1080978823360118928) (lf 2007219)) (node (node (lf 9731940485) (lf 15771959336) (lf 9731940485) (lf 9731940485)) (lf 12550824083) (lf 6376087579) (lf 141304224751857)) (node (node (lf 5838659603) (lf 15435915366) (lf 5838659603) (lf 5838659603)) (lf 12819226783) (lf 1603336999258325028) (lf 3326251)) (node (lf 55528088969221) (lf 1925325) (lf 139104396091621) (lf 3490139))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 51132995624981) (lf 16980549861)) (node (node (lf 927837190414786694) (lf 14227767363) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228276247) (lf 12839492372788973043788) (lf 3260675)) (node (lf 155037179789339) (lf 1728707) (lf 1612345298024710182) (lf 3506487)) (node (lf 56628003282983) (lf 15906513101) (lf 62129856897103) (lf 3342691))) (node (node (node (lf 2617434119) (lf 16107421808) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 1098997070629994644) (lf 16712016089)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8254890043) (lf 122609976598687) (lf 3277077)) (node (lf 12617728140) (lf 954875284410613892) (lf 136904835915945) (lf 3293511)) (node (lf 26940786647049) (lf 14027448519) (lf 62129856946257) (lf 3309933))) (node (node (node (lf 2751537159) (lf 1335403) (lf 2751537159) (lf 2751537159)) (lf 132503030833321) (lf 9076770979996205891734) (lf 1711436586065559612)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 1548475) (lf 123709958062288) (lf 3227941)) (node (lf 8191210140077751713934) (lf 5436399685) (lf 1958123) (lf 3457359)) (node (lf 876589) (lf 6510223437) (lf 9445818464107210014896) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 7315365933) (lf 5839167571) (lf 2023603)) (node (node (lf 13758472325) (lf 12080144436) (lf 13758472325) (lf 13758472325)) (lf 29140480991253) (lf 14967070875) (lf 17249050865)) (node (node (lf 86871553228934) (lf 138553901154406) (lf 86871553228934) (lf 86871553228934)) (lf 2105535) (lf 130307766132901) (lf 3309873)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 139104396091565) (lf 3211615))) (node (node (node (lf 13221568645) (lf 1335454) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 1531274456545771540) (lf 16443547829)) (node (node (lf 82209907429028706310520840) (lf 15033172035) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 170428463464470) (lf 53332690001999) (lf 3416479)) (node (lf 14698111123) (lf 6778626117) (lf 131407143297191) (lf 3522875)) (node (lf 3154436103) (lf 15906480269) (lf 7449927759) (lf 3457381))) (node (node (node (lf 10134560903) (lf 11275624488) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 1540282755446358038) (lf 8389615707)) (node (node (lf 10403111059) (lf 125358553464916) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 53332690051153) (lf 3473689)) (node (lf 122606218076311) (lf 5839118407) (lf 136905372803241) (lf 3424585)) (node (lf 1333091880732508168) (lf 14966972615) (lf 1657386792662171728) (lf 3244399))) (node (node (node (lf 73733) (lf 2031779) (lf 73733) (lf 73733)) (lf 11879653521) (lf 136903762043093) (lf 9445872513900345131196)) (node (node (lf 117110136283283) (lf 126458870415456) (lf 117110136283283) (lf 117110136283283)) (lf 1548469) (lf 140752589619408) (lf 3309863)) (node (lf 319523) (lf 1477224662940811272) (lf 68727060930661) (lf 3473749)) (node (lf 1417379) (lf 6510223377) (lf 9445818463007429755056) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 11611185293) (lf 5839151123) (lf 1859795)) (node (node (lf 1216014783430647814) (lf 123157382692916) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387137825643986964) (lf 53332555817045) (lf 17249018081)) (node (node (lf 2214780937) (lf 2031851) (lf 2214780937) (lf 2214780937)) (lf 140750240579760) (lf 8707908163813707907236) (lf 3424565)) (node (lf 125906229502117) (lf 5436448837) (lf 130307497500845) (lf 3440993))) (node (node (node (lf 11074183301) (lf 1597598) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 119311307530437) (lf 16577781975)) (node (node (lf 936828446616682632) (lf 15435874371) (lf 936828446616682632) (lf 936828446616682632)) (lf 1482921) (lf 6376054863) (lf 3547567)) (node (lf 981886983952621714) (lf 6778560517) (lf 9076843046387410583718) (lf 3326269)) (node (lf 127005338443943) (lf 6376005711) (lf 132507192058063) (lf 3408231))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 11216124826914795126800) (lf 119311441748167) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 131955623329876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3277083)) (node (lf 105014031999119) (lf 6912794631) (lf 1117024664621465768) (lf 3162443)) (node (lf 11342766217) (lf 14966972559) (lf 1657386792661942320) (lf 3375473))) (node (node (node (lf 2751602697) (lf 11274838056) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 136354006221012) (lf 1153060609204256956)) (node (node (lf 117110136283269) (lf 16644833376) (lf 117110136283269) (lf 117110136283269)) (lf 2072765) (lf 15504023779) (lf 3457321)) (node (lf 1368227) (lf 180325276221448) (lf 68727060930605) (lf 3408215)) (node (lf 1532079) (lf 123709085573265) (lf 811091) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 116557896908816) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 14698602707) (lf 16980582645)) (node (node (lf 113810124972175) (lf 15772057652) (lf 113810124972175) (lf 113810124972175)) (lf 12685058213) (lf 68725987057749) (lf 3187075)) (node (node (lf 153933775552520) (lf 138554572243056) (lf 153933775552520) (lf 153933775552520)) (lf 680003) (lf 1892455) (lf 3359031)) (node (lf 8412490009117514285188) (lf 7315497029) (lf 9298240007368015970476) (lf 3539297))) (node (node (node (lf 1105927) (lf 15302115428) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 972894631594852500) (lf 16712114409)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 16644473000) (lf 123710025162959) (lf 3457297)) (node (lf 12684796045) (lf 125908377247941) (lf 136904835916005) (lf 3227973)) (node (lf 1035923583015338118) (lf 5302181903) (lf 1080995317913796782) (lf 3539303))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 16174686383) (lf 118211661586583) (lf 2072701)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 1423171021246464044) (lf 1585320401323032608) (lf 3277089)) (node (lf 999886538786652302) (lf 127007486173319) (lf 909419) (lf 3293515)) (node (lf 15637815465) (lf 6510223439) (lf 141303419363537) (lf 3482023))) (node (node (node (lf 92368171745412) (lf 123156577386536) (lf 92368171745412) (lf 92368171745412)) (lf 483379) (lf 6376104027) (lf 210014909087838)) (node (node (lf 5838659603) (lf 15772450916) (lf 5838659603) (lf 5838659603)) (lf 1564735) (lf 55531981545509) (lf 3195179)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 68726792233005) (lf 3539287)) (node (lf 1053944579064430754) (lf 132505178579089) (lf 2023669) (lf 3441021))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5a491c3530899 0x249e36689258fe6 0x1934341492989b6 0x24b6207844e9257) (w 0x24be10a82170281 0x24c633185f30859 0x1ac435987ff0ede 0xccc28487ad0f5e)) (q (w 0x17cc34149338ade 0x24de3fe87aa926b 0xeb404949398fb2 0x19dc30086729277) (w 0x19de07282948ce7 0x20243ba493d84f2 0x114c4a0c74b127f 0x149c2fc82b09287))) (q (q (w 0x1acc35a87bb0e4e 0x6ac229877b0efa 0x202438f46b386a6 0xabc4a3c6c9128b) (w 0x252e13c811b1293 0x1ff43fd494d81ca 0x198c4a8c795129f 0x1a4aac4db12a7)) (q (w 0x14724abc06700da 0xab228bc5170c06 0x6340f58303034a 0x1a7c35286e50e02) (w 0x1476003869d0d46 0x1a024acc1050235 0xb3c09b495b8b4a 0x257e0a1814912bb)))) (q (q (q (w 0xaba4b0c93f0d91 0x203439386830bea 0x1de43be86b10d6a 0x25962fd844e92c7) (w 0x110401c80ed0035 0x181421f4967887a 0x184c220443f888e 0x25a6314866d088f)) (q (w 0x10ba4b5c279055d 0x2024403496d881e 0x11a24b8c7f912df 0x1f62231c4630c1a) (w 0x173c3318469929e 0x22942c3889892e7 0x161c46749759142 0x24824bbc8d711b6))) (q (q (w 0x23e24bcc6250c56 0x19b24bdc68b0d2e 0xc1c0ff497d8c12 0x13cc291497f860a) (w 0x1dd440487689303 0x1d663fb87589307 0x404b837f0d76 0x20243c940038006)) (q (w 0x137435dc807012f 0x261e4c18430930b 0x262635c87e50bf9 0x19224c5c61f0c91) (w 0x1fcc38b498d8c46 0x26463c984dc931f 0x264e3dd87df0ef5 0x1daa4cac5f70a0d))))) (q (q (q (q (w 0x26663ca89978ffa 0x1dd24cdc5870a25 0x1e743cd4097812e 0x1abc38a82968f37) (w 0x267e326867e933b 0x1db24d0c01f052d 0x1c6c14b49a38fe6 0x19fa4d2c7710d6a)) (q (w 0x26a622689a78be6 0x137a4d5c7f50e61 0x26b63b586af0f2a 0x4924d7c64d0d01) (w 0x98c0ff49b18906 0x8bc11582ac84c7 0x8be38f82ac8457 0xa5a4d9c091028d))) (q (q (w 0x20243eb49b584f2 0x189430f88a4936f 0x26ee2c386729373 0x26f630f862911b1) (w 0x1d7a4dfc7fd0fb1 0x7ac1bf87050f22 0x18ac30f88a29383 0xefc1e189a89387)) (q (w 0x18ac1788670877f 0x26a616c86708787 0x1c1e0f586ad0e0d 0x11024e2c60508cd) (w 0x17e428349c78832 0x272e32c81fe9393 0x11024e6c5a50d09 0x1ff438a49cf8c52)))) (q (q (q (w 0x21bc462801a93a3 0x274e2c68672918b 0x1dba4d2c9a50861 0x10c44eac7af0fbe) (w 0x26b421a49d78a0e 0x27663ce8770935b 0x1ed24edc56d0ce5 0x277e3d489dd9012)) (q (w 0x149a4f0c6530d05 0x195c24a49e393be 0x279e2fd843093cb 0x201a382c70503d5) (w 0x26de2eb8807936e 0x1ed429149e98d0a 0x27ae27985a50d72 0x6a4f6c935089d))) (q (q (w 0xa22417c82f106e 0xaf415c81bd03ee 0x263c3ff483782ee 0x27c63f987fe93df) (w 0xa6c4f9c9ef0ccd 0x27de20c896693eb 0x27e638a87fd0de5 0x5741e7848f0991)) (q (w 0x196c30e44c982ca 0x27f6258844c93f7 0xa524ffc6b90eea 0x1d643e64a018bf6) (w 0xd8a3e6c5b506fe 0x17c0bb832513ee 0x280e3f9877893ef 0x281e2268a05901a)))))) (q (q (q (q (q (w 0x1e5c504c7f30e9d 0x283626e83751417 0x2034391c7f30e45 0x1a0c508c2ad141f) (w 0x28563f886a29427 0x167a50bc0070e02 0x286628985190432 0x1f6c50dc7f30de9)) (q (w 0x1d6a50fc1cb143b 0x28561bf8007142a 0x199a4a9c95309ad 0x288e26f8a2192a2) (w 0x1412512c2790525 0xb643324a278be2 0x28ae4ff87689453 0x28b63b587fd0e99))) (q (q (w 0x1252117c6b9045d 0x164c28a4a2f825a 0x28ce2fc82ac9463 0x7fa51ac2790559) (w 0x141a175c2eb05fa 0x25143a54a37830a 0x1aae35686aa9473 0x10b4356c5f70a05)) (q (w 0x28ee357876b0f56 0x20dc30e84930cb9 0x58c0b280cf08be 0x1e6c26b445f80be) (w 0xcac2894a3d9022 0x29063ce877c947f 0x33c0884a438e4e 0x4460c281ca819f)))) (q (q (q (w 0x1872522c64d0cc5 0x11d43244a478cae 0x292e0c285089493 0xc5a526c95109bd) (w 0x103c2264a4f85b2 0x294e1f684de94a3 0x179252aca2109b5 0x192252bc5ed0426)) (q (w 0x6f252cc62308de 0x6f252dc23503aa 0x297e0bb8a5d857a 0xae446f81851129) (w 0x1be40e6817d0a2a 0xfb41ba87530d6a 0x21f4473859f00f2 0x7b411a81b70bda))) (q (q (w 0xd8c1c083c714be 0x68c1a6832511ca 0x197c296852f00be 0x4142294a5f8a56) (w 0x1d2c35c877514c3 0xd341f6807906ea 0x299652182b094c7 0x299e082827908a6)) (q (w 0x29ae1a68a698962 0x29ac43a84b114c5 0x29ae53488a094c7 0x298c1b183c70bda) (w 0xc9415c81bd046a 0x17c0d18177069a 0x297e295852f14be 0x1be4536c79d0ea5))))) (q (q (q (q (w 0xaf452f4a6f86ea 0x1b4e35b86d294bf 0x8f411d845f1071 0x235415e81bd03ee) (w 0x192452f8a5908b2 0x14ac02f81770c66 0x235a52fc65f0a5a 0x19942b6856f0bce)) (q (w 0xa4c38b86b10ffe 0x8d413c831705b2 0x19340bb81bd0476 0x179a538c87b030a) (w 0x29c2539c2490ada 0x188444988cf057a 0x17c52f86250c46 0xdd252fc52f0a56))) (q (q (w 0xfb42ec4a7180f2 0x29de1f984dc94eb 0x10d2537ca6f0399 0x179c4504a798666) (w 0x10b253dc56d0ade 0x268c3ff4a7d8666 0xcac331843514ff 0x2a0628a85190ada)) (q (w 0x1dc433385f3085d 0x1c6c35886b50ffe 0x1a8c00347178e2e 0xb6449e4a838d4a) (w 0x2a1e3108a80950b 0x17ec358876d085d 0x1c5c33382950ffe 0x2a2e31085129513)))) (q (q (q (w 0x2a3621a8a2d06dd 0x5f40c28a8711bd 0x103c515842e951f 0xa5c2fd842e9457) (w 0xc5a548c7150ed6 0x482549c23b046a 0x2a4c0de49299252 0x17c0bb8a8905b2)) (q (w 0x297c07282bd093e 0x124c06b4a958c9a 0x66430e801b0cba 0x7e40fb829d0542) (w 0x124c0b38832853b 0x2c41b861d0cba 0x8f411d829d0336 0x6f40f681f703f2))) (q (q (w 0xa76310865f02ee 0x168254bca2d06e5 0x2a662f385ed074e 0x21d254dc2b91131) (w 0xae453d4a9d8572 0x73c2fb82490a06 0x1dac3d586f9085a 0x1d343a986af0d6a)) (q (w 0xccc54e807906e6 0x1eae24f81a31536 0x198c2b6829d0a29 0x29ee24f87fb0c9a) (w 0x167c54dc3dd0bd9 0x146419583ab06de 0x7b40fc82350a2a 0xd3419281bd053a))))))) (q (q (q (q (q (q (w 0xa7632f805f02ee 0xa7254fc12b02c1 0x29ec357874d00f2 0x11d422b845908b6) (w 0x1eac26684250c92 0x297c15e8a95069a 0x17c295852f0a5a 0x2a5454e83250c66)) (q (w 0xd343d58621057a 0x297c15e852f0a56 0x1cc08f429d952a 0x27ee20f89fa8f57) (w 0x226252fc07906e5 0x1c1c3ea4a7b8666 0x2a861cf8662952b 0x1bea37ac9250de9))) (q (q (w 0x24960e786fb8d6e 0xab4394c6b70e51 0x2a960db81fe9547 0x22642b786951141) (w 0x2aa617f8680954f 0x1e4555c3ed06e9 0x2abe0958146955b 0x1c72558c0e51369)) (q (w 0x1dcc55886b78d6e 0xc7c19085fc9567 0xa41f68a8c956b 0x1c010818b1202) (w 0x1c0435286a3156a 0x3f42ae816d03d6 0x198c55883030202 0x1ffc38d82ad0562)))) (q (q (q (w 0x1ac435a871f0fca 0x1da43b687710d72 0x2a2416d82dd04f2 0x1db624f80e50c9a) (w 0xdb23b8ca1703d5 0x1fec1f686af0e9a 0x29ec34a86631142 0x1db23f2c49f154e)) (q (w 0x127c0d184350d2a 0xccc32687e501ca 0x135a3b6c34d053a 0x117c35884a90f2e) (w 0xdd441f87e58e9e 0xfb40fb823d00f2 0xaf448081bd1102 0x1db447f8695061e))) (q (q (w 0x17c0bb8633069a 0x18f424f865f0a5a 0xcc0a4476d853a 0x7b40cd8037142f) (w 0xb640e98177037a 0x19340728a89150e 0xdd43f28832950f 0xfb403c81f7047a)) (q (w 0xaf44508875037a 0x2a1c44f8695061e 0x18cc1a6863d0eda 0x14b4295805f02ee) (w 0xc3e24f829d0cbe 0x2a423b6ca0b09bd 0xcac28c47e581ca 0x1dac3f2843502fa))))) (q (q (q (q (w 0x1c5c14a4a8781ca 0xfb41b64a918bea 0x1c0638081ea956b 0x2ade3318a7f085d) (w 0x1fe421785f30cc5 0x17c42814ab98ed2 0x1d6e3ad837e9577 0xc3a55ec2e503fd)) (q (w 0xbe455e430f8572 0x10b42f98666957b 0x2afe357876b0ff6 0x1e643eec7df0fb9) (w 0x2b0e199836c9583 0x2b160bb8a5b0bd9 0xf0c563c6150545 0x20de41b861c9593))) (q (q (w 0x2b2e38a87fd0d95 0xa5a566c9370e99 0x1c543b58acf93ce 0x2b4609086cb0d5e) (w 0x1fa569c9370de5 0x39414b4ad5805a 0x1d463ef875095af 0x34c1444ad98d9e)) (q (w 0x2b6e044821e81a7 0x52256eca2d0861 0x1dac21a4adf810e 0x1d440b476b8d5e) (w 0xbdc5494ae180f2 0x5dc34581bd15c7 0x137a572c2bd00be 0x1452573c121124e)))) (q (q (q (w 0x1ff45434ae98b2a 0x2bae3458648950f 0x1b2a576c1830a39 0x1a740034aef932e) (w 0x1e40e6469d8d3e 0xccc0c28ad08d3f 0x18844dc890501ca 0x7b452e4ad180f2)) (q (w 0x5a441682751532 0x297634a891b02ee 0x2b44578c2bd1119 0x212a52ec62114ba) (w 0x7dc11e823b08be 0x192422c82bd037a 0x17c0bb863314ba 0x246c296852f0a56))) (q (q (w 0x2bb222fc91f0d2a 0x4041058a5d830a 0x24f4558830101fa 0x1c7c38a82ad0562) (w 0x1d2c3a686b90d5e 0x229403c8aab04f2 0xd3415e82b9111a 0x231c43889190346)) (q (w 0xc3e1878ae508be 0x114422fc93f0e25 0x1c5620781051562 0x1b3c37bc7df0ded) (w 0x1c561a6871490e3 0x4144ac896108a1 0x2a1c3bb4959881e 0x61422884d1120a)))))) (q (q (q (q (q (w 0x22340828a6712b2 0x68c1a68715057a 0x23ac207852d0a56 0xae445280e5061e) (w 0x2a1e20789fc8e2b 0x9e4568ca6508a1 0x103c38a89b9020a 0xc3c0d1834d11d6)) (q (w 0x127c0728a2a8e2b 0x2bb635b8ad695cb 0x2bce2178aef0235 0x16d416f89ab0f95) (w 0x157411883b90b8e 0x24ac33f820f0586 0x203426b86670cc6 0x1ae435887930ff2))) (q (q (w 0x12c44fe87750ef2 0x127c28f834d0c9a 0x5c456b46b1881e 0x2b9435847cb82da) (w 0x1c8415846b1869a 0x13243f280fb0d5e 0x21f411e823b151e 0x17c0d18177037a)) (q (w 0xaf413c864d01ca 0x14b429584cd1076 0x8ee18786b1093e 0x1ac411d82b91129) (w 0x47a11dc30f0e2a 0x255c003852d8202 0x8ea351c6a50d46 0x1fcc36646a58d16)))) (q (q (q (w 0x1ac60bb8a5a8d5f 0x8ec30f86a51491 0x13343198425061e 0xc941b1423b8a56) (w 0x1a965658296861f 0xf1c1b146cd8242 0x29aa38ac3250bda 0x1f962248715069a)) (q (w 0x1c563f2871511cd 0x404180825114b9 0xab40e781cd01fa 0x1ad438f86f90562) (w 0x2aac3a587530d72 0x225435ac27900f2 0x22ac42e88e310fa 0x255e13c82b08fcb))) (q (q (w 0x11bc38a8a630fc9 0x1c5630f8649069a 0xf744bb818514dd 0x1ad446b8ac50bce) (w 0x234c43d889300f2 0x1ac438a8859114e 0x18cc1a682bd0572 0x14bc295805f0346)) (q (w 0x1102295c65f0476 0x1a2c295452f81b2 0x1c561a285188a57 0x47a4d5c5fb08a1) (w 0x1d2c5564a4980f2 0x2976070812094b7 0x1ad2531c69511ad 0x234c4538859069a))))) (q (q (q (q (w 0x29ae0c281cc8d6b 0x224c0d186b514c5 0x14ac46d829d0572 0x1c7c15846b58476) (w 0xaf443d46b98d72 0x8ee11d86b514c7 0x17c0bb832512cd 0x8ec20c846f0c46)) (q (w 0x259e53488ea8d6b 0x512537c05f061d 0xaf43f24a8f8252 0xae4534869511ce) (w 0x1ad61a681a30d6a 0x2e23f2c0630175 0x11bc4fb4a698112 0x5224fbc62314de))) (q (q (w 0x25c26e4ac5811a 0x2b6408f409788a6 0x9b613680b895cb 0x59257ac345087d) (w 0x1e45354af781f6 0x2bee258887c95f3 0x20cc0b180cf02c9 0x12c4229896305fe)) (q (w 0xd3435a8895020a 0xf4c1e782b900be 0x68c4b340cf86b6 0xd6c067829d114a) (w 0x33e15c852b069a 0xa761928a5906c5 0x33e11d80cf13ed 0x2d405d808b0805)))) (q (q (q (w 0xd8e404874a8477 0x14ae38f88090de1 0x51235ac6870bd9 0x1ca415a471f825a) (w 0x259e2b78662856b 0x17f42da81731529 0xb6c14683b90462 0x24ac2ae820f0b8e)) (q (w 0x198c33384d70cfe 0x1fe43c9880d0fda 0x1df440487f30f3a 0x2a1c51587750ef2) (w 0xa3624f864d081e 0x1de616a82d30c39 0x1992146c4b10519 0x1e3a3bec57705ba))) (q (q (w 0x29a3acc37f0eb2 0x200c4b3478f847a 0xb9c17981fe93ef 0x19fc40385d09457) (w 0x2a562d6824d150f 0x146457ec3ab0a29 0x2c06195843e95ff 0x10b2581c3c709cd)) (q (w 0x2c16199866b14fe 0x110a583ca1d039d 0x20243d44b098832 0x2c362fc85049617) (w 0x1c743d68b0f852e 0x20143ff873b0fe6 0x17e421582968e3b 0x1ea433185050a12)))))))) (q (q (q (q (q (q (q (w 0x15bc0c287f90e26 0x17b41d385e69623 0x2c5643881209627 0x11d258bc079039e) (w 0x1e40e74b1986b6 0x11442fb85229637 0x2c7e1f88374963b 0x19fa590c5a50cfd)) (q (w 0x1fcc40649b7936e 0x14fc27b85369647 0x1d341bb4b258c66 0x2ca65168376964f) (w 0x19944f8c9f10f59 0x1182596c5091657 0x12ec2304b2f897e 0x10842334b31883e))) (q (q (w 0x2cd62f886629667 0x260e4968983085d 0x206259bc79d0f79 0x264c2284b3987e2) (w 0x2cdc3a94b3b8a52 0x2cf61e885c0966f 0x270259fc2170291 0xdca5a0c5af0b62)) (q (w 0x1fcc3ed4b439282 0x2d1e3dc85d1168b 0x14925a4c7d70bad 0x13cc2d2856f168e) (w 0x2d2e2d28522968f 0x148a5a6c5a50ba1 0x1fcc3d64b4f8be2 0x27564ea85028f5b)))) (q (q (q (w 0x26da591cb230f71 0x1f7c3dd49b78c9a 0x103c53d84308f77 0x2d4e26084ec96a3) (w 0x2d561fa84bf09d9 0x19925abc4bb09d1 0xd3429d4b598ade 0xccc2b78b2c96b7)) (q (w 0x2d761b58508965b 0x1d3a3d7c7df0f5d 0xddc2ec874f968a 0x2d7e03b83f1168b) (w 0x14da5b0c09d048d 0x149a5b1c1a3069a 0x4ac16b4b65869a 0x2da6195850696cf))) (q (q (w 0x19ba5b5c12b0289 0x16944684b6d8b0e 0xd4c4734b6f91ae 0x141c585877496e3) (w 0x13cc1a9833308a2 0x2c2e02985368eeb 0xdd25b9c4a902c9 0x17623a9c79d0ea6)) (q (w 0x2dde3318b7588d2 0xdda5bcc02f0a31 0xfc41bb4b7b8656 0x2dfe1d384ee96fb) (w 0x2dda355c6ab000d 0x1dc1bb4b778c9a 0x2e0e3db85249703 0x17425c2c4f30a49))))) (q (q (q (q (w 0x149a3fdc7fb137e 0x19d24dfc35309e6 0xf6a5c3c56d0c96 0xd4c59d4b89813e) (w 0x94c48f4b3b8b4a 0x94c4134b8b905a 0x94c46b4b8d9216 0xd8c1b94b8f903e)) (q (w 0x2c8c34243638f6a 0x1ee63f987b88f6b 0x14c25c8c4a909d1 0x103c4c14b9389ee) (w 0x2e56286866c9307 0x19b45cbc6110a35 0xcc10b819e9733 0x24ee01a893a9737))) (q (q (w 0x2e6a3c7c0570f1d 0x5e41444b9b82ea 0x19762b5865c8513 0x16fa2e1c5670b85) (w 0xc941b245bf8ace 0x13e619484f886cb 0xd1a211c3270845 0xc8c1a443478646)) (q (w 0xd2e191834a8693 0x6fa0dec1770379 0x159c2e041bf82ee 0x16762b2859c8b83) (w 0x166a2cfc5650b3d 0x15942d0459b8aca 0x67e0ba819e8b43 0x6820cdc1750335)))) (q (q (q (w 0x5d40ce41a182ea 0x296631a8a58833b 0x2cf2069c2d301a5 0x15742c242d38ace) (w 0x160e2ae85828b0b 0x6d22c0c55d0b01 0xc6c19e41b582de 0xd6618e8358867b)) (q (w 0x13d22dac55f0b69 0x5b40c644f58ac2 0x63e0b6818e831b 0x2ba2518c6271461) (w 0x18b438a4ae98c4e 0x2cf63138b988e2b 0x2d7a1dfc4b7077d 0x157c5a04b5f84a6))) (q (q (w 0x14760b6851c9683 0x1a354c6a9000d 0x1a9c00346a18d42 0x31e36280c6800f) (w 0x7aa353c6fd03d5 0x1c0c0f546c58dfe 0x8ce384823283d7 0xb2237ec72b0591)) (q (w 0x1cbc16446ff8e5a 0x1c0e3ab837e8593 0xdfa384c75d06fd 0x1d841bf472b8ebe) (w 0xe8e3b183a286ff 0xf12396c7650789 0x1e0424443c58ece 0x1d5e3c184888e5f)))))) (q (q (q (q (q (w 0x12223aec7870911 0x1e8c27a44898f0a 0x1d863d384f48ebf 0x13d23b1c7a109e9) (w 0x1f9c2fe44f58f4a 0x1d9e3f485fc8ecb 0x17f23c0c7ef0bf9 0x1fac2fe47838fda)) (q (w 0x31e40480c68bfb 0x1cba396c8090e59 0x1ff437e472f9012 0x1d5e3fe87568dfb) (w 0x1afa3b2c7fd0ec9 0x1f7c11946bf8fbe 0xf163ef83c48467 0x1b023b3c7f30ecd))) (q (q (w 0x1e7436846c18f3a 0xe8e3ce83a28da3 0x1b0a3aec79d0eb9 0x1cec16446c38e76) (w 0x1a9e3fa86a68593 0x1f0a381c7f50e05 0x1fdc350473b8fee 0x1b163fb86c48d43)) (q (w 0x1b9a3b1c7f70ec5 0x1fc437646e78fe2 0x1cfe3f8873e8ddb 0x1d7a3a2c7f10e89) (w 0x1f44003475f8fe2 0x7ae3e881ea800f 0x1b62384c7d10e11 0x1e4437046d98f22)))) (q (q (q (w 0x1d1e3c887468dc3 0x1caa354c7910d51 0x1ce436d472b8f22 0x1cde39c87368db7) (w 0x1c42371c7390dc5 0xe2400d47118e72 0xc9e193801a8713 0x6a191c3230035)) (q (w 0xc6400d4739917a 0xc96192801a8633 0x6a194c3290035 0xe3c00d43838706) (w 0x1e1643c801a871f 0x6a3c3c8b50035 0x232400d47919152 0x1e86460801a8f3b))) (q (q (w 0x6a3d1c8ad0035 0x22c400d47a59172 0x1f0e448801a8f4f 0xe4a00dc81d0035) (w 0x215c1c940198032 0x3e00783928fa3 0x1f4200ac0150725 0x5ec27c439390d2)) (q (w 0x34e0bc80d289f3 0xc6239cc8670e71 0x5ec194431990aa 0x1d860b987608653) (w 0x1d8a27ac17309e9 0x5cc3af476382e6 0x1d7e427878482e7 0x1e423c2c8630f0d))))) (q (q (q (q (w 0x21cc3ce478790b6 0x1e7643587a08f23 0x1e923d0c85f0f45 0x21843d347a390ca) (w 0x1e9e42987c28f4b 0x2c3a00dc8150035 0x272414947c3830a 0x9ec3b847d1830a)) (q (w 0x24dc3e847df84fa 0x6446247d193a2 0x1f9e48b800f002a 0x1adc3d68b0d0525) (w 0x15bc33288050ffe 0x1ca415747e9830a 0x19c23f6c8130fd7 0x184c3f7c59d0436))) (q (q (w 0x18a4220843f0756 0xd5454147f192d2 0x1fce2278453082e 0x1fd645085a51135) (w 0x24b23f7c7ef0cd9 0x28742ec47f792c6 0x1cc1f981d10ffb 0x1ebc282480984a6)) (q (w 0xa4c2f888158e32 0x17d42b781850fd2 0x207616c87e98fd2 0x14ec42bc5a30d01) (w 0xaba43cc6110c96 0x1f7453a489184ee 0x22b65cd81489153 0x24dc4a78b350a09)))) (q (q (q (w 0x104c2088a149163 0x22e61f68376916b 0x2bbc21a48bd8666 0xdda464c1211183) (w 0x276c2ec476d8eda 0x265c4f3829494eb 0x84c4e54b0f93a2 0x2a224e5c6730ce2)) (q (w 0x6b43b84a899522 0x9740ff4a91834e 0x3f45414b3584d2 0x16940d585249733) (w 0x12b44f04b9d89e6 0xf8c1f5837e93c3 0x2e7c329872e973f 0x1d92397c4d509a6))) (q (q (w 0x17642eb84fd0cf2 0x1aa406080c30e5e 0xabc18087070e0a 0x6a40d282a304ee) (w 0x73c0be8181030e 0x36408c811303a2 0x73c155811c8187 0x120c14080c689fb)) (q (w 0x135c1bf86a90902 0x1c140368067022e 0xc0427e867d0e0e 0xabc06281248907) (w 0x19e6329867e818b 0x1cbe26985cb173e 0xa8c2ce86150ce9 0x5245cd80890116))))))) (q (q (q (q (q (q (w 0x15c42e74ba18c56 0x12cc256867d0e56 0x1c1c382872f09ae 0x3645d0472f8602) (w 0x119a5d1c5c50382 0x172c3424ba58c26 0x12b433c4ba789a6 0x1c1a33cc5cb173e)) (q (w 0x172c5cf86810caa 0x6ac5c24ba993c2 0x2eb61418b669757 0x2ebe18b8b350cb2) (w 0x2ec608f82ab039d 0x141427885590a65 0x17240e081a30386 0x2ece31b85c50b46))) (q (q (w 0x2ed62eb867d09b9 0xfac5dbc8b5085d 0x120a5dcc4d507c6 0x175c2b985710b56) (w 0x4645dc44838bb2 0x1dc25ddc06d00ce 0x6040c381a901ba 0x13f60e881cf09fa)) (q (w 0x22d41bf8497085d 0x15cc2b885ab0e0e 0x1b45dd85d90bae 0xb5a5ddc11900ce) (w 0x7fc09482850cae 0x27c04e88c50fce 0x21c04580890132 0x245c43780bd0176)))) (q (q (q (w 0x2ef41ee8482977b 0x2eec3b489970f2a 0xbfc27e80630232 0x245443683010606) (w 0x5a441588491186 0x104c28084308907 0x1c045dc8a830bb2 0x73c0c081870352)) (q (w 0x25140618bbb03a2 0x120c36586c9132e 0x21b418083030c56 0x28ba061c8c3122a) (w 0x120e32b84c5083e 0x13f45dcc6d30fc5 0x21b418083030186 0x35a061c8c3122a))) (q (q (w 0xa1427ec4210216 0xdfa5ddc0eb0252 0x19f438384d7092e 0x175c2b985710b56) (w 0x1e6c3ed83ed0bb2 0x1e406186f91436 0x21b448a88c31206 0x30e18a83030602)) (q (w 0x21bc48b8b351055 0x1bec3698bb0977b 0x1e7c3f18bb49763 0x2ed403c8bb0976b) (w 0x23640618bb587da 0x10bc08982ae8187 0x134c34189350bea 0x22441514bbf89aa))))) (q (q (q (q (w 0x2852448c0d90226 0x161250ac1870ae2 0x10ba5e0c72b0f8e 0xb2409284970822) (w 0x1c1436b82e30caa 0xaa435480070e6a 0x694448811d01fa 0x5f40c081870352)) (q (w 0x197c14581d1039e 0xaa636987290c56 0x175c07e85ab1429 0x1f7408e89e10bb2) (w 0x1da43b7889112de 0x73c154817d0352 0x1ca4369807903a2 0x230c48a886d0c56))) (q (q (w 0x6a445a842c8593 0x7440e781870a02 0x19c08c8bb68daf 0x1a0c26886d700da) (w 0x16b41bf87070caa 0x27842b985710b56 0x1f8c40985d90bae 0x21b41f682c90ee6)) (q (w 0x1b5e48188c3122a 0x195413f80c50df9 0x1b6c39b870705c6 0x15c42d585ad06fe) (w 0x2efc2ec85d70ae6 0x25144b787db13c2 0x1bcc3788a1b132e 0x245446189030dae)))) (q (q (q (w 0x31632f828b10da 0x38c06e81010d55 0x46a171c121023e 0x1aaa36bc0fd01ba) (w 0xb8c36dc06d00ce 0x12cc1bf42e38dae 0x2e7c26f84dd093a 0x136a39bc2e30daf)) (q (w 0x125c25689e10d76 0x15c42d5837e9123 0x1e643ee85d90bae 0x28561718737173e) (w 0x1aac13f80fd055d 0x6040d481a50e0e 0x2ede0e881cf030e 0x3f45dfc281055d))) (q (q (w 0x2f0c36d8bb69787 0x1e5c36b86f70db7 0x1b2436786af128a 0x240c448c891142a) (w 0x31443689151186 0x10b2061c8d90186 0x12b426d40c5892e 0x1e41544a15892e)) (q (w 0x230c48a886d0df6 0xfb43f18a748553 0x21245d782ff0552 0x21bc48b81691056) (w 0x1b6c4f08b9e8553 0x1ca437d896f0592 0xbfc15487730ed2 0x5a4424882b175e)))))) (q (q (q (q (q (w 0x245c48a886d10de 0x240c5da82a99186 0x245443682a91122 0x10ba154c9031186) (w 0x1e4c4cb896f126a 0xaa2164c4db0f2a 0x1b5a061c8d90186 0x87449d42a9942a)) (q (w 0x19d40a484451742 0x1b5e30a862b01ea 0x224620c85c50382 0x3d40a48b9b0545) (w 0x7044488a758c56 0x1b5e36b8a749123 0x129a003c0070d8d 0x149a363c7030f12))) (q (q (w 0x3dc18c4a758356 0x1e40e840ef81de 0x18ac07a844081ef 0x131c26287e69743) (w 0x30c44888e8976b 0x22462798b4a8187 0x30a2e9cbb90ba5 0x1cbc5d340c385f6)) (q (w 0x2e1c33f4b4b89aa 0x13441bf85ab0b9e 0x1cbc383849d092e 0xab2397cb4b0602) (w 0x12744e04b4b8bea 0x1a0c26b85ab0caa 0xdda5c3c9e10d0a 0xac25d3c0790666)))) (q (q (q (w 0x15b42e74bb78352 0x2f1e04480b4978b 0x1e445e4bc98132 0x2f2e1f584de917b) (w 0x1c1a5ccc1011731 0x19e633c8ba90602 0x2e8c5c384d10869 0x944126862b0e5e)) (q (w 0x265c4b787990fb6 0x1d343a587511412 0x21b41f68333174e 0x20ac48188c3122a) (w 0x2432397c2f104a6 0xab45ce86811766 0x24dc4a289dd12de 0x1b2432a827f0602))) (q (q (w 0xaa439b87070d96 0x21b4128824d142a 0xaa648188c3122a 0x25bc5048679174d) (w 0x93415487930f2e 0x230c48a886d04a2 0x1112154c72f1206 0x1b5a33cc32b01b2)) (q (w 0xaa446c841905e2 0x7042e280c311d2 0x231c2b785028187 0xaa618d83211166) (w 0x2d6236bc49f09bd 0x1cc416f472f8c9a 0x158c16386a70e6f 0xc5a5c3c66b0cc6))))) (q (q (q (q (w 0xd41a44ba385fe 0x5242228ba9875a 0x198a5d9c63101ea 0x19443334bcd8ac6) (w 0x1ffc50488bc979f 0x15bc436828b170e 0x127c128824d1206 0x2eca45ec0c31242)) (q (w 0x23a45c3c2ef0832 0x291245ec8bd11b2 0x2f464818a458ade 0x20025e9c96f133d) (w 0x24842b78bd11152 0x22a60618903117a 0x2f46085810d1189 0xcac03c83ed1689))) (q (q (w 0x18c420c80f5088a 0x22f4454849f11b2 0x240c47489210ade 0x89c34040c38186) (w 0xc6c21648a9844a 0x36409048bd863e 0x1c0c3e08582968b 0x1574104839b17ab)) (q (w 0x2f562ae8bd497af 0x8941118b4b1151 0x95c353870a9697 0x2f6e013850897b3) (w 0x2f7618e831b14bd 0xaca5efc5610a09 0x7325f0c2250446 0x8941564be3830e)))) (q (q (q (w 0x2f362ae8bcc97cb 0x2f9e0b7816d0399 0x2fa62bd83391475 0x149a003c00701d1) (w 0x88c5c240e98092 0x38c0904beb844e 0xce445a4bed80da 0x2fbe45e842f086a)) (q (w 0x140a074c04701d1 0x61c5ed4bf189e6 0x1e3406e84a697b7 0x129e3ad87091506) (w 0x2fce31582f11591 0x2fd62b1855f0cfd 0x1a0a5f3c07917cd 0x18ac5644bf78caa))) (q (q (w 0x2fe620c84449593 0x19925efc55d17bd 0x19925fdc57d040a 0xf7c1ba4bfd9576) (w 0x300605f800697ff 0x2fea601c3ef06ed 0x14b2513c57d144e 0x940e6452d80ce)) (q (w 0x6400a8784980b 0x7141584c07801e 0x302e368811a9813 0x1112606c6f7039d) (w 0x118a607c41901ea 0x5f42844c118952 0xe5c1cd8a3a9827 0x3ec1a68c10982b))))))))) (q (q (q (q (q (q (q (q (w 0x305e28086629823 0x1a0a3e7c7cf0b69 0x15842814c198966 0x19543404c1b8aba) (w 0x27c1fc80b8983b 0x30862d18aa8983f 0xfe42db835b07b5 0x1602611c4c7013e)) (q (w 0x16d2612c72b0f8e 0x163c10f4c278faa 0x30ae4bf8c298112 0x6400780150f41) (w 0x282c1bb4c2d91ca 0x502618c4dd185f 0x2f8c5414c3381e2 0x149a5f1c2ab0e02))) (q (q (w 0x2a5c21641ad835a 0x1194231840d069a 0x2a5e46c847b0666 0xcac3698b4517f1) (w 0x13746188b458f3e 0x30de4098682986b 0x1b1a61cc4110859 0x2f0c3514c3b873a)) (q (w 0xcbc39486d30eb6 0x137c3b6879f066e 0x196433a46a380f2 0x2f445da8462987b) (w 0x1b3c3a88376987f 0x14142f886689883 0x24dc1048203040a 0x2e1c46c4c43929e)))) (q (q (q (w 0x1c1a623c49f188b 0xc04181837f1886 0x137c351832f0f2a 0x95a624c0790eda) (w 0x1ca4621896f1696 0x2d2e3aa874d0e96 0x310c4a28be104ad 0x2f8608f86cb0d92)) (q (w 0x6ac2838ad30399 0xdcc1ac8ad389e6 0x4045418187066e 0x1c445a58be101fa) (w 0xf9c3ad837f0e8a 0x2d2e03c8c4907de 0x137c3518bb10f3d 0xc0c38346a380f2))) (q (q (w 0x198c36d857d0602 0x1b3c4a789450dee 0x1b6e32686cb0d92 0xdfc36d82e31889) (w 0x311c5a586a307ce 0x245443684b3095a 0x240c06188e91186 0x8c41808be285c7)) (q (w 0x19fc49580fd0afa 0x25bc296811f0cc6 0x1e4c36986fb129e 0x311c26d879f0f2a) (w 0x2454436864d05c6 0x1e448188e91186 0x1a8e12f831685c7 0x163c32c897f03fe))))) (q (q (q (q (w 0x245c43786730ce2 0x25e417888490d1e 0x30c48e82e31242 0x1b6e1ca87e685c7) (w 0xc5a4bcc9f10a05 0xef429349f184ea 0x2d2e0d584f31756 0x7fa5f0c3030e09)) (q (w 0x196429b8531047e 0x19cc338858f0c22 0x310e04380b897c7 0x2a5c5e880f115bd) (w 0xbbc48184cd188e 0x120c4e987e6952f 0x308c54b89210d1e 0x2b7e5c382ef0c6e))) (q (q (w 0x1da423189dd16c9 0x364078843517a2 0x2a5c2ff860f0546 0x133423d82ef188e) (w 0x240c27988d90666 0x1a3c6158316952f 0x2b4c0be8a971242 0x21bc56f890d0356)) (q (w 0xccc13a82ef122e 0x2a5e4818b8711b2 0x2640a98c3300fd 0x22c1ff80b9017a) (w 0x70403c8a97176a 0x2124415827505de 0x23a448e82e302d2 0x16e429c40c38186)))) (q (q (q (w 0x2a5e195837285c7 0xd2256fc9950859 0x1ca43df4b65801e 0x12cc256872a970f) (w 0x12cc256875a9857 0x31620880c49867 0x1102117c22f0de1 0x47a622c41908de)) (q (w 0x127c26d4c4790e2 0x9ac12f81fe9893 0x30c61f78c309897 0x313607d834d08d5) (w 0x484627c92709b9 0x11ac30b853698a3 0x30e15c80c298a7 0x28ea617cc2f09ad))) (q (q (w 0x254a62ac49f0ade 0x315e1f6856f0c9a 0x31661518b9b0281 0x50262dc64f0cc5) (w 0x291c1c94c5d825a 0x317e194832502f2 0x14dc298823f0379 0x318e17d82a298c3)) (q (w 0x1742632c56909f1 0x1f742828b850386 0x31a6210832698cf 0x31ae26d86bb0cfd) (w 0x2e2636c08b0291 0x9861308c6f813a 0x1702638c0990169 0x127c4994c738796)))))) (q (q (q (q (q (w 0x1d263a483589267 0x47a601c0751805 0xd342304c7580d2 0x31e61d5834898ef) (w 0x1aa45cc81b30561 0x148a63dc7050e02 0xdb263ec3b9076a 0x137263fc31d0636)) (q (w 0x25ca640c16907de 0x29a641c5a50c9a 0x29e0b0815f0482 0x2a1e2d2864d150d) (w 0x19b2642c6230885 0x161c3364c878d1a 0x2dd65ba86649913 0x2c2a645c7dd0bad))) (q (q (w 0x24fc2274b0b80a2 0x113a647c793191b 0x323c26d4c918be6 0x324e3dd8890991f) (w 0xd9264ac09d02b9 0x10842338465079e 0xd442914c978c6a 0x29343354c998b4e)) (q (w 0x162c0cb8514949b 0x14c406785329937 0x327e27b8514993b 0x328629f84f71515) (w 0x10642334ca38ada 0x15b41ee85ea994b 0x32a61a98452994f 0x18cc29f84f71939)))) (q (q (q (w 0x32b62d5867e9957 0x1fcc07f81030d55 0x1cb2657c75b06fe 0x24fc2d5834f077e) (w 0x264c29143bf92de 0x32c64c985268e5b 0x2c84403c8070b9d 0xcac21e4cb38b4a)) (q (w 0x32de23689c6996b 0x2c7265cc07516f9 0xdd258ec93f13ba 0x2c8c3404cbb8e96) (w 0x32fe4ea8430997b 0x10c259dc40f1675 0x13cc28246ad8d5a 0x12ac20a8c8e9983))) (q (q (w 0x25443354cc38932 0x19ae250857514a6 0x254623f8485085d 0x1872662c10508a1) (w 0x33263108cc789ee 0x20d2665c2790529 0x302c38d4ccd825a 0x333e32687649817)) (q (w 0x1102668c69709d1 0x188c669c43d0072 0x335e3a88bdc99ab 0x336639287bb0a4d) (w 0x22f2460c8c10235 0x24f444748bd893e 0x1a2c33882b905b2 0x1e443b4cdb8c3e))))) (q (q (q (q (w 0x110266ec2bb023e 0x3be312847301de 0x1e427583dd06dd 0xc7415d864510ee) (w 0x29d443b4cdf8636 0x22fc2a1854f116e 0xc6c18e836d07da 0x33863dd87510642)) (q (w 0x3312671c5a31955 0x2ad2672c31f063a 0xc6255ac31b063a 0x13aa065c0cb01e6) (w 0x2940b24ce78802 0x2c0e25f8b0299d3 0x20d2675c08f12bd 0x3c18c4ced8982))) (q (q (w 0x33c61fa8cef8032 0x33ce27683cd02c9 0x20d24ffc9ff0e95 0x18dc2334cf58252) (w 0xc8418d8a3699ef 0x33ee10c819a99f3 0x29d267ec2f70ce5 0x33c253ac321063a)) (q (w 0x14442224cf187f6 0x33a62618ce899ff 0x1dfa680c6290ce9 0x164c33a47eb8fd6) (w 0xc7c32589889a07 0x1da42184d058642 0xc6c18f80e51a0a 0xd42224d0784f2)))) (q (q (q (w 0x229a684c0cb0292 0x19c43098d091a0e 0xbdc34583190c3e 0x342646182b9111e) (w 0x1eca685c3f709d9 0x343e14b8d0d8d6e 0x344623283cf08cd 0x344e31a846f08c9)) (q (w 0x74268ac6330c91 0x11cc2204d178de6 0x33d46844d198c3e 0x17f667085fc9a13) (w 0x331413c8ccf0eed 0x106445582b9111e 0xc8418f831d0886 0xaf443b44438c46))) (q (q (w 0x1dec3a88bdd199f 0x2f7618f831d198a 0x223c3a6893719f1 0xaf443b80c314be) (w 0x22cc18d831d17ba 0x32c4638443068a 0x22bc4618d090632 0x11bc5ee88aa8197)) (q (w 0x32e67a88c30196 0x223a221c2791311 0x223a67ac76504f2 0x262413c8d1b8572) (w 0x231c190831f0c9a 0x231c45788bd0ed2 0x342406588c3114e 0x33c645d8cf08197))))))) (q (q (q (q (q (q (w 0x1ef468eca6d18fd 0x148a690c5231a3f 0x110c3d44d239646 0x189431082a9111e) (w 0x2c82221c321063e 0xc8418e85a51a46 0x29b452f4d238c9a 0x349e53a8d258f7a)) (q (w 0x33d2694c2790ec9 0xc8418f87b70572 0x29d46674cf58c9a 0x29043c14cf599ea) (w 0x223c08c8cdc9a57 0x1d44218827906e6 0x1dec36989970eca 0x1134082877f0eee))) (q (q (w 0x11c423988ab114e 0xc8418d831f063a 0x33e443b4cdd8c9a 0x9e44c487a9057a) (w 0x1894310888f1166 0x18cc2a18cdd0c92 0xc7c2548cf5116e 0x33d6349864d0642)) (q (w 0x34b631985430c91 0x13aa697c69309d9 0x33d63498cf119ea 0x1d4413c8cdf111d) (w 0x33143bb877b0eca 0xc7c18e84711156 0x337e463864d0642 0x22dc698c53f1a29)))) (q (q (q (w 0x1edc3d48a750552 0x223c13c87651312 0xaf434b82b910ee 0x19342218321063e) (w 0x22fc66f8d33918e 0x231c66680cb19ea 0x34ca66fc8c31a12 0x337625488c719ba)) (q (w 0x333467a88bf19be 0x342446380cb1186 0xc7c13c87828197 0x261a666c64d0642) (w 0x22ac4538ce501ca 0xc6c18f847108e6 0x33d635b829699bf 0x342667c81851a1d))) (q (q (w 0x343e230805d08c9 0x150c29f82a9117d 0x24dc4ee8a75116e 0x1e41b9874d0e96) (w 0x1ea2699c31b063a 0x22dc45f82a913d6 0x15342a3854f1166 0x34ce18e8d3310ee)) (q (w 0x22fa676cced115d 0x192c2fe4d239a46 0x34c45782790c3a 0x4dc5d084c1111e) (w 0xc8418f84f90ef2 0x18d4687848f0022 0x34cc237861f0832 0x33b227cc8bb0196))))) (q (q (q (q (w 0x29d43de8a6d155a 0x15242a688bf10ee 0x343c18e88b709f2 0x32c23784190c6a) (w 0x10f41d5859c89f3 0x7c416782d51a02 0x14fc233814f026e 0x123c27c83610a86)) (q (w 0x4420c846f1a1e 0x34cc30f86350196 0x364151888e859f 0x1b4c49b811d19f2) (w 0x1e41b987550e9a 0xb5618d831d01f6 0x5f417d86431591 0x36467c8507111e))) (q (q (w 0x1dbc3a68431126e 0x22bc1f68ce11586 0xc7c18e88350982 0x22fc69983210636) (w 0x22cc2a388770a86 0x13e616788a70a7e 0x112423880c3115d 0x4dc0f8819e8bfb)) (q (w 0x118c30d810d05aa 0x21dc00480111a1e 0x39468441379166 0x22cc2fe888f04f2) (w 0x4dc086895c85ab 0x18d400884f908c6 0x32c1b08d330c3e 0x14fc2a3887705aa)))) (q (q (q (w 0x343a09bc2cf114e 0xb5409b8491091e 0x32c2a3853f10ee 0x4de16788a70c6a) (w 0x13e6086835d08c5 0x336c15c8d07111d 0x21dc53a87bf0d6e 0x39415d888e8bfb)) (q (w 0x257618d831f0862 0x22cc18e8c930ede 0x17f42a788bf0a9a 0xb3c4538137116e) (w 0x39421841379a66 0x10642378d0e859f 0x349c43b45fd8c6a 0x2e8618d831d057a))) (q (q (w 0x1702649cccd111d 0x14dc29881bb07aa 0x33b6086846a99b7 0x18d423886930c91) (w 0x343c0a7883499f3 0x53e30b863508ce 0x30c2683c10d1069 0x18c03d881b02d2)) (q (w 0x123c265815300c2 0x16dc683846b0952 0xb5443b81b90a72 0xc6c0a7846f114e) (w 0x13dc30b83610c6a 0x265c4ae414f915e 0xb5455a88770e9a 0x132a4aec46f114e)))))) (q (q (q (q (q (w 0x16c247853907aa 0x25742338d0f021a 0x18d4457814f117e 0x53e27b861706c2) (w 0x343c45f868919b9 0x53c2388cf90c92 0x53e31a86030c2e 0x118c3028cf919b5)) (q (w 0x14dc02d847108ce 0x19224aec63506c2 0x18d423386050d2a 0x33762c385149863) (w 0x73445e817d118e 0x1d543a686fb132e 0xb5403c862106e6 0xc74618846f114e))) (q (q (w 0x18d429b81a30636 0x28c41a385189863 0x73445e817d118e 0x1e437d89970c42) (w 0x229c3aa874d05aa 0x118a16ac46f18fe 0x22fc1f682d519b6 0x21dc4ae88af1862)) (q (w 0x14dc0d1805b0372 0x2e8445b8361029e 0x18d40658009026e 0x140c49c85ce826f) (w 0x22fc5568876829f 0xb5618e8695057a 0x1a2c15c8c93118d 0xc744fe8a41117b)))) (q (q (q (w 0x25046624939863e 0x1e45d0c37312bb 0xc7c18e82bb10ee 0x1a5c4574c318636) (w 0xaa2693c9391a0f 0x262432487a90a7e 0xc7c463864d0886 0x110e13c86330642)) (q (w 0x1adc68289a90525 0x61451b87b30f52 0x151c29f88771166 0xc8418d861f0c92) (w 0x223c22182790c66 0x2e4452844439862 0xa3466688af1482 0x187c44788a7118e))) (q (q (w 0x150c32486250c46 0xc746938443117e 0x18cc28f81371156 0x110e2668474851b) (w 0x22bc66f8c31111d 0x22fa221c8ab0886 0x2ab417b88b31376 0x231c15e8877146e)) (q (w 0x1d4415c888f199a 0x1ddc3bd8a41126e 0x110c23988af13fa 0xc8418d831f063a) (w 0xc7c16744439156 0x24e445542cf8636 0x341c14681370886 0xa3609b828d0886))))) (q (q (q (q (w 0x1eec53a82bb10ed 0x265c167888f0ef6 0x11cc4538ce50eee 0xa7c28a42bb915e) (w 0x110e25484e4853f 0x19c43bb864b0ec9 0xc7c18e813b198a 0x9e430f86970642)) (q (w 0x13964578c31111e 0x1924304813b0ce1 0x183428686488c4b 0x24e63f88969087e) (w 0x1a5c15d84e51a32 0x1396457861f116e 0x10fc2c3858d0691 0x153c312496992d2))) (q (q (w 0x187c4598d0910ee 0x18964b480d9111e 0x25a4312813b1375 0x1a5c15d800909ca) (w 0x30c44478279115e 0xfec00a413b916e 0x13a4277848f0792 0x1ddc4cb82ce89cb)) (q (w 0x30c444788a719ca 0x1d408f413b8276 0x13942548d228c4b 0x4ec46388bb09d2) (w 0x22dc15d88af0d2e 0x32c09b828d1156 0xc7c18e89fc8197 0x1ef452089fc8277)))) (q (q (q (w 0xaee18f831d14ea 0x206c45f82730bd9 0xf741f783ed0b46 0xc6c18e836d0a46) (w 0x1d443dd8ce10642 0xaec43b813b0ef6 0xa3445b81371156 0x1a2c463413b8196)) (q (w 0x28142588b210c9a 0xc7434a88bf13fa 0x22dc065813b063e 0x32e09b88ab051a) (w 0x11aa09bc16914ed 0xf7426b413b86ba 0x32e06588c2851b 0x343a15dc6271911))) (q (q (w 0x19ca272c6090c26 0x1a44274496996fe 0x29de1778144940b 0x10c416780d9111e) (w 0x229c618c31b063e 0x333600a8cf09913 0x33ba66fc41d0881 0x22ec6664ce1802a)) (q (w 0x22ec6704ccd87ea 0x33be10e859e99c3 0x2792678c4bd1069 0x189c5b64d058976) (w 0x10f4309866c96db 0x341e31483a5074e 0x3426461869709dd 0x348e2a18a75116d)))))))) (q (q (q (q (q (q (q (w 0x30c2693c21b0b3d 0xdbc3a689970196 0xc7418d8d0907ba 0x3bc6494c3180f2) (w 0x29b461888a70836 0x230c18d831d06de 0x3be68483dd00f2 0xdba618c41f1a1d)) (q (w 0x30c44558cc51282 0xc7c18e807901de 0x3be68483dd0636 0x29d40d1853b116d) (w 0x1d2c37d89dd039e 0x94c03b83710eaa 0xf2c1e388bf1036 0x3bc6708ccd07ee))) (q (q (w 0x34241ee831b063a 0x22dc59282a881df 0x27740e78a750346 0x1d343a586fb126e) (w 0x94c03b83710eaa 0xfdc1e388bf1036 0xc6c18e8ce1199a 0x12521b7c65f07ba)) (q (w 0x32c07786110c2e 0x3be4618d0906de 0x32c304860d0929 0x3424461836f01de) (w 0x231c34484e881df 0x3382077c8c301de 0x342407783c919e2 0xdbe15e88c281df)))) (q (q (q (w 0x1d2a077c0ef10ee 0xc7469048c793d6 0x250645b85a50642 0x2cf44598a371a35) (w 0xe9c1d283210636 0x5f445b8ca10552 0x24dc4ee81d114ea 0x1d543a6874b0df6)) (q (w 0x21dc03b825306e2 0x230c18d831d06de 0x22fc1d383a507ba 0x3bc1fe881b07f6) (w 0x3be46186971a12 0x1ddc4cb80cb1911 0x22ac18e831f198a 0x230c077847308e2))) (q (q (w 0x32c55a88ae8197 0x339406140ef8ea2 0x3bc3bd80cb115e 0xaa668f8a7481df) (w 0xfb4077853f116e 0xaa2077c0cb115e 0xaa606588af07da 0x22cc51b8d1d0f61)) (q (w 0x223c15488b70a7e 0xfb4190831b01de 0x31fa077c0cb115e 0x22bc1f6831d118e) (w 0x22dc2a688b30196 0x3be07788770a8e 0xc741f689ff18fd 0xaa606588af063e))))) (q (q (q (q (w 0x1d344cb82cf1a35 0x32c457831d155a 0x22ac52c88a7199e 0x1752077c0ef0552) (w 0x29b416a42a98fba 0x3bc06588af117a 0x3be4c286848197 0xffc16ac08b0179)) (q (w 0xdc6577811c86df 0xb3e1678cd70edd 0x32aa2eac2fb1375 0xb3c68d481b90ae) (w 0x2f744558a59114e 0xb3e06588bf0d2a 0x1e416783631a45 0x32c45f831b063a))) (q (q (w 0xb3e34a8a588197 0x145a065c0cb199d 0xd94230436382fa 0x32e06588c290af) (w 0x13aa45ec41f08c9 0x189c4cd48c787ba 0x27ae34689ba9337 0x10f2147c28f0ec9)) (q (w 0xe1426549ff8c52 0x2ad610b819a94eb 0x1e1a5eec9650561 0x235400a800f0032) (w 0x11941b08c689863 0x50a634c63708c6 0x8e42e04c7f8116 0x98e12c82629913)))) (q (q (q (w 0xbac2dc825b0bcd 0x18dc1874c938ce6 0xdca666c5330a6a 0x333e4df8353038a) (w 0x335e18083031381 0x25524c6c4731319 0x66a670c49f0c9a 0x2a2c10a8ce58076)) (q (w 0x26ec33686110a2a 0x19ca678c6870b0e 0x30f2684c2f70d1e 0x1aaa61ec1ff05d6) (w 0x341268dc0df01ce 0x25941574d05883e 0x347649f8945020a 0x19b410d82cb03fd))) (q (q (w 0x1f7c14a42cb8ce2 0x347e16e86668fbf 0x632690c5970a35 0x1aa43738109176e) (w 0x27b2691c7050e02 0x103c3ba49ed8962 0x2da65b484448eeb 0x113a699c56d0a09)) (q (w 0x1cc09049a7934e 0x2996532844e9a6b 0x149269bc2b910d9 0x28742eb47b58f6a) (w 0x34ee50786809a73 0x2c8269ec3ab068d 0x1bdc5f34d3f8952 0x1934258867e9a83)))))) (q (q (q (q (q (w 0x351624f896c9a87 0x3332171c1b705c5 0xc3a6a3c535078e 0x352e2998d4987a2) (w 0x350a6a6c5a30b9d 0xaf44264d4f8b46 0x1bdc4368be71aa3 0x5bc08282b10e4a)) (q (w 0xe9c289416f82e2 0x354e16c89da97cf 0x35561d7821d0b39 0x135a5e5c49d1795) (w 0x350438c4d578962 0x34dc3e588509a83 0x356630984448f97 0x13ba6adc0d91601))) (q (q (w 0x194c3b24d5d8792 0x188c20c852e9abf 0x5bc42e8d6188de 0x21440b68171052e) (w 0x5b66a88d411a6e 0x21320b7c49f1511 0x21620b8c2bd1a82 0x5b60b8816d0f96)) (q (w 0x179c2f783cb0b85 0x1f2e01d834682e3 0x213635b82d90525 0x2ea2428c2f713a5) (w 0x11040a4843f0c5a 0x4b432e861c90b3 0x21b242ec77901a6 0xc8427a416d82da)))) (q (q (q (w 0x5ce190817289eb 0x1d8a3b0c3210ec1 0xebc67743218642 0x21b63118c448ec7) (w 0x21424e9c4191a25 0x18c460748518d1e 0x303e3198c9c9753 0xb8a622c6331991)) (q (w 0x17345eb42e38a8a 0x2fa62518be897af 0x2f0264bc011192d 0x18846784bc18aba) (w 0x21e63048878993b 0xefa513c203144d 0x151464943bf896e 0x20400480829927))) (q (q (w 0x102c1c084088103 0x14d430585388107 0x102e1cc8c148813 0xefa29ac5491939) (w 0xbdc5d743bf87c2 0x2cce0648b328a73 0xdfa5d7c3ad028d 0x28da60ac497093a)) (q (w 0xb745ec4a3789e6 0x33fa64ec16d05b6 0x19c43398ac90c26 0x31e2664c0f505f6) (w 0x19cc30984450076 0x3d417d83c31592 0xa3c2184cef8c52 0x33c66aa8148851f))))) (q (q (q (q (w 0x3a43b84cff8ce6 0xa4c11282c3017e 0x28d415881cb052e 0x9e439486fb0d6e) (w 0xa4a3b8c16d0356 0x1adc3b881cb040a 0x1dc60d582790df6 0x2fac118822f0395)) (q (w 0x1aa2117cbab0356 0xac401380e9017e 0x24dc4a282970a0e 0x9e437986f113a2) (w 0x6ac0c284f30196 0x26843b840bf82da 0x3a606582790d6e 0x3a43d983690a0d))) (q (q (w 0x1c1405f81cd01d3 0x8bc27981ab0a4e 0x2eac2af818504f2 0x157c074477182da) (w 0x6ac29381cd1756 0x2d040b940e989e6 0x83c11882c30e02 0x2f34331892b0cfe)) (q (w 0x253c3b287571022 0x30449687771482 0x103c0658281020e 0xb0c5f040c182da) (w 0x2f34331892b041e 0x1ddc520894f1022 0x48c244475782da 0x1f042c085ab0e56)))) (q (q (q (w 0x83c16183030d4e 0x2f34331892b0cfe 0x1d5c4a788110db2 0x24b43bb8a411406) (w 0x103c06580c1020a 0x3060b6832d0666 0x1aac244c7611311 0xd541a98107054e)) (q (w 0x25bc226844f1256 0x1d5e0b680cb127e 0x1da433380c1085d 0xccc19a87570ff2) (w 0x15bc2da40c1881e 0x1e0c38387d50ec2 0xa9c1618303041e 0x198c333834f06a6))) (q (q (w 0x113c495867f17ea 0x24fc4b78803089a 0x304216876913b2 0xa5a060c16d081e) (w 0x2ca421647578316 0x2f8620783331343 0x26ea689c6570785 0x4143594d378d0e)) (q (w 0x333e66785069a83 0x2f726a8c3ab0ce5 0x2a6a6b1c945127e 0x34342834a9b8b46) (w 0x11dc2744d65852e 0x46c4b0892c9acf 0xb0c16282ac92c3 0x28ce51985249ad3))))))) (q (q (q (q (q (q (w 0x29326b5c227044a 0x148a526c3ed0ade 0x35be2798d6d86a6 0x301a6b8c1050239) (w 0xbdc67f4c0791fe 0x35d607f844e9ae7 0x15bc52988b10f29 0x35de1a984509163)) (q (w 0x17dc19785710a05 0x26fc5c382b09af3 0x41c14082b09af7 0x128c550842c9afb) (w 0x63a6bfc94f132e 0xd242224d818406 0x35766ae84e89b07 0x135a6c2c3fb09d5))) (q (q (w 0x175a242c481090a 0x32b26c3c223045a 0x11b44ff4cad8be6 0x362e49b87c29b13) (w 0x173c2eb82091781 0x363e4c28b209b1b 0x3646027805308c5 0x5b425a84b71381)) (q (w 0x365613d86769b27 0x365e1fe83f7001d 0x36663f785950cd9 0x366e30186170889) (w 0x367626e839909b5 0x262e31a86871315 0x2a425a0c16d1681 0x5b434e4a9182da)))) (q (q (q (w 0x1a860b686a08d3b 0x1aaa45ac16d1169 0x5b454146ab82da 0x1aa60b686a89507) (w 0x1c1a382c16d0e09 0x5b4380470782da 0x1a9e0b686a68e03 0x7aa362c16d0d89)) (q (w 0x5b43f941eb82da 0x2fbe0b68bee8fe7 0x2f624e0c16d1381 0x5b42534bd982da) (w 0x1e0b68006894f 0x2e62600c16d1801 0x5b463d4b9982da 0x32be0b68cae98f7))) (q (q (w 0x1f7a66bc16d19ad 0x5b468d47df82da 0x5b60b68d229a37 0x2702691c3dd0bdd) (w 0x1bbc0da4d9f87be 0x1aa43824da18d52 0x36961ab85269b47 0x369e46f818510f9)) (q (w 0x24726d4c5c30bd1 0x1aa43744dab87da 0xfb44f44dad831a 0x36c61f685d69b5f) (w 0x1e924b0c10512c1 0x23cc00c800f002a 0x36d6355837e9b67 0x36de1ef834f06d9))))) (q (q (q (q (w 0x277415885f90a49 0xc0c69d8a349b73 0xa5a69dc1b10b62 0x36f613c8dbb830a) (w 0x5226dfc57b1381 0x2a926e0c21d0436 0x1e242524aa582ee 0x946d64dc38e06)) (q (w 0xc5a012c293052a 0x14da109c21b0426 0x36b631b81b906c2 0x24ca6e2c32d1b69) (w 0x186416b4933830a 0x68c5ad42d78c22 0x9e408282ae96b7 0x15ac313866e9b8f))) (q (q (w 0x1f2c28a4dc98aca 0x2c6a6e5c5130f97 0x15a42b38a7116b6 0x373e0d185329b9b) (w 0x14c26e8c18503a1 0x159c6e9c53300be 0xd846764dd58ad2 0x375e187853a99db)) (q (w 0x376632684b10181 0x28d26edc61f0cdd 0x2d043404ddd8356 0x3786302846a9bbf) (w 0x376a4adc64d12b5 0x33926edc5650ad6 0x152454585150572 0x15a42b281f30c42)))) (q (q (q (w 0x3796072811c9bc7 0x18726f1cde3122d 0x1b4c08e4de78512 0x17f420c88569bd3) (w 0xbdc6e44deb8c6a 0x15dc4e04dc99236 0xeec25683eb1bdb 0x19fc2eb85d10602)) (q (w 0x25bc3f18ddd0a52 0x1bc437d894513ba 0x227c0d58d3b1636 0x22ec2ad82490572) (w 0x19342d28917110e 0x37be47f8de31226 0xac42948c110cfd 0x1bc44a289dd12de))) (q (q (w 0x227c0d582791636 0x37c62d284710572 0x9e4158852b1635 0xae444f81050356) (w 0x37bc4798df111ca 0x245c44382490c9a 0x372447f8de31226 0x73a6e4c8ff062a)) (q (w 0xb6c3824de38356 0x141405f822f041e 0x274449b89dd0526 0x6140e586f30de2) (w 0x227c0d582791236 0xc5418882b91bb6 0x3724279855b0492 0x83c3b840bf910e)))))) (q (q (q (q (q (w 0x9e46ee82930602 0x1bc44ee894513a2 0x61437989370a0a 0x1a2c6ed422f89e6) (w 0x2fe05f89169b93 0x3da6f7c2f71b91 0x72a6f8c7190dee 0xaf448b4df3845e)) (q (w 0x2c0446a40bf817e 0x1f0c558850901b2 0x74437989d1126e 0x227c48d81850ade) (w 0x92418882b91b92 0x1bec5048dcc9603 0x37262ec87e30fb6 0x301c2a18b011225))) (q (q (w 0xe341c383910a7e 0x24242a3888700f2 0x27e41494387817e 0xe360c2827903a2) (w 0x1ac21c3c647070d 0x159c1c385331baa 0x2fc48486330ad2 0xe1e0828d62817f)) (q (w 0xd1a05fc0bf122d 0x5f428a43918072 0x15ac30f866c9603 0x33942894dcd8aca) (w 0x15940f98ce58a2a 0x105c3b241f38ad2 0x37de0b987649beb 0xc3a6fcc05b0379)))) (q (q (q (w 0x10646c44dfb88e2 0x82c10785049b13 0x51c01881449bfb 0x37366e6891a8063) (w 0x37ce0d581851be5 0x215a6ffca831865 0x127c6e648579a1e 0x380e37387009c03)) (q (w 0x3816327849b0cc5 0x2702703c1ab0559 0x18840f94e098b52 0x14cc6ea81bc83e7) (w 0x277c3b84dd58c66 0x37524efc1851982 0x37562b481f90ace 0x1fa416e82db13bd))) (q (q (w 0x7cc47f89df8ade 0x227c4438dd51212 0x37340f9c2b9057a 0x159c05f85e71226) (w 0x7cc48945658aca 0x1594345891b0d2a 0x159624c8b4083e7 0x2824657833706ed)) (q (w 0x1fe43ff893f077e 0x296a2b3c8bb0ab6 0xb6c4e083bf069e 0x2d6415c889f05ba) (w 0x254c24c84a10ace 0x22ec2ad84b1152a 0x1e432683ed0ade 0x296e1a4843c8acf))))) (q (q (q (q (w 0x1ee466081c30a49 0x1eb46334dcd926e 0x1fe43ff880113ba 0xd4c4484c6789e6) (w 0x6ac0828b3a9123 0x248c2fb8d6c9677 0x350c4068a030f72 0x94c4db4dd58962)) (q (w 0x355e1f68d569c17 0x3722706c0e5161d 0x70427d85530ade 0x25943f64dc98b8a) (w 0x29fc53e47ed92c6 0x281c5904a7f8cc6 0x17dc3dc8d6c940f 0x16945908a07101a))) (q (q (w 0x356c5254a0786a6 0x27440c2856f052e 0x6141494e0f926e 0x6ac1178a6a9c23) (w 0x23fc03c82b9113e 0x150c2a488871212 0x244e0f989130a9e 0x173c0d483bd06b1)) (q (w 0x1d343ec8a6b06ea 0x1c1470787470de6 0xb6c16e88d5049a 0x24cc2b78dc90ace) (w 0xfb46f7891b0fd2 0x18e4323855b00f2 0xaf4443891303e6 0x159e15c889f04f2)))) (q (q (q (w 0x246c3df884d1bb5 0x7cc32189df173a 0xaf4443818504f2 0x23523a3c2b9113e) (w 0x1c844a28e0f1622 0xaf444381f30c8e 0x193415c889f04f2 0x1aa400e8c68909b)) (q (w 0x3ec47287050982 0x2f0c6e381a9034a 0xc244268a35055e 0xb6c16e831705fe) (w 0x37bc48d87e905b2 0x1d1c484856711e6 0x156c0fe81f910d2 0x191c32180bf1176))) (q (q (w 0xaf4443891303e6 0x7e615c889f04f2 0x156e6ee8a0f12b5 0x34614480d1192d) (w 0x380407282d91511 0x34430e841911aa 0x23942ad82ff062e 0x15ac6f7891b1baa)) (q (w 0x190c05f856903fa 0x227c31c86470c7e 0x242448985a50572 0x7cc0fc88ff0a7e) (w 0x14a205fc2bd110e 0x4141a982b1170e 0x23942608cd081a3 0x2fc479884501a2)))))))))) (w 0x14fc48485a50356 0x221c13c81f911fe 0x191c15c82bd113e 0x5fc91303e6))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,25389877416323669033009156),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(18,51177306242105847302383458256748167174),(24,12617728133),(64,11275468937),(65,131956429430928),(75,29319919505397767626555414),(83,67102983763327300746215558),(95,2040043),(96,4612235509265148338261),(97,1026920227353051177),(98,1531277205727518788),(99,124824616366432827151122451),(101,67),(103,1121523314164293729),(105,12081062043),(116,108209781791927237704228900),(119,4058720597062372016160),(123,162730942472228),(136,10920927384338698674214),(155,1585329197751713809),(157,74357129229057803783684231),(167,34156213174253781957345348),(182,3456759802112935745219127364654724322785640452),(183,4612122914324513988628),(184,77380144848956866029813934),(185,218259904036963),(198,10773348923201055662084),(199,10773348927599370608644),(205,810742502202318980),(206,1026919682631073957),(207,1026915284316102788),(208,1026919682631049348),(214,13208332681418425835527),(218,10847144907794660253702),(222,95668787273862),(223,126455515504774),(245,1806001728584532012),(265,140753394712749),(277,170427658133519),(279,1337625720956297257),(281,128452426897000134244352014),(285,72543814246061062355009672),(304,8892267488468435869836),(305,1053944579265732770),(310,8892267487367984693388),(324,102266662445202),(326,1585381974309847132),(327,8458606640825314068308624958464037),(334,633900564823228747904940826758),(335,73753182904656193364926645),(340,15680241429891399680048),(346,1950092726867640342),(349,1153060609606951141),(356,29319919527918514005606420),(357,633901773896676369863185645730),(359,1121528813937418453),(361,131957435981998),(362,936861434247258248),(363,1022421581635739802),(369,9076883578782177681577),(373,1139539361270186146),(391,117661570228358),(396,80273342496835),(400,216060880781411),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(414,11953940565911115702276),(419,116561924366468),(420,125358017388676),(421,125358554259588),(428,12027736550504854511622),(433,1062977070777794597),(434,126457663250566),(439,1085480221950484616),(440,187468209094664),(447,15053020595190753755202),(449,923326993851793540),(451,227055460081702),(452,932334193106534532),(454,3726512548007251353608),(455,986377388634980484),(456,116561924366485),(457,119860593524899),(465,129661279064764051601522700),(479,227056735150159),(481,140754468946101),(482,128452427041132916653998094),(516,1071984270166769830),(517,1878056575655616589),(529,981902380739747986),(543,118761551593620),(545,1153045214162190431),(547,1130537661385842836),(559,2810165),(561,999917878962077846),(564,3121521),(577,139102919516319),(578,1585320401255948368),(580,124836643967869845626306610),(595,20605184100368234123130393486312914948),(612,67707742001203571594543246),(626,1130525566757953671),(634,222108194734179),(636,8191327264457945768071),(638,7932901679850289528979),(651,1062977070777794724),(654,421967749281312230811522458248172875595780),(661,2548009),(662,153934379614215),(663,1098997070630109205),(666,9335174030110768922792),(668,633901773306137335985597571217),(690,2535576054278599099717986134999084),(704,13429734148748914294828),(705,13429788193594314162220),(706,13429788191944442740780),(717,1135039063399366828),(718,1080994217999302828),(719,1135039063399170220),(720,1135037413527748780),(730,13503521126143398363182),(735,131957436235950),(736,131957436039342),(737,131407076245678),(745,10367579136663048814640),(746,1153060609002873013),(766,1121518367436087431),(786,153933775552529),(814,138555311210682),(821,4612194978516762591264),(825,140754468831420),(827,1387155418501259314),(828,1098995421160185877),(846,1751936540138848260),(847,162730472685604),(848,1769950938648330244),(849,1153054008510218415),(850,1265540635704983572),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,107606942218116409841975316),(855,3449113),(856,11879637126),(857,463922444504473622),(858,76473745654672370307825840),(859,3547445),(860,227052506890262),(861,3137889),(863,3481873),(864,3514641),(865,3547409),(866,1769972931565568044),(867,307041169708493863709275947074),(870,1955580071587937943560),(872,3514649),(873,3547417),(875,12987070831176964505632),(876,3318043),(877,136354073264205),(880,3318049),(881,3350817),(883,3252517),(886,3252519),(890,2892073),(891,3481897),(893,3547433),(894,126035017979635242799349786),(895,126941712344346214680379418),(896,1783483730447679532),(897,14352044320389790793794),(898,1819512527466643500),(899,1842030525603495980),(900,14794766178158820032578),(904,3350833),(906,8560320698775009263749),(907,11400650838089163833364),(910,14056905428455328612372),(911,120409141010580),(913,3449143),(916,3547447),(917,14942340130748496445506),(918,1544795152240623686),(919,1711436585461653564),(923,1747430194417139756),(924,80273342496875),(925,3219821),(927,3252549),(930,3252551),(932,15053002578593220976646),(935,3023177),(936,3481929),(937,235850613440520),(939,11363649242107861958661),(940,12950091770787864870978),(941,14610298737421724516418),(942,129661795582611912733114394),(943,756685010740740136),(944,224307217989731),(945,138554573168781),(946,1878068121400131634),(947,1896082519909613618),(949,1878051627853185044),(950,3579082725450399875080),(952,108202661339683947062591529),(954,3800484190580992409622),(956,9076897086833086128283),(958,14020088513050473570349),(960,1945622115810689074),(961,1927607717301207090),(962,1026900988382969956),(963,954843394345042004),(967,113260906021007),(968,1134987379439861884),(973,3514721),(974,1080944183911415920),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(979,810728206269186100),(981,1261030437799772177),(982,3449189),(983,3481957),(986,4058747620860099018790),(988,3449191),(989,3481959),(993,107605761626495690282967060),(997,604186074354943536047022768325),(998,2271904730338006202848682145497134),(999,14610325770565971460142),(1000,15385039458423552778281),(1006,3481969),(1007,51177427936563469212387987540404125700),(1010,936845489248256009),(1011,136354073264332),(1012,4612194980714644938793),(1013,188570405322774),(1014,1724930340168384534),(1015,77380587633871627583520972),(1016,77380587588826833606058132),(1017,119998505593084561080893444),(1018,1080990366486618164),(1019,423386199433396246),(1021,1715933587817988144),(1022,1337631218984419376),(1027,1724940787072729168),(1028,4169450602747180384273),(1034,1391671665264181284),(1037,115461603292203209733185598),(1038,6973432271944817221673),(1047,86871217586308),(1051,5071218969410422660700352806011014),(1064,16980517069),(1067,74357424408491479600349390),(1068,972894631594786964),(1070,623996137740766995190251774107),(1078,136903627808916),(1080,2433305),(1084,14094443002827449352254),(1096,1612350795918647383),(1108,210014908588079),(1110,1026924080409125012),(1112,37783101282034714920910880),(1114,262468981064678267941168398340),(1116,1477242806694608904),(1118,9076798003793396162710),(1120,3394583752916426997780),(1122,136349240836228),(1123,140752589668433),(1124,3394583752916426981384),(1169,1540287703718486098),(1170,1950085029682266120),(1171,2892057),(1172,3579091739244308365320),(1173,210015110283326),(1174,1540282755446382614),(1175,95118830026900),(1176,114860497212369227316109380),(1178,210013029818430),(1179,3416421),(1180,5192923331459341394050903793361044),(1181,108313439240333),(1182,169330495422517),(1183,3383639),(1184,126451421151299),(1185,1481735960290443286),(1186,3383607),(1187,2547993),(1188,154485544861718),(1189,279252316102770708),(1190,382840056743985174),(1191,3416445),(1192,1531276106215890964),(1193,37783433354953239219109968),(1194,37783433354953239219109920),(1195,170427859386390),(1196,391859901523296276),(1197,1720443784716410942),(1198,180875501912134),(1199,981871590118670476),(1200,423386199433150484),(1201,188572552904726),(1202,1540282755446104086),(1203,14020088513050473963612),(1204,9445872500154570481852),(1205,170428463489046),(1206,1531274456680013844),(1207,3383679),(1208,3137917),(1209,37783433377478385121067088),(1210,8744567407048492089396),(1211,8744711522236567945300),(1212,1715930838434857028),(1213,141303955292256),(1214,1153060609405649132),(1215,1053947327709200543),(1216,1612349146651205702),(1217,3468402264857574031380),(1218,1724931989905735712),(1219,1544781406935744532),(1220,1860053722890649650),(1221,9335174030110970544343),(1222,9445854497302006997205),(1223,3449141),(1224,1855536379099480096),(1225,2941271),(1226,1603336998251692068),(1227,3416405),(1228,2892117),(1229,9335137996365948010692),(1230,1878030185027371028),(1231,210015110414430),(1232,3394583760616229994504),(1233,3449173),(1234,25692699239112873404039188),(1235,14094852763866106617878),(1236,1153060609606975549),(1237,1540278906014556182),(1238,29319845709414273399390228),(1239,210015110414398),(1240,155037380861970),(1241,112712559730842),(1242,169328347742228),(1243,4612194985664729186352),(1244,136905640345652),(1245,1153060609002873020),(1246,16980549716),(1247,1612345298226176038),(1248,262470492037476332793191841836),(1249,16980549684),(1250,9076901584935490994326),(1251,1098997070764351636),(1252,1603336997244919844),(1253,633901773675270379692690358434),(1254,1720437186975481918),(1255,1139529467276443796),(1256,3416373),(1257,1121518367436087446),(1258,1535786853340037188),(1259,30528992889958886600376340),(1260,3514709),(1261,140754468438125),(1262,3383655),(1263,4612194981816908029993),(1264,210013231210558),(1265,1607841698397339686),(1266,1139532766213980314),(1267,1531270607113969684),(1268,4169459608299785142320),(1269,1139543212245655740),(1270,14094852756718811070486),(1271,3121461),(1272,1153054008510218385),(1273,1391681012522254396),(1274,37783433282875301464145940),(1275,15790975944126590918748),(1276,2531625),(1277,74357940935341591244529842),(1278,1540284404713799750),(1279,1139529467276443844),(1280,1387154318989631508),(1281,3449175),(1282,139103322226904),(1283,549501283859152983),(1284,3449161),(1285,2892105),(1286,3579091732649788833800),(1287,3137847),(1288,210560637878310),(1289,549490835746865190),(1290,1585320401255964704),(1291,103365167186053),(1292,5111771407403575510474127448834244),(1293,3449129),(1294,3023145),(1295,1661854653530554404),(1296,1589839396126556220),(1297,37783433305410893599178784),(1298,169328817643556),(1299,14021128846212858257453),(1300,1711471770639220844),(1301,128655545450658),(1302,2793801),(1303,1126021967331868831),(1304,9335097462319832735908),(1305,13209264933140576059430),(1306,170428463489062),(1307,13134545706772720951337),(1308,2695479),(1309,15385071001765033975876),(1310,1724931989905834064),(1311,9003074085041039228997),(1312,3514711),(1313,2810167),(1314,1711436585461653596),(1315,76473634987712128990462130),(1316,153934379614230),(1317,13134568224770857803817),(1318,37783101282034714921107488),(1319,140750240481341),(1320,1540282755446382662),(1321,1585329197751697440),(1322,37783433305411993916112928),(1323,9445818464106941382829),(1324,1153058409375523029),(1325,73752887684684622807531652),(1326,1261037034869424133),(1327,180324605132841),(1328,188022797295686),(1329,136903425425448),(1330,3468379744108309430294),(1331,423386198426689574),(1332,936845491127328910),(1333,10920927384338228887560),(1334,3514697),(1335,117661570228391),(1336,180325276237865),(1337,9445818464106940571697),(1338,1008928925903593630),(1339,12147966100),(1340,1531279404817883156),(1341,1026919676791791668),(1342,1531279404817883218),(1343,37783433354955438108090450),(1344,40546159957512829663711936759556907028),(1345,1787965337157812228),(1346,169337474949173),(1347,4612194984565821653040),(1348,4612100396326377136148),(1349,9187541525778134745284),(1350,27808430157955459302195208),(1351,103364764532883),(1352,2150190453584585897409895756611588),(1353,140750106255527),(1354,4501514520122959978537),(1355,180333127974920),(1356,5192920853161189796119410466226348),(1357,9445818460804647608401),(1358,136900472373288),(1359,999903583431549078),(1360,14020088513049064480837),(1361,238048428572710),(1362,8634116660276118233255),(1363,77682671415708311308050484),(1364,210019539697774),(1365,1477242806694625288),(1366,1477242806694625321),(1367,103366643671180),(1368,169330495365156),(1369,187472437223460),(1370,810740302977540228),(1371,37783433354950489835978772),(1372,15200680126069894455316),(1373,1603349094557589572),(1374,1053946228801650850),(1375,15385147558010427047996),(1376,3023201),(1377,1477236208819634246),(1378,103365704056965),(1379,9261364506677514371220),(1380,9445872479811256221844),(1381,2531609),(1382,2924873),(1383,102770058244436240212721684),(1384,3210102802481169088534),(1385,3800484180132679155720),(1386,92370050818182),(1387,1387155418031472676),(1388,2695449),(1389,8707709976289488437393),(1390,1481731012152557588),(1391,107606942186586264648056868),(1392,11275468809),(1393,140754468331687),(1394,180871810433032),(1395,3579082725447983857672),(1396,9335097462319832473764),(1397,9335174032860555051224),(1398,1950105371452784676),(1399,2793753),(1400,138555176222760),(1401,3394583760613008392212),(1402,1031443076219043973),(1403,999903581552361495),(1404,1333121018595975206),(1405,963862685744357416),(1406,73753035317191154129739940),(1407,9003056068993060806820),(1408,9003074085041039228965),(1409,1013428677844263111),(1410,37782916814591228576940092),(1411,1661854653530554376),(1412,9002984003701568995476),(1413,9076843046387410083975),(1414,1603340847750209572),(1415,15384967400829514850324),(1417,9445818464106941358256),(1418,163279624372232),(1419,216195324652552212),(1420,8523404687681584226503),(1421,162730942472230),(1422,15237506057473788264470),(1423,1477242804882251784),(1424,1720442135448969310),(1425,3137895),(1426,1121523316177813670),(1427,228703787843592),(1428,187472101801992),(1429,1607853794636169276),(1430,37783433377473435774976036),(1431,74357239914028594649227462),(1432,9076811514592278274246),(1433,9076770979995400183955),(1434,1053944579265675409),(1435,2941257),(1436,810727105347854388),(1437,508963388580864041),(1438,9445872506202756776100),(1439,103365704196244),(1440,33551491928950896100589612),(1441,188570942341128),(1442,106696706560490017432797192),(1443,4612194981816907989030),(1444,1855545176266244144),(1445,1612345298226110505),(1446,1657386792527913008),(1447,1612356293946564678),(1448,102767107193236858792738836),(1449,9445746394417134698655),(1450,9445818456959042117839),(1451,1153045214363582679),(1452,14020088513050473963580),(1453,9076870067985173766183),(1454,13134568224771730079753),(1455,508966136084504593),(1456,71938096822548198350643345),(1457,9076843046387409543207),(1458,8634103167071704154309),(1459,9224227824150620029087),(1460,881487060305446060800489570340),(1461,103366643671188),(1462,9445872513900143747260),(1463,1080990368634101844),(1464,1080981565830127687),(1465,855771350442295391),(1466,37783433377477283730128944),(1467,4612194984565083340848),(1468,73753035317191151377784965),(1469,180333128056840),(1470,1477242804748034056),(1471,1153051811836002509),(1472,1477224662806372369),(1473,1873557925038669862),(1474,1612349146651205670),(1476,71939277558301698171330705),(1477,9298239956233342033961),(1478,8855473062466562695209),(1479,8855391997672062066729),(1480,140752589619295),(1481,9076870068535266418886),(1482,77380587633871627113767109),(1483,9261364533069014925476),(1484,218257487486980),(1485,125355601207437),(1487,123314603042287727034376258),(1488,391858252256149512),(1489,140750106263615),(1490,9261373529272213880982),(1491,1477236208819634217),(1492,118211795779765),(1493,1612349146651205673),(1494,9224227824150620053663),(1495,112713163833498),(1496,15975164121000026832904),(1497,1026937827123232949),(1498,1117015317564457119),(1499,1396143375027191815),(1500,3023129),(1501,118209647992979),(1502,136351925542928),(1503,170428463235091),(1504,307042076661112988414421516332),(1505,20804255763),(1506,1657454962584436816),(1507,792728651904958600),(1508,6494033124102203572359),(1509,12987016787981436035104),(1510,208915598762076),(1511,1711436584052031547),(1512,1117010915759415428),(1513,227057540644958),(1514,307042983687519092713074475052),(1515,37480722203630075017445425),(1516,33853833920188962826453008),(1517,13134568224769045602309),(1518,12618969113984703447062),(1519,195720251220004),(1520,3726656681889508229128),(1521,348491185552484634634873123743610881671330),(1522,1396143375564267558),(1523,73753035317191154398240964),(1524,1878069770868924493),(1525,1612345298225864751),(1526,1261054627659644933),(1527,6896281739058667973788143892611076),(1528,1603340847884836932),(1529,1153060604975808660),(1530,25636462686),(1531,210013029646395),(1532,1098996520874180756),(1533,14020088513049668231213),(1534,114861087508179586625601596),(1535,1477234009393643528),(1536,25389877416324768745963524),(1537,180326417072145),(1538,10920657160112907026437),(1539,1026940575633997924),(1540,11437206528223762104329),(1541,169876694155284),(1542,1914056232663302152),(1543,9187550532977523703905),(1544,972895723387936791),(1545,1603372184301772868),(1546,123314344747336099095494722),(1547,114852565098902885035974693),(1548,1720442134375030846),(1549,195720251220036),(1550,210014103388219),(1551,8892262985418564313228),(1552,210022761488506),(1553,8892371093253319286929),(1554,2271899778577775274351287710793772),(1555,15053047628335000698926),(1556,76473450268042321884119185),(1557,14942340134597927993410),(1558,981902380337037398),(1559,3579091739247529984008),(1560,981901280825409620),(1561,14610298741271156064322),(1562,604179726792819736715452481544),(1563,237502699651134),(1564,1531274456948449348),(1565,307041169708493863709275889730),(1566,76473561164711432159592610),(1567,74961370777932934717628548),(1568,154486752968712),(1569,936845489248256133),(1570,9224493560170953719986),(1571,163279624388616),(1572,12987070831177568526368),(1573,1085496165540438178),(1574,9076798001593969074199),(1575,1265564827913945120),(1576,3579091732647238598664),(1577,609136625549340423124380074134),(1578,126035128889805808591347780),(1579,4612194980717128302684),(1580,604183654879774629128886763668),(1581,1711436585126035547),(1582,986391683158671500),(1583,42041825443638678169279933591151755396),(1584,74357498236005667501834374),(1585,9335151479123860553876),(1586,15436906723),(1587,115154353777909426801123369),(1588,69823657410009289765077124),(1589,4501501003276764282912),(1590,112712559526033),(1591,7674638264415529607308),(1592,6493970066010503446663),(1593,131957436063918),(1594,153933775552519),(1595,9076798002144061571143),(1596,130307430326404),(1597,51509735027119074660946957828498800644),(1598,1612345298024800335),(1599,112710277824657),(1600,193520556818449),(1601,4612194984565821636688),(1602,9187451443338951557268),(1603,9335178535360469500129),(1604,131957436039345),(1605,1914091971422060592),(1606,1860038328989663254),(1607,29319919527919614859411478),(1608,1540298698834763798),(1609,633901773564598947742079066274),(1610,7010550965365929853073),(1611,9187514495383337353363),(1612,1612350795918622799),(1613,73753367372096930460377261),(1614,309518863655278770685714219024),(1615,9003074085041173471396),(1616,1121526065091354820),(1617,1121523316177797229),(1618,9076770979996407218326),(1619,9445818464103182475345),(1620,1540287703718486038),(1621,1121527164602982497),(1622,1720437186371412047),(1623,6936846556150277352341345514569732),(1624,1544791303614152742),(1625,4501514520123564343376),(1626,1098997070630109253),(1627,1099002018566676628),(1628,180327490813969),(1629,226504764604424),(1630,197370525368382),(1631,32644723813297375276466196),(1632,1603340847884836900),(1633,4612122917624860639254),(1634,188022327492678),(1635,75566940623003906559590578),(1636,9445872510600803426485),(1637,169328817643540),(1638,71939646596776409689276550),(1639,7261984150550986895125064903589929),(1640,136904298971352),(1641,1098997070630109317),(1642,1121515068766961797),(1643,32039854985043497655459884),(1644,1400676115538296870),(1645,609139043437913678975786860679),(1646,76473561187228334476247204),(1647,1098997070629601427),(1648,4612172460519766794272),(1649,1121523316177100897),(1650,604186074354943536044875022504),(1651,1153054010859307153),(1652,8301967182757513912470),(1653,8043703740932327358597),(1654,74357461301979076927676551),(1655,1153060608130326709),(1656,1080994217999171732),(1657,633893310382795283698187231382),(1658,1950087779065298964),(1659,8523368657784919343254),(1660,9187577559523157352663),(1661,1067452079008948356),(1662,17181941996),(1663,9445872508401712857236),(1664,1139548160517644476),(1665,9335178535359663939772),(1666,1139534415481462938),(1667,9445872495206566863053),(1668,16980517100),(1669,9445746397715736682641),(1670,2924853),(1671,9076798002144061571207),(1672,9076770979996205965462),(1673,140754468692149),(1674,9445854496202495418584),(1675,1873523836016951304),(1676,9335174021313602404500),(1677,15089819494550180372486),(1678,227055460081726),(1679,14020088513049064284205),(1680,73752924623204367514050724),(1681,9445818463007429492817),(1682,197367035363369),(1683,1135039063399170237),(1684,1878068121400131637),(1685,1544801748974714930),(1686,9445854496203099398360),(1687,9187564039927511056592),(1688,9445854496202428293336),(1689,1603411766250586148),(1690,1261030437799755793),(1691,1139547611097505980),(1692,1337631219118637104),(1693,67077121941551),(1694,130306356584580),(1695,1720497661390233703),(1696,56631157776425),(1697,1720443784515035223),(1698,12544348973408069525524),(1699,71939646596776409890603142),(1700,131406002446470),(1701,609136625549358436973200851078),(1702,1657456062096048208),(1703,1720506457684451415),(1704,1153060606586691772),(1705,140754467790909),(1706,131957302001805),(1707,1585329197751697495),(1708,1130537661184376980),(1709,118761550553109),(1710,140752589619407),(1711,1878054926790836274),(1712,136903627808789),(1713,1860038328989302806),(1714,30528992813381748808515604),(1715,9445849982156836356308),(1716,170428396429350),(1717,13209264929288661360678),(1718,1612349146651181143),(1719,1612349146651205719),(1720,153937466523656),(1721,1153060608935755924),(1722,1540282755446358035),(1723,1540287703248683030),(1724,1603343596529541197),(1725,3800484190578643615766),(1726,170430141087763),(1727,15385147574503101579341),(1728,10773348927599706152964),(1729,73752887671172174254866564),(1730,1153054010859307213),(1731,1657386790648406055),(1732,1139534415213011140),(1733,126041880375618785197236244),(1734,61147003104704680988997221355635703874),(1735,36876406926330942429200416),(1736,999917878961578119),(1737,262472003526792244406432153644),(1738,1387155418501308469),(1739,8634089656273022886021),(1740,77380587633871627583324333),(1741,124808865546388),(1742,1585320401457225760),(1743,2150175605558518084890695901233196),(1744,252559716987521837668862312452),(1745,262463237744553761983627837444),(1746,1612345298024448007),(1747,8412679160296561352741),(1748,596758434119235748101247860910),(1749,136355548766289),(1750,8560329705974398263431),(1751,4169459609949992108080),(1752,1657386792662081584),(1753,1008926177124515936),(1754,262470492037476332790507159556),(1755,1477234009930588228),(1756,15238406781248626540566),(1757,11363649242107862130708),(1758,1387164214124421140),(1759,20771398479259925572409333558976823340),(1760,15906218132),(1761,262472305979671137239970709570),(1762,2150158272886700103058918511525892),(1763,170430141284405),(1765,73753182904656193365115084),(1766,8539926918379562255679575762018345),(1767,9076870068535266394151),(1768,10920927384338698674184),(1769,9076870068535266394247),(1770,563010433473847383),(1771,609138438938087858917432672390),(1772,563003285909987413),(1774,1396172513494868009),(1775,7748182557097684346054754070642732),(1776,9076901588234025877654),(1777,1333122117772058632),(1778,1261054628464869384),(1779,619044377583625474091058102418),(1780,238045743972360),(1781,75264118773202451481403598),(1782,20771479616327491572077834781940203566),(1784,169877768052772),(1785,463926290513526825),(1786,15385134050510213890067),(1787,126045163959114853190877234),(1788,95668787273879),(1789,9187491977934352736390),(1790,1603336999258267693),(1791,262472608284849956897687650308),(1793,1319612968828518444),(1794,1711436585126027349),(1795,1396172513494843433),(1796,18777597050402363529304283675741339692),(1797,37783101322565461494538257),(1798,1878047778421571637),(1800,11363649245956354228265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693871,get4 s2693871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c2068c05906c9 0x1bc5cc41f38666 0x7f65cc870083f3 0xa522adc0370335) (w 0x15a618b856785b2 0x46a2b5c4b114c1 0x9ec149474781fa 0x213664e8bd9108b)) (q (w 0x21a625985af0cfd 0x2c3a443c34d14e1 0x139a44fc0e50666 0x368a45dc4c108da) (w 0x126c61c48d5944e 0x1f02479c33311cb 0x37408e48ff8d4e 0x244e370816a9213))) (q (q (w 0x246e1bf86e302d5 0x1a7a499c3bb14e1 0x1e41bb469f8356 0x2c461f684d694c3) (w 0x2e1e38081a91505 0x245a5cec2f71a01 0x11fc33140bf817e 0x12645cf49178c9e)) (q (w 0x1aaa61cc4db09ba 0x199264ec0ff0206 0x27046e4c65105b6 0x37be2d687009bb7) (w 0x173a700c64d1641 0x2a0a707c5d70412 0x1b143754e1386aa 0xedc1dd836c9c2b)))) (q (q (q (w 0x386670a81b49c2f 0x6d270dc40f1afd 0x1a4467e4e1d8dd6 0x2bd60798af49c3f) (w 0x1492710c0350291 0x16945908e238be2 0x1a9c39882e09c4b 0x38a60848a829c4f)) (q (w 0x38ae11482310a49 0xb8439883030d4d 0x29f419989948e63 0x38b630d846a932b) (w 0xdfa717c3330319 0xd54479c6ab11e6 0x38ce4cb81f29c63 0x47271ac07303a1))) (q (q (w 0x1a446b34e3780ce 0x38ee325867e9c73 0x1a342ea4e3d8cea 0x38fe2e789108bab) (w 0x36060e68d81039d 0xda622883690239 0x10c2720c12b02b9 0x390e207836986d2)) (q (w 0xdfc722c3550d55 0x392617b83169c8f 0x3940f94e4b8d22 0xcd41a78db49c9b) (w 0xb1e16389889c9f 0x19cc564856d1825 0x301600f8c049827 0x39462b185611311))))) (q (q (q (q (w 0x394e1da83bd0b9d 0xdfa125c24b0e01 0xc045fb46538ca6 0x9e40bf851c97ef) (w 0x23cc3b0451d830a 0x26403048f38d56 0x1954161868280c3 0x94412687009cab)) (q (w 0xe861d085849caf 0x3966251849b0eb5 0x2112125c24f0495 0x17d4331424f85b6) (w 0xcb41aa8e4e908b 0x2ad60198ab49c9f 0xabc0d5867b0911 0x1ac1b944898562))) (q (q (w 0x6ac294406b86aa 0x396e29e85128cf7 0x66a5dfc107177d 0x13dc72d4e5d8b2a) (w 0x7fe05f81fe9cb7 0x2a624bfc0bf12fd 0x2fc1754a99817e 0x2af605f8abc85d7)) (q (w 0x28aa50cc0bf1431 0x2fc0074a2b817e 0x14e605f8538801f 0x2cd24e5c0bf1395) (w 0x2fc00a4b35817e 0x6605f8018802b 0x2d925f1c0bf17c5 0x2fc6254b65817e)))) (q (q (q (w 0xb2e05f82ca9897 0x324a131c0bf04c5 0x2fc61e4c93817e 0x365e05f8d96987b) (w 0x395a05fc0bf1549 0xe641b64aa58dce 0x397e13f89888733 0x63a163c27f058d)) (q (w 0xd542284e61841a 0x83c2c04e638212 0x397e3288e5e9ccb 0x29f2733c00f0f4d) (w 0x1a9c39b4e69932e 0x306e1998c1a8e6f 0x1e8a735c0190f21 0x39b60078019002a))) (q (q (w 0x399e00c80151ccd 0x1d7a032c06506e9 0xa4a737c00f0032 0x1c1c3b04e718bea) (w 0x3c00a8e6a9ce7 0x39d607288969cd7 0x226273bc0e51141 0x15bc2844e7981ca)) (q (w 0x39f604e80b49cf7 0x22473fc12b03fd 0x3a061758149028a 0x19ca741c60716cd) (w 0x547374e85842a 0x3a1e2d485d69cdf 0x2efc744c2290369 0xcd41b94bbf9afa)))))) (q (q (q (q (q (w 0x32741da837e9afb 0x38c26e8a151b3a 0xed618e84b10226 0x391606e80e31c89) (w 0x3712745c2ff02c9 0x38c3554dc5866a 0x16b43404e8d81ba 0x357e3b08d5e9d1f)) (q (w 0x3a4625e84c31ccd 0x13aa749c20d0525 0x174274ac68d07ea 0x1d843b24e978b5a) (w 0x3a6e105818c9d33 0xccc6e286ab1abd 0x109471c4d5f866a 0x3a7618087009c73))) (q (q (w 0x26fa74fcc4b062d 0x14da4c9cd771326 0x3a862a38d4b9a96 0x22e2751c2d30a65) (w 0x113200fc01f004e 0x29043cd892d076a 0x83c39b43b5881e 0x1eec4088e249d4b)) (q (w 0x19c2753c77b1482 0x338c44d4ea98d12 0x2ba2671cb210cfe 0x1d44154eab8322) (w 0x3abe2dc85329d5b 0x1f9a758c3710861 0x20aa759c3f707fa 0x32c46624eb584de)))) (q (q (q (w 0x3ade26187e69963 0x20aa75cc3a709d5 0x29047214ebb82d2 0x1c9c4cb86d11d7b) (w 0xc8470e4ebf8e42 0x2f2603d8bc88643 0x38761df834f1975 0x2d3a760c68d0575)) (q (w 0x16540ff4b4f8b4a 0x2aee55d89669d87 0x19b26ecc49f1bb1 0x14225bfc7ef16fe) (w 0x26646ab4ec58ae6 0x28c41a34ec794fa 0x3a5e4548e969d93 0x34f26f4cde90efd))) (q (q (w 0xe628c85150072 0x2f2269eccd71bbd 0x127c5794bc984ca 0x377e2ba8dec95e7) (w 0x10b2585cb0b1d41 0x17c44fb49d593aa 0x15bc21689d513b2 0xefc3a58db693ef)) (q (w 0x8b611686809b6f 0x2d0e73183551685 0x2862620cc41023d 0x1d441ba4ded868e) (w 0x3b3615e88a29d97 0xccc4ea42b7856e 0x7fc05f8eae93ab 0xa3a767c6110cb2))))) (q (q (q (q (w 0x35dc3ba8777132e 0xa3e2798333081e 0x394c1aa80df11e5 0x1f7422884310a06) (w 0x200449f89a30f5a 0xa3c0c587f90ffe 0x128c1998b2d16b2 0xa3e207856f160a)) (q (w 0x1f642288e531c61 0x1ec449b893f13b2 0x140c06f80e70f52 0x128c14785f1197e) (w 0x15bc2078333160a 0x1dd6034811c851f 0x371a479c5a30811 0x390a582c1051d7e))) (q (q (w 0x1c6c49f86d113b2 0x32fe49e8b2d8e26 0x2b0a718c6cb0239 0x32f45c24e438e9a) (w 0x2d0c0218ad0970b 0x68c1584cbd86aa 0x1df466b86809da3 0x1fe470d88111da7)) (q (w 0x1ddc52084b7096a 0x35dc5038353163a 0x386e326840f0b4a 0x16941a98b1d1975) (w 0x1c1c74c86ca9977 0x3a6618182dd023a 0x1ca41df8cd71b8d 0x1dcc3b484a30936)))) (q (q (q (w 0x126c4e04ed585ba 0x3b542184ed78946 0x15bc199828f156e 0xa3e32680e5081e) (w 0x1d8403187651c61 0xb740be870703c6 0x2ac418083030346 0x15046e382b1127a)) (q (w 0xa3c4818ebf165a 0x3942078e1b121a 0xadc13c864d1186 0x3b5615e88f69c63) (w 0x247408283151c61 0x3b5676a86970d32 0x3b5676a897b1241 0x127c25880e51305))) (q (q (w 0xccc4fb4ed99242 0xadc0828ed893ef 0x23fc2c04ed59daa 0x350c2e38ab691ff) (w 0x135c24f840f0c9a 0x1da44cb896f0f2a 0xaf476a4ed9885e 0x1b8637087049dab)) (q (w 0x3b6624f840f1db1 0x328e2e7832b1945 0xd4c49185f10e59 0x12c476c472d940e) (w 0x5a41f984de9db3 0x10bc4cc84d69db7 0x3b761fd84ee9333 0x13a425e84c30fce))))))) (q (q (q (q (q (q (w 0x3b8623b88491dbf 0x329a771c4250892 0x350c33184d70b46 0x2764401864d0962) (w 0x1da44b789970f2a 0x127c20780e5085e 0xadc1388ee311ee 0x3a62653c9211daa)) (q (w 0x20ac49e82af00ea 0x9bc5968ebf0582 0x38c41478e1b04c6 0x39443788c3081e) (w 0x41415b82790c9a 0xa3e653891d1242 0x329e08280e5197d 0x260a65fc12d0285))) (q (q (w 0xa3a70dc1050962 0x127c4fb428f857a 0x348e2b68d229c63 0x23ca74cc6331d41) (w 0x2b7445c48f3869a 0x3a8604e81fe95bb 0x6323f5c7eb1259 0x12c447b418d9c06)) (q (w 0x3b8e1478ed58d22 0x1cc2576caed0ee5 0x258c5588e550416 0x290435b8811194e) (w 0x41432f892d0efe 0x1cc614782b71dc6 0x272a72ac2d90291 0x1adc49e4ee384b2)))) (q (q (q (w 0x11242128d669dcb 0x293a6b3c8f70952 0x82c7134a4f85fe 0x8a4774c2c31dcf) (w 0x1adc158893d1562 0x24b43f5877f0e52 0x197c13c81051ace 0x359e15b8731051e)) (q (w 0x5a417f8eb5062d 0xbdc25889610fd6 0x3946b38279020a 0xa3e14782b70e62) (w 0x51a398c3ef06e9 0xb4c6554d678252 0xb8c1758be29d6b 0x1cb62d2872c85c7))) (q (q (w 0xa52775c6ab0ec1 0x2b0426e49a99352 0x2d0471d4ac18b9e 0x2ac416c820b0ce2) (w 0x290435b8811127a 0xc0424b849d0efe 0x12c43f58983089e 0x2d0613c80e5081e)) (q (w 0x1dfc33886b71509 0x3a2542c40f089e 0xa5c3898e3b93ba 0x3bb613c8185045e) (w 0x135a28ec1830a39 0xccc4d24eef8856 0x14fc67f4ef1830a 0x1ca4163851c9de7))))) (q (q (q (q (w 0x60c77587730ed2 0x1dcc35b8295052e 0x25fc0b042c784f2 0x16f454985329deb) (w 0x6a41aa8ad09def 0xf3c1e384ea9df3 0x3bf601981409df7 0x38ea77fc3ef1701)) (q (w 0x14143d987a90df6 0x3b1a71dc4f3030a 0x1eec6674ec7881e 0x1ddc3bd89370ea2) (w 0x226453d89fd09e6 0xd4c2078875112e 0x226c2a188a0999f 0x225c44c8ccf1d8e))) (q (q (w 0x35266a48c60999f 0x1eaa763c7dd1b61 0x13fc44047ab82d2 0x4745588431038a) (w 0x1e0c36986b7132e 0x192c3bf87771482 0x9e4542892d14ca 0x13fe072840f020a)) (q (w 0x2d0c56e8e8d1829 0x29ec03c8ccf1b6e 0x32c27f88751142 0x192415c853f0a86) (w 0x103c224842508ea 0x133434582bd0c3e 0x2cd418b4add8962 0x209c43282f71687)))) (q (q (q (w 0x5a45a0865905fe 0x25840658a850fee 0x2d0607284b1020a 0xc5a667c1691a69) (w 0x2b745a04d3592fe 0x21d26dbc61f0d16 0x12c415c889b1a82 0x2b7615e8add1b6e)) (q (w 0x3bc46dbc5f913ad 0x187c29a84fe9e03 0x2c12781c28b0d16 0x103c7784f0581ca) (w 0x1222778c27901ca 0x4740bf86c90e0e 0x2cb4244c0791562 0xc041818ef11d7e))) (q (q (w 0x103c08282791e0a 0x3c0e7818ef181ca 0xc0c0da81891c29 0x371c1588ab10602) (w 0x32f43b987290d6e 0x39420783330862 0x2ac20dac279020a 0x2cb427b85871602)) (q (w 0x3c0c08281b51102 0x147c072861f0a86 0x1b4c0e2811c997b 0x2cb4532877f1562) (w 0x103c0828279125a 0x37a44964e1581ca 0xc0418184889e07 0x9e47828ebf165a)))))) (q (q (q (q (q (w 0x1226072840f020a 0x2c94298823f18e5 0x24fc228834d09d6 0x394207811d0d92) (w 0x3bc470a4f0789ee 0xc0c19087829de3 0x13ec3258a410086 0x24b47818a650fd6)) (q (w 0x39420784ff150a 0x632190c279020a 0x1bc18083030416 0x14fc7838dc71562) (w 0x6d44408ebf165a 0x41419084a9194e 0x1a2c30f8ef110fe 0x63665e851f01ca))) (q (q (w 0x6d60c283331e01 0x35da190c4891c29 0x6d419044899bd2 0xbfc5a141b5881e) (w 0x19c46e388170cb2 0x122416c8ebf00ea 0x220c4278105194e 0x1a2c30f840f1de2)) (q (w 0x37120c6c18d01ca 0xae444b43218636 0x13fe5498eae8913 0x196467f8dc103fe) (w 0xbdc7548e1f0c22 0x187c15c864710a6 0x35ca3f5c0d90d16 0x150c6b94a8581b2)))) (q (q (q (w 0x1a2c30f87eb0c92 0x90c18b47eb81b2 0x7fc54985330472 0x3aa470f86590b2a) (w 0x13dc15c885305ee 0x1a2c30f87eb0a7e 0x1e41b88b508fd7 0xdc615c84fb020a)) (q (w 0x16c02b8e8b0565 0xd345928c610346 0x1b244a2893f08a2 0x3c0c08e88330952) (w 0x41403c853f09ee 0xdc415c840f1132 0x4144c943718fd6 0x103c15c889b0356))) (q (q (w 0x2cec4ba8e1e8fd7 0x1fac15c865f1136 0x2a740c6848906e2 0x63615e8add031a) (w 0x18cc345861f1681 0x350444d4371831a 0x63431982b90962 0xaf41b88a9d06e2)) (q (w 0x9e459689a886e3 0x1a2c30f80e5020a 0x3aa2244c18d0c12 0x225c3f5c2f70c3e) (w 0xdc40c686090572 0x168c607418d8912 0xa6c6a987c286e3 0x1f0e5cd8ac68913))))) (q (q (q (q (w 0x285403383e3094d 0x47c64784dd1796 0x1dfc36980e3081e 0x12c4496893f0f26) (w 0x4746048ab092eb 0x1d9436487130e42 0xaf444282791ca2 0x103c07285610ac6)) (q (w 0x63408282b9113a 0x264e28e8296831b 0x2b2c08e49a98d6e 0x2b7610a819a953b) (w 0x2cb618b8b671895 0xc5c59dc97f1091 0x2d0e05081fe9683 0x372a163c2c7085d))) (q (q (w 0x189c2c3853d10a2 0xbdc3384b5189ee 0x28fe2b68a3e9813 0x189c2898e5d0a31) (w 0x329e02d8536991f 0xc5a65ec5a30bcd 0x189c66e4d4185d6 0x37163ca84d699bb)) (q (w 0x1c9437b87bb01d1 0x204c7124dcb830a 0x27744b78e249bd3 0x2cee4378b3a9c4b) (w 0x14da72ec28f1115 0x1b4c6674e8b9d46 0x63448a828e9d47 0x12c43fb428f9116)))) (q (q (q (w 0x5a429c882a9d53 0x245432f89751092 0x14e6082886f1186 0x3a7a4bac3051759) (w 0x3b8c18b4bad92fe 0x2ac474d893c9dc7 0x33ca780c6e51d37 0x24540da4cf38986)) (q (w 0xa3c0c688a301ca 0x24dc60941b5831a 0x13b447b428f8666 0x24b41ee84d30952) (w 0x1d343bb811f174e 0x3ac406c828f0d96 0x109423b840f0666 0xa3e08280790892))) (q (q (w 0x41429c82ff1d51 0x25a46ae87e68a73 0x2d4448e853911ee 0x3c0c359890d1a26) (w 0xbc4224842508ee 0x23da29cc10500f2 0x14e425484b11c72 0xbc4224828f1206)) (q (w 0x245472e818d036a 0x3bbc53041b5831a 0x1dec49f87510f26 0x1e4082892d1e06) (w 0x247447b8e5d07da 0x6d434786911daa 0x59a0c6c18d122a 0xe4c0ff41b581f6)))))))) (q (q (q (q (q (q (q (w 0x196460785b90b6e 0x16342c786110cae 0x14e62c781fe851f 0x66a359cdcb1bb9) (w 0x84428a4b518012 0x195c33a4c1399ca 0x23ce0d188f29c73 0x327a72ec6571cdd)) (q (w 0x8740a04c9f8a7a 0x397672e87ee9d53 0x3b0a1f2c3e509b9 0x164c3364eb18cb2) (w 0x3bbe27b8ce49d87 0x3522033c067023d 0xe9c3f74f038012 0x19c475886729e0f))) (q (q (w 0x3c1c3364eb185d6 0x5d47648c8e9e0f 0xd1c6474ec9801a 0x2ba2785c0091e13) (w 0x146a742c5951d0a 0x121c0934f0d842a 0xefc2d58b48824f 0xcac647448787c2)) (q (w 0x38262d38e089693 0xa4a787c08b0761 0x12442114f1182fe 0x42477c40d581aa) (w 0x2841228dd68847 0x188469840a1814a 0x33263178cc88923 0x22d2698c6271d85)))) (q (q (q (w 0x11bc6f548b5863e 0x314e31b8c529baf 0x3ac2147c543051d 0xc747274deb8c4e) (w 0x377e2ae8dde9c9f 0x282704c55f1c11 0x193406040a1847a 0x8f60d88d6a8183)) (q (w 0x38725dfc005177d 0x6140744d6b87c2 0xb8e2a282e281d3 0x33ba6afc31b1abd) (w 0x1e46b84cc99992 0x204c2fc8aa299df 0x1ed62d289cd0f6a 0x10c2551c3c70a61))) (q (q (w 0x196429c4d5f9abe 0x14e617586710ce6 0x35c64ee86f701d1 0x174270ec4bd1d6d) (w 0x1ae43644eb1841e 0x3be60c182969d6f 0x41465885f915a1 0x22b64568ac89963)) (q (w 0x22b2564c3f709d5 0x1f0c33a48ad85f6 0xbec3158cf10292 0x13aa3e1c8ad0d1a) (w 0xfdc3f348ad9c3a 0x3c563ee87249e27 0xd1a78bc6871a59 0x12f42744f19874a))))) (q (q (q (q (w 0x184430186709e37 0x1b360c286cc9e3b 0x24dc2444f1f80f2 0xa5a244c18513a2) (w 0x3fe13e80ff1816 0x2632605c9d11b15 0x21ec43f8d8b8d12 0x3c6c6034f219116)) (q (w 0x13bc6ae883f1a0e 0x2a5e1a68a969e47 0x273a792c3f709cd 0x13fa793c0ed083a) (w 0x249c08d44ff9e3a 0x392613a8e489e53 0x3cae03c83ed18a1 0xd1438a8037087d))) (q (q (w 0xc5c12e89ca9e5b 0xbdc35185389397 0x21c07981488d47 0x3cc604f81649e5f) (w 0x27c0b283c90175 0xa3e14786709e67 0x1b3a79ac30f0811 0x65438a4ecb9d96)) (q (w 0xfa41d14f3789ee 0x27221d1c571065e 0x27260c58757066e 0x1fcc20a8d790eb5) (w 0x12c41df8f39889e 0xe941a44f3b927e 0x3cfe20b8da09e7b 0x358c479c8f3134d)))) (q (q (q (w 0x3b45474f418ad6 0x3d0e1fb8c30951f 0x358c22783031e7d 0x414065893f1a3a) (w 0x17402c84c89e7f 0x24fc4b78f409e8b 0x2f27a0c4b1020a 0x195c10e85991e26)) (q (w 0x272c339867112fe 0x30da789c86f0d22 0x3c4c4244c378e52 0x9bc17b818d137a) (w 0x41408e80631056 0xaf4082811d00ea 0xbfc2b38ee29e27 0x1b244e889451b8e))) (q (q (w 0x21bc13c8f130d96 0x6344de8691057a 0x91c73f81628acf 0x353273fc3cb0792) (w 0x39fc2014f138fae 0x2ec771808b0d1e 0x2f2404c897f016a 0x2a3c13788c50372)) (q (w 0x20ac42482f71e5e 0x47408d806302d2 0x236443789bd020a 0x2f262b388f7031a) (w 0x12c48187571e7d 0x3d046b1856b0a82 0x1b2c36489d1127e 0x147c47b84b11792)))))) (q (q (q (q (q (w 0x159c13c81c1020a 0x33ba2b3cecd057a 0x105c4c94bc98da2 0x32c2588301089e) (w 0x264e13c82b10352 0x3972771c567057d 0x150c2778d5d07fa 0x3c8440b84730a7e)) (q (w 0x474677807510f6 0x18cc0c689bd020a 0x341c7374e5d899a 0x11cc78d84ef1aba) (w 0x3d1e345887b1062 0x11cc24884891e45 0x32242b44f498d16 0x14d4592853307a2))) (q (q (w 0x36ec46784f70a7e 0x18cc0c68f471e92 0x1b2c4e88ee30d16 0xac40d18dc705fe) (w 0x4142b386c9128a 0x1a2c2b38e5d04f2 0x30dc6e345699dc6 0x19c44e5864b05fe)) (q (w 0x47403a881705ee 0x3976258884f020a 0x12c44089c91e7d 0x3d046b1856b0a7e) (w 0x1b244e88937127e 0x147c2588e5d0d96 0x272643f868b020a 0xc3c1b980091691)))) (q (q (q (w 0x2c94299834d07a2 0x18cc47684f70a7e 0x12c45fa89929693 0x371c15881a31692) (w 0x24fc4b787511b76 0x1b2436789d1128a 0x272467780790d96 0x6344de81050892)) (q (w 0x15a477182790ace 0x35746838e668ad3 0x11cc4198f1b09de 0x2726345818d1126) (w 0x228445c83371e75 0x4140658f410a86 0xd345928899113a 0x12c46b184530346))) (q (q (w 0x24fc3a889c9112e 0x1b2c36486cf126e 0x228c43a8cef00f2 0x159e08285670ad2) (w 0x17b22b4c04b08a5 0x5418749c984ea 0xcfc29b853307a2 0x196432b8445017e)) (q (w 0x13dc31486090c26 0x2d942224b498a82 0x397631486130cae 0xe4c00a80190645) (w 0x1112771c345067e 0x3c5b28019064e 0x11025b2c393002a 0xcbc7234f3b88f2))))) (q (q (q (q (w 0x1132723c37706ea 0x1f3a226c31d063e 0x114c4d387f3077a 0x33fc2ca8b488f9f) (w 0x391a5a4ce1f0ce2 0x12a425a84b7118e 0x3d1e39e833c9c8f 0x52404381290f0d)) (q (w 0x1b0c3cf4f49828a 0x19e08180668d87 0x269c22782311269 0x5fc0b641038f9e) (w 0x1a445a4416d830a 0x12c2b547cf85ee 0x41449f8d631e7e 0x204c4f64b498962))) (q (q (w 0x4146e389630e52 0x3cbc75d49ed8962 0xfc02188c5023e 0x103479d40439b42) (w 0x2124547804314ca 0x2d2436489ed0606 0x9e406581050892 0x7043e788f70962)) (q (w 0xbdc4de851f0892 0x36415f818d11b2 0x10e2b380db01c2 0x184c2228e2118f1) (w 0xbdc67e89bb0ce2 0x10c34789bd11b2 0x10e2b380d9031a 0x4146b185691e7d)))) (q (q (q (w 0x10c4514569927e 0xd24004829c8087 0x161c35a8d9b078e 0x96e12d8eaf0b1a) (w 0x1a2423984910fe1 0xbdc1478d08853b 0x25fc4e5893a851f 0x218441e81491b82)) (q (w 0x19c4309844505ee 0x197c4bd82f719fa 0x159c021861f01b2 0x159c06c8043053a) (w 0x1a2c7798f408f9f 0x46445c47f185ee 0x1fc43a5879309ba 0x19c430984450656))) (q (q (w 0x187c06c83ed05ee 0x40a3f8c68b0962 0x211a081c93f12de 0x20a44e58dc112fe) (w 0x33f408186c90f56 0x1fc4435888905ee 0x187c06c851f0d16 0x12c4065810501c2)) (q (w 0x159c02187cf057a 0xb8c0db825a8f9f 0x16e42a186331926 0x96e30f86870a72) (w 0x2f8c2f683c71cb9 0x214417b825f0ce2 0x14e42dc825b0a6a 0x150c343863310c2))))))) (q (q (q (q (q (q (w 0x96e30f8f1708e6 0xa3e343861f051d 0x10c06c87cf04b6 0x3bdc618425b8ace) (w 0x195c29f8deb0b26 0x1fac70f8cff1e3a 0x364466868905ee 0x159c42d80430c66)) (q (w 0x35ca171c25b031a 0x133422484750922 0x29a44bf47cf8d16 0x1f3c17147f1861a) (w 0x159c12d804301b2 0x14e417b84fe85c7 0xb8c343854310b6 0x18cc30f818d04b6))) (q (q (w 0x3c5c14e425b8086 0x1a14ec61f08e6 0x113c1aa8417003e 0x1e4c49f888f012e) (w 0xfb426e87971412 0xc1c4e540078962 0x206434582f71d02 0x187c00381691066)) (q (w 0x224c14e889710a6 0x1e08280d9031a 0x36414e828f112d 0x10c2b380071142) (w 0x1e0c6825b1126 0x7e065827902d9 0xd2401a802f016d 0x1961f880648087)))) (q (q (q (w 0x113a05bc34d10f1 0x96e25a816d882a 0x17642eb85791bdd 0xa763ad8e5707d2) (w 0xb8e18181a51469 0x13fe1d283cb0029 0x1f42084c109176d 0x159e31484890cf2)) (q (w 0x2eb22bcc707184d 0x19c433986590b1e 0x1f3e1a489fe8cf3 0x38423e8c627193d) (w 0x27743b849ed84f2 0x2d2620d843c8ee3 0x3adc08d4bad8c52 0x46c5658cca976f))) (q (q (w 0x324e3148678984f 0x2da26f7c3ef104d 0x324a5b4c40d0bee 0x174c3d54c9385ee) (w 0x1b2a2e9c3f304a6 0x3341444e5d9816 0x10f275dc61d088a 0x18a43368cd518f2)) (q (w 0x3bde3148c089de7 0x20c44208e3b107d 0x3cfe1478d090ada 0x3cfa4fec5fb13f9) (w 0x264c68e4f3f8a6a 0x1b244e88945127e 0x38ec43249938d96 0x19e42b6884f10c6))))) (q (q (q (q (w 0x18a414782f71a12 0x19e67658120851f 0xa3e29a828f1e7d 0x1824306863b1de5) (w 0x2b9657283749a3b 0x16dc77186570575 0x3b2e2c38cab1942 0x2b4415885f719b1)) (q (w 0x3b46768853699b3 0x414258899319dd 0x32c42fd8cd89327 0x11141958a4a9963) (w 0x321a66cc6130ada 0x384430985f91a66 0x61449b86290ace 0x19cc66c86708acf))) (q (q (w 0x122406c856705b2 0x29c22b3c9370c52 0x10f254dcd6f1536 0x156c2224c878c26) (w 0x27442b3455b8a36 0x26fe0d589be8acf 0x33660c383370a0d 0x1f3e3148cd30f9d)) (q (w 0x6ac658c1051961 0x6ac1a98cb09a67 0x35be32b8ef69963 0x11126dac4151b69) (w 0x1a946774ef38c1a 0x3cfe66b82ae8d4b 0x26ec29a8611053d 0xa7e2a485870576)))) (q (q (q (w 0x16347a5c6130f9d 0x18a417b86730ce2 0x1f3c68384ee9e9b 0x18a47a68b7f0c26) (w 0x2dfe30989fe8f9f 0x3d2a791c4731e45 0x3c1e3148f071a0e 0xaec7a5c6091b15)) (q (w 0x2e545d64f4d8a92 0x2dfa5cac6290cae 0x18a433986710a1a 0x2eb61c9832696ff) (w 0x2bd43098d31002a 0x27fe77189ff1e4e 0x18a43388b7f1e95 0x1cc68b4b7f88e6))) (q (q (w 0x130c2764d1784a6 0x36408e44ed87ea 0x323c1c083469a63 0x318411f80090b82) (w 0x14fc3198b250a62 0x74c5924c8f89ee 0x84e109859c9e97 0x167650385f30e59)) (q (w 0x1cb63148c870ce1 0x3892503c2491745 0x2b1c6804c878356 0x3d40a48cf11736) (w 0x1c419b88b8958f 0x2e6e6788d0080e3 0x2b1a64ec06d1939 0x16d2563c2f70c52)))))) (q (q (q (q (q (w 0x155a2dac67f0462 0x5f428d851709ee 0x17640e8832b0ada 0x2e0612980771702) (w 0xdca678ca830db9 0x248c1a9840d196a 0x18a42238b9a9247 0x32d61a78f389737)) (q (w 0x38fa083c1071c51 0x3b42712c55d0abe 0x1aaa714c34d0896 0x324a71fc0e101b6) (w 0x2941234c938d1e 0xe9c1d285129da3 0x156a7a7c4031e73 0x105c6ba455b9e1a))) (q (q (w 0x38d61298e349aeb 0x29be2988a6f0a65 0x2e265accb508a5 0x14441514f0d875e) (w 0x6641a2851a8a23 0x3d4e11c81e29ea3 0x243448e8ed50b39 0x222276ac68b0d1e)) (q (w 0x21fc4418afb0b3a 0x21fc445828f0892 0xa3c5424f559daa 0x243447789071326) (w 0xa3e76a8f551962 0x226c7aaccb110e9 0x12c42ce428f851e 0x3d66353870a9eaf)))) (q (q (q (w 0x3d6e2398d1d0c91 0x222c7aec4730f9d 0x97c54d4f5f8d1a 0x159c29c874d0f6e) (w 0x18a443789030aaa 0x248a2aac68d06a6 0x159c3a687771722 0x1a3431484731e46)) (q (w 0xa3c7af855500f2 0x222c68e8f208aab 0x36c7234567899a 0x24dc2448a6d19b2) (w 0x22442ce87b70f7a 0x13cc48a88c300f2 0x159c7ad8903123a 0x154c76a8629031a))) (q (q (w 0x3d72244c28f0aaa 0x122448685558d12 0x15544514489851e 0x3b54664828f0912) (w 0xa3c6648006851f 0xa3c56380068913 0x3152147c4890d1e 0xfb471244898666)) (q (w 0x17ec4eb45559222 0x159e0c283331aca 0x2e4a346c0fb0239 0x1a6427548918b6e) (w 0x2a6e30284609247 0x11aa563c93717bd 0x28042174b93881a 0x31563438eca9403))))) (q (q (q (q (w 0x226a66cc0e50235 0x6945c3481b9036 0x389625e84e6970f 0x1602723c4c31e49) (w 0x2e64158439f873e 0x9e406d80e1170e 0x1ebc19b8e7a8b03 0x36ec08e87191732)) (q (w 0xb7416d87010b02 0x61403c82e30fd2 0x6c45c24ecb84f2 0x18047414b858606) (w 0x14c402f81bc9d07 0x183c5b34ed58a66 0x276475e4f218c12 0xcd44d24ebd8da2))) (q (q (w 0x1ab444c4f238306 0x5ec30e4f2594f6 0xbd43394f5b82f2 0x22527afc58f05eb) (w 0x26f27b0c893031a 0x207a4dec8e9031a 0x63442d4f6380ea 0x35446ae83929ecb)) (q (w 0x216c2368d8905ee 0x7427b3c69110be 0x61403c8a6b0446 0x3dae1998bf09ed3) (w 0x33927b6c3d10bd5 0x36ea7b7c515042e 0x13044244815902a 0x3dce260882e9ee3)))) (q (q (q (w 0x3dd6616818d1861 0x3dde1e3801506c9 0x36227bcc2f712d1 0x5400c83930646) (w 0x36261fe8d971862 0x25f2685c4bf1a15 0x17fc54d497d8bfe 0x3dee26084e89537)) (q (w 0x19b25d2c6091749 0x25f65d2897d138a 0x1a124e2c009021d 0x10d27bec4b30b56) (w 0x1b4c07181210046 0x3dfe3ca89970f3e 0x65428c802f03c5 0x13dc29f8530805f))) (q (q (w 0x37344064f818c66 0x38042d28a871016 0x10f26e6c56f09e6 0xb747884f839dc6) (w 0x3b3e2a28ece9e23 0x10bc02080231169 0x8e08d8121086a 0x10631880f5196d)) (q (w 0x32de307861b08c1 0x3e16192832708c1 0x2e027c3c6b70ea9 0x1f242c24b8187e2) (w 0x14fc28c47c98e0e 0x21c64388b1a9f13 0x224c53d8a6110e9 0x159c2fb81f29f17))))))))) (q (q (q (q (q (q (q (q (w 0x5dc0bd85369f1b 0x3e463498d2c9f1f 0x188428c8cfb1515 0x15344314cfb8a92) (w 0x5dc75a8b249f27 0x161c3e841f583ea 0x3ad61fe84e68fa3 0x5ec0bb80131a95)) (q (w 0xe661ce83989a97 0xdb225cc7590971 0xe4a3accc7d06a2 0x161c28d4c7d883e) (w 0x3e560bd81750c4e 0x3e5e0d983570a51 0x27027ccc413085d 0x21542fb84111c56))) (q (q (w 0x12a463b4f9b90ce 0x3e761e3836498ef 0x19ec4c08f93109d 0x5ec0ba8afe9f27) (w 0x3e7e28a859f15ff 0x7e608d81f90241 0x14ec1ad8c7d18bd 0x12c443287a10c6e)) (q (w 0x3400b85a30b4a 0x187c0bd81770026 0x5c00688c498bf 0x3d5c3d14c7d8026) (w 0x3e8e1a784529f43 0x5dc3198d4d0a75 0x23146a6c3ed02f6 0x1f643ad88650ae2)))) (q (q (q (w 0x10541a68353069e 0x113c22987f3126e 0x4c0068017196a 0x3d922b8c86710aa) (w 0xf4c3f24f65851e 0xd3418783c71556 0x9241298d4d0036 0x3d94439856f0bb2)) (q (w 0x3400b8e990ebe 0xfb40bd81770026 0x1f743a884fb0892 0x213a3f2c86f0ef6) (w 0x1e8c4df8f65857a 0x4c00680170fca 0x1f96437877b0f76 0x4c1478e9910dd))) (q (q (w 0x26fe224817b02ee 0x21bc49b87d91a99 0x26fc439856f0a06 0xd341a9833710ca) (w 0x114c2b885f70f0e 0x13ec3f2844f125a 0x15c6009800d002e 0x1e8c1a98d331ec9)) (q (w 0x3400b85c503ea 0x15c62b888630026 0x5ec0ba81ef1f3d 0x5c2b888c483df) (w 0x37122b8c013001a 0x15c23f2c49f0912 0x2dec5fc4571820a 0x9524dfc0d90232))))) (q (q (q (q (w 0xae44294b7b9eb2 0x38043d14d4d90de 0x171443981ef0a7e 0x1884009800d002e) (w 0x2c9464387a29eb3 0x3400b8aad069a 0x28247b281770026 0xfb426b87930f2e)) (q (w 0x32cc3d14f9f90de 0x19c40fa856d0c96 0x5c2e2868b0ce6 0x3e963108013001a) (w 0x22e43a5896f1eb1 0x106403c843d0656 0x15343c3875f08de 0x3e9443981ef093e))) (q (q (w 0x15c43d083ed0b8a 0x18840098017001a 0x3e1c45c4f5990de 0x10f406c832b052a) (w 0x11bc20c886d00f2 0x127c2a687870ebe 0x1e842e2887303de 0x4c00b800d0ae2)) (q (w 0x3534437862104f2 0x3e7c7ac82d905ee 0x21cc24f87169eb3 0x39416c82f7127a) (w 0x1f961f687e48e2f 0x1f94439868b19fd 0x171442d80f90e2e 0x3d643c2828b10de)))) (q (q (q (w 0x3534009800d002e 0x1a2c17b8d508e2f 0xd241c2865d1a9b 0x11bc00681fb087a) (w 0x188c31a84191eb6 0x1e8443787171f0f 0x3400b8f590ae2 0xe1452d45718026)) (q (w 0x106431a8f5b0cba 0x3400b84b10f42 0x15c431181fb0026 0x11bc258885e8e2f) (w 0x95238bc5710e2e 0x1c5c4624a5b8e22 0x1c5e009800d002e 0x375c7ad838b0cb9))) (q (q (w 0x375e20c81fb0c6a 0x4c0068017118a 0x7d60fa88c49eb3 0x18b425887a11eb2) (w 0x3400b85c50e2e 0x1c5e2b884a90026 0x5c00685c503e9 0x2cdc55641f58026)) (q (w 0x15341a6875f1f26 0x11bc3458a5908c2 0x1e8c2d2886f0c6a 0x12c43d0841903ea) (w 0x12a4009800d002e 0x30720fac7170ae2 0x3e1c43747178602 0x5c0fa84b10f42)))))) (q (q (q (q (q (w 0x7d62b88013001a 0x265c60ec0e51f19 0x2e9c061874d0f4e 0x4c00680170f0a) (w 0xfb4258885b1eca 0x5c46281f50ae2 0x3d927acc013001a 0x3400b88c500f2)) (q (w 0xc0c6ef4f658026 0x3e364b587a69f0f 0x24c619685751261 0xc8474680fd0239) (w 0x27745048f9706ee 0x1f8c3eb87db0da6 0x15b42c98c5f0b9e 0x21540bd81750a36))) (q (q (w 0x7d442d83ed10ce 0x12b47ac86211eca 0x3e4e2b88c7d0966 0x31f40fa8d4d068d) (w 0xcb41bb4f9f801a 0x3e4c3ed837f1412 0xfb443388550b9e 0x12b47b281f510b6)) (q (w 0x164c62f856d0966 0x14fc3d185710a36 0x18840ba8f9f0a32 0x5c7ac8c7d02f6) (w 0x320a2b8c013001a 0x5c3d188730ada 0x3e6a62fc013001a 0xab458d82051ad2)))) (q (q (q (w 0x1bec55f89dd1932 0x1d2c2fd85f70e52 0x26841ca87550e9a 0x146c19583471172) (w 0x1d7c3d181ab18be 0x7bc24f854d0a7e 0x31f4310857110e6 0x7d442d8f591eca)) (q (w 0x4c00680170b8a 0x7d61f6817b02ea 0x3640728c6310a5 0x214a0bcc17502f2) (w 0x5e607281790c56 0x1d5a2b8c49918b5 0x62c4e88937161a 0x1c4c6b887188c57))) (q (q (w 0x117e22f8cc4961b 0x307262dc4a91c01 0x368a559c1851566 0xb6c0708c1d81b6) (w 0x28946dd8f110352 0x1bec35b8f6914d6 0x1e40c2886710aa 0x36421f4c5f84f2)) (q (w 0x3b2a631c2791b76 0x2514368886710aa 0xcac63187130e36 0x15bc62f87b31496) (w 0x1a5c32387cf10e6 0x2acc3c381f510c2 0xae43d382bd0ebe 0x4c00b800d0f0a))))) (q (q (q (q (w 0x7d44308697131a 0xaf43af8ab30f0e 0x343c282b90f4e 0x1e8a42ac013002e) (w 0x1f3c319887313be 0x2acc3c3847310aa 0xae415e87a70ebe 0x4c00680170f0a)) (q (w 0x21560fa88610d2e 0x7ec6eb84bb0cb9 0x7ee31a84191eb6 0x1e840fd8b571ecd) (w 0x1e8c15e875f1962 0x1a5c21284730922 0x215431081f510c2 0x277e00b8013001a))) (q (q (w 0xd941c98ba51d85 0x5c26084bf021e 0x2d4a62fcb570026 0x1194230810f1f3a) (w 0x31f611e8c7a98c7 0x317c63186130fd5 0x3b243d086470c72 0x5ec15c818d057a)) (q (w 0x18840fa88610d2e 0x5c009800d10aa 0x33420bdc9df10b6 0x3dcc0fa886108e2) (w 0x4c00681f510c2 0x32c442f47eb802e 0x7bc2a6875f0fd6 0x215431087a302f6)))) (q (q (q (w 0x5c009800d0b8a 0x352c1ad8dfa82f7 0x18cc29f8b250922 0x4c34b885502f6) (w 0x5de0fa886102ee 0x23120bdcf0709dd 0x4c00b800d02ee 0x7be77d830e82ef)) (q (w 0x140a0fac2911cf5 0x395433247eb93b6 0x118242ac56d0ec6 0x140a4efc63508e2) (w 0x151c2984c5f86ce 0x1a144e685a30f46 0x318e0bb83250652 0x2702498c4a31261))) (q (q (w 0x18d44624c999932 0x37407186a89ae3 0x375e0d48d809b47 0x170272ac53f1189) (w 0x8fe29b8531047e 0x10f2761c46f1909 0x1e1c2378ec98c46 0x23142a3875f1566)) (q (w 0x39543c283270646 0xca46b88325047e 0x39562e281770712 0x39543d382b91189) (w 0xe2415c87e69cab 0x3b2e0bb8383071e 0x12a415e8c870ebd 0xe243f38e550f46))))))) (q (q (q (q (q (q (w 0x3bee0bb8383071e 0xac40d582bd0ebd 0x251477d846b01f6 0x1e8c6b88327064a) (w 0xe3c1c487e71caa 0x1e9c13c81770706 0xaf43f34efb9d96 0x5dc1c1838f0712)) (q (w 0x1ca43dd8de89eb3 0x2b5c3c34de98e4a 0x3f4233851d08de 0x1ce415880fb0202) (w 0x37927adc2790632 0x11bc3c38de580f2 0xc942358f8501f6 0x12a46f44f65864e))) (q (q (w 0x1d7c0d58f5b1eca 0x3bec36487131eb2 0x35c419383250602 0x3b2c3d38e550f46) (w 0xe0c1c783890fce 0x43c2334d7182ee 0xc944ef84710982 0x43e31a8177064e)) (q (w 0x192c29d861f106d 0x1a0c3d185a30f22 0xca44e686851256 0x1a160bb8327064a) (w 0x204c39482b91f19 0xc9423380fb0d0a 0x5dc31a8d71064e 0x24d47be8d5e8d0b)))) (q (q (q (w 0x1e4c4cb896f139a 0x1a2c4e548378f2a 0x5143c881550c3e 0x320426b801b093e) (w 0x2f0c08082d9106e 0x1ca435b896b127a 0x39413c83ed0e72 0x14fc603415582ee)) (q (w 0x24d43d181f3047e 0x5543b98813139a 0xae43d380f901ca 0x132c342846f0f0e) (w 0x35c419283290b8a 0xe240878db30c6a 0x5560bb838f0706 0x204c7b28c630ebd))) (q (q (w 0x25ac39387290da2 0x11ac07d82b90f4e 0x35c4193832502aa 0xc820aac1770c6a) (w 0x10d408e841300d2 0x13444cb86d1085e 0x25ac4a687210e4e 0xae43d344cb81ca)) (q (w 0x3ec23787870996 0x12b4259846b1f0a 0x43c6d981550952 0xc9c19287390c6a) (w 0x5dc1c1838f0712 0x11b421e410f9ae2 0x132e318843c82ab 0x2052087c10f1189))))) (q (q (q (q (w 0x1c744b388450be2 0x39c2342c56f030a 0x1c763be82dd0312 0x8fa40ac0f51909) (w 0xa2c15b48378a8e 0xc9c23984ca908b 0x2052265c1770646 0xc941948c610c8e)) (q (w 0x5dc1918327108a 0x132c6d98fa10c66 0xe0c1c4810f185a 0x301a265c177071e) (w 0x20562b6856f1942 0x103c6778aef03e5 0x39640838f3e939b 0x2942083c49b0946))) (q (q (w 0x17e4083834f1c2e 0x39ec28181870302 0x1ca449f87510f5e 0xccc3b987690ede) (w 0xf844ae8ac2820f 0x3a324aec40f069e 0x103c18c893f1cc6 0x1d2c0358e8c93bf)) (q (w 0x10c44ae837f13be 0x29fc251849b020e 0xccc20783190e72 0x18cc630853f0f0a) (w 0x21143af83250652 0xc8c7ba8791102a 0x43c61684cb0f0e 0x5dc1c783830712)))) (q (q (q (w 0x25744ef837e80d7 0x276421684310946 0x193c28187a90f62 0x1e14199806b0be2) (w 0x18cc40a8c610a7e 0xc8c18c87390652 0x30b42078845064a 0xe3c0878f750f22)) (q (w 0x1e1c0bb83890706 0x32c43af406b8996 0x30b403587a3108a 0xe3c1c48383021e) (w 0x414616406b82ee 0xe3c1c48383021e 0x85459f410782ee 0x390a10acdc10a36))) (q (q (w 0x2ff218cc3ed0912 0x253c0f985090522 0x12261998997126e 0x3792265c8370ebd) (w 0x1d7c6bb877f0da6 0x286429f854d0f46 0xc8c19485c50c42 0x63403587a7081e)) (q (w 0xe0c1c4810f185a 0x14260838177071e 0x122436581071bc9 0x1e4428487850ade) (w 0x43c616840f031a 0x5dc1c783830712 0x18cc265806b0f4e 0x12243bb8d770f46)))))) (q (q (q (q (q (w 0x41c28487850ade 0x17140c6840f0f22 0x43c61683250652 0x5dc1c783830712) (w 0x3b22035c06b0f4e 0xc9c191810788e6 0x132e035878702ee 0x18cc11f86470879)) (q (w 0xca42e28f570f46 0x188c19383250646 0x43c616806b0f0e 0xe0c1c484cb1b66) (w 0x35b2035c177071e 0x3a5c4e0410f8b4a 0x1ae03588c48997 0x1142284c4bb1a1d))) (q (q (w 0x2f9c50c454d8be6 0x205620a8e5e8e73 0x20de2f985f113a9 0x198a422c617181d) (w 0xd5c45a4837906e 0xccc1bb83730816 0x257606d86a08817 0x117e207845f1279)) (q (w 0x275634a85430bd9 0x3fe06d818501fd 0x24e631489390881 0x277e4cb893715bd) (w 0x137a528cc4703a1 0x2bbe1f38adf8942 0x5c259fc35b1121 0x8460f682110432)))) (q (q (q (w 0x4144abc1ab12ad 0x1a9613c86a497cf 0x318e05e83cd0169 0x4145128acb023d) (w 0x15242c48512990b 0x35b626288bc9abf 0x25e25783df012d 0x1a40d98eb7023d)) (q (w 0x390e20c8ec29ae3 0x106401d80371d85 0x39c60f685c09cab 0x14c475bc3d508c1) (w 0xf542314ec38c6e 0x329c6304ec987a2 0x1e46238a6a994f 0x18dc1ad8b2e988f))) (q (q (w 0x3b2e2798d64965f 0x2e1a6a3cd470bd9 0xe5c19e4efb85b6 0x3b2e0c28eca872f) (w 0x1faa3e7c6910f9d 0x383421882d90bee 0x22f23f5c997126e 0xfd46974e0d8976)) (q (w 0x188427b8f889a5f 0x3d6e2628ee29eb3 0x13cc51b81ab13c5 0x9e45868e1093c7) (w 0x61c20b8db4946f 0x141e49b85070eca 0xa6a178c2f11a4d 0x2922586c2050406))))) (q (q (q (q (w 0x114a6dac4dd124e 0x41449f838716c6 0x3d9619f843e96c7 0x29fa675c38519d5) (w 0x1ffc3d685030bee 0x16ac76b4f6792ce 0x3e2626088329ee7 0x6ac7538de917b9)) (q (w 0x2284343829e97bb 0x3d8414789b91eae 0x226a753c8a50892 0xaf44528ea7000e) (w 0x2c4c1fc8e669d4f 0xffc1304f8d8bda 0x16ec733808b1f27 0x42c7c245bb9f1a))) (q (q (w 0x14e27c2cc69021a 0x3e2a7c6c8530b72 0x3c746074f9b87ba 0xbdc2a18f8d1f3f) (w 0x3e364dc88a50d16 0x3c947d0c0d919fd 0x33f2792c937132e 0x106421e8cd318f2)) (q (w 0x3c927d2c68b08de 0x22e44edc74d13b6 0x2284345807905ee 0x224c15e88751f1a) (w 0x26e475388951f4a 0x224c53d8cab114a 0x26e44528cab1f4a 0x3e2a792cea7112a)))) (q (q (q (w 0xbdc7d2889313b6 0x22544dc88a50d16 0x22841f682bd1d4e 0x2f127d3cf8d13b7) (w 0x7b45368ce50fc2 0x323c1a682d31556 0x3e9c27b853f14b2 0x22841f68f250b46)) (q (w 0x26e434580791f1a 0x3a9c44a82bd10ea 0x1b9c6194aab914a 0x223c0d58c871b02) (w 0x298419a832d113a 0x1f5c3ed86fb1412 0x226c2b685cf0fc6 0xaf443a807909f6))) (q (q (w 0xfb455587f51126 0x229417b8d371142 0xc5c1248de2978b 0x1ca43dc8a32991f) (w 0x204c40681ab1467 0x36c26f1c2ff0d02 0x323c12486fb0fc6 0x19bc3258de3062e)) (q (w 0x34dc45087f5178a 0x1e417b8aab1136 0x21d44dc88a50d16 0x143467e4bc5857a) (w 0x11bc20c843d14b2 0x26e4452868b178a 0x276c5e2cea7112a 0x28ec53981ce93b7)))))))) (q (q (q (q (q (q (q (w 0x28ee3aa874d0df6 0xf744e4c9c91031 0x29ec43a8f8b1dfe 0x2f547b54a739126) (w 0x28ec49b8497093a 0x2d2c2d18a730e9a 0x6ac2e2888f1756 0x29ec03c8ad30302)) (q (w 0x28ee44c88751126 0x3dac7c583df17ad 0x24dc53681cf018a 0x1edc3de86fb132e) (w 0x191c0d58a3b0f7e 0x1a1c555889b111e 0x224c53d88a513b6 0x1e45e2889908de))) (q (q (w 0xaf443a8ea7112a 0x10d424e88b4818b 0x16344be4a3b83e6 0x120c23184c71cce) (w 0x13cc69285268b1b 0x3ec3d5825694e7 0x2fac6d1858d0e1e 0x27740e78a3b1066)) (q (w 0x1d2c36986fb132e 0x227444787550e9a 0x2b4c0c081870b8a 0xd441ab834d00f2) (w 0x20ca0c3c1ab14e6 0x1636429858f12fe 0x17ac3098eb71ccd 0xc5c2c6866f1c72)))) (q (q (q (w 0x3bfc1ee881904ea 0x29cc1a681871f16 0x214444981ab14f6 0x1a1c06282f71f4a) (w 0x226c5e2889913b6 0x18d415e88751556 0x26e44528ea7112a 0x2d5476e8e66818b)) (q (w 0x11c4324855316ae 0x26e42128f610c6a 0x13ec28f88a50d12 0x61e06288970382) (w 0x1a240c38f5d1125 0x13ec45280c5112e 0x11c43448f7a830f 0x22942f5c8330b1b))) (q (q (w 0x1672337c0c5112e 0x153c4508f070886 0x3d842398d1d1b16 0x61c43a866f112a) (w 0x225c452868909f6 0x2e442ce4187818a 0x3d842398f4d1142 0x225c4528689112a)) (q (w 0x61e0c38899018a 0x1a245ab8f791ccd 0x225c0c38471114a 0x61c2388d5d018a) (w 0x229406288970d12 0x1c2f58894830f 0x31444b81871136 0x3e2466840c5914a))))) (q (q (q (q (w 0x3d5444a418788e2 0x110e15e889b030e 0x3422f5ca29062d 0xeec25c40d187a6) (w 0x179412f85c28cdf 0x1eb462f89809373 0x13cc3fc87ff13ba 0x1e4c4b78ce29303)) (q (w 0x127c3f284d71132 0x276e1f680c50c9a 0x25bc4b38ce31131 0x28a63ca8793129e) (w 0x28ee062864d1aae 0x14a2555c06f06ed 0x2c8259bcaad166e 0x28a25a5c79312de))) (q (q (w 0x135a514c0c50c9a 0x2e4624f8a219442 0x5a43d583f3189d 0x1c4283874c978b) (w 0x17cc2fb8caf066e 0x259422781a9069e 0x41449f838708a6 0x259651583168a0f)) (q (w 0x2e1a5eace131cb1 0x37f439b4bd784fe 0x22646078b5909e2 0xc0c6a18ce30b46) (w 0x29044b188110602 0x12c4062864d113a 0x2fac0138cae97d7 0x128424c8a6119de)))) (q (q (q (w 0x1fe4364874b0f52 0x3d0451d83ed1ad6 0x223c34a86431142 0x41425880c5113a) (w 0x21d4658889b00f2 0x22e2321c8a3057a 0x1b243a58cef1ab6 0x28ec25084990a0e)) (q (w 0x34b424888a11132 0x1e4449889b0c86 0x22744478dd91962 0x12c415e8875018a) (w 0x15f439b45079146 0xc0c40186630cce 0x260c3fb83b50602 0x188c44c8893093e))) (q (q (w 0x12c408285070c42 0x228c062864d113a 0xc0418187368a0f 0xacc5eb82ae8c87) (w 0x190c49588130e52 0x223c33186670afa 0x2a625f5c64d113a 0x303c3fa827514ae)) (q (w 0x135c40c85a307ba 0x25bc3cd87ab133e 0x20143fc88030da6 0x21d4062865f17d6) (w 0x295e44c88a3057a 0x15f44b786430d05 0x31246708a550f26 0x38c52b81131893)))))) (q (q (q (q (q (w 0x18fc44c889301ba 0x180c31e86210c46 0x228c062864d113a 0x295e3268c488c7b) (w 0x10b43ae833919ad 0xac436c85fb0246 0x48e1818b870e0a 0x92412889d51141)) (q (w 0x15f4660889b03a2 0xf741dc81230302 0x1a0c5fb84d70b46 0x268c3d6879b133e) (w 0x200c39486fb12de 0x2fac40287f90ffe 0x223c52b81190226 0xaf443a864d113a))) (q (q (w 0x228c07180dd018a 0x1a542a486488247 0xce44ed88a08673 0x225431a81231132) (w 0x48e31e88a30a0e 0x224a1dccc570189 0x36431e8123138e 0x1e9a091c507112a)) (q (w 0x4340ac810b1886 0x1a0a216c46708c2 0x25bc4c4811d054e 0x10cc3b987690da6) (w 0x10b420684191126 0x13cc5398833069a 0x225431a864d0356 0x1e406281230a0e)))) (q (q (q (w 0x10b645182bd10ea 0x15b44cf896f1571 0x188c2f785a31126 0x314696854313aa) (w 0x1a7a219c8a30d2a 0x1edc37d894f182e 0x10b41b385270f7e 0x10cc44d81ab09e6)) (q (w 0xf741f7881904ea 0x31409188750c9a 0x1a0a216c8a3057a 0x25bc08e81cd0556) (w 0x1e4c28086d30df6 0x135c61789530f3e 0x21d43268079085a 0x228c0628123057a))) (q (q (w 0x10b64dc85ee8247 0x228c09183b91141 0x22845148b108247 0x48c44c86210672) (w 0x228c28388950c6a 0xd3453988988247 0x43426284671dc6 0x10640d58833098e)) (q (w 0x43441943b98656 0xee444d836108ce 0x334c07687a70bfa 0x188c20c886d087a) (w 0x18d4062849f1126 0x22845538d2c8773 0x31427d89670cc6 0x292426983748867))))) (q (q (q (q (w 0x20143ff86d31412 0x3d62280c0790866 0xd342808899068a 0x274c72a846101f6) (w 0x12a431a86230832 0x7b42b68ce48a03 0xf442e083ed12e6 0x32ac4508c610b46)) (q (w 0x2419c853f09ee 0x18d441984a91f0a 0x22541dc812310a6 0x193415e88750a0e) (w 0x297a31ec8a3018a 0x29f23aec34d14f6 0x28243ae8461081a 0x226421987ff1346))) (q (q (w 0x3e1428088930c7a 0x214c31a88330952 0x141c44a83b90246 0x31432682bd10ea) (w 0x190c34044339146 0x277c55f896f0302 0x29ec2d1874d0e96 0x2a6c44c8c0f0eba)) (q (w 0x10cc30186210c7e 0x22747c285011126 0x18d4062864d10a6 0xee409188330952) (w 0xaf443a8507112a 0x15f466b44339146 0x253c5f482b30cc6 0x149c3df87b70e52)))) (q (q (q (w 0x224c1a680fb09e6 0x188c54d84651132 0x227444786050c42 0xee431a80c50c9a) (w 0x35a469e45018356 0x198c333857d0af6 0x1eec394894f101e 0x18f632687bf0f6e)) (q (w 0x224c1598e690e41 0x118c206841901f6 0x149c33e834d08c2 0x223c279863d1756) (w 0x6ac31a80c5113a 0x12b425984331136 0x22541dc81230952 0x228c15e88750a0e))) (q (q (w 0x204c519880c8a4f 0x9442e8463d8d02 0xfac4008cd70fba 0xc0c6ef8c830cc6) (w 0x22843fa863d0602 0x140429388990672 0x12cc219889b0356 0xee409184a9095a)) (q (w 0x21d428388950c6a 0x193444e888f057a 0x2a62091c8a3018a 0xee651582f30b72) (w 0x32aa1f5c7ed1255 0x28ac1dc84338b72 0x9d41f582ff062e 0x3d0436487ab1032))))))) (q (q (q (q (w 0x191c0828cb11136 0x214c23788950962 0x1a5409180c50cbe 0x140676688751146) (w 0x2062283c20f0c85 0x199c64082d913e2 0x202c408894f0f36 0x224c24f86950c9a)) (q (w 0x149e45180c50a02 0x20640b4850719c1 0x1a5444e82d913e2 0x149c34185011126) (w 0x141e45180c50c9a 0x2e441ee83ef1391 0x149c4cf85a30a0e 0x224c34a80c50c9a))) (q (q (w 0x228c09186470a02 0x29245f68b988a0f 0x149e1f384d31866 0x27431fc12d02c5) (w 0x9d44f88a2b0b76 0x5a440c45bb90a6 0xc84601475d8b76 0x2824524852d01fa)) (q (w 0x137c3cf87970da6 0x16ec40c479787de 0x12cc419875d0f2e 0x227428384a9095a) (w 0x48c323849f0d2a 0x228c06285011126 0x32f2283cecd10ea 0x25bc33186810ada)))) (q (q (q (w 0x193436586c9129e 0x1fc41ff8e668b77 0x22460f8151025a 0x1d76186885312fe) (w 0x3e2c30b82111501 0xd343a8846b18a6 0x10d454681bd0ede 0x4040af83210132)) (q (w 0x36408e80fb01fa 0x1934044875d0282 0x133423a86410c76 0x12b4254830b00f2) (w 0x20cc4bf83070966 0xc342dd852710a6 0x127c323850705fe 0x224c45180c50d2a))) (w 0x48c76688750a02 0x108c88f113a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,139103724535895),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,51509734987502575367690101888523583492),(17,6896712543703496560642099014533140),(18,51177306242105847302383458256748167174),(23,604184865318429918686031954053),(24,12617728133),(28,73753035317191154599231637),(32,123709488275637),(33,8412652158497456267406),(48,59847953106111429574983815),(50,1477242804882251783),(51,1261055727171272711),(53,80273342496881),(56,12101573074643205824517),(64,11275468937),(65,131956429430928),(75,3579060206902641426454),(80,74357461319992923332534415),(83,67102983763327300746215558),(91,14094443002825301090366),(95,1040433780048076967),(96,563001636642545749),(97,1026920227353051177),(98,136901278269492),(99,124824616366432827151122451),(101,67),(103,1121523314164293729),(104,15436669071),(105,12081062043),(106,117661972979867),(116,13209201878897367883817),(119,4058720597062372016160),(123,162730942472228),(127,3726634145196720521235),(129,1022572326136232493918474911748),(131,1121520016569286852),(132,1396163716596441095),(135,1612350795918622807),(136,10920927384338698674214),(145,118759336190004),(147,155037515333659),(155,1585329197751713809),(157,74357129229057803783684231),(167,34156213174253781957345348),(170,9003024536098215444676),(182,1540282755714834454),(183,4612122914324513988628),(184,77380144848956866029813934),(185,218259904036963),(187,1335409),(188,139099160354837),(189,77380587588826834210062549),(195,1121520016703258676),(198,16979255381),(199,10773348927599370608644),(205,810742502202318980),(206,1026919682631073957),(207,1026915284316102788),(208,1026919682631049348),(214,13208332681418425835527),(218,8191210140077751648279),(222,95668787273862),(223,126455515504774),(245,1806001728584532012),(247,1153045214027899014),(249,1531279404348096532),(250,881451091072472774498098520085),(252,1788082988123422740),(253,623997044435149728809328746659),(254,32038969451239472898433028),(255,102266259734690),(264,8892141371182033920052),(265,9445813959957289730238),(266,9003042556542897725588),(277,170427658133519),(278,1720442132025958439),(279,1337625720956297257),(281,128452426897000134244352014),(285,72543814246061062355009672),(286,1612459097813557295),(287,74357793388417197140459718),(293,14610298719827592028177),(295,1387177408666705956),(301,188022595969046),(304,8892267488468435869836),(305,102266461036706),(310,8892267487367984693388),(324,102266662445202),(326,1585381974309847132),(327,1139536064345866327),(334,8032745361071041046989189721571369),(335,77380587629368028023267496),(340,15680241429891399680048),(346,1950092726867640342),(347,1384500),(349,1153060609606951141),(355,1182078347345042908864062583292464404044595206),(356,29319919527918514005606420),(357,77380587633871624294744226),(359,1121528813937418453),(361,131957435981998),(362,936861434247258248),(363,1022421581635739802),(369,170427859460137),(373,139100905914530),(376,1080994216388567221),(378,140754468831405),(391,117661570228358),(396,4612194980717128228934),(400,32039855016569794759639046),(401,887298196832829572),(402,896305396087570564),(403,950348591616016516),(404,124804368744580),(412,9187586568372283547864),(414,11953940565911115702276),(419,116561924366468),(420,125358017388676),(421,125358554259588),(428,12027736550504854511622),(433,1062977070777794597),(434,126457663250566),(436,846853755896435892690528419860),(439,1085480221950484616),(440,9187523510829667180641),(447,15053020595190753755202),(449,923326993851793540),(451,227055460081702),(452,932334193106534532),(454,3726512548007251353608),(455,986377388634980484),(456,116561924366485),(457,119860593524899),(459,11953940565911451246596),(460,180326148710470),(463,13429734148748914237484),(464,13429788191944442880044),(465,15827815377532200001548),(474,129661205300313452152791061),(476,5192920853160968421677525428994210),(479,227056735150159),(481,140754468946101),(482,128452427041132916653998094),(498,12986944728737727643665),(501,563001636306796566),(516,1071984270166769830),(517,69292662173113159517990847188020822020),(529,391858250913751047),(534,77380144848956866030076110),(537,9187564043226515365985),(543,118761551593620),(545,1121522766153416756),(547,1130537661385842836),(550,188022797295683),(559,391859901523525685),(561,999917878962077846),(564,3121521),(577,139102919516319),(578,1585320401255948368),(579,62128246087728),(580,126035128867287809649164341),(584,1153058409308528856),(595,20605184100368234123130393486312914948),(604,262472306053458114634320543810),(612,67707742001203571594543246),(613,4259943248836475756883808318666123194986348588),(626,1130525566757953671),(630,9445818456959042052255),(634,222108194734179),(636,8191327264457945768071),(638,7932901679850289528979),(639,1076480171736342663),(640,1085484620265037876),(643,1085471975881318452),(644,74357239927539943622721671),(648,604186376475573839181181763732),(651,1062977070777794724),(654,6287809440369762416709180925820934),(661,2548009),(662,153934379614215),(663,1098997070630109205),(666,9335174030110768922792),(668,9445872510601608413346),(678,1540298698364862486),(682,202326246514785),(685,40546241087151246078557398428865167528),(690,2535576054278599099717986134999084),(691,3726683702385613021204),(692,15237470023728966729732),(693,188022998622278),(696,1711436585126076507),(700,277332120402588641210264829996),(704,8052884167513039545320817406844949),(705,13429788193594314162220),(706,13429788191944442740780),(710,1139547610023649439),(717,1135039063399366828),(718,62129319952471),(719,1135039063399170220),(720,1135037413527748780),(730,945896811228035281817214500927),(735,131957436235950),(736,131957436039342),(737,131407076245678),(745,34156213174251579108409361),(746,1139543212245655733),(757,114857398452136205500760172),(766,1121518367436087431),(786,153933775552529),(789,15385071001762416197637),(798,549499634591449126),(799,999919526551478414),(801,477416199211614252),(809,15053097165180512075842),(814,138555311210682),(821,4612194978516762591264),(823,262472306053458114634186285122),(825,140754468831420),(827,1387155418501259314),(828,360326455244259336),(829,1612349146650951721),(834,37783101282031963524636692),(838,153941761490952),(846,1751936540138848260),(847,162734633459748),(848,1769950938648330244),(849,9445872510601608544418),(850,391842307391127572),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,107606942218116409841975316),(855,3449113),(856,11879637126),(857,463926291117547561),(858,76473745654672370307825840),(859,3547445),(860,227052506890262),(861,3137889),(863,3481873),(864,3514641),(865,2892049),(866,1769972931565568044),(867,307041169708493863709275947074),(870,30527332525343723378343944),(872,3514649),(873,3547417),(875,12987070831176964505632),(876,3318043),(877,136354073264205),(880,1301598570319036460),(881,3350817),(883,3252517),(886,3252519),(890,2892073),(891,3481897),(893,3547433),(894,126035017979635242799349786),(895,126941712344346214680379418),(896,1783483730447679532),(897,14352044320389790793794),(898,1819512527466643500),(899,1842030525603495980),(900,14794766178158820032578),(904,3350833),(906,8560320698775009263749),(907,25636487227),(910,114859316620751259287593005),(911,120409141010580),(913,3449143),(916,3547447),(917,14942340130748496445506),(918,9445872495206566756540),(919,1711436585461653564),(920,1477234008789229576),(923,3910984495093021786156),(924,623995533130310267332200112324),(925,3219821),(927,3252549),(930,3252551),(931,153933775536147),(932,15053002578593220976646),(935,3023177),(936,3481929),(937,235850613440520),(939,11363649242107861958661),(940,13209345994085242626116),(941,14610298737421724516418),(943,756685010740740136),(944,224307217989731),(945,138554573168781),(946,1878068121400131634),(947,1896082519909613618),(949,1878051627853185044),(950,3579082725450399875080),(952,124825391359385098214801449),(954,153933104447495),(956,9076897086833086128283),(958,14020088513050473570349),(960,1945622115810689074),(961,1927607717301207090),(962,1026900988382969956),(963,954843394345042004),(967,113260906021007),(968,1134987379439861884),(971,2150175606163313076630329835651089),(973,3514721),(974,1080944183911415920),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(981,1261061224729329681),(982,3449189),(983,3481957),(986,508963389050437670),(988,3449191),(989,3481959),(993,9335079445719279796372),(996,307042076882518952194490089516),(997,604186074354943536047022768325),(998,2271904730338006202848682145497134),(999,1139536065151566037),(1000,1139543212379906212),(1006,3481969),(1007,51177427936563469212387987540404125700),(1010,4612194980717128302677),(1011,136354073264332),(1012,4612194980714644938793),(1013,1032519373350969897126256353300),(1015,77380587633871627583520972),(1017,119998505593084561080893444),(1019,423386199433396246),(1021,1715933587817988144),(1022,1337631218984419376),(1027,1724940787072729168),(1028,4169450602747180384273),(1034,15237573608719688327227),(1037,7748497031952146771624041587916852),(1038,6973432271944817221673),(1047,86871217586308),(1051,14020088505353087189077),(1058,9187550532977523581025),(1062,51177813416250324855320107964411707408),(1064,16980517069),(1066,114857251103397133841047674),(1067,74357424408491479600349390),(1068,972894631594786964),(1070,623996137740766995190251774107),(1076,1720442134777831503),(1078,136903627808916),(1080,154484605263910),(1084,14094443002827449352254),(1091,180333262274601),(1096,74357830281905344760897734),(1103,1878056575655444533),(1108,210014908588079),(1110,9445849982155896750239),(1112,37783101282034714920910880),(1114,32039670540121858879045636),(1116,1477242806694608904),(1117,1013428127954239647),(1118,9076798003793396162710),(1120,3394583752916426997780),(1122,136349240836228),(1123,140752589668433),(1124,3394583752916426981384),(1130,4237626170582651432904893260144566382616428548),(1138,1531292598890307652),(1145,7748727289708029658852625431715862),(1151,277331515939669825596911108140),(1156,1261054626384470024),(1161,222657547345936),(1163,1711436585126060123),(1165,262472305868936625203332784144),(1169,132506252460240),(1170,1950085029682266120),(1171,2892057),(1172,3579091739244308365320),(1173,210015110283326),(1174,1540282755446382614),(1175,95118830026900),(1176,14021056788619625930829),(1177,1477232909949198377),(1178,210013029818430),(1179,3416421),(1180,77380587629365827322159252),(1181,108313439240333),(1182,169330495422517),(1183,3383639),(1184,126451421151299),(1185,1481735960290443286),(1186,3383607),(1187,2547993),(1188,154485544861718),(1189,279252316102770708),(1190,382840056743985174),(1191,3416445),(1192,1531276106215890964),(1193,37783433354953239219109968),(1194,37783433354953239219109920),(1195,1396172512890789910),(1196,391859901523296276),(1197,1720443784716410942),(1198,14499438108649581494276),(1199,981871590118670476),(1200,423386199433150484),(1201,188572552904726),(1202,1153025970024071330),(1203,14020088513050473963612),(1204,9445872500154570481852),(1205,170428463489046),(1206,1531274456680013844),(1207,3383679),(1208,3137917),(1209,37783433377478385121067088),(1210,1126003273486475423),(1211,8744711522236567945300),(1212,1715930838434857028),(1213,141303955292256),(1214,77380587570805837959577750),(1215,105014904504479),(1216,14056914439506230026321),(1217,3468402264857574031380),(1218,1724931989905735712),(1219,1544781406935744532),(1220,1860053722890649650),(1221,9335174030110970544343),(1222,9445854497302006997205),(1223,3449141),(1224,1855536379099480096),(1225,3911146640622592794644),(1226,13135613059886018633764),(1227,3416405),(1228,29319919527918515348176916),(1229,9335137996365948010692),(1230,1878030185027371028),(1231,210015110414430),(1232,3394583760616229994504),(1233,3449173),(1234,25692699239112873404039188),(1235,14094852763866106617878),(1236,589420569242000927812282542216562671239174),(1237,1540278906014556182),(1238,29319845709414273399390228),(1239,210015110414398),(1240,155037380861970),(1241,112712559730842),(1242,169328347742228),(1243,4612194985664729186352),(1245,1153060609002873020),(1246,139104865919190),(1247,99140920187898585829089301),(1248,262470492037476332793191841836),(1249,16980549684),(1250,86871553228933),(1253,77380587606820339515146385),(1254,454911396824817684),(1255,1139529467276443796),(1256,3416373),(1257,1121518367436087446),(1259,30528992889958886600376340),(1260,3514709),(1261,75262273607837292079783988),(1262,3383655),(1263,15385039471619370156068),(1264,210013231210558),(1265,3800484181234002862121),(1266,1139532766213980314),(1267,1531270607113969684),(1268,4169459608299785142320),(1269,1139543212245655740),(1270,1387164214594281513),(1271,3121461),(1272,1153054008510218385),(1273,1391681012522254396),(1274,37783433282875301464145940),(1275,4612194980716792684626),(1276,2531625),(1277,74357940935341591244529842),(1278,1540284404713701427),(1279,77380587539281740146843854),(1280,102770058275970783923052564),(1281,3449175),(1282,139103322226904),(1283,140750105337905),(1284,3449161),(1285,2892105),(1286,3579091732649788833800),(1287,3137847),(1288,210560637878310),(1289,549490835746865190),(1290,1585320401255964704),(1291,103365167186053),(1292,623995533130310267332200071364),(1293,3449129),(1294,3023145),(1295,1661854653530554404),(1296,37783433305411993916276796),(1297,37783433305410893599178784),(1298,169328817643556),(1299,14021128846212858257453),(1301,12685000866),(1302,2793801),(1303,1126021967331868831),(1304,9335097462319832735908),(1306,170428463489062),(1307,463926290983329833),(1308,2695479),(1309,616548545395403096718060478516),(1310,1724931989905834064),(1311,9003056068993060020293),(1312,3514711),(1313,2810167),(1314,1711436585461653596),(1315,76473634987712128990462130),(1316,153934379614230),(1317,13134568224770857803817),(1318,37783101282034714921107488),(1319,140749300031549),(1320,1771072098454196109320),(1321,1585329197751697440),(1322,37783433305411993916112928),(1324,1153058409375523029),(1325,15089657353967874932752),(1326,1261037034869424133),(1327,180324605132841),(1328,180325276221481),(1329,136903425425448),(1330,3468379744108309430294),(1331,423386198426689574),(1332,936845491127328910),(1333,10920927384338228887560),(1334,3514697),(1335,74357719601440902302318798),(1336,180325276237865),(1338,1008928925903593630),(1339,12147966100),(1340,1531279404817883156),(1341,1026919676791791668),(1343,37783433354955438108090450),(1344,40546159957512829663711936759556907028),(1345,1787965337157812228),(1346,1153060608935755797),(1347,4612194984565821653040),(1348,4612100396326377136148),(1349,9187541525778134745284),(1351,117110606127251),(1352,2150190453584585897409895756611588),(1353,140750106255527),(1354,4501514520122959978537),(1355,180333263233032),(1356,633901471333153050184327233708),(1357,1103503968993730758),(1358,169876023050248),(1359,999903583431549078),(1360,14020088513049064480837),(1361,74357719601440902302277839),(1362,10810300992229699100713),(1364,210019539697774),(1365,180325276221445),(1366,1477242806694625321),(1367,103366643671180),(1368,169330495365156),(1369,55531041890345),(1370,98967322140813),(1371,37783433354950489835978772),(1372,15200680126069894455316),(1373,940942028867029695485570678852),(1374,103915996954786),(1376,34156213174251582665654304),(1377,1477236208819634246),(1378,103365704056965),(1379,229255355867172),(1380,1153045214564835473),(1381,2531609),(1382,2924873),(1383,102770058244436240212721684),(1384,3210102802481169088534),(1385,3800484180132679155720),(1386,92370050818182),(1387,1387155418031472676),(1388,2695449),(1389,8707709976289488437393),(1390,851279296895164548),(1391,12987070831176628936736),(1392,11275468809),(1393,140754468331687),(1394,360326455244275720),(1395,3579082725447983857672),(1396,9335097462319832473764),(1397,9335174032860555051224),(1398,1535774205734699044),(1399,1585335794821341216),(1400,138555176222760),(1401,37782510914158511813476372),(1402,125908578640005),(1403,999903581552361495),(1404,1333121018595975206),(1405,963862685744357416),(1406,73753035317191154129739940),(1407,1099005867796832419),(1408,9003074085041039228965),(1409,1013428677844263111),(1410,391859900986597396),(1411,1661854653530554376),(1412,9002984003701568995476),(1413,5050929127934815293999836757803145),(1414,1387137825576951828),(1415,15384967400829514850324),(1416,1585329197751713884),(1417,9445818464106941358256),(1418,163279624372232),(1419,216195324652552212),(1420,8523404687681584226503),(1421,162730942472230),(1422,15237506057473788264470),(1423,1477242804882251784),(1424,1720442135448969310),(1425,3137895),(1426,1121523316177813670),(1427,228703787843592),(1428,187472101801992),(1429,1607853794636169276),(1430,633900866870027045895014727839),(1431,8523409190731657134287),(1432,9076811514592278274246),(1433,9076770979995400183955),(1434,102266460979345),(1435,34156213151733582917869606),(1436,810727105347854388),(1437,16644563116),(1438,9445872506202756776100),(1439,74357830281905344760963279),(1440,9445849961812783890594),(1441,6862963503626974257287),(1442,106696706560490017432797192),(1443,4612194981816907989030),(1444,1098998720098902212),(1445,1589837746255224926),(1446,1657386792527913008),(1447,1612356294147891270),(1448,810742502202318983),(1449,9445746394417134698655),(1450,9445818456959042117839),(1451,1153045214363582679),(1452,14020088513050473963580),(1453,9076870067985173766183),(1454,13134568224771730079753),(1455,508966136084504593),(1456,71938096822548198350643345),(1457,124830667718256849698144343),(1458,73752887693691821793837204),(1459,9224227824150620029087),(1460,107603400916158058079084580),(1461,103366643671188),(1462,9445872513900143747260),(1463,1080990368634101844),(1464,1080981565830127687),(1465,855771350442295391),(1466,37783433377477283730128944),(1467,4612194984565083340848),(1468,73753035317191151377784965),(1469,32038674262801896899411984),(1470,1477242804748034056),(1471,77380587629359780612186300),(1472,500950148459655934462586937398212117733393),(1473,1873557925038669862),(1474,549499634591768623),(1475,262463237744544753136515039236),(1476,71939277558301698171330705),(1477,9298239956233342033961),(1478,8855473062466562695209),(1479,8855391997672062066729),(1480,37783433305411993446514748),(1481,9076798001593164415059),(1482,77380587557302186171629781),(1483,9261364533069014925476),(1484,218257487486980),(1485,76473413554720152476942484),(1486,139105000063189),(1487,123314603042287727034376258),(1488,391858252256149512),(1489,140750106263615),(1490,1130522268155822230),(1491,1477236208819634217),(1492,118211795779765),(1494,65894242622850078675615876),(1495,112713163833498),(1496,15975164121000026832904),(1497,1026937827123232949),(1498,1117015317564457119),(1499,225200874237116436),(1500,3023129),(1501,118209647992979),(1502,136351925542928),(1503,11438305440071300743187),(1504,307042076661112988414421516332),(1505,20804255763),(1506,4169401061502011752465),(1507,792728651904958600),(1508,235851082965012),(1509,12987016787981436035104),(1510,208915598762076),(1511,1711436584052031547),(1512,1117010915759415428),(1513,227057540644958),(1514,20771337599840442171142085379954458628),(1515,262463237486290336104581316612),(1516,33853833920188962826453008),(1517,13134568224769045602309),(1518,4169428083102863138838),(1519,195720251220004),(1520,3726656681889508229128),(1521,42540427923887284501318277862008520866),(1522,1396143375564267558),(1523,1396172515172589609),(1526,1261054627659644933),(1527,6896281739058667973788143892611076),(1528,1603340847884836932),(1529,1153060604975808660),(1530,25636462686),(1531,25636356155),(1532,1098996520874180756),(1533,14020088513049668231213),(1534,114861087508179586625601596),(1535,1477234009393643528),(1536,25389877416324768745963524),(1538,1333088032240345093),(1539,1026940575633997924),(1540,140754468946164),(1541,15385071001762416369684),(1542,1914056232663302152),(1543,9187550532977523703905),(1544,972895723387936791),(1545,604186074354943536044875063464),(1546,123314344747336099095494722),(1548,1720442134375030846),(1549,195720251220053),(1550,2150098843603642681608405090615300),(1551,8892262985418564313228),(1552,210022761488506),(1553,8892371093253319286929),(1554,2271899778577775274351287710793772),(1555,270245116848029716),(1556,76473450268042321884119185),(1557,14942340134597927993410),(1558,981902380337037398),(1560,981901280825409620),(1561,14610298741271156064322),(1562,604179726792819736715452481544),(1563,170982246170686),(1564,8276094665860639745236720700375072),(1565,307041169708493863709275889730),(1566,9335151509360161947810),(1567,74961370777932934717628548),(1568,360325355732647944),(1569,936845489248256133),(1570,9224493560170953719986),(1571,3726481016212118831126),(1573,132503634845858),(1574,9076798001593969074199),(1576,3579091732647238598664),(1577,70126220933327874010955926),(1578,76473745654668521815842913),(1580,604183654879774629128886763668),(1581,1720497661591560295),(1582,986391683158671500),(1584,74357498236005667501834374),(1585,932341889620869256),(1586,15436906723),(1587,115154353777909426801123369),(1588,69823657410009289765077124),(1589,4501501003276764282912),(1590,112712559526033),(1591,7674638264415529607308),(1592,6493970066010503446663),(1593,131957436063918),(1594,153933775552519),(1595,9076770979996205047879),(1596,130307430326404),(1597,51509735027119074660946957828498800644),(1598,487335859165810998754213384801769845047300),(1599,112710277824657),(1600,193520556818449),(1601,4612194984565821636688),(1602,3210003713942578528264),(1603,1860048775423967273),(1604,131957436039345),(1605,1914091971422060592),(1606,1860038328989663254),(1608,1540298698834763798),(1609,1139543211171397791),(1610,7010550965365929853073),(1611,9187514495383337353363),(1612,487303126926414804873430394193598350737452),(1613,73753367372096930460377261),(1614,15089828501748629823497),(1615,9003096605238333579428),(1616,1121526065091354820),(1617,911199133069738041490151178309),(1618,9076770979996407218326),(1619,74357498236005667501834391),(1620,1540287703718486038),(1621,1121527164602982497),(1622,1720437186371412047),(1623,6936846556150277352341345514569732),(1624,6912925737),(1625,4501514520123564343376),(1626,59157582676319694354885823030234365956),(1627,999917878962077875),(1628,180327490813969),(1629,4169428079254102523912),(1631,120407194763404),(1633,4612122917624860639254),(1634,188022327492678),(1635,75566940623003906559590578),(1636,140754468642997),(1637,169328817643540),(1638,71939646596776409689276550),(1639,1261061224729313297),(1640,136904298971352),(1641,1098997070630109317),(1642,1121515068766961797),(1643,32039854985043497655459884),(1644,1261054628464951318),(1645,609139043437913678975786860679),(1646,9335137996365948010660),(1647,1098997070629601427),(1650,604186074354943536044875022504),(1651,1153054010859307153),(1652,8301967182757513912470),(1653,923324794962854021),(1654,74357461301979076927676551),(1655,153937466695700),(1656,1301576577401798660),(1657,77379554463060768196911254),(1658,1950087779065298964),(1659,8523368657784919343254),(1660,9187577559523157352663),(1661,616566985794377865346520776836),(1662,17181941996),(1663,9445872508401712857236),(1664,1139548160517644476),(1665,9335178535359663939772),(1666,1139534415481462938),(1667,9445872495206566863053),(1668,16980517100),(1669,9445746394417134690449),(1670,2924853),(1671,9076798002144061571207),(1672,9076770979996205965462),(1673,140754468692149),(1674,9445854496202495418584),(1675,1873559570144854033),(1676,9335174021313602404500),(1677,15089819494550180372486),(1679,14020088513049064284205),(1680,73752924623204367514050724),(1681,9445818460804647592017),(1683,1135039063399170237),(1684,1878068121400131637),(1685,1544801748974714930),(1686,9445854496203099398360),(1687,9187564039927511056591),(1688,153941627289608),(1689,56630687875113),(1690,9445579739237803376799),(1691,1139547611097505980),(1692,1337631219118637104),(1693,67077121941551),(1695,1720497661390233703),(1696,9445872480910432387234),(1697,1720443784515035223),(1698,12544348973408069525524),(1699,5192893617573409778599405383106694),(1700,609138741206458775317888958598),(1701,1108013067185864867),(1702,139104932700357),(1703,1720506457684451415),(1704,1153060606586691772),(1705,140754467790909),(1706,131957302001805),(1707,1585329197751697495),(1708,1130537661184376980),(1710,140752589619407),(1711,75264635367612055832600772),(1712,136903627808789),(1713,1860038328989302806),(1714,30528992813381748808515604),(1715,103364764524684),(1716,170428396429350),(1717,62128246087688),(1718,9076784491345179041942),(1719,140754468692181),(1720,463898251557519367),(1721,1153060608935755924),(1722,188022797295635),(1723,1540287703248683030),(1724,1603343596529541197),(1725,3800484190578643615766),(1726,1477227411719389189),(1727,15385147574503101579341),(1728,732948758531360015135107252228),(1729,73752887671172174254866564),(1730,1153054010859307213),(1731,1657386790648406055),(1732,626465669999504546960073957460),(1734,61147003104704680988997221355635703874),(1735,36876406926330942429200416),(1736,999917878961578119),(1737,262472003526792244406432153644),(1738,1387155418501308469),(1739,1013429776952729733),(1740,77380587633871627583324333),(1741,124808865546388),(1742,1585320401457225760),(1743,2150175605558518084890695901233196),(1744,252559716987521837668862312452),(1745,1824004582758588422),(1746,1612345298024448007),(1747,8412679160296561352741),(1748,596758434119235748101247860910),(1749,136355548766289),(1750,8560329705974398263431),(1751,4169459609949992108080),(1752,1657386792662081584),(1753,1008926177124515936),(1754,3579091732647842676758),(1755,30528513261094473547677716),(1756,15238406781248626540566),(1757,11363649242107862130708),(1758,1387164214124421140),(1759,20771398479259925572409333558976823340),(1760,15906218132),(1761,262472305979671137239970709570),(1762,1873550777609060432),(1763,170430141284405),(1764,1711436585125765173),(1765,1400676115739484201),(1766,4612194981816908365865),(1767,9076870068535266394151),(1768,10920927384338698674184),(1769,9076870068535266394247),(1770,563010433473847383),(1771,732948758531360015133093978116),(1772,68725987008597),(1773,517249969098023311461261407400700556984364),(1774,1396172513494868009),(1775,309519165997544756919495245870),(1776,9076901588234025877654),(1778,1261054628465025046),(1779,619044377583625474091058102418),(1780,1400681613432176678),(1781,1153060608197116066),(1782,5111771407403501709985383521550468),(1783,1035907085978312785),(1784,169877768052772),(1785,463926290513526825),(1786,15385134050510213890067),(1787,126045163959114853190877234),(1788,95668787273879),(1789,9187491977934352736390),(1791,262472608284849956897687650308),(1792,1720443784716410974),(1793,1319612968828518444),(1794,1711436585126027349),(1795,1396172513494843433),(1796,279808000370424893023302664236),(1797,37783101322565461494538257),(1798,9076811514592278274198),(1799,1657386792661942317),(1800,11363649245956354228265),(1801,14647106646730057334788),(1802,423386199433322537),(1803,180326282944580),(1804,262474118076930293647676858374),(1805,436899747228983316),(1806,1117016417612955807),(1807,16980476129),(1808,108314513014917),(1809,1612356293946564646),(1810,1013430327178821791),(1811,4575269945379467411500),(1812,6288156113757567189795192640692274),(1813,1612345298024652847),(1814,9076798001593164652694),(1815,88254721089133026606358532),(1816,4612194980717128228946),(1817,1878056575655624724),(1818,1333127614860394513),(1819,1261030437128667143),(1821,486445391383273513),(1822,115461750924706447285403742),(1823,1842008535035191302),(1824,855786744209129614),(1825,1121514519011033236),(1826,15089828512196003905557),(1827,1013428677306998929),(1828,1153060609002553489),(1829,139103321964720),(1830,1531279404348096565),(1831,32039855025580842439712786),(1832,227056332455986),(1833,1657386792527716423),(1835,14610330271413866733609),(1836,119688268305299409180672066),(1837,9003096605238333579460),(1838,10367556613713418330132),(1839,1860055372158091323),(1840,10773389486384832880644),(1841,188022327492615),(1842,13429734148748914294845),(1845,1135026966690889852),(1846,1035947774888738918),(1847,981897982156013608),(1848,131957436039341),(1849,32040297805993102333558828),(1850,1008905279020638229),(1851,1080962874132307989),(1852,1026919677798555669),(1853,13134644792563807584292),(1854,6494042131301458346120),(1855,4239536171769933726358021562687630),(1856,9334836216703308955793),(1857,1103486374928408735),(1858,9445872504003733766317),(1859,13577312601638340788271),(1860,10847144917140509089798),(1861,74357793388417197140197542),(1862,1842018981268070406),(1863,1720442135448633391),(1864,8302039248048468779060),(1865,11363685274753373192237),(1866,1139543211977195727),(1867,14094969864054763257903),(1868,75264155684703894810968198),(1869,93098061459272188368846852),(1870,1783483730783223852),(1871,9445818437715709345954),(1872,6862963503626974273679),(1873,1950111967716999185),(1874,4021867623168180912174),(1876,1067456477390913684),(1877,9335097462319832473769),(1878,16644177929),(1879,74357830281905344559308966),(1880,13577312605485356417069),(1881,1117016417277452433),(1882,1013431976446238865),(1884,1153051811836051661),(1885,5071211541165059897277942070722740),(1886,1932092074602184724),(1887,1400667318572466196),(1888,1139548160853319905),(1889,574474002033400409435856822470),(1890,13134590742768994590756),(1891,1914091971422199856),(1892,1076479072627450006),(1893,31133566403653505653219348),(1894,12080980020),(1895,626473529050466815860102471842),(1896,71938724074897649618436255),(1897,4259959582888731014416440787043295125310029877),(1898,74357719601440902301991080),(1899,2535563671855448907461402672087084),(1900,4612194978517433884692),(1901,1585329197751697425),(1902,1153054010859258061),(1903,9445849990953130721439),(1904,9445849990953130705108),(1905,1031444175731146949),(1906,238049972158517),(1907,4575269945379467411493),(1908,4575269946479180365861),(1909,30831298194880434066735108),(1910,463926290513469460),(1911,604186074354952544893397205160),(1912,477429394961768489),(1913,1112523262674894996),(1914,8191129076934062063766),(1915,140754468946133),(1916,11363433067675876753413),(1917,20771337532983820851159295846537904132),(1918,846767449990922373),(1919,1477234008655208465),(1920,117277168147375130568622084),(1921,609138741206458775317888958597),(1922,47834460569653),(1924,5132024103121443089840328007811204),(1925,5132024103121443089840328007811207),(1926,8744693552372574724238),(1927,1062963875027648657),(1928,11363757328498919055401),(1929,1855614445700350032),(1930,3023159),(1931,9335174031760842088664),(1932,116562259910788),(1933,1153045214363582623),(1934,140754468757692),(1935,3726481021160122482708),(1936,1112493574183149727),(1937,25692699171557229121929221),(1939,139102718173331),(1940,194065949966356),(1941,4169401061502011834388),(1942,8560320698775210991749),(1943,117110606012549),(1944,8191286718314182787217),(1945,62568921720526025079791752),(1946,71939646596769812619509894),(1947,8560329707623531487365),(1948,9003056068993060839629),(1949,74962403836138957664043156),(1950,125358352932996),(1951,6287809447624055307756440553619478),(1952,1860114204955779159),(1953,68010121088617062100770900),(1954,8265105224756295360647),(1955,14315123807345938309124),(1956,64080005131500775395082324),(1957,9187519006128649609381),(1959,604187283280763150677002821838),(1960,73753182891143744342892677),(1961,72241877799447149084442760),(1963,62129319977047),(1964,1121523316177797284),(1965,69219231389185426411004063),(1967,140754468872365),(1969,116557896908809),(1970,1031443076219510932),(1971,309521886228293919864236187716),(1972,1333121018596024361),(1973,1603340847884836949),(1974,77380144848943670346965168),(1975,604186074354943536044874989709),(1976,136354543165655),(1977,20771479621279251839931340023090495532),(1978,9335034403677772824780),(1979,1035947775090065607),(1980,1153060607929024717),(1981,1153045214162247839),(1982,1720437186572705854),(1983,1589821251701178373),(1984,1121527164602982598),(1985,73752924587181618950193358),(1986,609136322985817104540134269060),(1987,309519165997544756919495286842),(1989,99140329878559292205432884),(1991,1108013067185733795),(1992,9187577559523090243800),(1993,8892253977669553758348),(1994,1139543212245418147),(1995,196819964190727),(1996,1531274456545263635),(1997,99140329878575235930062900),(1998,126457864577158),(1999,633901773859755859021175160929),(2000,9445872508401712857109),(2001,1540282755446333462),(2002,9335174031759969542357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693871 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84440c81690f2d 0x21d444e84ad0966 0x1404449849f1d9a 0x135a108c8a3018a) (w 0x253c3cd86631a46 0x844495880b1022 0x191c28382ff061a 0x127c34a81230c9a)) (q (w 0x228c06285011126 0x140612f8a2a8423 0x314326895b1035 0xcd46eb83208a0f) (w 0x1bec5048bc314c2 0x141c409880d0e52 0x15dc6198cd70dce 0x259c33188990aea))) (q (q (w 0xfb4326889d111e 0x12b4062849f00f2 0x25ca293c9db0966 0xc04181867d1bbe) (w 0x25bc5048f8b0a0e 0x12cc29387f90ffe 0x109424f89db095a 0xfb4062864d111e)) (q (w 0x9442ec450790ea 0x335c3eb8ddf0a4f 0xfac7a083010606 0x35ac25084991136) (w 0x12c451d8f57020a 0x141c449846f112a 0x191c43a83ed00f2 0x31444e888f057a)))) (q (q (q (w 0x84445081231146 0x8461a7856a8247 0x141e258810507d5 0x267a2ddc5f712f1) (w 0x150c1dc46418b46 0x214c27d8b591142 0x1a5c062864d0cbe 0x228c09188970886)) (q (w 0x14fc777475d85b2 0x15b43ae88990c42 0xb6418882f30cca 0x225c22180c50c9a) (w 0x1d7645182bd0246 0x3e04299805f03dd 0x7be319853f09ee 0x14c4299805f0d61))) (q (q (w 0x3e2c59c88a080bf 0x18645b38c4b166a 0x1a5c18b88530c22 0x1e5e4518123112e) (w 0x17c3238f9b09dd 0x1d7418b81ef0f2e 0x1d44408899f0b46 0x1dec52082ff129e)) (q (w 0x24b43fb88330eee 0x31421282bd020a 0x225c22186330d2e 0x1d7622488a30246) (w 0x370c3eb84811919 0xf741ca85d916ee 0x223c66884ef1d22 0x1e46b58105113a))))) (q (q (q (q (w 0x22842b782bd10ea 0x11cc24888991a5a 0x224c3118833018a 0x228c22186970eba) (w 0x1fca3cbc123112e 0x24fc3d68cef17b6 0x20143fc87ff0da6 0x395c18b82d90cca)) (q (w 0xbfc18087970492 0x2284082856f07d6 0x124469688751132 0x224c2398623057a) (w 0x193444e888f0eba 0x225c2218697018a 0x2f5a3aec8a30246 0x25fc15782b30402))) (q (q (w 0x61c44b479785fe 0x2e820c3c8a30246 0x396406e80e31c26 0x15bc53f89cd0666) (w 0x21723d3c40f00f2 0xb4c76a47ed81aa 0x5840b18ca70142 0xf64653815e8fe3)) (q (w 0xc1c76a85c105a6 0x124c32e47f18fe2 0x34c249c7790c3a 0x14fc27b87f101aa) (w 0x10943d388990c42 0x193432f889d111e 0x1d7441984b70952 0x21d40628187112a)))) (q (q (q (w 0x110c31988a1057a 0x1e9e4518123112e 0x224c3f8c47319a1 0x22543ae84a90f4e) (w 0x228c0918897030e 0x12a44638be08f4f 0x2e823fac0791132 0x128c1bf89cd1c8a)) (q (w 0x227444780790fea 0x103c25b84b5018a 0x22543ae8a7b1132 0x150c4c68893030e) (w 0x110c31986970f4e 0x1fd609188971146 0x228c3fa82bd10e9 0x28ac7b781468feb))) (q (q (w 0x7bc27585b90bb6 0x188427b82bd0fda 0x1e9c2a1898d0fea 0x22543ae84a91066) (w 0x1a5c2218633030e 0x31432f8123112e 0x2cfa091c8531146 0x162472d41878c6e)) (q (w 0x137a2edcee30887 0x3b4222475d9e52 0x1bc0348a828f4f 0x104c5c382b08fdb) (w 0x2640af47f58bf6 0x11bc20c84608fef 0xd3429148198c6a 0x148e20685f708c2)))))) (q (q (q (q (q (w 0xec240dc38114e9 0x14f40c34833811e 0x16d62da8682830f 0xdb41bb804506b1) (w 0x12cc1ef84d68d07 0x13dc2a08dac90a7 0x223e1b08cf690eb 0x1e9a449c2f70291)) (q (w 0x12a450647a7883a 0x225e2338465069a 0x17f44e980c90649 0x4c427e48999032) (w 0x13f634c8edc8263 0x18920a5c14b0169 0x26405c462582d2 0x2cd45158aae9137))) (q (q (w 0xd145fc489d84ba 0x226443648a18c5a 0x226620c846f19aa 0x2ff2054c2410151) (w 0x1702451c937129e 0x150475548c78486 0xeb41a3497989ee 0x15bc35649b9806a)) (q (w 0x1ab649b89970666 0x39024aec0e112b9 0x4724e3cb35060a 0x17dc6b249c995c2) (w 0x5dc3e8886a93ab 0x18bc64d417582ea 0x1e76035879c8fa3 0x291a0bbc17710d5)))) (q (q (q (w 0xd0c28d486b883e 0x3da4edc62f0332 0x7dc2e04a298df6 0x18bc0cb8d209467) (w 0x3ac078879c9477 0x21ec0c6887c948f 0x18b4771851294af 0x23640c688e894e7)) (q (w 0xebc1d68ca094eb 0x29f61618ea494f7 0x398a17ac59905e9 0x18b466345998bf6) (w 0x137424c8d9e94ff 0xac2546cd9d09b6 0x7ca553c2af1d12 0x8c44cf4aaf8826))) (q (q (w 0x4ac0b14abf9256 0x2cfe7ca81769673 0x3c5a4dec61f1379 0x150479b4bab8c3e) (w 0x4c6143813097b7 0x3d425bfc68916fd 0x14f44484be18c5e 0x142620f85089123)) (q (w 0x357a19cc6210671 0x106c5174be98c42 0x2ff6347853897d7 0x362214fc621053d) (w 0x15743e44c0387ee 0x305e3048ece8f93 0x3b0a617c00b19d5 0x18dc7c24c4986b6))))) (q (q (q (q (w 0x29f62ae8a7c989f 0x25a2bcc55f0af1 0xccc4ef4097869e 0x315e3118fa493bf) (w 0x1a8a3f9c44d0fe5 0x188c0fd46a38d1e 0x2f8e7c78be283f7 0x156a62fc3cd1cfd)) (q (w 0x39c791455b8c5a 0x323e0808d70991b 0x1fd2226c44d1969 0x3943f5431f863e) (w 0x1fd60e08b808fd7 0x22925c0c3bb19ad 0x8d476a4c9b81ca 0x1e7211ac5e90a66))) (q (q (w 0x4b409485e9801e 0x126c25a80c0996b 0xdfc25a85b48183 0x199a329c6530faa) (w 0x301a65ec64f08fe 0x233a660c3fb07ea 0x113a663c8df031a 0x31ac40681131406)) (q (w 0x338625885a51642 0x48408f81011d19 0x1aac746874699c7 0x1d1e671806f00d2) (w 0x1eb42ec82030a09 0x17dc40087dd0ffe 0x33ae17d814899c7 0xaba5f2cbe50395)))) (q (q (q (w 0x2242162c2c50586 0x13dc5f4801506be 0x2240a34be98c66 0xc1c4bf8a2b19ef) (w 0x337e0768cde9a3b 0x6640c98f190469 0x396c64f84f70c6e 0x33e211ac62f0a7a)) (q (w 0x2e042274d218a92 0x251449f8cc51b8e 0x38c08e4b81820a 0x13044204d2380da) (w 0x1f263e485ce9a4b 0x16fa4a8c9510971 0xd740b283db0486 0x12f4420435d821a))) (q (q (w 0x11cc6ae84e91cda 0x634468890d0d12 0x11cc3448d0711c2 0x23840c688d1121a) (w 0x2434239868909de 0x16fe470818d11a2 0x11c43448d2509d1 0xdca2dfc90d0b7e)) (q (w 0x4721cbc375072e 0x2b6603a8cb915b2 0x261e20789871aed 0x24fc5b18e291989) (w 0x33e62a78cf8998b 0x341e0d585a50c79 0x349658d852b0565 0x23ac2388f7b1095))))))) (q (q (q (q (q (q (w 0x2bc4266897b1962 0x1c943dd80e89a7b 0x312074c22f0562 0x106c5b240c58572) (w 0x3574220843f074a 0x365a6adc0d909de 0x13046278b531e36 0x2e2c35288eb1096)) (q (w 0x36ec38c86f703a2 0x236c3118f911ab6 0x241413c8ab3030a 0x25ec4398491018a) (w 0x1e469e890f099a 0x13dc6624b8b95e2 0x241475f86c90a7e 0x9e455980e51bca))) (q (q (w 0x31420781050c66 0x11c423988eb11b6 0x2bc469e890f1716 0x2e2e6db89a4818b) (w 0x2482662c1691059 0x1742644d3d818a 0xf440508243061e 0x246f6424385a6)) (q (w 0x13dc11f8c610702 0x356e1878c608993 0x385469e84b111f1 0x248415c888d114a) (w 0x4142588bdc914b 0x229415e892097bb 0x25647148960914b 0x16412349599d7e)))) (q (q (q (w 0x258629e81bb0812 0xc8269ec5fb1c0d 0x10d421784110826 0x35c610181ce9abf) (w 0x2acc44a82b911d1 0x1d267468748912b 0x482494c0791251 0x2b7a64ec11b193a)) (q (w 0x12bc255837f173e 0xebc2d04adf9872 0x12c455f45a1843a 0x35de6c9899e9873) (w 0x36262d481a70a49 0x15c62b78571173d 0xaba5ffc34f17fd 0x26ae4a2893f1356))) (q (q (w 0x3d626c5c341087d 0x68c0be8b25152e 0x282450d81cf01ee 0x18846904a1b80f2) (w 0x34863698746952f 0x102a37ac6f51c69 0x34c30e440b8eb2 0x286c3ed40d581aa)) (q (w 0x1d663a3837e8c3b 0x9b250dc62d193d 0x244c374426d8112 0x88c11385289227) (w 0x135c1cd86629b2f 0x1a3c74f439b8942 0xf9c1968a609b3b 0x36b62bb85269b3f))))) (q (q (q (q (w 0x1dd25c9c34d1725 0x8142e84db78202 0x8245bd45d18cca 0x2f926ebc5cf0bae) (w 0x2f960d287290df6 0x378e3148d591ded 0x232a550c39d1541 0x2a0c14e4dfd912a)) (q (w 0x13dc29e87d09c0f 0x384e2368b568fa3 0xc5a5b0c5b916c1 0x1bf2176c2ed04d2) (w 0x1bf632a827f0602 0x11322ccc5990211 0x98270ac937127e 0x38e604e8163027a))) (q (q (w 0x3906515889d1cf9 0x1e1420d82cd01ad 0x27404c8c0703fe 0x3916431815d013e) (w 0x301c5f582d103fd 0x218c04f8159013a 0xe1a0acc08b0112 0xb9c59a82470346)) (q (w 0x2702168c8631456 0x19941cd8415041a 0xa4c3268a6517ee 0x48c48281a304f2) (w 0xb9c59a8221048e 0x23f451582ef05ee 0x1fe416c88b310c6 0x83616887930e26)))) (q (q (q (w 0x240c168c6231b05 0xb9e501844f081a 0x301c1d983d50419 0x203448182d10836) (w 0x58c25480fb05ce 0x21c09f8e4502b2 0x836045813d0112 0xb4625e84c3180d)) (q (w 0x237c086810b0f09 0x58c16888ed041a 0x22c0448e4502b2 0x4fe09e813f010e) (w 0x56626384c5180d 0x224431897f027d 0x2f7429d88fa827f 0x9bc4808881037a))) (q (q (w 0x2f74480420d84ea 0x14ec15f88fb0d2a 0xb9e44081bd18b2 0xc5c17382bd1e75) (w 0x1e1420e8287041a 0xb5c0fb88df11da 0x24045ee8880841b 0x14ec13a826f11f6)) (q (w 0x834027805b0176 0x3a0c79082d702ba 0x83646f88ed0256 0x91c0288a8f0f09) (w 0x8340ff8b350176 0x5641ea83c9079e 0x301c04f808705a2 0x25fc045813f0e3e)))))) (q (q (q (q (q (w 0x2ea106c8630112 0x1e14027805b18be 0x59459a812905cf 0x25fc1068b3902c6) (w 0x218c38f8c07013e 0x4fc043808b0112 0x4740e28296841b 0x1ca436986b70562)) (q (w 0x353c15e88131102 0x355468089050d36 0xb4447682790bbe 0x301c246815911be) (w 0xaf434d41c58792 0x35545ee8c3d1102 0xf3e47688631202 0x1a542f181e3057d))) (q (q (w 0xb5c29d88fb079e 0x91c0ff8e831e42 0x218c05d8317038a 0x2240d080d9027e) (w 0xb4402d805d009e 0x57407d80f50246 0x2640b1815911be 0x4e404380ed0f0a)) (q (w 0x220202dc08b041a 0x237c02d826f1326 0x58c168815911da 0x4e406c808b11fa) (w 0x1e1404c80f50246 0x25fc043820d01da 0x240a02dc08910c6 0x4144c18e790572)))) (q (q (q (w 0x4e60c68905093e 0x4f609e8c951455 0x23b40ac813911bd 0x233c254808b05a2) (w 0xb9c603405b80b6 0x5940968129166a 0x21c04581631672 0x218c044897f00b6)) (q (w 0x196c1438b6680b7 0x301c0ff8a2b0f0a 0x16c04f809d0132 0x22c044886312fe) (w 0x218c68e405b810e 0x214c6af41398252 0x6861838a2a827f 0x2740ae80c90285))) (q (q (w 0x4a402d88631456 0x32b466b40c98272 0x3240a34139926a 0x10ba064c05b0252) (w 0x135c3ca89971cf2 0xa2c254849f07da 0x3e46e0859a838b 0x71447683fd0762)) (q (w 0x1094064805b0696 0x7162e2865f0516 0x2adc4cb85c71b89 0x39e4106c49f085e) (w 0x56447688df1a86 0xa2c25481c505a2 0xa3405c42d78c9a 0x265c13a8795051b))))) (q (q (q (q (w 0x16c24f8e79085e 0x12a406487850132 0x9d405c42e78516 0x23b4246c401079f) (w 0x16c16b890105ce 0xb5e06487850132 0x1e1404c805b0919 0x9d414642e78192)) (q (w 0x16c17388ed093e 0x12a406487850132 0x237c24f8d56851b 0x714168815911da) (w 0x20443cd828d1202 0x3e444941c585ae 0x324145828d80b6 0x2414212828c85a3))) (q (q (w 0x716064828b038a 0x357a146c42505a1 0x265c4b780d9195a 0xb643ca87930292) (w 0x12a41f68b9109ae 0xf3a168c49f0be6 0x23f4168890107fe 0x23b404c803f00b6)) (q (w 0x103c46f81590982 0x24140648785038a 0x25fc59c405b851a 0x2c82064cb3504d2) (w 0xa045eb41c5969e 0xb461778122851b 0xb5e47588a511b5 0x198c3338c3914f9)))) (q (q (q (w 0xed4401881107d6 0x2f62173c4b11306 0x127c21743b580e6 0x3cc076879c879f) (w 0x5be072816e891b 0x166e072849f1c35 0x2132074c1ab01d1 0x1adc3d581d11e22)) (q (w 0xed22e3c6d30df6 0x157410482e31ad2 0x8bc6e58a37039a 0x6ac0c28e3b1be6) (w 0x181c3008b2c8413 0xc1c2c581708bbf 0xee20b8c30d12fe 0x177460943b98622))) (q (q (w 0x224e17b8d36909b 0x22ce43d8a5910f9 0x260e78889ef1a3d 0x234253ec2490719) (w 0x9e4003810501d2 0xa2c43d88cb119e 0x1b5e49386d6965b 0x2bcc36585fb1339)) (q (w 0x3a24cec0e519b2 0x12f451740e984f2 0x6c411e8232945f 0x8ce181822b0b62) (w 0x3b9a11ec2db1995 0xac415782c50452 0x30cc5fb82e095e7 0xa45798b990e66)))))))) (q (q (q (q (q (q (q (w 0x9e4218842f073a 0x57259cc20b0522 0x37d21ebc16107ae 0x18b45fc4b4f84fa) (w 0x312c5158b6a96cf 0x12842b24b6b84be 0x2e460088dfa8acb 0x3b525ebc96f1a85)) (q (w 0x3e40f680111a92 0x13dc31980370336 0x1a542e04c3d8a7e 0x145419f859e98b3) (w 0x14fc27b86211eb2 0xf645344c5f8336 0x31ce0f68c730b82 0x24bc28a821b1d51))) (q (q (w 0xd84653888e8437 0x32562e08ed4925f 0x7b40cd4cad83da 0x347e144886a9a03) (w 0x305e4bc8c170575 0xd1c28a819919c9 0xc3c1c08a190b3e 0x14cc29881ed0376)) (q (w 0x5922cfc4f71daa 0x27f41494d4f80ba 0x204c40686b71406 0x28b421a49fd9a86) (w 0x31642f785c0945b 0x7b41a38381074a 0x2a2c6098ce50076 0x328c45c4c138c42)))) (q (q (q (w 0x13dc60785a307da 0x13dc7964ca38a7e 0x36c0124d838a7e 0x265c5674025852a) (w 0x2b3e3f187d90d6e 0x328a6a2c0e51a89 0x203c5048ca38fba 0x11c45ab4dc5901a)) (q (w 0xd0c0074dcb8d12 0x1c34488dc8687 0x386e06288f89beb 0x39167978a8f00d5) (w 0x384315874d1171 0x1182315c06f066e 0x27dc1a684a9081a 0xc6624f83190fca))) (q (q (w 0x118612987fd1c69 0x13ba3f2ca951381 0x43444747fd87fa 0x39564038d42911f) (w 0x295c46f8ab31195 0x1ebc24f89949ccf 0x265638d89d90e32 0x4543f680970eb5)) (q (w 0x31dc572409781b6 0x1e444b80fb1b6a 0x39e655989049cd3 0x20dc71883330b75) (w 0x48a2ddc56f093e 0x1a2c6b940c38186 0x2e2a41bc0d911d6 0x149a2b3c5670bee))))) (q (q (q (q (w 0x8345eb4b8b8ae6 0x103c6a280e50ed2 0x23b2106c64d0962 0x2acc4184bd79566) (w 0x5226b9c83f1a8b 0xae40914abd957a 0x39f65ec80f69c63 0x159a192c0ed0649)) (q (w 0x10222b3c333030a 0x37b273fc5b706b6 0x24748c34719f6 0x347e0058d1e9d3f) (w 0x170463083811e15 0x3452169c4f705a6 0x5b268ac61f0d12 0x32ac54c416d8956))) (q (q (w 0x3a962a181ed0b72 0x171e13c8be50b8d 0x39ea696c6951a59 0x34360c28dbb1a1a) (w 0x15bc49b894f1575 0x1064237843c9577 0x2d8c7894e7b8c46 0x1f5a753c633181e)) (q (w 0x32ba70ac7d91c2a 0x37245bd4ea99f46 0x1ddc49b894f144e 0x17642e782271d52) (w 0x3aae2b7862b1c2a 0x5226c5cd8b001d 0x193c51040918122 0x3cc0354a218932)))) (q (q (q (w 0x376a035c86d1e4e 0x338c09c4ddb8efa 0x376c3fc896f1312 0x16b42d58c0f09e2) (w 0x12642508e550b46 0x9e406583ed12a6 0x338e2b784b10c9a 0xa1e32c82871889)) (q (w 0x2fc0ff8f530a65 0x1ab421384889cab 0x357a244c56f1576 0x1d840b98d1b1cb2) (w 0x2aee06589971a52 0x346e27b884d00bd 0x32c157828d0565 0x15bc19988a2851b))) (q (q (w 0x3b540f68a989a53 0x15bc7b3405f80be 0x3bea75bc64d0666 0xa4c761c0cb05ba) (w 0x3b3e18c88389d9b 0x14142e784f106e1 0x1c8439289370fba 0x18cc2de82d286e3)) (q (w 0x7b462f42d38a7e 0x3bfc5ec81109ddf 0x1bcc3a68ec305c6 0x277c4f6824f0e42) (w 0x193424f89951306 0x37c199818504f2 0x3aba06fc56701ce 0x2f8c29c8f1d019e)))))) (q (q (q (q (q (w 0x150c319861f05ee 0x106c22041118d2a 0x265657e8f588a73 0x39c24efc56f1101) (w 0x2bf63108ce50a6a 0x59a5f1c33310f5 0x91405c4e718252 0x20ea77dcc890b82)) (q (w 0x3c5d64f07820a 0x16dc7718be8975b 0x186c21c851097d3 0x144600a85e88873) (w 0xa322f4c4a91031 0x37f446f428d9732 0x144600c85109033 0x342e3fe8b571a16))) (q (q (w 0x1d341f08e5306d9 0x3c0c6f64dfd8fb2 0x101a729c4f70b3e 0x2465a8143010e) (w 0x1d6c2d580ee9e07 0x329c7644f0b9866 0xf0425c4ec986b6 0x14fc27b89948783)) (q (w 0x14dc1218532932b 0x3c5e0c080f69e27 0x28742934f1984a2 0x193c4a945279e32) (w 0x2ffa255c4ab0932 0x12be257834f1286 0x2eb24a1cbfb1e2d 0x30cc26d4a1d802a)))) (q (q (q (w 0x1ebc3ca87ed1836 0x1dbc4cb80fd07ce 0x29e446088c9135a 0x377a5d6c3330196) (w 0x3e1c3404bfb8b56 0x32c40188110cc6 0x276438b8bff8c9a 0x3c2260dc76912de)) (q (w 0xbfc0da4d1f9a3e 0x9e451a82b11076 0x3c743238f12836b 0x68c34582f71926) (w 0x217c13c86330562 0x38c414580071076 0x2da78bc4cd08ea 0x2ab477b81a30556))) (q (q (w 0x25bc37b875114d6 0x20dc6dd87130e32 0x237c32f827911ce 0x1e434584cd08ea) (w 0xa2c00382bd10fa 0x1c42f8c931c62 0x133423a8e310516 0xa2c003883b1e2e)) (q (w 0xaf473340b79c62 0x2dc46e84731ccf 0x2de718828b000e 0x11cc46583330fd5) (w 0x1c46f8df511ba 0x20da3f5ce310516 0xaf443e8dbb0222 0x2dc39089d10fd6))))) (q (q (q (q (w 0x237c42f865f04f2 0x2de718828b000e 0x8fc1668b910511 0x122c7608671188a) (w 0x7bc1ea8f750cae 0x1a2429f84f70c3e 0x38c414580b708ea 0x59c41d42cd8c66)) (q (w 0x1746e98059118e 0x3b0406a823f1bf6 0x13dc30f8f750cae 0x1c05b84750a7e) (w 0xb343198e310516 0xf446e781b480b3 0xf640da405d87a6 0x17459285310346))) (q (q (w 0xb6449e8713128a 0x187c31980d50ce2 0x1c465853f09ee 0x7ba02ece310516) (w 0x17432c81ff0b7a 0x3a1442f82cd00b2 0x11d429f84f70d12 0x38c41458007016e)) (q (w 0x164c15e8ce480b3 0x13dc30f8e8500b2 0x1a24718828b0a7e 0x328202cc0b708ea) (w 0x17629f84f70f96 0x2c940e98b510379 0x38c414583d10b7a 0x245ed8d5a81ab)))) (q (q (q (w 0x195c53f416789ee 0x164c61642cd8836 0x7dc14482cd14e6 0x74c74c80110b82) (w 0x3a1406a81670336 0x38c414580070c66 0x32ac345853f09ee 0x2dc23988dd18aa)) (q (w 0x38c4145800700b2 0x1d44530887c81ab 0x6d419187250372 0x7fc0d18779050e) (w 0xf441ec85bd164a 0x217c30f863307aa 0x315447383ed1956 0xa2c003847311ba))) (q (q (w 0x14fc57487151c62 0x3d6421b832b09ee 0x6d602c80b701aa 0xa2434582e90ce1) (w 0x187c3198d5b0022 0x14fc27b8e310516 0x2fc5858e548023 0x195c16680111466)) (q (w 0x265457481b5185a 0x23746558c5501aa 0x13dc29f805908e6 0x187c319885f016e) (w 0x46718828b000e 0x11642ca80bf1649 0xe144f2805d1e12 0x13dc008846f0c3e))))))) (q (q (q (q (q (q (w 0x2c069861b0a7e 0x166718828b0512 0x1642888a7b0285 0xa2c0698289019a) (w 0xaf457e40599c62 0x16443585110b26 0x32ac718828b0c66 0x4429f84f70c3e)) (q (w 0x1a1c60b829e80b3 0x39c441e405d82ea 0xbc22d84590f3a 0x3224463823f048a) (w 0x21d405f81ff199a 0x13dc30f863312f2 0x17402c81750a7e 0x1442017c01108e2))) (q (q (w 0x32b467240599a3e 0x18cc01780590b26 0x11bc30f8e310516 0x17429f84f70022) (w 0x13dc3198c94805f 0x125202cc1f70a7e 0x107c3bc823f08b2 0x14fc27b861f0c66)) (q (w 0x4402e802f0cb2 0xc8c2108286816f 0x164c4ca8ca1032a 0x16443a80b70a22) (w 0x5d4008861f005e 0xaf4169402f80ba 0x18cc2388b190a62 0x11bc02e853f09ee)))) (q (q (q (w 0x440178e310516 0x1e454286cc805f 0xc1c7454059919e 0xbdc3238f1d1396) (w 0x1640b48839103e 0x187c13c86330346 0x11c4466802f1c62 0x1a2c008846f10b6)) (q (w 0x35a45c58e2680bb 0x25143f189ed05c6 0x1bcc37886fb13a2 0x21ec03c805d14d6) (w 0x197c46b83ed057a 0x233c23888cd1c62 0x4423788d3005e 0x17442d811080bb))) (q (q (w 0x442378471119a 0x2b8c6fc846a80bb 0x39fc2db884502b2 0x21442418c071632) (w 0x11bc2388633107e 0x1a1c2a1802f0022 0x213c08840b7857a 0x38c402e80b71566)) (q (w 0x2acc43f40b7857a 0xaf405b80bf91da 0xbc00884711c62 0x2b2c3ab40b780ba) (w 0x2a0c3f680cd94ba 0x253478580fd0202 0x12741f682790196 0x3560728bad092e))))) (q (q (q (q (w 0x173a066c06f0199 0x16ac2b98189159e 0x2a9a088c75b0e02 0x310436880690e4e) (w 0x4443768b9919b2 0x3541808303019a 0x32c5d6849d092e 0x3561f680e504f2)) (q (w 0x2a9c2098e330e41 0x32c3768b991506 0x5d64ea89a48223 0x2e6408886cb0ee9) (w 0xc0c7738701113e 0x39413c80cb0602 0x28e41bb41118312 0x6d6080806912d6))) (q (q (w 0x7cc7be8d791169 0x1ca44cb89371026 0x1d3c6c341f78e42 0x28d408b8da106ee) (w 0x6d40fb8bc3055e 0x3541f680cb0222 0x62c13c80e502ea 0x16cc07740d582ea)) (q (w 0x30cc3ad870107be 0x22045f180d48223 0x39413c88851112 0x3b9c2688bf681ab) (w 0xb8c0908297086a 0x1adc4cb8b0f12de 0x1d343a587290da6 0x39413c8a610eaa)))) (q (q (q (w 0x3e7a08bc3ed00f2 0x2cd418b897f18e6 0x2dc17b868b02ee 0x19c20dac02f107e) (w 0xbdc32381b50cb2 0x1a2c30f8169104a 0x38c402e802f1566 0xa5c579893c836b)) (q (w 0x30cc4e889451732 0x48479586cb0d92 0x45c19a832d036a 0x1e455988fd1202) (w 0x39413c80cb01aa 0xbc02e80b7057a 0x38c432f801108de 0x2acc44440b78a3e))) (q (q (w 0x4720fbc901036b 0x21fa143c7270da2 0x23b45598289857a 0x11c4718805d016e) (w 0x1fb2008c02f0022 0x1c6c08e89d9155e 0x32c44f893d0d96 0x384066402f81ca)) (q (w 0x4040d48c4680bb 0x9e43458058816f 0x13ec0088bab1c62 0x44c158405994c6) (w 0x1bc44e889451b76 0x1e413c8a6b0de6 0x2a0c197875a819b 0x27847be807114c2)))))) (q (q (q (q (q (w 0x1c4c38c896f0ea2 0x3f408982ab1b76 0x3341f682790196 0xb3654e8dba80e3) (w 0x6a467f807101b2 0xbdc43d8079019a 0x9e402c82bd0d16 0x235c4698e3109f6)) (q (w 0x31e202cc0111756 0x24e467e872d01e6 0x445d5868b05ee 0x16627d805905a7) (w 0x36ea174cc0309dd 0x1bcc16c89d11f42 0x207c5c78e35071a 0x21ec03c818505d2))) (q (q (w 0x372c68a86890a8e 0x9e446588d7119a 0x2eac718828b000e 0x16602c84fb0022) (w 0x20f2174c4fb05a5 0xba402c43d1911e 0x1a2c24882d280b3 0x1a2c24842d38022)) (q (w 0x16416988cf05d3 0x4417440598022 0xa2c0038e6685a7 0xba602c84251c62) (w 0x251c6f243d385a6 0x2e1c5cc848b8562 0x125613c80cb0e02 0x5fc07b89f91561)))) (q (q (q (w 0x3df43ad457384a2 0x37941558b9913c2 0x25bc37b86d1039a 0x2ac438987190e36) (w 0x2fda2d9c0790196 0x379424a8b991866 0x25144b786d105c6 0x1a2606587130e36)) (q (w 0x284c3ee81c30bb1 0x2fdc32a8301101e 0x1f1461982e10b0a 0x32c6f28b990e66) (w 0x15cc55983ed04f2 0x45c19a832d0b66 0x104463b81388387 0x1d4459c8aad081a))) (q (q (w 0x1b3c4cb894512de 0x32c0e186cb0d92 0xcd419685b30ae6 0x3f46f24139822e) (w 0x24f438d86890da2 0xcd419685730272 0x35455988fd022e 0x38c4319851f057a)) (q (w 0x10940088bab0cbe 0x3561e982d300b2 0x35448082bd0369 0x1640088bab1c62) (w 0x3dec6b940d585a6 0x1a2c24882e9017e 0x1640088e31057a 0x38a45b1401181aa))))) (q (q (q (q (w 0x117c49e8713128a 0x117c43e405984f2 0x1b416640d590f6 0x3b34158411781c2) (w 0x4e613c87290d6e 0x33520dac5ab19ad 0x212a0e1c41908de 0x11040768791111e)) (q (w 0x106423786230022 0x34044ca42d38386 0x38c41458e9118b2 0x14fc27b86210022) (w 0x13dc62482bd05d3 0xf4e2488cab0a7e 0xc9c43a8ec905d1 0x21cc31983d30842))) (q (q (w 0x32ac29f84f70022 0x3a8c3aa42e98922 0x9146218aad105a 0xc541a6891f1e9e) (w 0x3b246308d2d18b2 0x442668633111a 0x32ac29f84f70c42 0xba415e80090922)) (q (w 0x38c400888db01ca 0x24145598af085d3 0x4446d82e9062b 0xc5446d42e99c62) (w 0xc561698e310022 0x1164463885d02c1 0x132458c845708b6 0x18cc15e83d389ee)))) (q (q (q (w 0x18840088e310516 0x13342e2884b0a7e 0x32ac16982e90022 0x304c64f42e9862a) (w 0x212c18b897f0b16 0x16e415e8a2b109a 0xa2c174891f0d2a 0x4416988731c62)) (q (w 0x32ac29f84f70c42 0x3d3c77d42d3862a 0x12b41818dbe85d3 0x214c4cf86810cc6) (w 0x303c18ac5a30c9a 0x32c18a44578196 0x335c5cc896a862b 0x1e0c2bd84110eb6))) (q (q (w 0x32c32688530cc6 0x200c4cb87950e52 0x62413c875713b2 0x29e43b986b71562) (w 0x2a9a22fc49f01ca 0xb322b9c6d318ea 0x15ee41882cd80f2 0x360c7648eef18b1)) (q (w 0x13dc29f8cab0922 0x44718828b0c66 0x188c23782bd1a5a 0x223c2bd883e8b0b) (w 0x329459980fb0f3a 0xc922bdc0d90832 0x18cc220857b06c2 0xaf420c8e3104f2))))))))) (q (q (q (q (q (q (q (q (w 0x188c2378d2d02ee 0xb32192c1c30b0a 0x6a4761807101b6 0x39a42bdc0cd00e3) (w 0xc64469887b0fd2 0x18cc718827907da 0x3c7c06c8f488b0b 0x118440f87e905b2)) (q (w 0x15ec1f6856f030a 0x234c43d87e91d9e 0x38c413c86330632 0x74004832505a6) (w 0x171c12781fc88c3 0x80440986b717ca 0x168c17f897f0d02 0xee402f85df0c9a))) (q (q (w 0x150c69686950c06 0x61446988d71072 0x32c31980791566 0x34718801104f2) (w 0x25bc610457b803a 0x1da42ef805f0c9a 0x1a5453c83b90c06 0x39424f85431a5a)) (q (w 0x15ec43d88311112 0x340088e310c66 0x118619282d308c2 0x3c441e782db063d) (w 0x27444cb8945127a 0x9e46f286cb0d92 0xc0c509431f81ca 0x17cc20684650952)))) (q (q (q (w 0x15ee71882790c66 0x3b0c2bd89830e01 0x9e42f9816f05b6 0x2e64163849f1c62) (w 0xc7c07d80fd0202 0x23f444080e5093e 0x147c00e8461119e 0xc9471882d30196)) (q (w 0x20940b48928858f 0x31a441f84a900b6 0x38c4072886301f6 0xcd43b5405b893e) (w 0x16c6f2831f0d96 0x23f444080e5093e 0x16e1698e31119e 0x3e42638c6d1861))) (q (q (w 0x20e4210841f189e 0x202416c8585103e 0xa2c2b787e90c56 0x38c4559885b030a) (w 0x644d9897e81f3 0x42c6b685df0252 0x3b2449787871072 0x180c30283b900be)) (q (w 0x235c2a18d2d0d2a 0x18cc559885b01f2 0xb1c02d8e310022 0xc5207cc2d3064a) (w 0x24f402f818905b6 0x1e5440186031562 0x34b434a86b712de 0x1da44cb89d90a86))))) (q (q (q (q (w 0xc6421a88890ee6 0x2f8c44280e5093e 0xb1c02d80f910f6 0xb4c0088e310c66) (w 0x218a02dc2bd064a 0x219c427885b01be 0x333c4938eda80bf 0x3e624289c081bf)) (q (w 0x10bc49882e310a6 0x265c4a789450f3e 0x32c36586c90da6 0x22e2163c3ed093e) (w 0x12b43b783210ea2 0xfb442984d71abe 0x1e7c39489a8862b 0x379407e8101062a))) (q (q (w 0x23f44408079058e 0x9e406581f70b76 0xb6c16e849f01ca 0x2e6416642c782de) (w 0xb6c17187010b02 0x1fa431583710a4e 0x235c2b7818507da 0xb1c46988cf10f6)) (q (w 0xb1e71882790196 0x13442bc82db0ccd 0x24ac60c86811286 0xaac4b786f7100a) (w 0x1c4c38c86b7034a 0xb3478f8dbb019a 0x49218ac64d04f2 0x263c37f896f13c2)))) (q (q (q (w 0xb6c12783010e26 0x15e2092c64d04f2 0xb8c60c8681144e 0x25bc3d7880505fe) (w 0x1c6435b8317128a 0xe344f682490e26 0x14ac17143198c9a 0xb74761870114d6)) (q (w 0x61436a81250632 0x6a406680b6824b 0x36c07081251506 0x21ec092c079062a) (w 0xc5606588d3119e 0x1e5440184f108ad 0x265c4ec845f12de 0x2acc53c88850ed2))) (q (q (w 0xb6c16e849f01ca 0x10d218cce3102de 0x39419a818315da 0x265c2598d5e86e3) (w 0xb8c18187211426 0x3f40808495170e 0x23f44408371063e 0x5bc16e82db0632)) (q (w 0xee418a80e5093e 0x191c16385c500be 0x147c32682bd0c8a 0xb4c00882790196) (w 0x16e02d83251c62 0x38c41458c130a29 0x17e29f84f70c42 0x162c515897f13e1)))))) (q (q (q (q (q (w 0xba2163c6950b72 0xb1c264876306b6 0x13dc31080110c66 0x173a163c05f0a7e) (w 0xba646b8b8f0c3a 0x16e42c58a2b1a69 0xba434a8d1b062b 0x15b4163881f07de)) (q (w 0x38c4145863300be 0x168c29f8621099a 0x20e442d81c11956 0x2012174c05b064a) (w 0x2a04331817d19ea 0x9e402f864d0ada 0x32ac29f84f70c42 0xc6624f8e3101ca))) (q (q (w 0xc9416981c105d2 0xaf418c42e980b6 0x298c02d832505a6 0x20fa02dc2e9064a) (w 0x1a5c7188ab31ef6 0x3dec6a242d388e2 0x11c471882d31102 0xaf471880bf0d2e)) (q (w 0x32d46938146817f 0x3d644ca85151372 0x13dc31084250022 0x92405e42d38a7e) (w 0x1bdc71a80f71046 0x2ad456a82970e32 0x3d3c41e82d302fa 0x132447a836106b6)))) (q (q (q (w 0x9e414586330d2a 0x38c407284250022 0x21fc29f84f70c42 0xc1c1638ed485a7) (w 0x13dc3198161014e 0x3bac3c042c78a7e 0x177418a42e9991a 0xa2c319805f07a6)) (q (w 0x14fc31080111c62 0x116416343158922 0xc547c08dd306b6 0x1934174840d10ba) (w 0x3ec07e8101107a 0x1c6c35b86d11bca 0xa2c06586330a3e 0x10940088e1b04f2))) (q (q (w 0x14fc27b862109f6 0xb4c248887f10c2 0xb1e05f8e31057a 0xd6c6d98c5d1079) (w 0x26e4748800918c2 0xb6401c8f59132a 0xb1c558893d02fa 0x1094008828b0c66)) (q (w 0x14fc27b86211c62 0x1242163c2bd017e 0xb1c169c4710d2e 0x337c3d240bf817e) (w 0x10640e182bd125e 0x14fc16988cd08de 0x2fc319862109ee 0x3b41e887a4858f))))) (q (q (q (q (w 0x11bc20c81c30882 0xb4e05f88cd0c46 0x41c0e18f3d09dd 0x20e20e1c4710832) (w 0x1a5c23881c31ef6 0x16c05f82c705a6 0x20846058d1680b7 0x5421f87fd01b2)) (q (w 0x337c3d08f3d1692 0x106c6c540bf91be 0x15bc05f8cd501e6 0x21f46d388e711be) (w 0x3e4424884ef1aba 0x38c43118473057a 0x1a5c02d801111d6 0x70e15e887c817f))) (q (q (w 0xb1e02d80bf1032 0x30f40048add0291 0x167c4ca8a7b1a92 0x44718828b1ca6) (w 0x13dc31080bf00b6 0x18cc16382bd0a7e 0x35242c48e9e85a7 0xb4c02fc1ef00be)) (q (w 0x188427b853f057a 0x18cc34b80bf058e 0x16c0088e310516 0x7be02d883a817f) (w 0xbfc0d18f451649 0x1b244a2896b0562 0x18cc43e8d491492 0x14fc27b8e3104f2)))) (q (q (q (w 0x16c05f88dd1956 0x5946e28aa8858f 0x168c44883d511ce 0x1e400888eb0c9a) (w 0x33c16380fb10fa 0x7bc15e8d4900ae 0x2fc46e8cab0a7e 0x33e31984f700b6)) (q (w 0xb1e21d871f17d1 0x170419c8cfb08ea 0xa2c0dd8a2b019e 0x3524004885f1c62) (w 0x32ac29f81ef057a 0x13dc02d80bf11ba 0x28ac16340cf8c66 0xce42dc8cfb08ea))) (q (q (w 0x240678f13058f 0x18cc0f782bd1a92 0x13dc42f8e310516 0x2fc46e8cab0a7e) (w 0xa2c16340cf80b6 0x3524004885f1c62 0x32ac29f883b057a 0x13dc02d80bf11ba)) (q (w 0x32463941ef8c66 0x90c2648cdb18be 0x3524004809903de 0x5a441d8821057a) (w 0x44718828b0c66 0x14fc27b862110be 0x16c05f88dd1956 0x49443e40c9819e))))))) (q (q (q (q (q (q (w 0x150c34a83b9057a 0x38c4065851f0b8a 0x238c42f801111d6 0x32446f80bf11ba) (w 0x3340e140cf80b6 0x16c06488df1c62 0x21f403887e8824b 0x238c13c8125057a)) (q (w 0x44475856f0c56 0x33c47380c911be 0x16c05f88dd1c62 0x1c14181811080e3) (w 0x1aa454184990942 0x2dc45880db05b6 0x369c78f87e90a4e 0x238c13c80cb10fa))) (q (q (w 0x237c2b7862b07da 0x12642508110816f 0xa4438288b10606 0x44606582dd05b6) (w 0x30cc3fc85ab17a5 0x19ac33284990eb6 0x1aa45418111149a 0x15bc31580cb01b6)) (q (w 0x27bc66541118c9a 0x201c74741258cca 0x2eda0e1c3030b5a 0xb6c3808e191732) (w 0x32c088812505ba 0x19340e1862b04f2 0x1ae2088c3ed0ade 0x47c57286c90096)))) (q (q (q (w 0x4440f7c10100d2 0x147c03880b70382 0x444758e3104f2 0x2fc46e83ed11c6) (w 0x32446f80cf11ce 0x89c382405b80b6 0x1c746e485cf0bb2 0x1c944e8894f0fba)) (q (w 0x1b2a038c56f0e42 0xb7416d8b87158e 0x1fa462380ff023e 0x4140658079030a) (w 0x221205bc27900ba 0xdac45140bf857a 0x1bac553872100e2 0x46c034895d0d52))) (q (q (w 0x1742b780cb023e 0x193c5c040c984f2 0x1c745ac832f0be6 0x1b244e8894f1146) (w 0x33e2b780cb0d96 0x33c08d80db0191 0x3862064c0b7020a 0x1b244a282b10452)) (q (w 0x1406d894b0236 0xf846ed400584f2 0x398c0f7854d1af2 0x8a448b8da106aa) (w 0x24fc6e382b1089a 0x1b2449b894f128a 0x15bc08280cb0d96 0x33e05b827900ba))))) (q (q (q (q (w 0x1c84038893716b9 0x257435486eb154e 0x47c08d80690522 0xb7416d8005019e) (w 0x17405b80bf0192 0x41413c80cb0a3e 0x2de2b78e3100b6 0x18cc064c6971319)) (q (w 0x7b474540cf8a7e 0xa2c008800918be 0x112429f8d491c62 0x3fe31984f700b6) (w 0x151c7a084b11321 0x128404b411180b6 0x1e6c08f811b14a6 0x68c15887270da2))) (q (q (w 0x221443d8cab01fe 0x330c2cd81111102 0x38c413c80cb07da 0x16c05b85c5020a) (w 0x21ec0728958812f 0x21fc27b853f019e 0x38c413c86331102 0x25c15e805b020a)) (q (w 0x49c0634097816e 0x60c00f87f3082e 0x1c142c086d90d4a 0x69449f80cb0e02) (w 0x9e408289450562 0x103c06788d2803f 0x23f42aa8e5111e2 0x31e02d8e3104f2)))) (q (q (q (w 0x13d456f88150949 0x2a0c35486ab0f16 0x60c333857501b6 0x19446ca8dc9184e) (w 0x31c00f82db049e 0x1f743cf8f110212 0x1b4c4e8894f128a 0x47c36586c90d9e)) (q (w 0x147c05b809700f2 0x16c08282790196 0x370a04bce310b8a 0xe5c20a88b9069e) (w 0x13d439e8e5f067a 0x15d406d86a90d3a 0x372466581830cce 0xb6c12786511b2a))) (q (q (w 0x1d447888109003e 0x1b3c4e8894f128a 0x9e406586cb0d92 0xc046e340b780f2) (w 0x1c0c7a340c7928a 0x44625784991172 0x1aa422784f51a55 0x12941aa8415197a)) (q (w 0x199c39e8789072e 0x29c42e681ce824f 0x49c34e83550352 0x372433385750222) (w 0x31c3fc86f10e96 0x9e406582db0ca2 0x36c0828de500f2 0x31e05b8cef01c2)))))) (q (q (q (q (q (w 0x1cfc5418355072d 0x1bc43a581cf1cae 0x1e4065801f170e 0x5fc6f88f108223) (w 0x36c088412784a2 0x31c67780e11bca 0x9e40828127016e 0x3a9c2688972816f)) (q (w 0x31e04b805b07da 0x2654072817d0d49 0x23c40678e5311a6 0x188427b853f018e) (w 0x15742b1855f11fa 0x18cc28f81c1016e 0x171402d84490022 0x280c10840b79c62))) (q (q (w 0x20343be84991382 0x1e4c26b839b0602 0x141c1818d430ff2 0x32c3268f410962) (w 0x14fc65585a307da 0x16c71880b7017e 0x44615e8880818f 0x442063c0b7018e)) (q (w 0xc0c7394111816e 0x2c143c182dd05b6 0x3942078ebd00b2 0x193408282790a3e) (w 0x21ec067887e83df 0x38c431981ef057a 0x44429f84f700b6 0x2de05b80bf018e)))) (q (q (q (w 0x128c24d82dd1701 0x7cc4fb80590ed2 0x16606580e5081e 0x18cc02c80c910f5) (w 0x221405b805b1c62 0x2bec7534059857a 0xaf402c887f07da 0x2dc2b7805b0892)) (q (w 0x2fe2508eaa80b3 0x2dc02d8ce31c61 0x3af43d840c7910a 0x2f8c43d850301ca) (w 0x18cc063887f0192 0x15bc718805b020a 0xaf402c84f1016e 0x10fc1d2851080b3))) (q (q (w 0x21ec78d84ef1aba 0x15a2063c0d901ca 0x272456c86c9066e 0x12a428883fd102e) (w 0x13a478d84ef1aba 0x20c406385c5020a 0x38c428f86970c8e 0x151c05b805b0b8a)) (q (w 0x2fc4a940c780b2 0xfb4255864d0962 0x31c43f81690ade 0x32c02c8547110a) (w 0x16c04b8e31020a 0x12945e64059816e 0x1ebc3ec88010aaa 0xde41be8bdf126e))))) (q (q (q (q (w 0x36c5418b870f16 0x45c16682db0352 0x6143f480cd024e 0x32c05b80591566) (w 0x171402d810504f2 0x311a02cc0971c62 0x11fc3348ec3019a 0x1144541834f0eb6)) (q (w 0xcbc2f885f70846 0x20142268a4b0a0a 0x36c09c877f0f66 0x15bc1668117030a) (w 0x25e08282790196 0xac439287511945 0x70403c80ff0346 0x17140828e3104f2))) (q (q (w 0x32ac02d844905ae 0x2bc400880591c36 0x258a05bc01100b2 0x27b42268e570586) (w 0x1bc438987a91ba2 0x5b45fb829c817f 0x2a0c05f893f12de 0x36d470a80cd0352)) (q (w 0xfb448c80cb0962 0x36c03c84af022e 0x41415e888d059a 0x386c05b890500b6) (w 0x38c413c801100b2 0x1c7c2db8e6a80b3 0xd341dc83950812 0x15ac27b81a31d52)))) (q (q (q (w 0x24fc5b1838702da 0x246443981050196 0x307c73540b78962 0x1c7c4bf80910112) (w 0x9d47528a2b13e2 0x2dc36487ab105a 0x264c06c80e11096 0x150c34a82bd111a)) (q (w 0x386c4398919123e 0x4140088e310c66 0x209205bc05900b6 0x177c1248d1b1ba2) (w 0x70414589f1062e 0xee42198a2a817f 0x1e40088e31017e 0x16c22486331a96))) (q (q (w 0x160452187f2817f 0x38408280cb0e02 0x150c34a80be818f 0x16467780c71222) (w 0x16c0828e310f56 0x1b2437887131e22 0x2fe05b8e3104f2 0x14fc48081170205)) (q (w 0x147c05f8f410a86 0x16408282790196 0xc0c18082ff0962 0x2dc718805b0a0e) (w 0x150c2a38888817f 0xaf444440cf80b2 0x1fcc5218aa681ff 0x446082806f00d2)))))))) (q (q (q (q (q (w 0x49e2d183b31e69 0x299c6a186530346 0x290401f83551022 0x1c1c38087f31506) (w 0x41422480cb0a3e 0xe6c28383030602 0x1e4c258864d0ff2 0x7be07080db1e82)) (q (w 0x84616e8e930cc9 0x147c0f781110239 0x1c0436484b1020a 0x1c4c10886c50dd6) (w 0x9e43268f410ff2 0x44628383010606 0x2fc06782bd110a 0x2dc02c805b1c62))) (q (q (w 0x1ddc4ec8368817f 0x1e043b287830da6 0x263446980e5081e 0x244447885430d26) (w 0x41413c86330ac2 0x7be02d8e3100b2 0x2641878f4b1eb1 0x2ec2db89b90b42)) (q (w 0x10042f685ef017a 0x4443d8f6304e6 0x1a4c4c6805b0892 0x3862114c0630c66) (w 0x24f4180830305ba 0x1c9c38d8dc70562 0x47403482291d7a 0x41413c851f19de)))) (q (q (q (w 0x2fc0f7805b1c62 0x8a2121c0b70c9a 0x8a671880e500f2 0x9244a28797062d) (w 0xee44f6838d0e26 0x17a14ec0cb119e 0x38c4145862109ee 0x263402d84490022)) (q (w 0x33202fc6330d26 0x17c467829d1d86 0x8a408f82bd10f6 0x90c07280db01c2) (w 0x7bc08280111c62 0x352c05b864d017e 0x1a4c4c6805b0892 0x3c4400f405f8c66))) (q (q (w 0x12dc55d401f84f2 0x103c0f9892d1cc6 0xc0400f8a6301ca 0x265c4a2893f1b8e) (w 0x17c36586c913a2 0x38c428f8693131a 0x193405f81ef020a 0x17e02d8633016e)) (q (w 0x38c402d8ef10511 0x8a605b864d03de 0xc5c0b180a11455 0x162c21b897f10ba) (w 0x3d6427b8d1b1436 0xa4c4f6817d11da 0x38c400882790516 0x1a543118d2d1a96))))) (q (q (q (q (w 0x21fc02d84490c66 0x3b52050c0bf057a 0x2441838db30b6e 0x92427b831712fe) (w 0x1c7c06681c911da 0x1e416c82911d86 0x38406d80d910fe 0x318402b815c8123)) (q (w 0x21744bf8b25194e 0x114c21b858b069a 0x12a47ac8a1b09ee 0x27b4050817d11da) (w 0x47408f80910526 0x274437b86d11482 0xa2c39087250e4e 0x11243198d4b0022))) (q (q (w 0x23343118d2d0d2a 0xaf443f80790452 0x7bc02f8279020a 0x38c402d80b70c9a) (w 0x3abc4b24057817e 0x29f2048c4f71a36 0x45c18b80db1d86 0x24447683b9059a)) (q (w 0x371c15882ff0346 0xaf443f807900ae 0x8a446686230d2a 0x38c413c828b00be) (w 0x2fc0f781050022 0x18cc6a580b70c9a 0x235a008c05b0892 0x38c43198ef10192)))) (w 0x2dc32681ef00b6 0x4407f805911ea 0x8c0bf00b2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,32039854985043496312889349),(2,2150187975286471219978800287891475),(3,139103724535895),(7,119860593524869),(8,136904768807071),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1022631564349997881333666717737),(17,6896712543703496560642099014533140),(18,6247229765882061438279230744231942),(23,14647169704821019549718),(24,12617728133),(28,73753035317191154599231637),(32,123709488275637),(33,8412652158497456267406),(44,16711999601),(45,16711999574),(46,454892702778261509),(48,59847953106111429574983815),(50,1477242804882251783),(51,1261055727171272711),(53,76473745542069733964169329),(56,1000349550337257283003001471029),(64,11275468937),(65,131956429430928),(75,37783101304554911745613865),(83,67102983763327300746215558),(84,927846537203146886),(91,16711999612),(95,136904701108321),(96,68725584355413),(97,1026874047126208553),(98,138555177050236),(99,2150168177010739354076896500719637),(101,67),(102,454892702174330913),(103,136904835915816),(104,15436669071),(105,12081062043),(106,64685353525513138028847144),(111,4169401060402500108305),(116,463926290513469462),(119,4058720597062372016160),(123,162730942472228),(124,479135186863224760473875253633936626401324),(129,1022572326136232493918474911748),(131,1121520016569286852),(132,1396163716596441095),(135,1612350795918622807),(136,4706090994128401795107330997002280),(139,3726481021160122400773),(145,1474612),(146,4612235516959581970452),(147,70126220897272134661693519),(152,968376734893375635),(155,1585329197751713809),(156,8782592875429484397964748338118660),(157,74357129229057803783684231),(158,57430950030625308885000333),(159,871612550262721600382352654342),(165,53198602825800088426741896),(167,34156213174253781957345348),(170,9003024536098215444676),(172,8412719718539650654308),(179,609136625549371947773022814341),(182,1540284404982276118),(183,563003285440004149),(184,633898146455071686178555314335),(185,218259904036963),(186,30528513198035832360173588),(187,1966243),(188,139099160354837),(189,77380587588826834210062549),(195,1085494519158989007),(198,16979255381),(199,10773348927599370608644),(205,810742502202318980),(206,1026919682631073957),(207,1026915284316102788),(208,105016045355167),(214,13208332681418425835527),(218,279808000481105357465560014892),(222,95668787273862),(223,126455515504774),(225,549501284194582575),(226,14094924823110016024646),(245,1806001728584532012),(247,1121523308996419680),(249,1531279404348096532),(250,881451091072472774498098520085),(251,8855464068462118871093),(252,1788082988123422740),(253,76171514150221969146683555),(254,32038969451239472898433028),(255,102266259734690),(260,504459789892755497),(262,4612194978517433884725),(264,114859316620756203868667949),(265,9445813959957289730238),(266,9003042556542897725588),(269,73753035317191151981904020),(277,170427658133519),(278,1720442132025958439),(279,1337625720956297257),(281,15681344921750932439087),(282,596759038729724023150615363765),(285,72543814246061062355009672),(286,1387177408666705940),(287,74357793388417197140459718),(293,14610298719827592028177),(295,1387177408666705956),(301,188022595969046),(304,8892267488468435869836),(305,102266461036706),(310,1085481871016599694),(323,170975534678024),(326,983018086854619087320589344772),(327,1139536064345866327),(335,9445872513350387933352),(340,15680241429891399680048),(346,1950092726867640342),(347,1384500),(349,1153060609606951141),(354,170428396429334),(356,29319919527918514005606420),(357,77380587633871624294744226),(358,3726481021160122400788),(359,1121528813937418453),(360,1548340),(362,936861434247258248),(363,138552828133500),(369,170427859460137),(371,2535603289866157738297454758363158),(373,139100905914530),(374,1153025970359607441),(376,1080994216388567221),(378,140754468577453),(391,117661570228358),(400,32039855016569794759639046),(401,887298196832829572),(403,950348591616016516),(404,124804368744580),(412,1121531563320582360),(414,11953940565911115702276),(417,1031444175261311109),(419,116561924366468),(420,125358017388676),(421,125358554259588),(428,12027736550504854511622),(430,4868347824397788202099940827185287),(433,1062977070777794597),(434,126457663250566),(439,1085480221950484616),(447,15053020595190753755202),(449,923326993851793540),(452,932334193106534532),(455,986377388634980484),(456,116561924366485),(457,119860593524899),(459,99143871148965503038455812),(460,180326148710470),(461,114860939934234693262360653),(463,13429734148748914237484),(464,13429788191944442880044),(465,15827815377532200001548),(474,277330607474187983474303246345),(476,633901471333126028036807303330),(479,227056735150159),(480,274854728797776962301364633666),(481,140754468946101),(482,128452427041132916653998094),(487,12544348973407935283220),(491,932349587141902486),(498,12986944728737727643665),(501,563001636306796566),(516,1071984270166769830),(517,4650192712743563726535591764084349611781718020),(534,77380144848956866030076110),(540,604186376475645909420677234869),(543,118761551593620),(545,9003096602489420095684),(547,1130537661385842836),(559,37782843027618233078947893),(561,999917878962077846),(564,3121521),(577,139102919516319),(579,62128246087728),(580,126035128889805807785902133),(581,3136185210801416880150),(582,131955690741894),(585,76171403532808471092543643),(586,2150145885325135526058852599611396),(595,20605184100368234123130393486312914948),(604,262472306053458114634320543810),(613,4259943248836475756883808318666123194986348588),(626,1130525566757953671),(630,9445818456959042052255),(634,222108194734179),(636,8191327264457945768071),(638,132506252411085),(639,1076480171736342663),(640,132503836172450),(643,68725987008574),(644,9076811514592278274183),(648,131956026753228),(651,1062977070777794724),(654,6287809440369762416709180925820934),(657,886439425257565840973453123667),(661,2548009),(662,153934379614215),(663,1098997070630109205),(666,9335174030110768922792),(668,1098998720098902164),(685,4787215711311954991283090314657960),(690,309518561313305554164122075180),(691,454910295165706260),(692,15237470023728966729732),(693,188022998622278),(696,8276163990502839726534314276036674),(697,1072149776619304361817364758550),(700,33854018585804027250196524),(705,13429788193594314162220),(710,1139547610023649439),(716,1540401502701821959),(717,563003285574426677),(718,62129319952471),(720,138554371768461),(730,115465919339359775612452942),(735,139103657795686),(736,131957436039342),(737,131407076245678),(744,940945655644529074519124312109),(745,34156213174251579108409361),(746,1139543212245655733),(749,604187585475324561788092661965),(751,77380292445404361280209055),(756,1121514519011049567),(757,114857398452136205500760172),(766,1121518367436087431),(786,153938137628689),(798,549499634591449126),(799,999919526551478414),(800,210022760947806),(801,477416199211614252),(814,138555311210682),(823,262472306053458114634186285122),(825,140754468831420),(827,1387155418501259314),(828,360326455244259336),(829,1612349146650951721),(833,99143944944950097314693188),(834,37783101282031963524636692),(838,153941761490952),(846,1751936540138848260),(847,162734633459748),(848,1769950938648330244),(849,1139544862318117026),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,15385147569556373020692),(855,3449113),(856,11879637126),(857,463926291117547561),(858,76473745654672370307825840),(859,3547445),(861,3137889),(863,3481873),(864,3514641),(865,2892049),(866,1769972931565568044),(867,307041169708493863709275947074),(872,3514649),(873,3547417),(875,10367633172710208176160),(877,136354073264205),(880,1301598570319036460),(881,3350817),(883,3252517),(886,3252519),(890,1589832793620512785),(891,3481897),(893,3547433),(894,229252201406490),(896,1783483730447679532),(897,14352044320389790793794),(898,1819512527466643500),(899,1842030525603495980),(900,14794766178158820032578),(904,3350833),(906,8560320698775009263749),(907,25636487227),(910,114859316620751259287593005),(911,120409141010580),(913,3449143),(916,3547447),(917,14942340130748496445506),(918,9445872495206566756540),(919,1711436585461653564),(920,1477234008789229576),(923,3910984495093021786156),(924,623995533130310267332200112324),(925,3219821),(927,3252549),(930,3252551),(931,1842126184927215648),(932,252565763055637102945328340998),(936,3481929),(937,235850613440520),(939,11363649242107861958661),(940,693278461854829523738739359776),(941,14610298737421724516418),(942,3579082725447983874068),(943,756685010740740136),(944,224307217989731),(945,138554573168781),(946,1878068121400131634),(947,1896082519909613618),(950,3579082725450399875080),(952,124825391359385098214801449),(956,9076897086833086128283),(958,14020088513050473570349),(960,1945622115810689074),(962,1026900988382969956),(963,954843394345042004),(967,113260906021007),(968,1134987379439861884),(973,3514721),(974,131951194325124),(976,963850593599782998),(977,1035908187637710950),(978,1008886589873487968),(979,134154714382483),(981,1261061224729329681),(982,3449189),(986,508963389050437670),(988,3449191),(989,3481959),(993,9335079445719279796372),(996,61147003104704680988952183158996320300),(998,2271904730338006202848682145497134),(999,1139536065151566037),(1000,1085494519158710445),(1006,3481969),(1007,51177427936563469212387987540404125700),(1010,1360499282686944387093446715847649129130197033),(1011,136354073264332),(1014,218257487446025),(1015,77380587633871627583520972),(1016,136904298971349),(1017,14648255077280829849604),(1018,61151141169391593562327507002926112785),(1019,8191070525740255682695),(1021,1715933587817988144),(1022,1153045214162165905),(1027,1724940787072729168),(1028,4169450602747180384273),(1037,123160269267102),(1038,6973432271944817221673),(1047,86871217586308),(1049,1062963875027648645),(1064,16980517069),(1065,193520556802127),(1066,114857251103397133841047674),(1067,74357424408491479600349390),(1068,972894631594786964),(1070,623996137740766995190251774107),(1076,1720442134777831503),(1077,76473634987712128990503090),(1078,136903627808916),(1080,154484605263910),(1082,1040457422433755271),(1084,14094443002827449352254),(1091,180333262274601),(1095,8523368657784919023751),(1097,139104932995301),(1098,963825851366547497),(1099,4990007617582793320960332178653192),(1100,1121518367436087458),(1101,7674638255618497020039),(1102,797226205157925004),(1103,1878056575655444533),(1104,1031442526463230085),(1105,15385147566807593812028),(1106,138546787311701),(1108,210014908588079),(1110,9445849982155896750239),(1113,77380439978812452836638760),(1114,32039670540121858879045636),(1116,1477242806694608904),(1117,1013428127954239647),(1118,9076798003793396162710),(1120,3394583752916426997780),(1122,136349240836228),(1123,131957436039359),(1124,3394583752916426981384),(1130,4237626170582651432904893260144566382616428548),(1138,1531292598890307652),(1145,7748727289708029658852625431715862),(1151,277331515939669825596911108140),(1156,1261054626384470024),(1161,161084896190480),(1165,262472305868936625203332784144),(1169,132506252460240),(1170,1950085029682266120),(1171,2892057),(1172,3579091739244912443412),(1173,210015110283326),(1176,14021056788619625930829),(1177,1477232909949198377),(1178,210013029818430),(1179,3416421),(1181,108313439240333),(1182,169330495422517),(1183,3383639),(1184,126451421151299),(1186,3383607),(1188,154485544861718),(1189,279252316102770708),(1190,382840056743985174),(1191,3416445),(1192,56494339993990114379708428226505752596),(1193,37783433354953239219109968),(1194,37783433354953239219109920),(1195,1396172512890789910),(1197,1720443784716410942),(1198,1769950940997263366),(1199,981871590118670476),(1200,596759038545247553771170816135),(1202,1153025970024071330),(1203,14020088513050473963612),(1204,9445872500154570481852),(1205,170428463489046),(1206,1531274456680013844),(1207,3383679),(1208,3137917),(1209,37783433377478385121067088),(1210,1126003273486475423),(1211,8744711522236567945300),(1212,1139537714687090857),(1213,141303955292256),(1214,77380587570805837959577750),(1215,105014904504479),(1216,14056914439506230026321),(1217,37783433282871452972195881),(1218,1724931989905735712),(1219,3800421139085556629524),(1220,1860053722890649650),(1221,9335174030110970544343),(1222,9445854497302006997205),(1223,3449141),(1225,3911146640622592794644),(1227,3416405),(1228,29319919527918515348176916),(1229,9335137996365948010692),(1230,37782510914142569163390998),(1231,210015110414430),(1232,3394583760616229994504),(1233,3449173),(1235,14094852763866106617878),(1237,1860034479557951510),(1238,29319845709414273399390228),(1239,210015110414398),(1240,155037380861970),(1242,169328347742228),(1243,4612194985664729186352),(1244,14228693133),(1245,1153060609002873020),(1246,16980549846),(1247,99140920187898585829089301),(1248,262470492037476332793191841836),(1249,16980549684),(1250,86871553228933),(1251,6530877072654057218190),(1253,77380587606820339515146385),(1254,454911396824817684),(1255,1139529467276443796),(1256,3416373),(1257,1121518367436087446),(1259,30528992889958886600376340),(1260,3514709),(1261,8707894651364148945029),(1262,3383655),(1263,8412471971076014710824),(1264,210013231210558),(1265,3800484181234002862121),(1267,1531270607113969684),(1268,4169459608299785142320),(1269,1139543212245655740),(1272,1153054008510218385),(1273,1391681012522254396),(1274,37783433282875301464145940),(1275,4612194980716792684626),(1277,74357940935341591244529842),(1278,309518258860444672981253660708),(1279,77380587539281740146843854),(1280,102770058275970783923052564),(1282,139103322226904),(1283,140750105337905),(1284,3449161),(1285,2892105),(1286,3579091732649788833800),(1287,3137847),(1288,210560637878310),(1289,549490835746865190),(1290,1585320401255964704),(1291,103365167186053),(1292,623995533130310267332200071364),(1293,8892393620049025999012),(1294,981900731069595794),(1295,1661854653530554404),(1296,4612122919274396909628),(1297,37783433305410893599178784),(1298,169328817643556),(1300,238047488974884),(1301,12685000866),(1302,1481734860644581396),(1303,1126023616599310495),(1304,9335097462319832735908),(1306,170428463489062),(1307,463926290983329833),(1308,2695479),(1309,8449626711987857039533),(1310,1724931989905834064),(1311,9003056068993060020293),(1312,3514711),(1314,1711436585461653596),(1315,131953543258246),(1316,153934379614230),(1317,13134568224770857803817),(1319,140749300031549),(1320,1771072098454196109320),(1321,1585329197751697440),(1322,37783433305411993916112928),(1323,1139528367697362984),(1324,1153058409375523029),(1325,15089657353967874932752),(1326,1261037034869424133),(1327,180324605132841),(1328,180325276221481),(1330,3468379744108309430294),(1331,423386198426689574),(1332,936845491127328910),(1334,3514697),(1335,74357719601440902302318798),(1336,180325276237865),(1337,71335183677961896652873934),(1338,139104865665236),(1339,12147966100),(1340,1531279404817883156),(1345,1787965337157812228),(1347,4612194984565821653040),(1348,4612100396326377136148),(1349,9187541525778134745284),(1350,58488567378209363114481932416573603872),(1351,117110606127251),(1352,2150190453584585897409895756611588),(1353,140750106255527),(1354,4501514520122959978537),(1355,1121528813736173783),(1356,633901471333153050184327233708),(1357,1103503968993730758),(1359,999903583431549078),(1360,1711436586065436741),(1361,74357719601440902302277839),(1362,10810300992229699100713),(1363,93702598165043754723098630),(1365,180325276221445),(1366,1477242806694625321),(1368,169330495365156),(1369,55531041890345),(1371,37783433354950489835978772),(1372,15200680126069894455316),(1374,815247200938524812),(1375,210015110283311),(1376,34156213174251582665654304),(1377,1477236208819634246),(1378,103365704056965),(1380,1153045214564835473),(1381,2531609),(1382,2924873),(1384,3210102802481169088534),(1385,3800484180132679155720),(1387,1387155418031472676),(1388,508944142764769297),(1389,8707709976289488437393),(1390,851279296895164548),(1392,11275468809),(1394,360326455244275720),(1395,3579082725447983857672),(1397,9335174032860555051224),(1399,1585335794821341216),(1401,93696326290079139970195478),(1402,125908578640005),(1403,999903581552361495),(1404,1333121018595975206),(1407,1099005867796832419),(1408,9003074085041039228965),(1409,1013428677844263111),(1411,1661854653530554376),(1412,9002984003701568995476),(1414,1387137825576951828),(1416,1585329197751713884),(1417,9445818464106941358256),(1418,163279624372232),(1419,216195324652552212),(1421,162730942472230),(1422,15237506057473788264470),(1423,1477242804882251784),(1424,1720442135448969310),(1425,3137895),(1427,228703787843592),(1428,187472101801992),(1429,1607853794636169276),(1430,76472970769809786620510261),(1431,8523409190731657134287),(1432,9076811514592278274246),(1434,102266460979345),(1435,34156213151733582917869606),(1437,16644563116),(1438,9445872506202756776100),(1439,139103590449315),(1440,9445849961812783890594),(1441,6862963503626974257287),(1442,106696706560490017432797192),(1443,4612194981816907989030),(1445,1589837746255224926),(1446,1657386792527913008),(1447,15385134050510213914643),(1449,9445746394417134698655),(1450,9445818456959042117839),(1451,1153045214363582679),(1453,9076870067985173766183),(1455,508966136084504593),(1456,596756921412191515098672783505),(1458,73752887693691821793837204),(1459,1031442526463623316),(1460,107603400916158058079084580),(1461,1085464827848286356),(1462,9445872513900143747260),(1463,1080990368634101844),(1464,1080981565830127687),(1465,855771350442295391),(1466,37783433377477283730128944),(1467,4612194984565083340848),(1468,73753035317191151377784965),(1469,32038674262801896899411984),(1470,1477242804748034056),(1471,9335174023513430991036),(1473,1873557925038669862),(1474,549499634591768623),(1475,262463237744544753136515039236),(1476,71939277558301698171330705),(1478,8855473062466562695209),(1479,8855391997672062066729),(1481,9076798001589942640711),(1482,77380587557302186171629781),(1483,9261364533069014925476),(1484,218257487486980),(1485,76473413554720152476942484),(1486,139105000063189),(1487,123314603042287727034376258),(1488,391858252256149512),(1489,140750106263615),(1490,1130522268155822230),(1491,1477236208819634217),(1492,118211795779765),(1495,112713163833498),(1496,15975164121000026832904),(1497,1026937827123232949),(1498,1117015317564457119),(1500,3023129),(1501,118209647992979),(1502,136351925542928),(1503,11438305440071300743187),(1504,307042076661112988414421516332),(1505,20804255763),(1506,4169401061502011752465),(1507,792728651904958600),(1508,235851082965012),(1509,12987016787981436035104),(1510,208915598762076),(1511,1711436584052031547),(1512,1117010915759415428),(1514,20771337599840442171142085379954458628),(1515,8412724156710349348905),(1516,33853833920188962826453008),(1518,508963389251969065),(1520,8707894651364685815941),(1521,954855486757838888),(1523,1396172515172589609),(1525,1126021967331893407),(1526,1261054627659644933),(1527,6896281739058667973788143892611076),(1528,1603340847884836932),(1529,1153060604975808660),(1530,25636462686),(1531,25636356155),(1532,1098996520874180756),(1533,309519166071417308204323258414),(1534,1139544862317985954),(1535,1059714456729608079676304638010),(1536,25389877416324768745963524),(1538,1333088032240345093),(1540,140754468946164),(1542,1914056232663302152),(1544,972895723387936791),(1546,123314344747336099095494722),(1548,1720442134375030846),(1549,103065538317132801738752078),(1550,2150098843603642681608405090615300),(1551,8892262985418564313228),(1553,8892371093253319286929),(1554,2271899778577775274351287710793772),(1555,270245116848029716),(1556,76473450268042321884119185),(1557,14942340134597927993410),(1558,981902380337037398),(1559,112710546260101),(1560,981901280825409620),(1561,14610298741271156064322),(1562,604179726792819736715452481544),(1563,170982246170686),(1564,1720443783642538031),(1565,307041169708493863709275889730),(1567,74961370777932934717628548),(1568,360325355732647944),(1569,936845489248256133),(1573,132503634845858),(1574,9076798001593969074199),(1575,69823657410009289765150852),(1576,3579091732647238598664),(1577,70126220933327874010955926),(1579,1139547610224976085),(1581,1720497661591560295),(1585,932341889620869256),(1586,15436906723),(1587,115154353777909426801123369),(1589,4501501003276764282912),(1590,112712559526033),(1591,7674638264415529607308),(1592,6493970066010503446663),(1597,51509735027119074660946957828498800644),(1598,487335859165810998754213384801769845047300),(1599,112710277824657),(1600,193520556818449),(1601,4612194984565821636688),(1602,3210003713942578528264),(1603,1860048775423967273),(1605,1914091971422060592),(1607,56628204535815),(1608,1540298698834763798),(1609,1139543211171397791),(1611,9187514495383337353363),(1612,487303126926414804873430394193598350737452),(1613,1135006070466060309),(1614,123622995624126564679286804),(1615,9003096605238333579428),(1618,9076770979996407218326),(1620,1540287703718486038),(1623,6936846556150277352341345514569732),(1624,6912925737),(1625,4501514520123564343376),(1626,8855365009064680710278),(1627,999917878962077875),(1628,180327490813969),(1629,4169428079254102523912),(1631,120407194763404),(1632,8892357587952733921380),(1634,1134986279256858657),(1635,1139536064413335652),(1636,140754468642997),(1637,169328817643540),(1639,1261061224729313297),(1640,136904298971352),(1641,1098997070630109317),(1642,1121515068766961797),(1643,32039854985043497655459884),(1644,1261054628464951318),(1646,9335137996365948010660),(1647,134154915848339),(1648,302091525540503079280968351765),(1651,1153054010859307153),(1652,8301967182757513912470),(1653,139100368830604),(1654,74357461301979076927676551),(1655,153937466695700),(1656,1301576577401798660),(1657,77379554463060768196911254),(1659,103365704106129),(1660,9187577559522687508649),(1661,616566985794377865346520776836),(1662,17181941996),(1665,9335178535359663939772),(1666,1139534415481462938),(1667,549501283858890793),(1668,16980517100),(1669,9445813953359414747281),(1670,309519165702297758803371040788),(1671,9076798002144061571207),(1672,9076770979996205965462),(1673,140754468692149),(1676,9335174021313602404500),(1678,860276599941185681),(1680,1950283494484099104),(1681,1261054627659563013),(1682,279249567927812118),(1684,15385147569556373020732),(1687,9187564039927511056591),(1688,153941627289608),(1689,56630687875113),(1691,1139547611097505980),(1692,1337631219118637104),(1693,67077121941551),(1694,1396172514904227881),(1695,1720497661390233703),(1696,9445872480910432387234),(1699,5192893617573409778599405383106694),(1702,139104932700357),(1703,8191250689517163757703),(1704,1153060606586691772),(1705,140754467790909),(1706,131957302001805),(1707,1585329197751697495),(1708,1130537661184376980),(1710,140752589619407),(1711,102762605791365006471888902),(1712,136903627808789),(1713,1860038328989302806),(1714,30528992813381748808515604),(1715,103364764524684),(1717,62128246087688),(1718,9076784491345179041942),(1719,140754468692181),(1720,10920675176161825038344),(1722,188022797295635),(1723,63473172372309037777039007370652794924),(1724,1603343596529541197),(1725,3800484190578643615766),(1726,1477227411719389189),(1727,15385147574503101579341),(1728,732948758531360015135107252228),(1730,1153054010859307213),(1731,1657386790648406055),(1732,13208377720165357707305),(1733,8043753310768690528389),(1734,61147003104704680988997221355635703874),(1735,36876406926330942429200416),(1736,999917878961578119),(1737,262472003526792244406432153644),(1739,1612345296145489967),(1740,77380587633871627583324333),(1741,124808865546388),(1742,9335137973273452036258),(1743,1477234009796354089),(1744,252559716987521837668862312452),(1745,1824004582758588422),(1746,1612345298024448007),(1747,8412679160296561352741),(1748,596758434119235748101247860910),(1749,136355548766289),(1750,13577366650331427348521),(1751,4169459609949992108080),(1752,1657386792662081584),(1753,1008926177124515936),(1754,3579091732647842676758),(1755,18790645767),(1756,15238406781248626540566),(1757,11363649242107862130708),(1758,1387164214124421140),(1760,15906218132),(1761,262472305979671137239970709570),(1763,170430141284405),(1764,1711436585125765173),(1765,1139547610023682263),(1766,4612194981816908365865),(1768,10920927384338698674184),(1769,9076870068535266394247),(1770,563010433473847383),(1771,7464206541842064321420503518871568),(1772,68725987008597),(1773,4237311749177297981555786200275051154778791982),(1774,1396172513494868009),(1775,309519165997544756919495245870),(1776,9076901588234025877654),(1777,1153060607123554452),(1778,1261054628465025046),(1779,619044377583625474091058102418),(1780,1400681613432176678),(1781,1153060608197116066),(1782,5111771407403501709985383521550468),(1783,1035907085978312785),(1785,463926290513526825),(1787,126045163959114853190877234),(1790,1873559574641500228),(1791,262472608284849956897687650308),(1792,1720443784716410974),(1793,1319612968828518444),(1794,1711436585126027349),(1795,500914421603220150925429335736497897259012),(1796,279808000370424893023302664236),(1797,37783101322565461494538257),(1798,9076811514592278274198),(1799,1657386792661942317),(1800,11363649245956354228265),(1801,1153045214363574485),(1803,180326282944580),(1804,262474118076930293647676858374),(1805,138555176222816),(1806,1117016417612955807),(1807,16980476129),(1808,108314513014917),(1809,1612356293946564646),(1810,1013430327178821791),(1811,4575269945379467411500),(1813,1612345298024652847),(1814,9076798001593164652694),(1815,88254721089133026606358532),(1816,2039860),(1818,1333127614860394513),(1819,1261030437128667143),(1820,596754201993243226928542113937),(1821,486445391383273513),(1822,115461750924706447285403742),(1823,1842008535035191302),(1824,6973598930422750871688),(1825,1121514519011033236),(1826,7859159739551120932977),(1827,1013428677306998929),(1828,1153060609002553489),(1829,139103321964720),(1830,1531279404348096565),(1831,32039855025580842439712786),(1835,14610330271413866733609),(1836,119688268305299409180672066),(1837,9003096605238333579460),(1838,10367556613713418330132),(1840,10773389486384832880644),(1842,13429734148748914294845),(1844,609131789255712046174341242912),(1846,1035947774888738918),(1847,981897982156013608),(1850,1008905279020638229),(1851,1080962874132307989),(1852,9298185902040080097321),(1853,136903627808964),(1854,6003870573288368619959962088800272),(1856,9334836216703308955793),(1857,1103486374928408735),(1859,13577312601638340788271),(1860,10847144917140509089798),(1861,74357793388417197140197542),(1862,1842018981268070406),(1863,1720442135448633391),(1866,1139543211977195727),(1867,14094969864054763257903),(1869,93098061459272188368846852),(1870,1783483730783223852),(1872,6862963503626974273679),(1876,6936846556150277352340245331492868),(1878,16644177929),(1879,74357830281905344559308966),(1880,13577312605485356417069),(1881,1117016417277452433),(1882,1013431976446238865),(1883,563012082607030357),(1884,1153051811836051661),(1885,5071211541165059897277942070722740),(1886,1932092074602184724),(1887,1400667318572466196),(1888,1139548160853319905),(1889,309517048606306346713332465668),(1890,13134590742768994590756),(1891,1914091971422199856),(1893,31133566403653505653219348),(1896,71938724074897649618436255),(1897,4259959582888731014416440787043295125310029877),(1899,2535563671855448907461402672087084),(1900,4612194978517433884692),(1901,1585329197751697425),(1902,1153054010859258061),(1903,9445849990953130721439),(1904,9445849990953130705108),(1905,1031444175731146949),(1906,238049972158517),(1907,4575269945379467411493),(1908,4575269946479180365861),(1910,463926290513469460),(1912,477429394961768489),(1913,1112523262674894996),(1914,8191129076934062063766),(1915,140754468946133),(1916,11363433067675876753413),(1918,846767449990922373),(1919,1477234008655208465),(1920,117277168147375130568622084),(1921,72543260843754245170823301),(1922,47834460569653),(1923,14362591255),(1926,8744693552372574724238),(1927,1062963875027648657),(1928,11363757328498919055401),(1930,3023159),(1933,1153045214363582623),(1934,140754468757692),(1935,3726481021160122482708),(1943,117110606012549),(1944,8191286718314182787217),(1945,62568921720526025079791752),(1948,9003056068993060839629),(1950,125358352932996),(1951,6287809447624055307756440553619478),(1952,1860114204955779159),(1953,68010121088617062100770900),(1955,14315123807345938309124),(1963,62129319977047),(1965,69219231389185426411004063),(1967,140754468872365),(1970,1031443076219510932),(1972,1333121018596024361),(1973,1603340847884836949),(1974,77380144848943670346965168),(1976,136354543165655),(1977,20771479621279251839931340023090495532),(1979,1035947775090065607),(1980,1153060607929024717),(1981,1153045214162247839),(1983,1589821251701178373),(1985,73752924587181618950193358),(1993,8892253977669553758348),(1995,196819964190727),(1996,1531274456545263635),(1998,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693871 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a42548b69089d 0x11cc34b877f0f66 0x36406d81390c46 0xb3408b818511ae) (w 0x33c47a890103ee 0x442a185470a7e 0x414718827903de 0x2dc326805900b6)) (q (w 0x263441c4011817e 0x15e00886330d26 0x15c77882bd1061 0x38c402d84cd03de) (w 0x15e00880b70c9a 0x44410880c71325 0xc0418187f90e26 0x12c42838f411086))) (q (q (w 0x38c441e864d04f2 0x4405b805900b6 0x4402c884700ae 0x15c2a1884680af) (w 0x1cba008c0590022 0x119202bce0112e2 0x3b6202cc4210216 0x193424f840f19c2)) (q (w 0x17e31a8b3080b7 0x12a4260859d10f9 0x205c57087308123 0x1e6c7cb813e8143) (w 0x1f5c3f0899713ba 0x16941f685cf0fb2 0x2de44188851112 0xcd438d86a71e01)))) (q (q (q (w 0x261c75e81b117c6 0x39416d82dd15a2 0x295c06a840f114a 0x41413c888510f6) (w 0x1c0205fc87d06a6 0x27744c482330caa 0x1da43b78b990e52 0x7cc0c4818b0ee6)) (q (w 0x21dc2798be313ae 0x21ec0728279110a 0x1d4420581f2818f 0x1b24367899713ba) (w 0x22d2064c4f30d96 0xdcc1bb835107ce 0x127c24e8582819f 0x265c49b8a791ed6))) (q (q (w 0x2e643e280cf0e9a 0x32408e80c70202 0x62c0c4888510ee 0x2f8c27982791aca) (w 0x2232063c87b01ca 0xb642b686610ce6 0x24dc44f84351ed6 0x25aa064c0e5132e)) (q (w 0x213c28040cf8602 0xa3c62b887c81ab 0x25fa07fc4fb111a 0x5f413a89f11852) (w 0x3940ba8ae11062 0xae40918279018e 0x2f8c0088883109e 0x1a5417b85c510f6))))) (q (q (q (q (w 0x31e446887f01fe 0x2234063829f1101 0x1b5c09040c78d2a 0x205c57083ef02d2) (w 0x20c416c817113e2 0xae409180e51512 0x1a54008884f093e 0x3fe2a480c710fe)) (q (w 0x27c40d982d90049 0x205c13c8a670422 0x253c15c86250246 0x1ddc0b886d30d6e) (w 0x15ac41881050efe 0x3fc45984b106a6 0x213c43b88810a92 0x193434a80111106))) (q (q (w 0x3752012c0c710fe 0x220c54c88b30b46 0x28207fc65f0022 0x1dec1238751013a) (w 0x35ec2b585a30346 0x2861a98dd5020a 0x4340858cd50ebd 0x2b841f78169112e)) (q (w 0x1d7a088c419102e 0x574086810b19a6 0x106442e8111013a 0x191c31c80a110fa) (w 0xc2c1798a2b01fe 0x197c34a884f01aa 0x9427d8c651106 0x9e431184250022)))) (q (q (q (w 0x21fc15c81231062 0x226443e40a1818e 0x213c17f815b0a0e 0x84407c40d59062) (w 0x27444a787650f3e 0x1b2c369832f06a2 0x189462082c115ca 0x2b8462583ef02d2)) (q (w 0x3544f88317102e 0x213c442887701f6 0x9e401284f30d2a 0x193400888831a76) (w 0x31c43f82b90246 0x1b0c64040d58142 0x5a404a84a90162 0x2b840ae816107de))) (q (q (w 0x9d4186812b102e 0x25642782491896 0x131464b865d1bcd 0x18d420c846f13a6) (w 0xbfc182850710fa 0x28406a8095062e 0x197c34a82b91062 0x13ec63280c710fe)) (q (w 0x2563118011004a 0x21ec15c845f0245 0x31c01284f3012a 0x44441888510fe) (w 0x11cc14f87ce804b 0x2b841bb40958d2a 0x20c45a983dd0802 0x220419980c90e9a)))))) (q (q (q (q (q (w 0x109405f8471152e 0x9434a80111106 0x39ba050c2b90246 0x20c478d84fd09da) (w 0x1a54050887b08e6 0x2442744025804a 0xae409180bf08e6 0x222400888830892)) (q (w 0x3dea048c697004a 0x1a5c048887d08e2 0x28f470040919062 0xd5c0728d5e8143) (w 0x9540f48d9705be 0x1e6c3338db11db6 0x265c4a787b90fba 0x202c406880f1022))) (q (q (w 0x320c2bb864d0b4a 0xfb424f80a10966 0x2fc66b895a817f 0x12b4615870f0e6a) (w 0x15dc2ba80a10966 0x11bc43d849f1906 0x21dc7ab83ed10fa 0x21fc0088883110a)) (q (w 0x2fe01288890122 0x1a04161873505c1 0x1dbc4548ec6818f 0x1cac19684351c4e) (w 0x1a0416180e5018e 0x31c10780b6818f 0x12b4434888510ee 0x1694048887f1642)))) (q (q (q (w 0x9444480111106 0x3b943f140b781ca 0xbdc18b82491b62 0x2224345809110fe) (w 0xbfc44680b7004a 0x4444185a50d02 0x2fc71880251112 0x3d5c43e846f10f6)) (q (w 0x44441809110fe 0x389a05bc0251112 0xa54292820b1b0e 0x1adc4ee87dd052e) (w 0x10bc3b987690ede 0x195415c812301ca 0x2dc2fa85f10be6 0xfb405f85a5110a))) (q (q (w 0x3d5c43e846f10f6 0x44441809110fe 0x1f8a05bc0251112 0x305426880c79a42) (w 0x15b44348b210b9e 0xbdc33886730c96 0x16944428877016e 0x2fc446868b0c3e)) (q (w 0x21f4237887b07da 0x220c048887f1eae 0x2de01288890022 0x3262e7856d19f9) (w 0xfb405b880f0fba 0x21fc00888830b4a 0x1a2c01288890122 0x3a6a05bc0bf111a))))) (q (q (q (q (w 0xaa205fc6a90dd2 0x198c2088801173e 0xf3a06ac49f156e 0x202c5cf89970822) (w 0x15d46158e010142 0x1b14386825501aa 0x193469d87070e0a 0x220c44288770b4a)) (q (w 0xb74072849f0022 0x94444816f05b6 0x25d206ac09110fe 0x35471840f985de) (w 0x356048887f02d2 0x27045ff879b1795 0x31ac69d84b3095a 0xb6c24f85a50c9a))) (q (q (w 0xae4091816f05ba 0x220c442887701aa 0x2224048887f0022 0x3d5c43e40d5804a) (w 0x32cc77189de81ff 0x226425484c7098a 0x213c1f68f5710fa 0x193444480111106)) (q (w 0x94048887f1062 0x3fa088c0d510f6 0x4444181111cf6 0x94444809110fe) (w 0x154a06ac0d510f6 0x18d432480250022 0x2234345861f016e 0x3b8c73d40ff81aa)))) (q (q (q (w 0x3444086806a8223 0x192420c8b950222 0x1ae31a88890c3e 0x125c088c0fd0641) (w 0x24f46af843115e6 0x1c8c7cb85231562 0x9e44d187b9131e 0x1f6c064411781ca)) (q (w 0x22141d984c7022e 0x1ac43d863507da 0x4444185a51062 0xae409180ff1112) (w 0x2dc06a888d0d16 0x1ae012809110fe 0x1a2c07f859319f9 0x39ba064c0d5111a))) (q (q (w 0x215a035c0c900d6 0x1ac1c5841f098a 0x2dc00886351062 0x447ab888280d7) (w 0x24443f80251112 0xb52012c06b10fa 0x8444e0406b84ea 0x1bc070811c8123)) (q (w 0x3263008d58816f 0x24a06accd71255 0xe1438f8cbf05e6 0x2ec621807e81ff) (w 0x2d40298f9c822f 0x4e6068808914d2 0x22841a08cbf16c9 0x2a6a09fc08717f2))))))) (q (q (q (q (q (q (w 0x3d4091415b9606 0x106020812282bb 0x48a0c5c4bf1a5d 0x3d455e41b3850a) (w 0x7263008b9681eb 0x175a0f7c62d0bb5 0x3d7a0f9c5ad1152 0x54468e41f78d1e)) (q (w 0x8a64bf826914d2 0xdda121c3fd1e85 0x48a134caa107d2 0xb94091428585f2) (w 0xa7615181228513 0x48a078c0f10245 0xa8409140eb81d6 0xa863188122853f))) (q (q (w 0x48a151c62f0245 0x64c09142838506 0x65e0cb81228327 0xafa0ccc1990245) (w 0xa2c0cd42a98516 0x676145819c8337 0x48a15cc2fb0245 0xa2c06942bf8786)) (q (w 0xb065dd812281a7 0x48a161cba90245 0x2fcc09142c79766 0xb4e53b8122859b) (w 0x48a16ac28b0a69 0x344c09142df8baa 0xb96664812285c3 0x39da174c28b1ce9)))) (q (q (q (w 0x1f0c09142ef8516 0x1e145800685f3 0x156a17dc28b1d75 0x2f8409143058516) (w 0xc661458cfa862b 0x2b72178c2f10245 0xa2c64d431f8516 0xc964ed81228517)) (q (w 0x48a1b4ca3b0245 0x8d4091436b948e 0xdc66758122846b 0x48a176c2ed0245) (w 0x10e409143798fa2 0x3e607c812286fb 0x1d5a07ac0f50245 0x2342091c33b13ce))) (q (q (w 0x2a219dc8d90022 0x40471b40a982ae 0xe3674b8dda870f 0x193434083c11255) (w 0xf0e0bf829a8783 0xf3e6128f691381 0x21f41ee8e0b1041 0x1a5c15e84ef0ffa)) (q (w 0xf4600888e10b4a 0x14621e9c93d1c61 0x10fc6cd817d0c8e 0x232c665829301b2) (w 0x102e3108279127a 0x9e415882e303f9 0x105e2fb852483fb 0x2db42c386111515))))) (q (q (q (q (w 0x105c21744218a92 0xa5c38b8ee6882f 0x238c3948813052a 0x37ac110865f04f2) (w 0x108447385a510be 0x19cc2b68e3b11be 0x1a2c15e887d1c62 0x108e17b801111c2)) (q (w 0x33a4410880911b9 0x3f4080851d1396 0xbfc180883b01f6 0x217c4718a350562) (w 0x19cc2b682791156 0x378c465443385ee 0x10cc21180d901ca 0x37ac2c988e7185a))) (q (q (w 0x195c71d88df0842 0x217c33986710ada 0xaf443e81ab1c62 0x26f4345801111c2) (w 0x28e445c442185ee 0xb5403c88e70866 0x30b446f88dd1bd6 0x184c32b8e3b1a32)) (q (w 0x353467e8ef70ada 0x217c06c80e51196 0xaf443e81ab1c62 0x26f4345801111c2) (w 0x22e446e44238656 0x10c44658b7f00f2 0x239c2d285250bee 0x21f400888e105aa)))) (q (q (q (w 0x1d4439089970656 0x38c417b87250f76 0x238415e887d0356 0x3b2c46f84230022) (w 0x21f471882790846 0x44470832b057a 0x94403681fc8873 0x1c6437b81cb039a)) (q (w 0xb64180851d0536 0x3f451a88ab11c6 0x6ac21c82b10202 0x3b2c46f82d511ce) (w 0xcac71882790846 0xaf443e801111c2 0x7fc2198c2c80db 0x19c42ca86570cb2))) (q (q (w 0x239c0368d510ce6 0x26f4345885f05aa 0xcac2118ecb11be 0x6ac71882790872) (w 0x4447082bd10fa 0x1c6437b869e80db 0xb56180851c8397 0x1b439089d10841)) (q (w 0x72c03684208847 0xc0407e81010a3a 0x238c2118a350562 0x6ac71882791156) (w 0x4447082bd10fa 0xaf40e5887c80db 0x40416a801111c2 0x251451a82b101fa)))))) (q (q (q (q (q (w 0x9e445588e30e26 0xaf443e81ab1c62 0x3a72210c01111c2 0x21f478888e3044a) (w 0x1b44758421057a 0x17aa112ce3104f2 0x162c292897f0be2 0x17b42f785a30ada)) (q (w 0x1a540d5885f07ba 0x4447082bd10fa 0x239c2a4806d11d6 0x1c943dd8721129e) (w 0x1bf44d886688847 0xc5c38082d90ca2 0x162c292897f044e 0xe7c28c851709e2))) (q (q (w 0x1eec21183770656 0x1c84392894f0ea2 0x1b543e282251bba 0x238c0be81831732) (w 0x3c440d588ab10be 0x1e400888e10d2a 0x3c1c07e82bd10fa 0x9e403688eb0842)) (q (w 0x152431084fb1c62 0x31f2112c24911ce 0x1bc4070894513ba 0x894127869f052e) (w 0x108478888ab11c6 0x38c403688eb04f2 0x4447082bd10fa 0xfbc058422581fa)))) (q (q (q (w 0x31ec46e88210456 0x384089898d13e2 0xa4c14b88cb05b2 0x22ac471824f1562) (w 0x23ac13c84211e22 0x3f4473869500da 0x28d417f86f90d82 0x1e40e786f1128a)) (q (w 0x238415e887d0356 0x28d416a8e310022 0x8940e786f1128a 0x38c40d588ab11c6) (w 0x21f403c801111c2 0x152408080fd057a 0x38463d40b191ce 0xb8c16a8301052e))) (q (q (w 0x3f40d58279146a 0x14bc46542258202 0xc5c16c893d052a 0x1c9437b81cf0492) (w 0x183431d8171044a 0x238c31085490162 0x3c440d588ab10be 0x4447088e70d2a)) (q (w 0x3c1c15e887d00f2 0x9e403688eb0842 0x1dc437840b19c62 0x237c6d38af9049e) (w 0x21f413c8f110356 0x28ac0b883168457 0x18945ec883b0442 0x217c471898d11ba))))) (q (q (q (q (w 0x239c2a486951e22 0x1c9437b81cf0492 0x1b446f288cb00f2 0x6ac13c82b10e4e) (w 0x23ac210822b0162 0x38c400888e100da 0xa52149c2bd10fa 0xa4408e42d58a5e)) (q (w 0x1884306863b05aa 0x1e439286f70d3e 0x1c9c3688de51196 0x2c40d582790562) (w 0x1b447584210456 0x21f4718801111c2 0xd5c53842d5857a 0x20ec38684230d42))) (q (q (w 0x47431280db04ae 0x263414988dd03d2 0x60c12488cb05aa 0x1b4434f81cf1bca) (w 0x1c9439386f70ea2 0x8ac2a480b10562 0x22ac473869500f2 0x3c4400888e10356)) (q (w 0x1b447582790842 0x2c671882bd10fa 0x22e4148832b0815 0x1c9437b87510d3e) (w 0x7a603c801111c2 0x238c0f482250561 0x108478881ab1156 0x38c413c806d11d6)))) (q (q (q (w 0x21f400888e10162 0x16a469c422b857a 0x95e72b87011636 0x2e64143c2870561) (w 0xa5c16d818304ae 0x23741f6822b1996 0x22ac471847300f2 0x3c4400888e10356)) (q (w 0x1b447582790842 0x2c471882bd10fa 0x1b440f4811c8457 0x6ac13c82b10e4e) (w 0xa4e03c801111c2 0xa4c46e8c5b19a1 0x2c403688eb0842 0xac439488130456))) (q (q (w 0x21f40d58e3104f2 0xa4e00888e1057a 0xb6c0c18b9904ad 0x3c440d58ccb052e) (w 0x89216ac3ed04f2 0x22ac47182d503d2 0x21f4788801111c2 0x1b44758421057a)) (q (w 0xa4c0588e3104f2 0x12a41e8801483d3 0x1a5c66884bd1aba 0x2bd43d081e911ba) (w 0x8ac1498f0719be 0x1884058806d11d6 0x5ac1f8825683d3 0xb5436e8e57162e)))))))) (q (q (q (q (q (q (q (w 0x9e478881ab1732 0x2ac40c182db01ca 0xf4c0d582790916 0x22ac47181e91196) (w 0xaf443e801111c2 0x38c403688eb0842 0x38477c40b18162 0x1bc44a2822483d3)) (q (w 0x22ac4718115039a 0x444708f110356 0x23ac14b82bd10fa 0x38c413c842100da) (w 0x3a414988de80db 0x238455888cb00da 0xaf443e8e310022 0x2c46d3406d8842))) (q (q (w 0x1b671882bd00da 0x5fc51a830103f9 0x1bdc34f80b18306 0x7f63898719128a) (w 0x89619d818d11c1 0x8ae14182890539 0x106412bc62d1f05 0x380c730428988da)) (q (w 0x1e4a149c56f0aee 0x23cc22942d5990e 0xf464b7893f1ac6 0xbdc1e9c68f1375) (w 0x10860c688a48817 0x7c44158bbd178d 0x265c53c890283e3 0x27444cb8a008847)))) (q (q (q (w 0x10e603688e88867 0x1c9431e87bb1c45 0x2dca226c1ab1bba 0x22d4726445781f6) (w 0x17e46c487de88b3 0xa6c14a817f0306 0x11861268e8688bf 0x119620e841b1439)) (q (w 0x269a0ddc1bb1d5d 0x333a23ac93f12de 0x94c1f985d91772 0x32740338e3e890b) (w 0x12c42d289a680cf 0x269a245c93f12de 0x12464b7893f0962 0x222a255c1970539))) (q (q (w 0x19dc15c4025804a 0x19fc71e85f505b2 0x21c0788148895f 0x13b61f085ce8993) (w 0xd92166c1990599 0x18d4238805f0a12 0x22a41118e2280bf 0x140613b829c8447)) (q (w 0x17e008838b00bd 0x1cda281ce2b1931 0x40416282b3035e 0x1b4c4cb8022835f) (w 0x17cc69f85228047 0x196407c42c58b4a 0x39e07381228a13 0x2712091c6610869))))) (q (q (q (q (w 0x1a446ae400b8016 0x149e2618ac88a47 0xf747598ead1975 0x212464988ad123a) (w 0x23a40828007121a 0x1a441c5838110de 0x148e291847308da 0x9229acca911d1)) (q (w 0x1b429fc2bd1962 0x33ca2a1c52314ea 0x33422a3c2ff01f6 0x2ac22a6c471097e) (w 0xc1c12345558162 0xbdc6f58a9304b2 0x21bc27583cd0796 0x153415486911092))) (q (q (w 0x240a1e6c543097e 0x148c1e68cc70a9a 0x442a688e0879b 0x1ac46a04543831a) (w 0x14c429b897f0b7a 0xaa443a854112f2 0x13dc31b835b1092 0x29d44378903121a)) (q (w 0x1a441e6833b0a86 0x3ec56c43cd8a46 0x75448e882b18a6 0x756138826f03be) (w 0x22d474a8d791239 0x1b4407384311b6e 0x1c9c4e88997126e 0x39448a83b30e42)))) (q (q (q (w 0x181416540e78666 0x25ac07d846b0c26 0x1a44175831705fe 0xd6c0ea863701ce) (w 0xccc559802510de 0x29d446c84bf01ca 0x3b420efc3cd0a46 0x77c2de81b7060e)) (q (w 0x29d425f835b03aa 0x94424833301ca 0xf3429188d91566 0xc44109867283ab) (w 0xe043488e4b04e2 0x2364559802509f6 0x2fc20efc3cd0a46 0xf742b68377159a))) (q (q (w 0x78c03184eb0ce6 0x5f427d86910aa2 0xccc07284f31aca 0xc3418581d5121a) (w 0xab40d18ab3004a 0x39c0ef82ff04f2 0x29d425f83cd11b2 0x29d425f8e950a46)) (q (w 0xaf401240e78a46 0x151a0efcab303ab 0x2cb407486b308e2 0x20e415e84fb004a) (w 0xf3407381df0676 0x21aa073c5230d22 0x39b2069cd0501a6 0xcea165c7e70022)))))) (q (q (q (q (q (w 0xc12188c18d1962 0x184430986571dc6 0xa3c2c389eb1d82 0x39c21c80250622) (w 0x21bc6498848860b 0xc1415e8a750623 0x21bc4bf8e4a860b 0x9c415443cd83ee)) (q (w 0x30c21e6c849079a 0x13bc1fd8cc11566 0x372c54b8095004a 0xf3430f847119f2) (w 0x2560738691060a 0x23a414782631681 0x164c32c872d08e6 0x5dc33986711aa2))) (q (q (w 0x1a4417a8629012a 0x35bc288426385ee 0x254073869104c6 0x2d5c4ff817a84c7) (w 0x39c348826308da 0xd944be417b812a 0x2cf418f80090016 0x25a42c984ef074a)) (q (w 0xaf432485110aa6 0x187c31a84711b96 0x39c34888490022 0x142c0f1400b812a) (w 0x65403e80d30346 0x3ec5e8845d0562 0xaa43898165128a 0xbac4bf893d013a)))) (q (q (q (w 0x19c46cc866d05b2 0x13a446c82790c4e 0x13ac2038b350cae 0x1304348817b0b1a) (w 0x39c2888d05026a 0x34e04a81770016 0x2d4029807d071d 0x84c0a6815108d6)) (q (w 0x4d459a841f1aaa 0x3a72099c13302ee 0x59407d896b005e 0x227c110809d0e42) (w 0x19cc16c82eb0616 0x940ba81890266 0x1fbc55983330bfe 0x341432b80d31206))) (q (q (w 0x5dc13c8511080e 0x130434884eb122a 0x16340bd88d901ca 0xbe00580e7012a) (w 0x13ac01783a71c3d 0x2e348800b0982 0x10e2017ceb90ce5 0x29d204ac00b031a)) (q (w 0xcec6588025057a 0x5ec00580951196 0x34e15b8024812b 0x39e04a8e3111b1) (w 0xb92099c3cb1545 0x39e07380950d22 0x11aa09ac095056d 0x3c43f383c717a2))))) (q (q (q (q (w 0xbc27586090c26 0x130415f82f905c2 0x38c417b86911092 0x6ac438811c805f) (w 0x14ec23585bf01f6 0x94c27583cb078e 0x2a4c288891d097e 0x3c742c986090c26)) (q (w 0xafc1708deb05be 0x21bc17b86911c3e 0x9404a8e3100f2 0x38c4415802f026a) (w 0x24a0a6c095026a 0x387c1d7821d059a 0x1a440a680d906e2 0xbe04a8135005e))) (q (q (w 0xc243f382411e19 0x3acc27584c1097e 0x272c32b8659061a 0xbdc34882bf0ce6) (w 0xbc718886f1386 0x38c453a402f812a 0x2540738425005e 0x2566aa8146805f)) (q (w 0x25144b7822d1469 0x376421040e78606 0x4fe079813e826b 0x5361c58385080d) (w 0x60c22f8a911b49 0xa6c2fc827b04fa 0x40434e4151852a 0x2c5434f417781fa)))) (q (q (q (w 0x2824530417b80f2 0x84e40386808307 0xcea0c9c1930049 0x2c8c33d421d9eae) (w 0xa62116c5a51c02 0x28dc3c242418a5e 0x131c2628db284c7 0x9ae135821e84fb)) (q (w 0x37243be850312b5 0x1f5c4a789dd12de 0x173c25084990fb2 0x19342b784f31906) (w 0x320a147c5a507da 0x25aa14cc5750942 0x3ac0a2429b986e 0x72433a42b78252))) (q (q (w 0xb362a5899a857f 0x3a4765811515a5 0x1e14061818504f2 0x2a5c0fd834a81d3) (w 0xc8c3ce88c50022 0x219400888c483f7 0x1e8419180251962 0x7ee01781fa85bf)) (q (w 0xb863ce85491189 0x23120fdc1fb05bd 0x7ee0fd82df857a 0xbae3108aff068d) (w 0xb3a17ac5c30bc9 0x9217cc79d0a9e 0x1e9419582f901d2 0xd2c00887a303f6))))))) (q (q (q (q (q (q (w 0x3a619187a110de 0x3a40088cb10f45 0xc8c43781d5118a 0x3a4175832281d3) (w 0x32c416787a083f7 0x1e742a482bd004a 0x7ec07480110f46 0x3a6074879d0a92)) (q (w 0x23120fdc9b90291 0xf6408b40e981d2 0x231208bc79d07f2 0xfe408b85ed0c8e) (w 0x3bdc39686570726 0x3a413a82f710a2 0x45e42d879d0d1e 0x15b406c8e5d199d))) (q (q (w 0x1e141728cfd1bc6 0x1e7434780e9167e 0x9442d802f0f4a 0x1e4416f81170036) (w 0x5e42b380c2822f 0xaf616f802482f3 0x1e1408b842102f2 0xbc3d280e9167e)) (q (w 0x324c41741178f22 0x5e63c8879d022e 0x1e12166c2cd0631 0x1e743f382cd03be) (w 0x5e43c380e90652 0xe241c18791071e 0x1540544117822e 0x2a626384f880ab)))) (q (q (q (w 0x362a0efc4c104f9 0xe040f7427d81e6 0x1ae1ff806a83df 0x2582166c2fd1851) (w 0x83421042df8b72 0xbae150837c841b 0x2e1217cc55d11fd 0xc743a443058b62)) (q (w 0xc2e2af87cc8613 0x4f218cc55d1849 0x89c111413d8342 0x89e2d68bfa8447) (w 0xd72149c55d0525 0xc4c1dc431d8146 0xc8e32f8854863f 0x921a3c54f0049))) (q (q (w 0x99c012426584ca 0x96612c802484cf 0x92137c26f0049 0x152c012427184e2) (w 0xd762a080248697 0x921b8c5450049 0x1f4012427384e6 0x1ee03d802480fb)) (q (w 0x920f0c1e10049 0x6dc01241db83b6 0x6e60dc8024836f 0x920c8c1910049) (w 0x75c0124195832a 0x74e0e9802483af 0x920eec1dd0049 0x78c01241d983b2))))) (q (q (q (q (w 0x6f60e081bc804b 0x66a0cfc1c1033d 0x7040ce419b8382 0x2060e08080833b) (w 0x155a0f1c1c10ab1 0x7042a9437d8382 0x1fe0e0807e8707 0x120e0c1c10551)) (q (w 0x2fd406a400581fa 0xaa62e287f481ab 0x1e1c0c680c301a5 0x45e08b879102f2) (w 0x1e4408b802f0f49 0x1e742058790822f 0x64c28c4117822e 0x25fc2ef41798546))) (q (q (w 0xaf40cd8e30831b 0x188454585190432 0xb840748329118a 0x146410c819a8327) (w 0x1e1210cc6211516 0x8620c9cab30326 0x48c44f42198a92 0x265c07283331ed6)) (q (w 0x64c0ea4123926e 0xd1c1674193918a 0xaf63ce81930f0e 0xaf410c8eed0f09) (w 0x4472187a301b2 0x1e1c19480e90f3a 0x11c46a41938326 0x2be47b48dd1049e)))) (q (q (q (w 0x2312023c079030a 0x41c46242bd8326 0x3a427e8d5d08ca 0x2312083c79d0d32) (w 0x146a083c10708e6 0xd4c2b542cf8c5a 0x98a170c0110f46 0x27c416c81d50432)) (q (w 0x3204495801b05fe 0x24fc52087931022 0x3a408b84b105c2 0x1e8c3ce86950652) (w 0x231415e87a10022 0x1e1200dc1070f4a 0x23140ea82191566 0x3a43ce801b0f0e))) (q (q (w 0x6e4628e310652 0x3682074c0350191 0x12e0258353016e 0x38408e8021052d) (w 0x2de150829c8043 0x41e6d18f990d51 0x58a08bc6571811 0x7cc4e04219813a)) (q (w 0x193425084b3099e 0x20443de81c483e7 0x54007801a838b 0x11c40c5400f8032) (w 0x162419f8516802b 0x55620c81548033 0x18c756826f0179 0xa5c38d86d1023a)))))) (q (q (q (q (q (w 0x17ba0c5c279020a 0x98e13886990696 0x1efc35b80d91369 0xaf627888e9021e) (w 0x1eec4a7880f1da5 0x169425b84b50f6e 0x2484326859d021e 0x243446189150d22)) (q (w 0x3ab458f42e189e2 0xaf46cd43299056 0xe141c08a73057b 0xcfc3168155121a) (w 0xebc1d48263123a 0x55415e438988e6 0x98c48e833f0c5a 0xaf623983af0752))) (q (q (w 0x243415e81db059d 0xe2423983af067e 0x203c62d84ea83b7 0x43c59e87bb1242) (w 0x5f428d84f105c2 0xea4131891d03b6 0x23a44868395075e 0x11cc19f862d02aa)) (q (w 0x1ec3d3801a821f 0x9bc1fe80bd00fa 0x32ea0edc33f0c5a 0x20ac1f8890d020a) (w 0x162413142bd9d5a 0x43c069426387f6 0xaf2087c33f0762 0x23a41c2810f1d66)))) (q (q (q (w 0x247419f862d02aa 0xaf2087c47304c6 0x43c2c9876303b6 0x5544748263123a) (w 0x43e239833f0c5a 0x43a0edc89d1135 0x554474890d1962 0x43e239833f0c5a)) (q (w 0x364a15ec5a709d9 0xd3429d85a30e2e 0x18342068451089e 0x27442442e18346) (w 0x2e212ec25d0172 0x3d2026c0bd009a 0xb3c3b1825d10de 0x20ac1fe802f09ee))) (q (q (w 0x7bc48e87dd0552 0x1b3c3a886f7070a 0x23a40878105023e 0x1e419f862d02aa) (w 0x93417040f588e6 0x29440e6844504a2 0xe5407a817d053e 0x247427b88c3122a)) (q (w 0x25bc49f838503de 0x47c36786f70d92 0x554474810f020a 0x11cc03c833f0c5a) (w 0x2514067801e81eb 0x47c36586c913a2 0x1e44748915020a 0x23a407a80071242))))) (q (q (q (q (w 0x43c19f862d02aa 0x3ab464240cf88e6 0x257c0a481db05b2 0x364222841d064e) (w 0x1d8c0be81950316 0x3ce40bc85190b26 0xe04067835d14e6 0x18b40aa88e910de)) (q (w 0xe140f78473067e 0x2e82067c10f09ee 0x14dc3a0834d067a 0xc9c01f81b90d56) (w 0x1114306840d083a 0x36408c80e101b6 0x23a4437818b084a 0x1d8c0be81951186))) (q (q (w 0x3ce40bc85190b26 0xe541c0835d14e6 0x7bc316833f09f6 0xf207ac4f7070a) (w 0x7a08cc08101e6 0x1bcc37889d1049e 0x146c129817d03a2 0xe1475983a71056)) (q (w 0x66a0bcc079122a 0x146c1d882170066 0x59c01b8ef28067 0x59e316850f0336) (w 0x30bc515889d18dd 0x21bc08c80f31e5e 0x2dd208cc76308e6 0x20ac12983f10c9a)))) (q (q (q (w 0xc9c16c895f03b6 0x21bc2228149083a 0x1d8c2b68921123a 0x274411e801e8317) (w 0x36467786cb0d92 0x165c0b381190316 0x1c49081790066 0x13dc47489150702)) (q (w 0x3d41c281ef123a 0x18b40aa810f019e 0x522019c473067e 0x1d8c08cc15d05a2) (w 0xcc1c281ef0b26 0xc7a34167821e 0x32e41108d6b0e06 0x29b40ff825b015e))) (q (q (w 0x1be407c893f0d82 0xfc471a88490de2 0x22c064882b04a6 0x13ec212839502ba) (w 0x2474461886f122a 0x3d403c838503de 0xcc0828369019e 0x5f4239815511d2)) (q (w 0x43c27b862d0a36 0xcfc0b383b1010a 0xc1d481188007 0xac03f40038066) (w 0x2be2608ef48067 0x13dc1ae8b010481 0x1994481856d0c5a 0x5ca064c64d0e5e))))))))) (q (q (q (q (q (q (q (q (w 0x10341a4898909f6 0x216438083ad006a 0xd616c82db0292 0x11602280490239) (w 0xd7427b81950e29 0x321c337867a8093 0x169447888af13ba 0x173c1db8de8819f)) (q (w 0x2b5c76b86610162 0x1c4c3eb877d127a 0x128c24d80cf0ff2 0x9e40d588f1115e) (w 0x1134180864d1a76 0xd3411640cf8b4a 0x17f408684a908ce 0x2c2207ac4190c6a))) (q (q (w 0xb144c4410f868a 0x17a208cc9dd12de 0xcfc73d4167869a 0x3cc20bcc83d03be) (w 0x83c1da418b898e 0x37cc71d822f039a 0x7460d58185146e 0x8b623180d102c9)) (q (w 0x13e02780531949 0x4a40958b430035 0x31c2029c16102ca 0x624282422f80f6) (w 0xb742be8b2b0afa 0x93e1e38f6c8483 0x17ba0cdc03b0335 0x9761a5858b04ce)))) (q (q (q (w 0x243c46d828b02f5 0xb1673c88da84cf 0x243a167cab31201 0x3b7400742e19962) (w 0x11b45aa8e13064f 0x3c6c261800e86d3 0x6dc16f8d468713 0xb7e27b83710b72)) (q (w 0xe2e0c8858b1435 0xb7e13882df12c9 0x6440448265043d 0xe4e0c88514871f) (w 0x2ec045809b0a21 0xfdc288409b809a 0x3a04dc09b07fa 0x16541c743a9813e))) (q (q (w 0x87c1d38402871f 0xe9e04480bd18c6 0x1821d7c3330911 0xd840dc807b021a) (w 0x1961aa806480c3 0x3b0a1d8ce090f91 0xed66f28b1b01fa 0x37941da8b991cad)) (q (w 0x285c14e43b58196 0xa1425543b781e2 0xa0c4fd42858546 0x65c2ca8ada8773) (w 0xf846d643cd8572 0x4543728d8087b3 0x3c4208acc0502ee 0xb6c5e7440384f2))))) (q (q (q (q (w 0x114617c8662888b 0x1e7209dc10d0275 0x8ba22ec07b00fa 0x4fc007801b0116) (w 0x34009801a88bf 0x353c1b2400d802e 0x3cc450401381a2 0x79418c8dc8802f)) (q (w 0x43e316810e83cb 0x2ea1b2cee316cd 0x392205dc36f0752 0xfe400743a98d1e) (w 0x9ce139836f0176 0x9cc0ec82cd12fd 0x3413784830752 0x9ac4dc8516859b))) (q (q (w 0x20921b7c58b0322 0x4ac1eb43a99566 0x120c4288d9d001e 0xbe21ebc00d05ee) (w 0x36c2232cf111c22 0xa5a233c5ad049a 0xec2244c2951dd2 0x25bc25743b19c1e)) (q (w 0x1e7c3c9856d0d6e 0x12cc1f184dd1582 0x1d5c5cc43e38b4a 0x9e436986b719b2) (w 0xfbc61a44ab81ca 0x262a257c82b1d5a 0x1745cc44ed868e 0x61c0f787e689f3)))) (q (q (q (w 0x140e2638f5a89fb 0x144a282c1290035 0xaec3088cdd0336 0x1a1c30f85490b0e) (w 0xaee17e838e8337 0x117400d8037074d 0x3a040a3822f0252 0x22413282fd03da)) (q (w 0x98417a41ed801a 0x9961ff808b0b12 0x2a1c4db83e11bbd 0xff400742f58b4a) (w 0x2de401242fd87ee 0x21c00d438f832a 0x26e22e8c630136 0x26c05e808b001d))) (q (q (w 0x28ba04dc45d1d66 0x142e20f8e0d0c12 0x15b419d8e3b12ed 0x197c2e28d0918ae) (w 0x143e4c5854909da 0x2acc41f885102b1 0x262c2a484ed0a1e 0x243c4f1890482b3)) (q (w 0x20941f78e6889db 0x3b2c6f78e688a1f 0x143e31a80110a1e 0x36ec33f856511f5) (w 0x1adc4b7823d0806 0x13541b687550e96 0x32c00882790a1e 0x278c476436d8c9a)))))) (q (q (q (q (q (w 0xd34276836d11de 0x1ac40d810d194a 0x1a5452c8349068e 0x3640c9804f0672) (w 0x33543118cdf0656 0x4420c8e7b10da 0x752027c4a90c6a 0xcec19c88cf0412)) (q (w 0x5642e28635009e 0xb1424f8bd6809f 0x109419c81d50327 0x13e31a8159009e) (w 0xf241ea86470d69 0x97c4288117001e 0x1a3c006861f17fa 0x92c5d84159809e))) (q (q (w 0x36d43cf80e11732 0xf740b48c8118a2 0x1624132842d103e 0x13142638301001e) (w 0x9e40d588391426 0x1a5425480110a92 0x193403c88a711a6 0x253c023424b91b6)) (q (w 0x36c37d86b7126e 0x36d43cf879501c2 0x11e1f78c8118a2 0x92c12fc209119d) (w 0x92e23785c50676 0x33141d2836304cd 0x3c2c48265085a 0x152442584c5098e)))) (q (q (q (w 0x44125849f058a 0x2ac2125c69508de 0xe9428b817d0396 0x77c2638589085a) (w 0x2acc4768549107a 0x4412588ef119a 0x13c23781590d2a 0x97c19d404f83aa)) (q (w 0x25fc35141598b8a 0x20fa0e5c00d03ee 0x66c30f81cb1566 0x66c0ac81d503ee) (w 0x13c44c81f703aa 0x6ac0fe4159801a 0x2c450788688337 0x9e411e82971382))) (q (q (w 0x100c3268d3b0356 0x1994434831883fb 0x1c84394894f1026 0xc5c16c8a250162) (w 0x100c0fe80d916d6 0x6ac41c81710336 0x171400884fb0a92 0x193445388d30d2a)) (q (w 0x128424c825f001a 0x171446d833b119a 0x1c941248c0c8497 0x5c412fc0b1062e) (w 0x212c132cad705b2 0x6ac0cd829500f2 0xa2c48c890f04f2 0x99e00680cb093e))))) (q (q (q (q (w 0x66c41e82651279 0x23bc03c82790356 0x1524065826711e2 0x64c00686950022) (w 0x48c36541938496 0x64c0ea424b8242 0x34027889902b2 0x29642868c56809f)) (q (w 0x56673d868b19fa 0x64e0e28a6d1559 0x66c22683030911 0x31c6c6426584f2) (w 0x125c32f83e3182a 0x31e1f685a5093a 0x115a0e2c7530389 0x207c2e98cb3046e))) (q (q (w 0x272c325856d062e 0x37ac3388673060e 0xfb441c800d05ee 0x4419d88d716de) (w 0xa5a133c68b0c3e 0x6ac0cd830704be 0x1e417b8deb04f2 0x34065890b1222)) (q (w 0x39a42688cb284bf 0x272c24283ed104e 0xc1c309864b0ada 0xbdc6f586710ce6) (w 0x18d4345861f0022 0x1a2c008825f001a 0x113411084888517 0x16946f582790336)))) (q (q (q (w 0xa2c42388411086 0x1a2c32f80110196 0x97a145c00d01ca 0xf6a12fc68b0022) (w 0x20c263816508b6 0x272c00782370472 0x19cc1838593062e 0x3417b81171bd6)) (q (w 0x8de345861f022f 0x210c65984d1018d 0x15b406583ed1082 0xbdc33886730c96) (w 0x13ec345861f0022 0x99c1458237108e 0x8de0ea804f02b2 0x233c71d8d53146d))) (q (q (w 0xbfc22642398676 0xea447d89cb0b4a 0xb3c242800d1566 0x39417b86730ada) (w 0x1a2c30f80110472 0x84e2d282128473 0x56411b823903a9 0x287c5a64237809e)) (q (w 0x113466b825102fe 0x2bda11cc5a50356 0x7fc4bf8de5014a 0x1654368800f03be) (w 0x1c9c32b86590b26 0xb6405886710ce6 0x66c49e8ab1107a 0x23c4345861f0356))))))) (q (q (q (q (q (q (w 0x4447788cd115e 0x3bb447640a5801a 0xba400888ef014a 0x56411b81d5119a) (w 0x12640cd81fc814b 0x32c42588430942 0x2102058c5031082 0x82448041598326)) (q (w 0x3d441f41df9216 0x11bc13c8ecb120a 0x23ec13c8d0c81eb 0x2c40ef80f5121e) (w 0x39ec19588990022 0x34436848d01b2 0x23b2058c04f014a 0x386c47a8dcd02f2))) (q (q (w 0x29400880b111de 0x3402788990952 0x127c46b40b183aa 0x127c46840f5923e) (w 0x234c11c41df921e 0xc0424f84a11bbe 0x8de2d2844d0606 0x236c48c80e50911)) (q (w 0x7a44698c7a8473 0x3f411c849f0806 0x321c6f4871312ae 0xc0c18081ab04f2) (w 0x3632133c5a5089a 0x39438c87dd1dda 0x8dc46d8239093a 0x99c25684cf0966)))) (q (q (q (w 0x32c13c844d0606 0x77e00881df0b4a 0x1e7c18186b70911 0x3be13c84dd01de) (w 0x1f7411987170761 0x1c644a289dd12de 0x2702119c5a50e26 0x8de665823d05ba)) (q (w 0x1f7438b8e0f03e5 0x8dc389871912de 0x9e42d28c8f1c7e 0x193469d84d1099e) (w 0x12cc25684a106fe 0x3d40ef81d483e7 0x77e16e83c281eb 0x444778449019d))) (q (q (w 0x9540568374819f 0x1c2c1f08351078a 0x169417a86a71382 0x38044068a09101e) (w 0x1df458687fa815b 0x33c0ea42398aee 0x8f405640cf91ea 0x380440986b70472)) (q (w 0x375a056c64d0b4a 0x34ec056423980ea 0x33c70d40ad8c9a 0x29405880f5119a) (w 0x2960e0804f809e 0xc5a058c13b0035 0x96442480cf860e 0x3d600682f71bd6))))) (q (q (q (q (w 0x53c25684b31875 0x53e2d28d8f09e6 0x18467684a9095d 0x230c48a814f121a) (w 0x8ba0a7c419084a 0x53c0b4882b177a 0xfb40a4848d1092 0x240c32586090ada)) (q (w 0x18a432f8d55123a 0x3bdc32c8cfd05ee 0x6a07ac0f50622 0x1b1a0a7c48d1142) (w 0x12b4259813b0db6 0x109446189150952 0x3ccc22f42598832 0x9bc22e81ed12fe))) (q (q (w 0xbdc54784830c52 0xc743f34267801a 0x9643638637072a 0x245425484ad0966) (w 0x12ba12cc4251186 0x20ac041825902d2 0x197c47b810d04ce 0x2fe2041c4830c52)) (q (w 0x966246801b1c42 0x18a417b8a8f0106 0x23dc07a868f1092 0xa6014833c8107) (w 0x20e02780a50105 0x743a38acb1d35 0x30ac6278c150dd2 0x3424e84a90966)))) (q (q (q (w 0x1e7c6908c14814b 0x29407784dd0b56 0x230c48a80c7121a 0x189c27d80e50cbe) (w 0x29648e83ed1092 0x32cc386873b0741 0x389c4f4865504aa 0x1ed2063c5a50912)) (q (w 0x82c06383030362 0x2434119893d1562 0x9e407288c3122a 0x1f9c0ec8a30818f) (w 0x27412385bd0476 0xaec4bf826f036e 0x3d600684f706ba 0x3a0474581d30071))) (q (q (w 0x18dc1ae84f701ea 0x13440b4882b018e 0x197c23d83ed014a 0x13ec48e849d092e) (w 0x236442484830c4e 0x3402788f70106 0x11641ab8682814b 0x245402e83331586)) (q (w 0x25433a40c79206 0x25632c812b1d06 0x12ac3aa8773018d 0x13442598c330e8a) (w 0x230c48a8449099e 0x31e13c8903093a 0x16ac3cf84ab0eb5 0x3d607280ef09ba)))))) (q (q (q (q (q (w 0x335c38882551b5d 0x6c624e8497182a 0xd4411d80630389 0x9bc2d281b10766) (w 0x11740458d668363 0x91c2de823b0fce 0x2740d8890d036e 0x2540c481ff0442)) (q (w 0x7b4199897f02ea 0x240c17b88c3122a 0x23dc48e83ed04f2 0x5a4006882b04de) (w 0x120c06383ed01ea 0x197c46189151092 0x2474072849d092e 0x29446c890311ee))) (q (q (w 0x13c0e0804f0106 0xbdc0c681ca8107 0x1a3c424800d03ee 0x582041c04f0106) (w 0x2560948a8f0342 0x33b4024814f17a2 0x29600684190c6e 0x376c5cc85731009)) (q (w 0x15bc038805d0386 0x7cc48680a51206 0x2474326849904f2 0x30cc25984d1099e) (w 0x230c2508c2b0dde 0x127c46c8849122a 0x6d449540718952 0x253c4b7877d133e)))) (q (q (q (w 0x31e32687950f26 0x131c262848d06c9 0x26fa052c0a500c2 0x3804056880d1412) (w 0xfb426e80a5121a 0x212424f88d90c5a 0x126406381371056 0x247448a88c30942)) (q (w 0x91c4b78640814b 0x1cbc04e81b70ff2 0x391416c8a2b0342 0x3d6006826f00c2) (w 0x240c07a828f1219 0x31c09b882b014a 0x128446189151092 0x247424f88d90932))) (q (q (w 0x252038c92100e2 0x1c204ac00d0216 0x13c47b80830382 0x33b4024801a80e3) (w 0x7e2052c4190c6e 0x38fc11b871b0da2 0x24346478d3b01eb 0x230c1bf864d014a)) (q (w 0x25fa052c279122a 0x3418f8317158a 0x252c16e8cd682eb 0x84479f4189984e) (w 0x1b244e8894f128a 0x36c3f6811f0d96 0x193402e8b990312 0x294481818d84f2))))) (q (q (q (q (w 0x12cc6198849012a 0x230c48a84a909a2 0x127c46c84990942 0xf7c4c28868814b) (w 0xdfc07a875a8363 0x19346478d3b0362 0x2f4402940f584f2 0x1244bf84c5036b)) (q (w 0x716006838b09fa 0x8641fc812d08bd 0x5c418b8a2b1c72 0x341a5862d04e2) (w 0xc4c79781b48397 0x24ac4e082ff0402 0x34461891517ee 0x253c0f28090836b))) (q (q (w 0x6d4409880b0d6e 0x9e432688c3122a 0x6c09687f68123 0xecc09f845f17a2) (w 0x171404a81cb0122 0x34ec31684fb04e2 0x24632681c5121a 0x140c2c483ff1e1d)) (q (w 0x5a44158091176a 0x24540e2890d01ea 0x1d6a048c8491186 0x2e6408f413f831a) (w 0x1438087ed031b 0x25bc073821117ee 0x1e4c36986b7129e 0xf7c26e879f0f2a)))) (q (q (q (w 0x193402e80f5027e 0x1f4720405d84f2 0x3d60068f2f010e 0x4a4547813d0285) (w 0x18fa09ec00d01da 0x1ac139897f176a 0x6c04c807b03e2 0x20ac07a8bd1027a)) (q (w 0x244481805d02d2 0x3446189151092 0x2461798cf680bb 0x248447b805d11b1) (w 0x127c24c84a1014a 0x270202ec8f71242 0x251411e81df05c6 0x48436586c913a2))) (q (q (w 0x6c03c803f1c7e 0x2454461837f002e 0x245409f40a5812a 0x212405289031186) (w 0x128425484d10966 0x29624f88d90932 0x30720dac63719d9 0x100c0fe81e90602)) (q (w 0x6ac0cd8d3b1426 0x6d20e2c2790c9a 0x72e20c84fd098a 0x341ff808b03b5) (w 0x72c0e2890c83a7 0x7164618915007e 0x3b404a850316cd 0x71600b81c50036)))))))) (q (q (q (q (q (w 0xf7c6da8c4d1419 0x2d820e5c079027e 0x68c7978a2b0342 0x72c0b480cd1056) (w 0x2454104890d0c6e 0x240c2e284191186 0x340798b6b038a 0x6d4104890c819b)) (q (w 0x171420c80cd0036 0x236405281c51206 0x3362508499093e 0x67401e8f930101) (w 0xd040a48a2b05e6 0xf600680f3011e 0x20ac0398169008d 0x2ed401e801b03a6))) (q (q (w 0x240c4618915019a 0x1c402e80a5038a 0x128424c849f11b2 0x13c47b80831242) (w 0x2ed41d682fa807b 0x183c30a86070c32 0x4c406b80950286 0xf4076810b0252)) (q (w 0x248424f88d90832 0x212402788f70106 0x38414b403d809e 0x1012014c33d0052) (w 0x87c00c83cb0112 0x162c0c8825d0bce 0x661a5827105e6 0x11e031806b1d59)))) (q (q (q (w 0x13e25d84bf0511 0x212461f8a2f1eed 0xcfc68784e50c6e 0x5c2208155091a) (w 0x5e23684190c5a 0x253c38e8dc903d5 0x173c3f187d90d6e 0x370c25285ab0f1a)) (q (w 0x9f4627405d8ade 0x11fc659890d165e 0x34236841908fa 0x334c0ad8f0280c7) (w 0x11b4273841901e6 0x30fc2858f7680e3 0xe540388c4f17a2 0x13340e1806300ba))) (q (q (w 0x109432688c3122a 0x15bc23684e707ba 0x3448e802f1242 0x139c00b89031092) (w 0xca202ecf7108da 0x864031c7190ea2 0xb6451581a1127a 0x3a6a040c00d0062)) (q (w 0x1c0435b80838dce 0x173c16d82dd0fc6 0x23e072864d024a 0x20cc49e8eb300c5) (w 0xd0c047856d0cc2 0xd44040812d196a 0x34ec05684b90766 0x230c48a84cd0b4a))))) (q (q (q (q (w 0x126c072891d0c9a 0x13ec01789210946 0x2600e80091092 0x6240b58075050d) (w 0x14dc5cc86e30346 0xecc1ad8e5906fe 0x9e4251849b01ca 0x3dcc04740638c6e)) (q (w 0x4940e182db05ba 0x4b41a185170ada 0x18c11f834d0102 0x243431b84f706ba) (w 0x112400e81950012 0x19344618915099a 0x3940178921123a 0x17442484fb11b2))) (q (q (w 0x57c068846a8013 0x107c517812d0c12 0xcd45048e1680c7 0x2062e7808f0fb6) (w 0x1c5c19480ab1bad 0x1c644b787510fba 0x204330893d0e26 0x34ec05684b906a2)) (q (w 0x193446189150b4a 0x206251849b01ca 0xe041ad8de11bd9 0x29a047c4f70c6e) (w 0x6c09480af0122 0xd74047823f06c2 0x204486863709ee 0x1334224800917a2)))) (q (q (w 0x236448e802f1242 0x3402e884909f6 0x58400e85048013 0x62403080fb1732) (w 0x1b8c056816b121a 0x39641bf84b90452 0xf741f883e11056 0x245426684490012)) (w 0x126c072891d1186 0x248402e88d90946 0xf40068849005e 0x13))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1031448024290336973),(2,262474118076961818845068394515),(3,139103723774005),(4,614090803484334197180440420392),(5,139103322169397),(6,163),(7,14631420108),(8,2040039),(9,8486502186286723874975),(10,1121528813467656399),(11,614090803484347711835801821393),(12,77380144817427269450833960),(13,9798992004),(15,1022631564349997881333666717737),(16,11364455386441161293829),(17,8783315832413866104264515744170004),(18,8560081975006121230376),(20,802278236434763903477767118898),(23,2072801),(24,12617728133),(25,81922811281449),(26,309063022870844905402972719125669138039375485179641900),(28,73753035317191154599231637),(30,123159731478581),(32,123709488275508),(33,8412652158497456267406),(34,153936392781831),(35,136355616759817),(36,1040457422299242536),(37,46524744597915008057069830326653730834),(38,936845489248239751),(39,1031448024693006549),(41,67102393526068135846920324),(42,113262516691087),(43,4612194981816908365884),(44,9076798002144061153427),(45,4612194981816639873109),(46,74962256266690517369856053),(47,136904298946775),(48,8523364123394603802664),(49,69521536662593875073032342),(50,1477242806023102471),(51,123622995624126565484666912),(53,132504909652104),(54,16711860310),(56,594279229125658614601262293125),(61,79723788034088),(62,79723788017704),(63,75325540171817),(65,119997251241508046211710980),(72,11611095185),(75,37783101304554911745613865),(77,614090803336742208755335307304),(80,37783101291041914310328400),(83,67102983763327300746215558),(84,972895730904850567),(88,609133602644441528596545290372),(91,7859159749997756579892),(93,72845824349043035328356488),(95,6247229771624680442372104535457796),(96,68725584355413),(97,1026874047126208553),(98,138555177050236),(99,7160000109254926541966853192302645),(100,34714098538968011848778456797837525861599143149608),(101,67),(103,1153024870512451743),(105,426024),(106,945823972414286739894553821228),(111,4169401060402500108305),(115,227057338851375),(116,1130520614391619717),(117,10000425012),(119,2515291169701563227750258744492052),(120,10000310324),(122,959354141536198696),(123,162730942472228),(124,137451504132148),(127,986375739501838468),(129,1022572326136232493918474911748),(131,122416283436329225825599492),(132,1396163716596441095),(135,8449581681490282053765),(136,32039855016569794759680006),(138,732890728837639915922471968789),(139,5192923329948036496044830062469279),(140,8377244298097395200828419550756914),(145,15385147564058814881845),(146,4612235516959581970452),(147,70126220897272134661693519),(153,9076843046387410673871),(154,6510272597),(155,1585329197751713809),(156,1035937327514755217),(157,74357129229057803783757959),(158,959354141871857809),(159,2535563674273485014136896212082720),(165,53198602825800088426741896),(166,131956093886608),(167,8855468597907047989382),(168,487335527000796358573901588477979444715540),(172,69519064307928560279535657),(174,14295408692),(179,1121514519010205767),(182,1540284404982276118),(183,563003285440004149),(184,633898146455071686178555314335),(185,218259904036963),(186,42540407629094653310382281166354022533),(187,213859440975876),(188,75264081888725351607738464),(189,463893304023711764),(193,231452566913065),(195,1085494519158989007),(197,7933032301282249064593),(198,14647975838707078987780),(199,10773348927599370608644),(200,125905692565544),(201,4169428084752600580137),(203,125905692565556),(204,125905155432500),(205,11400565275742282620969),(207,1026915284114505769),(208,105016045355167),(214,13208332681418425835527),(215,93695662009134102956310535),(216,4501469478079372582944),(217,12013690932),(218,8523395679382683246727),(219,127005338427432),(220,127004801294376),(221,74357830281905344559308935),(222,95668719894569),(223,126455515504774),(224,16643432489),(225,549501284194582575),(228,1130533264211607716),(232,277330609134629143886459945001),(233,1085480220809633927),(234,2039848),(235,11208302632),(238,128104178720808),(239,11363757328498583478292),(240,15637487656),(241,1117024664621449257),(244,1387137825644027909),(246,76473413536682110843232296),(247,8892371100950639321293),(248,1116987824874258448),(250,881451091072472774498098520085),(253,116561454530708),(255,102266259734690),(260,504459789892755497),(262,508960090045980725),(264,114859316620756203868667949),(265,4501514520123564228670),(266,9003042556542897725588),(268,8191210148874180313233),(269,73753035317191151981904020),(270,954825249919787092),(273,1720571877149515823),(274,1139537163924963430),(275,37783101327077308130410554),(276,936853736726454417),(277,1098981124422664244),(278,69521425955105634350522518),(279,6493970066010503438376),(282,596759038729724023150615363636),(284,7464206541842064321420503518871561),(285,72543814246061062355009672),(286,1387177408666705940),(287,74357793388417197140459718),(288,4612235513113841410093),(289,8302016734450324480084),(293,309516143387825283422891442184),(295,9445818463005751959728),(299,8449590689239293116622),(300,73753330402038790732529798),(301,188022595969046),(303,5132066196407435238432980756406292),(304,8892267488468435869836),(305,1085493419378843688),(306,307042379113987361152772153364),(307,5132043908650508557515676917571624),(308,114860054490519156277485576),(309,8892393596405767504012),(310,1085481871016599694),(311,11879456808),(312,16174686248),(321,12550823988),(322,1031422182813761588),(323,225200873566011400),(326,983018086854619087320589344772),(327,309519165886922851918857912373),(329,309519165997400627436425879556),(332,4612194981816639815757),(333,549490835746889750),(334,9002857882567748780084),(335,11074183220),(336,16443416628),(337,16443547700),(340,7464738912279247261020251908022289),(346,1950092726867640342),(347,103364764524596),(348,16980090932),(350,1657386792527913039),(351,76473561164708684857049252),(352,118208171499572),(353,118211795779636),(355,1026937827123232820),(356,29319919527918514005606420),(357,119860593524838),(358,9335137987015400890408),(360,1548340),(361,10335977524),(362,1589832797781737513),(363,138552828133500),(367,77380144826437215941050408),(368,1135033558256771113),(369,170427859460137),(370,140754468642868),(371,2535603289866157738297454758363158),(372,1008859098793811989),(373,71637304380335269904613428),(374,1153025969822507060),(375,1080925488924762133),(376,1080994216388567092),(380,33853944789819433645621292),(382,123709689569425),(386,67077122334767),(388,30830781623002576042762246),(389,277332120254960645426268094510),(391,117661570228358),(394,8707894651364685422644),(396,277331515718263861816842534956),(399,76171219011327288455700642),(400,32039855016569794759639046),(401,14020606490231889174650),(402,8707894651364148551732),(403,9445818456959176343758),(404,1477317026883969094),(420,125358017388676),(421,132506789388328),(428,12027736550504854511622),(430,128108608659496),(434,8449590688689537269908),(436,1153054010859249877),(437,131951395651636),(439,72846340952472484526268456),(440,132506789404712),(444,1085494519158644788),(446,1117024664621465641),(447,15053020595190753755202),(449,1080992019110461481),(451,153934379515911),(452,9445746398265492471967),(454,34897589233779443760299203435465136777009732010037),(455,604184865318429918685830357032),(456,116561924366485),(457,73753182904656193364795432),(459,99143871148965503038455812),(460,180326148710470),(461,114860939934234693262360653),(463,13429734148748914237484),(465,15827815377532200001548),(467,594278925639649451553334632584),(471,15385147569556373020725),(474,402940847949824619741194908413527404650500),(475,1098981675117879348),(476,74357940935341591244529716),(479,227056735150159),(480,7748189985644835847037650700091454),(486,9335083922380335226932),(487,3300662753995794406219167670608699959401611305),(488,15238055566997541543958),(489,139104396026044),(491,9335137987017481379990),(492,13577366650331360239657),(498,12986944728737727643665),(501,563001636306796566),(513,1387177408263987241),(516,1071984270166769830),(517,16980517093),(523,886467830881747137868582928404),(528,8322211925),(529,15385701575531854209044),(537,15384998935372755279892),(540,1753174),(543,118761551593620),(545,9003096602489420095684),(546,1711436584052023349),(547,1130537661385842836),(550,495452588020768809),(552,63140865403075183620079013154968158252),(558,1080944184649654312),(560,13577312601638340780073),(561,999917878962077846),(562,419248647505930095806747381927993737068585),(563,1657386791789256745),(564,3121521),(570,1860047125552488470),(577,139102919516319),(579,62128246087728),(580,762608544811195802385639653396),(581,15237519568273341603862),(582,131955690741894),(584,1860047125753815062),(585,76171403532808471092543643),(586,2150145885325135526058852599611396),(595,20605184100368234123130393486312914948),(604,262472306053458114634320543810),(612,103363824885812),(613,4259943248836475756883808318666123194986348588),(634,222108194734179),(636,119989614136321550739308567),(639,1076480171736342663),(640,9002857874870092857395),(641,8449613206687674048671),(643,68725987008574),(644,139100771573812),(648,131956026753228),(651,1062977070777794724),(654,6287809440369762416709180925820934),(659,1153045213557809297),(661,2548009),(662,153934379614215),(663,1098997070630109205),(666,12618689956779578343446),(668,1098998720098902164),(671,16710950999),(682,767615915556138682766101651494),(692,15237470023728966729732),(696,8276163990502839726534314276036674),(700,33854018585804027250196524),(716,1540401502701821959),(717,563003285574426677),(718,62129319952471),(720,138554371768461),(730,115465919339359775612452942),(736,131957436039342),(737,131407076245678),(744,940945655644529074519124312109),(766,1121518367436087431),(786,153938137628689),(798,549499634591449126),(799,999919526551478414),(801,477416199211614252),(828,360326455244259336),(834,37783101282031963524636692),(838,153941761490952),(847,162734633459748),(848,1769950938648330244),(851,1751958533056086060),(852,1823994134176776196),(854,15385147569556373020692),(855,3449113),(859,3547445),(861,3137889),(863,3481873),(872,3514649),(873,3547417),(880,1301598570319036460),(881,3350817),(883,3252517),(886,3252519),(890,1589832793620512785),(891,3481897),(893,3547433),(896,1783483730447679532),(898,1819512527466643500),(899,1842030525603495980),(900,14794766178158820032578),(906,8560320698775009263749),(907,25636487227),(911,120409141010580),(916,3547447),(917,14942340130748496445506),(919,1711436585461653564),(924,623995533130310267332200112324),(927,3252549),(936,3481929),(939,11363649242107861958661),(940,693278461854829523738739359776),(941,14610298737421724516418),(942,3579082725447983874068),(944,224307217989731),(945,138554573168781),(946,1878068121400131634),(947,1896082519909613618),(950,3579082725450399875080),(956,9076897086833086128283),(958,14020088513050473570349),(960,1945622115810689074),(967,113260906021007),(973,3514721),(974,131951194325124),(978,1008886589873487968),(981,1261061224729329681),(982,3449189),(986,508963389050437670),(988,3449191),(1006,3481969),(1010,1360499282686944387093446715847649129130197033),(1011,136354073264332),(1014,218257487446025),(1016,136904298971349),(1017,14648255077280829849604),(1038,6973432271944817221673),(1064,16980517069),(1065,193520556802127),(1068,972894631594786964),(1076,1720442134777831503),(1084,14094443002827449352254),(1091,180333262274601),(1095,8523368657784919023751),(1097,139104932995301),(1098,963825851366547497),(1100,1121518367436087458),(1104,1031442526463230085),(1105,15385147566807593812028),(1110,9445849982155896750239),(1114,32039670540121858879045636),(1117,1013428127954239647),(1118,9076798003793396162710),(1120,3394583752916426997780),(1122,136349240836228),(1123,131957436039359),(1124,3394583752916426981384),(1138,1531292598890307652),(1156,1261054626384470024),(1161,161084896190480),(1165,262472305868936625203332784144),(1169,132506252460240),(1170,1950085029682266120),(1171,2892057),(1172,3579091739244912443412),(1173,210015110283326),(1176,14021056788619625930829),(1177,1477232909949198377),(1178,210013029818430),(1179,3416421),(1181,108313439240333),(1182,169330495422517),(1183,3383639),(1184,126451421151299),(1186,3383607),(1188,154485544861718),(1189,279252316102770708),(1190,382840056743985174),(1191,3416445),(1192,56494339993990114379708428226505752596),(1193,37783433354953239219109968),(1194,37783433354953239219109920),(1195,1396172512890789910),(1197,1720443784716410942),(1198,1769950940997263366),(1203,14020088513050473963612),(1205,170428463489046),(1206,1531274456680013844),(1207,3383679),(1208,3137917),(1209,37783433377478385121067088),(1213,141303955292256),(1215,105014904504479),(1216,14056914439506230026321),(1217,37783433282871452972195881),(1220,1860053722890649650),(1225,3911146640622592794644),(1227,3416405),(1228,29319919527918515348176916),(1230,37782510914142569163390998),(1231,210015110414430),(1232,3394583760616229994504),(1233,3449173),(1237,1860034479557951510),(1238,29319845709414273399390228),(1239,210015110414398),(1243,4612194985664729186352),(1244,14228693133),(1248,262470492037476332793191841836),(1251,6530877072654057218190),(1253,77380587606820339515146385),(1254,454911396824817684),(1255,1139529467276443796),(1256,3416373),(1257,1121518367436087446),(1260,3514709),(1262,3383655),(1264,210013231210558),(1272,1153054008510218385),(1273,1391681012522254396),(1274,37783433282875301464145940),(1275,4612194980716792684626),(1278,309518258860444672981253660708),(1282,139103322226904),(1283,140750105337905),(1284,3449161),(1285,2892105),(1287,3137847),(1288,210560637878310),(1290,1585320401255964704),(1292,623995533130310267332200071364),(1296,4612122919274396909628),(1297,37783433305410893599178784),(1300,238047488974884),(1301,12685000866),(1302,1481734860644581396),(1303,1126023616599310495),(1307,463926290983329833),(1311,9003056068993060020293),(1312,3514711),(1314,1711436585461653596),(1316,153934379614230),(1317,13134568224770857803817),(1319,140749300031549),(1321,1585329197751697440),(1322,37783433305411993916112928),(1324,1153058409375523029),(1325,15089657353967874932752),(1326,1261037034869424133),(1327,180324605132841),(1328,180325276221481),(1330,3468379744108309430294),(1331,423386198426689574),(1334,3514697),(1335,74357719601440902302318798),(1336,180325276237865),(1345,1787965337157812228),(1347,4612194984565821653040),(1348,4612100396326377136148),(1350,58488567378209363114481932416573603872),(1351,117110606127251),(1352,2150190453584585897409895756611588),(1353,140750106255527),(1354,4501514520122959978537),(1355,1121528813736173783),(1359,999903583431549078),(1362,10810300992229699100713),(1363,93702598165043754723098630),(1365,180325276221445),(1366,1477242806694625321),(1368,169330495365156),(1369,55531041890345),(1371,37783433354950489835978772),(1372,15200680126069894455316),(1375,210015110283311),(1387,1387155418031472676),(1388,508944142764769297),(1395,3579082725447983857672),(1397,9335174032860555051224),(1399,1585335794821341216),(1402,125908578640005),(1411,1661854653530554376),(1416,1585329197751713884),(1417,9445818464106941358256),(1421,162730942472230),(1422,15237506057473788264470),(1424,1720442135448969310),(1427,228703787843592),(1428,187472101801992),(1434,102266460979345),(1435,34156213151733582917869606),(1437,16644563116),(1442,106696706560490017432797192),(1443,4612194981816907989030),(1445,1589837746255224926),(1447,15385134050510213914643),(1449,9445746394417134698655),(1451,1153045214363582679),(1453,9076870067985173766183),(1455,508966136084504593),(1463,1080990368634101844),(1464,1080981565830127687),(1467,4612194984565083340848),(1469,32038674262801896899411984),(1470,1477242804748034056),(1473,1873557925038669862),(1475,262463237744544753136515039236),(1476,71939277558301698171330705),(1478,8855473062466562695209),(1479,8855391997672062066729),(1481,9076798001589942640711),(1484,218257487486980),(1485,76473413554720152476942484),(1486,139105000063189),(1488,391858252256149512),(1489,140750106263615),(1490,1130522268155822230),(1491,1477236208819634217),(1495,112713163833498),(1498,1117015317564457119),(1502,136351925542928),(1503,11438305440071300743187),(1504,307042076661112988414421516332),(1505,20804255763),(1506,4169401061502011752465),(1508,235851082965012),(1510,208915598762076),(1512,1117010915759415428),(1514,20771337599840442171142085379954458628),(1516,33853833920188962826453008),(1518,508963389251969065),(1523,1396172515172589609),(1525,1126021967331893407),(1526,1261054627659644933),(1527,6896281739058667973788143892611076),(1531,25636356155),(1536,25389877416324768745963524),(1544,972895723387936791),(1548,1720442134375030846),(1549,103065538317132801738752078),(1551,8892262985418564313228),(1553,8892371093253319286929),(1557,14942340134597927993410),(1561,14610298741271156064322),(1564,1720443783642538031),(1567,74961370777932934717628548),(1569,936845489248256133),(1573,132503634845858),(1575,69823657410009289765150852),(1576,3579091732647238598664),(1579,1139547610224976085),(1585,932341889620869256),(1587,115154353777909426801123369),(1590,112712559526033),(1597,51509735027119074660946957828498800644),(1599,112710277824657),(1600,193520556818449),(1601,4612194984565821636688),(1605,1914091971422060592),(1607,56628204535815),(1608,1540298698834763798),(1609,1139543211171397791),(1615,9003096605238333579428),(1618,9076770979996407218326),(1623,6936846556150277352341345514569732),(1624,6912925737),(1625,4501514520123564343376),(1626,8855365009064680710278),(1627,999917878962077875),(1628,180327490813969),(1631,120407194763404),(1637,169328817643540),(1639,1261061224729313297),(1640,136904298971352),(1643,32039854985043497655459884),(1647,134154915848339),(1651,1153054010859307153),(1654,74357461301979076927676551),(1655,153937466695700),(1656,1301576577401798660),(1665,9335178535359663939772),(1667,549501283858890793),(1669,9445813953359414747281),(1672,9076770979996205965462),(1681,1261054627659563013),(1682,279249567927812118),(1684,15385147569556373020732),(1688,153941627289608),(1689,56630687875113),(1691,1139547611097505980),(1693,67077121941551),(1694,1396172514904227881),(1703,8191250689517163757703),(1707,1585329197751697495),(1710,140752589619407),(1711,102762605791365006471888902),(1712,136903627808789),(1715,103364764524684),(1717,62128246087688),(1718,9076784491345179041942),(1720,10920675176161825038344),(1722,188022797295635),(1723,63473172372309037777039007370652794924),(1726,1477227411719389189),(1727,15385147574503101579341),(1728,732948758531360015135107252228),(1730,1153054010859307213),(1734,61147003104704680988997221355635703874),(1736,999917878961578119),(1737,262472003526792244406432153644),(1743,1477234009796354089),(1745,1824004582758588422),(1748,596758434119235748101247860910),(1749,136355548766289),(1750,13577366650331427348521),(1752,1657386792662081584),(1755,18790645767),(1756,15238406781248626540566),(1758,1387164214124421140),(1760,15906218132),(1761,262472305979671137239970709570),(1763,170430141284405),(1765,1139547610023682263),(1766,4612194981816908365865),(1769,9076870068535266394247),(1775,309519165997544756919495245870),(1778,1261054628465025046),(1787,126045163959114853190877234),(1790,1873559574641500228),(1791,262472608284849956897687650308),(1792,1720443784716410974),(1794,1711436585126027349),(1795,500914421603220150925429335736497897259012),(1796,279808000370424893023302664236),(1799,1657386792661942317),(1803,180326282944580),(1804,262474118076930293647676858374),(1805,138555176222816),(1806,1117016417612955807),(1810,1013430327178821791),(1814,9076798001593164652694),(1815,88254721089133026606358532),(1816,2039860),(1821,486445391383273513),(1823,1842008535035191302),(1826,7859159739551120932977),(1827,1013428677306998929),(1831,32039855025580842439712786),(1835,14610330271413866733609),(1836,119688268305299409180672066),(1837,9003096605238333579460),(1842,13429734148748914294845),(1844,609131789255712046174341242912),(1853,136903627808964),(1854,6003870573288368619959962088800272),(1860,10847144917140509089798),(1861,74357793388417197140197542),(1862,1842018981268070406),(1863,1720442135448633391),(1867,14094969864054763257903),(1869,93098061459272188368846852),(1872,6862963503626974273679),(1876,6936846556150277352340245331492868),(1878,16644177929),(1880,13577312605485356417069),(1882,1013431976446238865),(1883,563012082607030357),(1886,1932092074602184724),(1887,1400667318572466196),(1890,13134590742768994590756),(1899,2535563671855448907461402672087084),(1901,1585329197751697425),(1902,1153054010859258061),(1903,9445849990953130721439),(1904,9445849990953130705108),(1905,1031444175731146949),(1912,477429394961768489),(1915,140754468946133),(1918,846767449990922373),(1919,1477234008655208465),(1920,117277168147375130568622084),(1922,47834460569653),(1930,3023159),(1935,3726481021160122482708),(1948,9003056068993060839629),(1950,125358352932996),(1952,1860114204955779159),(1963,62129319977047),(1970,1031443076219510932),(1976,136354543165655),(1977,20771479621279251839931340023090495532),(1980,1153060607929024717),(1983,1589821251701178373),(1985,73752924587181618950193358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693871 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c040c16b027d 0x1d346fe8cb906fe 0x230c48a8333075e 0x2474481856f11b2) (w 0x2364251849b099a 0x174004802f1242 0x2601e8f71007a 0x3b5a02ec3351555)) (q (w 0x54433082bd152a 0x1ee43ee81df047a 0x204c406880f0d6e 0x139a047c64d1642) (w 0x2200bc46d002e 0x16b47b940098382 0x2f443c7838e812b 0x5c40b186010c22))) (q (q (w 0x9c40968a2f00c6 0x1a646c287e7083e 0x25fa052c00d0696 0x29416f81a106de) (w 0x341a5869906d2 0xccc0918b26814b 0x29c0188bd0815b 0x24341b881b5063e)) (q (w 0x4b40528903015a 0x23643f3841f1092 0xda41ee83f51d5a 0x24846c2892319ce) (w 0x2401e8699005e 0x70401e8f71001a 0x3a052c1d50013 0x372c50284bf1ef2)))) (q (q (q (w 0x26da053c69708e2 0x2b646b8b6f171e 0x20d44208843011d 0x39ec05680e5108e) (w 0x130400783dd074a 0x35742778b570952 0x29c0628cd11a16 0x2423880110d2e)) (q (w 0xc9a047c03d014a 0x1a4c238801500be 0x2601e8009011e 0x1db200ac613111d) (w 0x3ab40b48edb168a 0x96408682671056 0x2442483ed151e 0x23dc31482f7123a))) (q (q (w 0x12b42598110807b 0x3bc64789ad0eba 0x318a047c27901ca 0x5945e8808700fa) (w 0x52a052c26f013e 0x5240a38bd10056 0x1f9c009808b08c6 0x2d2a015c26f014a)) (q (w 0x12a44cc84d70be6 0x20ac0f6897f0056 0x2124241808f02d2 0x197c48a80090b4a) (w 0xf446c80e505ee 0x23dc48e83ed121a 0xae01e847b001a 0x1adc4cb8bef1e01))))) (q (q (q (q (w 0x3dfc259810102ee 0x3bc3ae879f0f2a 0x8a047c0e509be 0x1e7c3ca85ab065a) (w 0x394529808f135a 0x8ec0958ea08047 0x313c052803100fa 0x23e006897f04de)) (q (w 0x1adc4b784891269 0x17cc3cf879301ce 0x29e13c899909ae 0x5a441581ed011d) (w 0xbdc461847b0046 0xfb405384a90056 0x2364072891d1092 0x245447b865f007a))) (q (q (w 0x25c422240238012 0x12cc66b89c112b6 0x320c0508577095a 0x24540048dab0532) (w 0x193448e8d3b1186 0x29740c6402b921a 0x39c00287010fda 0x1e4c16d82dd0da6)) (q (w 0xfb45298a230f3e 0x4f400d40058c9a 0x18401ec0f517a2 0x5a4002408f9056) (w 0x230c48a8009011e 0x2b628f8849123a 0x1646189150009 0x64474581d7074d)))) (q (q (q (w 0x3adc481835d09ee 0xc5c067897f123a 0x140b4882b04de 0x2b446c816f05b2) (w 0x2124015851f0c6e 0x8c49080090d36 0x1600688f7123a 0x3ec127847b08c5)) (q (w 0x25fc0b4894b0b1e 0x1f9c072882b05fe 0x2ed446c82cd062e 0x9c447b8c930906) (w 0x14428868f05ee 0x332a011c849001a 0x13e44a5402b93e6 0x8bc01e40ad84f2))) (q (q (w 0x5a441580af8112 0x230c00c8903015a 0x2bba00cc27111ee 0x25346158b991efe) (w 0xb7438287010592 0x2b6326802b05b6 0x118c03e805503e1 0x20ac4bf8bb5187e)) (q (w 0x7845894055801a 0x307c2e1805500d6 0x5a441581390112 0x6446c847b015a) (w 0xc5c06782ff12fe 0x1c0416c82711186 0xb6c4868d3b05ba 0x23dc002864d0056)))))) (q (q (q (q (q (w 0x245401189210012 0xfbc5734019801a 0xf2066c82b1d5a 0x294007863f0132) (w 0x74c01e40cf976a 0x33c057897e81a3 0x2406680af81a2 0x20aa06bc00d04e2)) (q (w 0x9c406b8169015e 0x38bc46040af801a 0x30fc07d801d133a 0x2ed4052801308c6) (w 0xe7c4aa40d78012 0x11c61588c90496 0x33417f80d7072a 0x1c142e288c3015a))) (q (q (w 0x236435387c10dce 0x34ec16e8701015e 0x193401582db121a 0x92056c9150012) (w 0x6fc05e80370bc6 0x21c03e809d0282 0x30fc31f812d021a 0x294009800f08c6)) (q (w 0x6a009c271176a 0x22c03d807d1ace 0x87a009c01300d6 0xffc2c88da903ba) (w 0x22460f805500d6 0x4c183897f0272 0x11ec05681691056 0xb641388019015e)))) (q (q (q (w 0x23dc002864d0056 0x3401189210012 0x6606880ce8027 0x3ec05e83dd0eb9) (w 0x313c45e808700fa 0x3431b8bb5001e 0x253c073845080ab 0x232436586c90666)) (q (w 0x1541ca80470242 0x9c42e288d908f6 0x193401582dd05b6 0x8c49080cd1846) (w 0x4c002800911ee 0x240668061007a 0x1c8202ac01311ee 0x178415885170846))) (q (q (w 0x55c01283170346 0x2d405e8391006e 0x21c03e814101f6 0x3c627812d117a) (w 0xdc431b8271176a 0x308c030803d11b2 0x54c0a34025801a 0x22c05c807d189e)) (q (w 0x11ec01283ff00d6 0x5a44158061007a 0xb6413c827100aa 0x248447b864d0056) (w 0x1400980090046 0xb743804013801a 0xf9c619402585b6 0x2a0c0128a551446))))) (q (q (q (q (w 0x193413c8d3b191e 0xf65cc8024806f 0x1e4c36980e70c4a 0xfbc51184df0f3e) (w 0xdc486808f0c9a 0x15646189150012 0x1c7c0448c1f0fcd 0x34400c81a112fe)) (q (w 0x236402a81691056 0x36407280e101b6 0x1413888f70026 0x212400680231242) (w 0x304426b40058382 0x1d343ca8de5155a 0xf3a009c3ed0d96 0x77c11e866315de))) (q (q (w 0x27444a786f70f3e 0x12cc36586cf0da6 0x1e44948121095a 0x2f640e740198c9a) (w 0x1c944a786f7088a 0x6ac4ab8d3b0e42 0x8e32682791306 0x198c208832d0631)) (q (w 0x265c4a7842f086a 0x4ac13581fe80ab 0xcc03f8141005a 0x22c2c4804d04c2) (w 0x3413a806b07fe 0x5e0278016805b 0xac4641803f1d11 0x2e641ee848d12d6)))) (q (q (q (w 0x9445d88590dda 0x39c3ab884905b2 0x230c48a82790056 0x15bc326846d0832) (w 0x201435b87290ff2 0x1400b8903148a 0x1c2019c009123a 0x22ec21f8f3d074a)) (q (w 0xcc42480d90982 0x11b40178921002e 0xcd40414033800a 0x265c0738435004a) (w 0xac36586c913a2 0x172026c64d01ca 0x2fc030c335145a 0x3ab41f8811d01fa))) (q (q (w 0x3946db88c31056 0xcd4083406b91b2 0x39c4ec8705086a 0x1c607287130e36) (w 0x8408d89131d35 0x1b8203dc27901ca 0x4843b4816b01ce 0x2fc19a806f086a)) (q (w 0x36dc038807b01fa 0x2ac035406f81ca 0x36dc03884cd00de 0xb6c16e8eb7009a) (w 0x248432680e50056 0x24544618005005e 0xcc48e88d90012 0x5c34289028067))))))) (q (q (q (q (q (q (w 0x1401789210012 0x2074481404d923a 0x13406c801710b2 0x106448e802f1242) (w 0x125200bc00508da 0x39c0f4842f0826 0x1b2c36489d1132e 0xed2026c27901ca)) (q (w 0x2ac40f4851d0a56 0x37946db80fd00e2 0xb7416d8279009a 0x13632680e51512) (w 0x2448e88c3122a 0xbc490801711b2 0xb642194017800a 0x5e00b803280d7))) (q (q (w 0x25fa019c00d03fd 0x34515406f801a 0x1ee0068b3480e3 0x272a03ec00d1895) (w 0x346494083801a 0x2960068c4e811f 0x2262056c00d138d 0x340b840af801a)) (q (w 0x2e6006831e816b 0x14a05ec00d0451 0x2a0c012400d801a 0x39c5e18db70eae) (w 0x1da439486d30d6e 0x9e419984350ee6 0x14e32680e51512 0x240c1a5836f1675)))) (q (q (q (w 0xb64461891500a6 0xbfc46c80e51512 0x39454482d9062e 0x2484004836911b2) (w 0x9c40028699005e 0x36c2002c1c1002e 0x5e2d281ab160e 0x10646888d6d1f05)) (q (w 0x2fe16a84d680a7 0x3361718f1508cd 0x1de03b8253002d 0x33e43486bb10a5) (w 0x253c22289311381 0xb6c6ef40d1932e 0x3be0ea800481af 0xbdc00b8a070899))) (q (q (w 0x1e400888d10d16 0x3ce46b801116de 0x118412681a7160d 0x28240148a60820f) (w 0x9ec40287ff0d6e 0x1cfc0838ddf088a 0x320c06784ad1866 0x193414780a10532)) (q (w 0x1e41f680f311b6 0x234445388d311ae 0x122422640298022 0x45a079c2790336) (w 0x4447d88410d16 0x2f02085c61f08e2 0x383c2e7832d095a 0x1f64530885309ae))))) (q (q (q (q (w 0x4461f6874d0f2a 0x27746f282ab0a49 0x1f8c3eb82130da6 0x33c6c6817f1782) (w 0x17cc2fb841115ae 0x10d4217832d0bf6 0x169408889d1132e 0xfb44a0865f0216)) (q (w 0xa407280111566 0x134487410b88de 0x3ca088c011120e 0x44408385a51232) (w 0x3ce03c83ed01ca 0x2a2406784ad01ad 0x3cc32680a11906 0x1e40858111020e))) (q (q (w 0x2504237802901ca 0x73a050c01107da 0x211a06bc1a70446 0x2acc480810b84be) (w 0x104c1ab8dfe822f 0x1e7c2178a7109b2 0x1b3c36989970ea2 0x2324090832d0d96)) (q (w 0x6b208dc06100f2 0x27742178d5f0bee 0x1b2c36483df132e 0x2324090811b06ce) (w 0xc6455b411b80f2 0xcb41ab84ad116a 0x1845308a7109ae 0x2ada091c64d019e)))) (q (q (q (w 0x267c208823105f2 0xf9c26980d51256 0x1d343ca880b0246 0x33c16d82dd00aa) (w 0x45c48f864d02de 0x24441778ab30236 0xa4050890b117e 0x10d2050c01108de)) (q (w 0x22bc13240cf9652 0x23bc2d280e511e2 0x4432f846f119a 0x356050847111ea) (w 0x1adc39481ab0aa9 0x35402688f8822f 0x22bc47888cd11ea 0x3bc238846f0142))) (q (q (w 0x135a050c0050012 0x1d443cf8aad02ce 0x3561f686cf0da6 0x14c1a684a902b1) (w 0x18d40088ca513a6 0x358408e41238c3e 0x1e406a812301f6 0x2e644a483868247)) (q (w 0xcb43ad84891abe 0x12cc25689d1132e 0x29c0098061019e 0x241c46880cd04f2) (w 0x29e06583ed00f2 0x118c1a685a5166d 0x9e40d5828701f6 0x12a405f40cd80f2)))))) (q (q (q (q (q (w 0x441f680a7019a 0x48c01480e50cbe 0x3361c18aea814f 0x187c0088635014e) (w 0xa1c07d8052814f 0x18d413c81ab108e 0x44485861f00f2 0x4046af40539ac2)) (q (w 0x235c072810a8247 0x187c06680a700a6 0x135a029c0110c6a 0xd342548aad1416) (w 0xfb431a8ca513a6 0x29e03c80d50d1a 0x2a447048351166d 0x253c5e6823d01a2))) (q (q (w 0xa5c0bf84130822 0x27444cb842f0bf6 0x44408380f301ca 0x184067831b065a) (w 0x1e4014801301ca 0x29a009c3ed00a6 0xf2009c0131ac2 0x332c69d802303d2)) (q (w 0x193403c82790336 0xf600c802982d2 0x244445f80111216 0x46a053c91f1ac2) (w 0x29c46b80e50052 0x242c45f8911123e 0x3bc00880530026 0x4e05080050012)))) (q (q (q (w 0x15bc52289811905 0x123408740298b4a 0x20f42fe80590f4a 0x2ba029c63502f2) (w 0x4c0508053009e 0xa44bd404f800a 0x4447788f511da 0x13c1c186490d2e)) (q (w 0x4c05086350012 0x14311801101de 0x1dcc3df84168053 0xba4027c1170356) (w 0x23bc47a88cd0b4a 0x14e00888af11e2 0x4c07780290016 0x2342005c0050012))) (q (q (w 0x1360658907009a 0x255c5c78c8b0e49 0x7a45cc83dd0486 0x20e40cd870116a6) (w 0x1134180827911a6 0x46455c40598b4a 0x394027855d0ac2 0x9e469d898300b2)) (q (w 0x13406585a50c9a 0x17c31a80110d2e 0x7a407e8494809b 0xa1c2d88403047a) (w 0x9e40d5804f0336 0x235c02cc0e500f2 0x13448588bf1222 0x24029800b1c36))))) (q (q (q (q (w 0x4407780130142 0x233a005c029000a 0x4e06588fd009e 0xb6c07386f71cf9) (w 0x27d4389871902d2 0x260c0c28dbd1e3e 0x243c29782790c9a 0x4448388fb18ae)) (q (w 0x11bc20c85490b8a 0x315c48240298c46 0x1714104404d800a 0x136077800b009a) (w 0x14bc01ec0cb0079 0x11bc20c85c511fa 0xc140e840538c46 0x157451b864d05b6))) (q (q (w 0xa402680531c76 0x142a485c50012 0x2342014c0ef0016 0x13600888fb1566) (w 0xa1c3b985af0245 0x1e407281170026 0x32c13c88fd119e 0x4e02682090356)) (q (w 0x171407780090052 0xa600580050a92 0x5a416c89f1104d 0x224c48780191512) (w 0x234442080e5016a 0x1a542e28011120e 0x2d41eb40198196 0x2964008883911b6)))) (q (q (q (w 0x1dcc6af40538d2a 0x32c02781170b5e 0x9e403c82870202 0x1ac3db404f8356) (w 0x158448c85251a6e 0x3ec029804f0abe 0x6ac13c8079050e 0x14e34a8a590032)) (q (w 0x2e0a01ec8d30079 0x79c2af856100aa 0x32c027864d06f6 0x13ec029803d0356) (w 0x1a5452c80190b8a 0x5a40898022807b 0x234c44988db006e 0xf407280e101b6))) (q (q (w 0x29642e280790032 0x171400986950196 0x24014869514b2 0x4e002800b01de) (w 0xda200cc20911d9 0x6447740238d2a 0x8e2e280110046 0x31447e8059119d)) (q (w 0x6410480cb005e 0x8c00cc5c5009a 0xba402740238a92 0x2a5c47788f1119a) (w 0x1a5452c80190022 0x1400480130046 0x322002c0ef0016 0x1fe4389845d083a)))))))) (q (q (q (q (q (q (q (w 0x168c2de84750476 0x1c40db809d048e 0x20ac137831705b2 0x31c42482ff026e) (w 0x230c13c810507d6 0x236425884cd122a 0x23a47ab890d041a 0x1264250891d000a)) (q (w 0x243400389210d36 0x24742668f5708f2 0x370a004c00511d2 0x11fc25b874b0732) (w 0x16941a9859d163a 0x41448a88c3121a 0xc3a005c00511d2 0x231c2e082451a9e))) (q (q (w 0x4e0998a6f047e 0x6dc4628071151d 0xf2c1e384090372 0x3b8a00cc35d0092) (w 0x4c00c8609145e 0xd7427b800509d6 0x1c410c893a8033 0x86c0a2814300de)) (q (w 0xcc6e083928047 0xd7c05183db0b7a 0x4ac096879d0fce 0x6427180230252) (w 0x286470e843b086e 0x1241ae862d0006 0xca00cc02f09ee 0x24432d806f0432)))) (q (q (q (w 0x1f9c2038a2f025a 0x15a2011ce1d115a 0x1cbc09287f901c2 0xfac17f831705b2) (w 0xa62b781050c9a 0x1d3449b81f51145 0x20ac7568b7d15b2 0x15bc00288e9020a)) (q (w 0x8440328e18806f 0xc043fc87130e96 0x12041f5856914ca 0xcdc0e18dc3096a) (w 0x20ac01b83f1073a 0x23a408282790c9a 0x147c4618915000a 0x3ab46b5856f0016))) (q (q (w 0x8a01bc00511d2 0x13ac17e83fd0836 0x212429380290952 0x2474017892111d2) (w 0x18fa011c26f000a 0x2a3c722809b0132 0x138c05e8313123a 0xdc137802309c2)) (q (w 0x2c28f80191206 0x24844248477084a 0x247400488f7005e 0xf1c2044023800a) (w 0x3ce40a6840709fe 0x34c2014c4f70e72 0x38741e88f650d92 0x3ab401484e70952))))) (q (q (q (q (w 0x337c3ce8849020a 0x4a014caf50c5a 0x389420d8a2f0c12 0xa4137809b097a) (w 0x13dc1ae879d0372 0x18b457a800b19be 0x23dc0178849084a 0x2e00288e9123a)) (q (w 0x1c6c10880951aed 0xc0475e88031022 0x3c1407284a30606 0x2454461800b11b2) (w 0xbc490864d123a 0x23a4082827911ee 0x4a463f400b800a 0x4e04d87e701da))) (q (q (w 0x28bc1a486010879 0x391c00983850836 0x109401b826f01ea 0x23dc01789211092) (w 0xe32009c903123a 0x37f43ec880b1006 0x128c24d83af1d7a 0x4c46c80e50666)) (q (w 0x8c00589030ade 0x23a448a88c3020a 0x2484326891d000a 0x2600488f7005e) (w 0xbc4868f5711ed 0x2e00288e9000e 0x1f92004c1c10011 0x193425884990942)))) (q (q (q (w 0x8e50789ae8027 0x2c49040299b8e 0x19f46e3400b923a 0xf600288e9006f) (w 0x32e42e7835d147d 0x201437d83f10552 0x20043ee87ff1412 0x5ac033404d89ee)) (q (w 0x1fb40258396809f 0xc0c1588bbf0042 0x1340278279020a 0x23a4461803d135e) (w 0x1ca4002890d123a 0x25bc40286b70da6 0x1bb43ff8a090ff2 0x332a01ec9030e7e))) (q (q (w 0xf4025ccaf01c2 0xdfc49f88050d6e 0x230c38486df0eb6 0x24743fc83bf122a) (w 0x240c316800511d2 0x112c08e403d884a 0x1d403283291c7e 0x1447488c30156)) (q (w 0x1ffc50488050da6 0x201435b804b0102 0x200c3cd8d57127e 0x230c38486df06fe) (w 0x199c3fc83bf122a 0x14474864d0012 0x355c01e800b123a 0x193433388030f36)))))) (q (q (q (q (q (w 0x23a448e80090016 0xdc2e7403d800a 0x23a448e83e90aea 0x4141e84037800a) (w 0x1c12025c8e906ba 0xd5419886a917ee 0x12c5388dad14c2 0x230c74b80371aea)) (q (w 0x24fc4028729122a 0x1ffc50487f912de 0x193433388010fba 0xfa42ba800511d2) (w 0xaa01bc903123a 0x1a412a870d12ba 0x292c65c8377040e 0xcbc1d18e9716ee))) (q (q (w 0xf42ba83e9006e 0x1fe44b7890d1186 0x1f743ff87ad1412 0x193433388031002) (w 0xae48e80090016 0xac46c80e512d9 0x23a433387ff1346 0x2c3268009000a)) (q (w 0xc0c0118aa68057 0x1e7401f8279020a 0x243400288e90092 0x3492011c91d0b5a) (w 0x9340828303034a 0x1bb45478023006f 0x12dc6c9875b1092 0x247447489151186)))) (q (q (q (w 0x35aa011c903000a 0xc0c11383e10472 0x41414d866319ae 0x230c02587f90fae) (w 0x193448e88e9122a 0xfb4027403d800a 0x204c4db86d307e2 0x16b455f824d0dbe)) (q (w 0x35ac4e0870906fe 0x230c011803d00f2 0x243448e88e9122a 0xa2011c903000a) (w 0x12dc6c98cd70b5a 0x8a014c2dd05b6 0x2416e82db05b2 0x132a011c02b0016))) (q (q (w 0x20044b783bf0fba 0x8c2b789670ff2 0x2447489151186 0xb6c002864d123a) (w 0x8e005802b05ba 0xd470c803f0919 0x39c15888490032 0xd7450c8279020a)) (q (w 0x197c00288e9122a 0x13dc16e82db0c9a 0x245400f862d121a 0x1ca43fc839505b6) (w 0x355c47b88050d6e 0x15d433188030f36 0x14474891d0c9a 0x2dea00cc00b0012))))) (q (q (q (q (w 0x2ddc74b8cb91496 0x1f7400c8903065e 0x20044b78a090f5a 0xfa433187f90ffe) (w 0x2448a80230aea 0xb7416d864d123a 0x306a00cc00b0056 0x2adc3b48227077e)) (q (w 0x2364072840f12da 0x230c01582db0032 0x2474004800511d2 0x96a00cc00b0c9a) (w 0x23a43fc893f020a 0x37dc0124023800a 0xa6c12d83030eee 0x12d43268279020a))) (q (q (w 0x8c5228667082a 0x193448e8009122a 0x1447480190016 0x1fe40828b1c8033) (w 0xd4c2d2864d0cce 0x320a011c00511d2 0x34ec0148ddf07d2 0xb6c25b84b50c9a)) (q (w 0x2454461859d0046 0x2400c800511d2 0x3aa2004c91d0016 0x27443688a410042) (w 0x3da005c7210e4e 0x1b4c37d811d0522 0xc7b2401980f2 0x8e30084468007)))) (q (q (q (w 0x31ea012c08f0011 0x8440108521169e 0x193413c82b117ee 0x204461c899f129e) (w 0x290439486d30d6e 0x12c429a877f0eee 0x9449089151186 0x8600288e9121a)) (q (w 0x27444d58a4f1995 0xa608e86cb0d92 0xae1c083f51159 0x13cc394824118f5) (w 0xa6c481877f0602 0x22b425482630a6a 0x1a6448a88c31246 0x193469d82790012))) (q (q (w 0x38400288e91962 0x3a45f5403581b6 0x38743f380ff197e 0xa406c803507f6) (w 0x32c413883531d5a 0x1a64015800511d2 0x11c014403d8012 0xf420088ad006a)) (q (w 0x24341a98cb104e2 0x1a64490800511d2 0x9401088f70012 0x11c70e8ce68043) (w 0x249c64040259d5a 0x105400540358c4a 0x84470c82b114ca 0x1c4c3c9839b1b6e))))))) (q (q (q (q (q (q (w 0xdc41e887f90d92 0x193413c851f1326 0x141c18083030962 0x68c1b881268017) (w 0x299c08485b5133e 0xfc1aa87291022 0x2a0c3ea877f1482 0x84438087070fe6)) (q (w 0x36c08187f90e26 0xc0c180800b01c2 0x171432684b10a0e 0x245446182790a3e) (w 0x23a400389210012 0x3862005c021000a 0x253c073823d0422 0xd5436586c913a2))) (q (q (w 0x940148287023a 0x1434c88e9122a 0x24138864d04f2 0x23a400389210a3e) (w 0x1240ba4025800a 0x1f9a014c37104e2 0xac6c28ce701fe 0x16840a4403d8d32)) (q (w 0x7bc1fd80b90bde 0xa401e8e1d097a 0x14474800701b2 0x241b882710d32) (w 0x2c47b81c1004a 0x9c452740078042 0x3bc46e3893d0d32 0x166c393871b11ee)))) (q (q (q (w 0x39400489151d7a 0x236400288e90842 0x144748105000e 0x324433340079092) (w 0x1e543c9894f127e 0x11a46d640099622 0x71c4fe400b8efa 0x16ac1a78d6b090e)) (q (w 0x2884250800b19ae 0x12c432683eb0012 0xe6c232400987da 0x1fe438987930cca) (w 0x15e425089828043 0x5b422983bd0616 0xc04010893f0922 0x9e432683eb0606))) (q (q (w 0x4e33080128043 0x2b2012c06f0019 0xc3454f40298132 0xbc490403d80fa) (w 0x209c7ab8822808f 0x3802024c8211052 0x2f2438d404b941e 0x754003404d9996)) (q (w 0xbfc0418048809f 0x12c4082829b178a 0xbdc3458ef70c96 0x1b400888ef121e) (w 0x1c311804f000a 0x14658806c8093 0x1260248007009e 0x23340088bdd0449))))) (q (q (q (q (w 0x1084027804911b6 0x126002800700da 0x124029c53f1215 0x14003806d0022) (w 0x12401780c48093 0x1b40034049800e 0x4140044055800a 0x260088907116e)) (q (w 0x1e7c3c986b7003d 0x2416d80131aae 0x22dc3268d6b0016 0x1e41f68011120e) (w 0x1547ab80070092 0x32c44774009809e 0x2400288dd0022 0x242a004c007009e))) (q (q (w 0x242c5b880111a66 0x1447380070022 0x1a004c04f0012 0x132009c0090fe2) (w 0x2e3406c87810032 0xbf47b28761081a 0x12f41c4870704ae 0xa6c00588410602)) (q (w 0x12a413c864d006e 0x25c47d81050026 0x13c0248055120e 0x1a5c27783dd1aba) (w 0x2400384730022 0x240258be68013 0x12400984a900aa 0x440294009809e)))) (q (q (q (w 0x2447380070017 0x32c44684009800a 0x14465804f0022 0x3bc2004c009000e) (w 0x13a009c011120e 0x13c02a80131962 0x6c2004c0070012 0x3b741c440138966)) (q (w 0x40c364401989d2 0x4144c98a4901c2 0x17140038011120e 0x12c4065804f0012) (w 0x1540278cb100aa 0x8940478840803f 0x9d452740499962 0x209c34a85070042))) (q (q (w 0x12c406585c5020a 0x7c02482e102d2 0x4402a80050012 0x13c658804f000e) (w 0x11cc00c400580aa 0x3bc446888410033 0x2448388ef0d26 0x1c0088055000a)) (q (w 0x1540278cb1009e 0x1e3498018800b 0x5aa004c2051d61 0x6d400d401999e2) (w 0x94c1f980b2803f 0x2c2010c07302d2 0x106477188a10a06 0x12e636800e8093)))))) (q (q (q (q (q (w 0x141dc404d8e3e 0x14e00280d2809f 0x10641a28503003d 0x134086818a803f) (w 0x140ae82c1029e 0x14718892080ab 0x1434782e480b3 0xf34037805480bf)) (q (w 0x1dc124882b1092 0x1e417b890d002e 0x17c48e802f11ee 0x156002805900a6) (w 0xb0c16084830091 0x15431b884902ba 0x14718800500b2 0x2e74175843e8093))) (q (q (w 0x140ae82b9139e 0x11e4002815d0046 0x8e0248921005e 0x8c024c0051c61) (w 0x9dc0be80b68047 0x14168804c80ab 0x26ac5ad82b2809b 0x140cc871480b3)) (q (w 0xcc0dd801a80bf 0xd940a2804f025e 0xde4151815d05a2 0x61c27b853d00be) (w 0xca032c0050c6e 0xd7c04483db0b7a 0x130c1fb809f0256 0x1341698e450292)))) (q (q (q (w 0x19e002815d05a2 0xf7402680bd0315 0x29b477f83771056 0x45460086f9004e) (w 0x23dc03c80cb084a 0x3ec0ae81ab0082 0x2a32013c0050202 0x80c1808cd7095a)) (q (w 0x35c0e78aef055a 0x25bc37b879f04ee 0x1b4c05b894513ba 0x4840be86c90d9e) (w 0x1e4065801302f6 0x4e002864d0356 0xfe40c5826d00dd 0x5a4415804d013e))) (q (q (w 0x245407d80270026 0x23dc42482d102ba 0x1a7a009c0050082 0x251437b82b100aa) (w 0x140d586c90d9e 0x310c5e88024804f 0x2ed404f83f904da 0x20ac13a8c6d009a)) (q (w 0x212400980270c4a 0xb4402088f702ba 0x1944864013800a 0x14c01184fb0026) (w 0x9245d1863c8027 0x193400b85a50d36 0x6ac16880790cbe 0x14c0118025800a))))) (q (q (q (q (w 0x4c48e804111ee 0x7c1614013800a 0x4c48688490582 0x1022009c8e9000a) (w 0x7e03f805106be 0x20ac13a83f90175 0x4142588849006a 0x14f42db805f003e)) (q (w 0x14c658890d09ee 0x3d941518539001e 0x4c22484cd08f2 0x2ef200fc00502ba) (w 0xb44309831701f2 0x1a6c01a844105fe 0x197c15184b10a0e 0x133423c815d020a))) (q (q (w 0x8c00f88490892 0x3a00fc0050026 0x339c2f6848f0b6e 0x52404982750802) (w 0x17c34c82d105a6 0x243427b83790a7a 0xc02980131962 0x140ae801f11ee)) (q (w 0xabc12d8cd6804f 0x1d2c2ba8729127e 0xcac5308b5f0eaa 0x804142821504ee) (w 0x19c415809307e2 0x32c1518d6b1092 0x24740828079122a 0xb440a48763062a)))) (q (q (q (w 0x7c47b815d0006 0x13dc011865f004e 0x14c0098cb1121a 0xe0028e31000a) (w 0xf92009c9451b71 0x333c5cc84a71866 0x3a00fc52d0f56 0x11ec0c58ba51a06)) (q (w 0xd8405683cd00de 0xc1518483021a 0xadc264801b0132 0x1422011c00505ee) (w 0x2fb400f4027800a 0x7e24e849702d2 0x2482028ca150eb1 0xc46c849f07a6))) (q (q (w 0x198c732866680ab 0x196365894f00bf 0x193448a810505cd 0x1f1c0324067800a) (w 0x136c5778c2b00a2 0x1a7a028c8530c9a 0x16d466b81ab1ae2 0x1fe437d896f1256)) (q (w 0x1f1c3e9805f100a 0x19603c864d0e56 0x2ec6c884c900fd 0xf741f3806508fa) (w 0x1442984fb09ae 0x17ec08982b480cb 0x367c4d080cf0eaa 0x292034c32d00f2))))))))) (q (q (q (q (q (q (q (w 0xa8c72d8c9f0076 0x6ac034403b800a 0x15fc321803b121a 0x245433186670ada) (w 0x14326800311b2 0xec0c187fe8077 0xee00188d9065a 0x1402034ce8d1abd)) (q (w 0x6c69882b10332 0x1a401f81010352 0x1ffc39486d31346 0xdfc3e3805f100a) (w 0x12b4269803b1856 0x9d40168bb500ca 0x214c02881691056 0x23a4160847b00f2))) (q (q (w 0x13ec326884900ce 0x14c48a84cd0546 0x248448e82d100aa 0xb6002800311b2) (w 0x8d46bf8d3d1219 0x26bc60c85a30632 0x15b4107864313c2 0x19c331866711d2)) (q (w 0x15448a84fb0c9a 0x2364490891d05a2 0x253c3cf87290006 0xb43c9896f0f2a) (w 0x102c00280cb00a6 0x1e6400f402d923a 0x8435e86bf0d5e 0xc5a00fc149010a)))) (q (q (q (w 0x1bc00d8bd10052 0xb0416881970332 0xedc5e84021800a 0x12a41a68cb708c6) (w 0xa60028c510cf2 0x1ed4128835119ad 0x24340d580170326 0x5a4268882b0046)) (q (w 0xa8c24b849d0052 0x212403c891511b2 0xfb400184cd05ee 0x13245e84017800a) (w 0xafa014c00502ca 0xa8c0148bb50b26 0x2a40254029800a 0xa40cc829f0036))) (q (q (w 0xf340378033013a 0x33c4158bbd0656 0x1e446c801701be 0x212424182c1004e) (w 0x141f6800305ee 0x1bc5da822c802f 0x224045802317a2 0x7c0a4882b010e)) (q (w 0x36417b8849122a 0x236421088e9002e 0x1334001847b1242 0x2740fd8028803f) (w 0x2ef41e6806f0066 0x186c73481691056 0x11ec151829d0c1e 0x9c17b84cd0006))))) (q (q (q (q (w 0x544864023800a 0x12a42c980bf0cea 0x2f44054800d001e 0x65c0cc806f0036) (w 0x5c06c801f0046 0x11ec15182c10906 0x133449082f71092 0xc46c842111d2)) (q (w 0x32c029800507da 0xa346194015805a 0x254c4a282510cfa 0x15b455c8b7712e6) (w 0x243401084f70a36 0xa8c32680250d36 0x245432f85c5099a 0x37c41580611092))) (q (q (w 0x127c067832d0656 0xc46c83ed00f2 0x20aa00bc053000a 0x223c0b4801b0992) (w 0xa8c14e861b1cd2 0xb44266800308f6 0x7e00286370582 0x20ac25486f51901)) (q (w 0x5f40cc8021014a 0x9434d890d003e 0xfb4266847b0b8a 0x1400188490cbe) (w 0x5e029801701b2 0x236400b813511d1 0x32c01680150006 0xb4200ac0051c62)))) (q (q (q (w 0x1414e4017800a 0x86002815c803f 0xa82011c0050365 0x141514025800a) (w 0xa60028282804f 0x65a016c005031d 0x140cc403b800a 0x14600282c08097)) (q (w 0x30a02ac005058d 0x14169405f800a 0x1960028d8080c3 0x190a020c0050081) (w 0x141784069800a 0x1b6002832480d7 0xde2038c00505d9 0x140754073800a))) (q (q (w 0x1de002836a80eb 0x132203fc00501e1 0x141154081800a 0x21600282928107) (w 0x2da043c005035d 0x141db4089800a 0x374c54981bc800b 0x12447b408b8a66)) (q (w 0x1fb46be408f802a 0x1c1438083510d52 0x1fc00d40919dae 0x18c01587e680ff) (w 0x361454b82b301f6 0x1f9a049c4c10d32 0x182c30b8a2f0276 0x23428d81c90036)))))) (q (q (q (q (q (w 0x1bc2c5826b1372 0x73c0be8249062e 0x1e400180270d3e 0x14400b8a970356) (w 0x1be26086991b0a 0x2f44698804b003d 0x1f401e802901f6 0x1b4404982ff062e)) (q (w 0x1bc37886f9128a 0x1e434c8027002e 0x13040d5851f152e 0x23c54b80531092) (w 0x2ebc22a87788053 0xfec2218d8509de 0x16e4019804f0596 0x1a6401380170116))) (q (q (w 0x61c29e807309ee 0xa454b890d0c6e 0x3b82014c08f00a6 0xa402480030d32) (w 0xe400f4029811e 0xc013860b0c1e 0xf6024891c8067 0x9dc00f40298052)) (q (w 0x3b5c6ef85d0809f 0xbc70d892080df 0x1f607e890880e7 0x1ce047801500e5) (w 0xc4191806d1969 0xd841ad80770036 0x1b600b805109ee 0x243203bc04911b1)))) (q (q (q (w 0x12c006408b8092 0xcc716403b8076 0xe41d5806b003e 0xd3401d85190a2a) (w 0x149429480fb09e2 0xc01389dd0026 0x4e0d580290b8a 0xcd407180910869)) (q (w 0x395c373802d0002 0x1f434f8b1b04a2 0x1b24378874b0ed2 0xdf426080790026) (w 0x32c27d89151092 0x6ac00180770b8a 0xc0c18082ff0b4a 0x1cc326808b1a0e))) (q (q (w 0x1240148053011e 0xa42e2806c8003 0x13dc0d185a30a76 0x5c02740138c6e) (w 0x13d406c876702fa 0x1aa44a888b501ee 0xdd419a832d0b96 0x1bec4d18a0906e6)) (q (w 0x9c27d88050ffe 0x245401480150196 0xd34009802d80f2 0x24ac2d185ab0a76) (w 0x19342248bc3135e 0x1cc00180770052 0x212431b84f70a3e 0x25bc4a280010022))))) (q (q (q (q (w 0xce02981a90346 0x2124039864d0025 0x1d9a01cc0010022 0xdcc6d1842909ea) (w 0x1ffc3698a09023a 0x14ec1a68039100a 0x193406584fb0b46 0x18dc27b851f00e6)) (q (w 0x403c800300ee 0xaac02981a90346 0x24ca01cc033054a 0x1d44498895107c2) (w 0x47436586cf132e 0x109c331403b80f2 0x2e1c27a85771312 0xec07180dd1b46))) (q (q (w 0xaa400c404f8352 0x1f7403e8d23023e 0x200436986fb1412 0x19fc02788050ffe) (w 0xc0415582a50072 0x9c27d81a90066 0x193422480150196 0x245428f802900e6)) (q (w 0x4403c800300ee 0x664b780530002 0x1d4458d85cb00b9 0x10c43b9876f0df6) (w 0x15dc3314033866a 0x1aa454187051cb2 0xce07180328073 0xe43a183590059)))) (q (q (q (w 0x17ec13f80330d42 0xacc15685ab0202 0x2f0c4d7892b1d1e 0x193402984490196) (w 0x245428f80730052 0xc03b80010022 0xb600c896f128a 0x33b424980230035)) (q (w 0x2f4420681610047 0x18dc008801d0066 0x3f408080388067 0x2c6c1288ed6809f) (w 0x1b3c4cb86f7085e 0x1ae03c811d0d96 0x14400f804b0035 0xfc03580d9002e))) (q (q (w 0x9dc2fd82810072 0x32c013804f0562 0x19200dc9150052 0x1bec58d801f954a) (w 0x16ac019801b100a 0x193432f802709f6 0x245427b802900e6 0x14c03c800300ee)) (q (w 0x400888490982 0xbfc00c8945011e 0xce01683030602 0x5cc3b98e571249) (w 0x8a01fc9890862 0x584153803f081a 0xcd40718bd10076 0x32c01384fb003a))))))) (q (q (q (q (q (q (w 0x13dc28f865f0892 0xc03b89150c6e 0x130400a805300f2 0x23c00080111092) (w 0xb418082ff0032 0x19344b780330cfe 0x173a00ec02900e6 0x1bec3f081cd010a)) (q (w 0xeec1ba875514da 0x1dc00e801b07c2 0x212402980790006 0x644a280010022) (w 0x19fc01683030602 0x1cc326896f0066 0xfa44a8401b8052 0xcd4071805d1c2e))) (q (q (w 0x2c6c72b86e700ca 0x1ffc37d89a31412 0xcc33f801b100a 0x25bc00c802d0602) (w 0x112400a80cb09f6 0x245401480730c9a 0x4403c800300ee 0x1ba00cc0530002)) (q (w 0x17421a88e507c2 0xe200dc33501c6 0x6a400d8b8707b2 0x2e4c218401d834a) (w 0x8e19a80e306e6 0x22d423583e1110d 0x1aa427a8765081a 0x1ca415780fb0046)))) (q (q (q (w 0x19344d788131016 0x7413f830100f2 0x32c27d81a90026 0x130448a86370a3e) (w 0x1f43eb87691092 0x1fe43a582690d92 0x23c03b864d0032 0x4403c80730006)) (q (w 0x4e02980290002 0x29c4190842b0089 0x172c702866314c2 0x7632685ab0b92) (w 0x93403c801b003d 0x284438b401b9636 0x7400d827f0602 0x1f5c03e80131636))) (q (q (w 0x1b24378874b0ed2 0x245403c80190ff2 0x193403b80010022 0xc27d805300e6) (w 0x2f0a000c0290196 0x4e08280dd1d7e 0x246a00cc00111d1 0x1f5c498811f0552)) (q (w 0x1b24378874b0ed2 0x5406580270ff2 0x2e2200ac0790052 0x3ad4517851105fa) (w 0x2d7c02c882b0c1a 0x9fc2d1822710f2 0x26bc1a68e4f0346 0x25bc4d582b3055e))))) (q (q (q (q (w 0x12a425a8015128a 0x1714065801307d6 0x1e46b5810508ee 0x13dc16b8849122a) (w 0xbc46c8cb1121a 0x23c01480530032 0x1f8a009c0010006 0x944004820b1452)) (q (w 0x348c703400980d2 0x200436987dd00fa 0x377c0048665100a 0x1664227825b0cfa) (w 0x41401b8945127e 0x103c03c8d6b0c9a 0x30400a401b8602 0x236448a80130036))) (q (q (w 0x41401782d71ad6 0x32c00180790032 0xa40298001011e 0x1d403f40018092) (w 0x23dc02f80528007 0x1a2009c0490002 0x6ac6838b4704a2 0x15bc633872f0c9a)) (q (w 0x10c21f40158b4a 0x134636809f07f2 0x8423c80351056 0x41448e8849002e) (w 0x400984b10892 0x4c21088d88033 0x127c033401b8032 0x4c00c801b11b2)))) (q (q (q (w 0x3645cd40198092 0x11e47a086c919de 0x248417b890d03c6 0x14c00c85c517ba) (w 0x12400080130892 0x4ac77e819e8037 0x8418b807b0106 0x21244158071002e)) (q (w 0x14c2838bc505fe 0x1a6c01284b1020a 0x6400d85c50cbe 0x296a00dc0010026) (w 0x1fe41f98571040a 0xc142458cb3150e 0x12400d401d80ae 0x4c210821c8037))) (q (q (w 0x236200fc01b0032 0x8e009801b026a 0x4467805b11f5 0x23446e6801c804f) (w 0x414065813511a6 0x9c2b7864d0962 0x6c00f80230022 0x12447b80130032)) (q (w 0x240a009c0410023 0x18a00cc0010092 0x18240018bd119da 0x4b451780610062) (w 0x5c015800f083e 0x212434c84c11b0a 0x20ec001c0490022 0x232c44a8052801f)))))) (q (q (q (q (w 0x23a400c800f000e 0xe01e80110006 0x140448217033d 0x5c0a480550c36) (w 0x14c00080250042 0x112423b8ede800b 0x1400888490d32 0x2474003c0490006)) (q (w 0x1c0058002801f 0x6047624003801e 0x440248046800f 0x3e00a80028017) (w 0x13045e882010019 0x2fdc424809505fe 0xc008899f1256 0x24694400d922a))) (q (q (w 0x12e41e08dfd0b56 0x128c24d84cd001a 0xccc5af882b0102 0x1dc00b8eb70ade) (w 0xc06589150026 0x14c00880490032 0x21c18440098016 0x2e9c52f806907c2)) (q (w 0x34a43568a09000e 0x202c4068729126e 0x1dc19980091026 0x12448a800f0026) (w 0xc005801900a6 0x2f545d040078872 0x27dc07180dd1ad6 0x103c4e680790666)))) (q (w 0x2454481800511b2 0x2c02980cb000e 0x2480010006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h36 h44 h52 h58 h59 h63 h64 h78 h80 h92 h96 h100 h110 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,Z2057,(R u121 Z2931 121)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4026,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2281 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4144,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u63 (R u27 Z1566 27) 63),Z2560,Z3521⟩,⟨Z896,(R u101 Z1889 101),Z2776,Z3733⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u121 Z2106 121),(R u121 Z2974 121)⟩,⟨⟨Z343,Z4046,Z343,Z343⟩,(R u92 Z1328 92),Z2343,Z3319⟩,⟨⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R Z4165 u60 60),(R (R (R u12 Z591 12) u28 28) u44 44),(R (R (R u12 Z591 12) u28 28) u44 44)⟩,(R u37 (R u1 Z1678 1) 37),Z2607,Z3574⟩,⟨Z934,(R u37 Z1913 37),Z2804,Z3767⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3974 u15 15),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1169 85),(R Z2166 u110 110),(R u92 Z3094 92)⟩,⟨⟨(R u1 Z411 1),Z4096,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1447,Z2415,Z3397⟩,⟨(R (R u78 Z718 78) u80 80),Z1756,Z2677,Z3641⟩,⟨Z989,(R u37 Z1972 37),(R Z2856 u127 127),Z3810⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,Z1218,Z2217,Z3178⟩,⟨⟨(R u12 Z473 12),Z4126,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1524 u14 14) u32 32),Z2467,Z3473⟩,⟨(R Z773 u80 80),Z1811,(R u37 (R u21 Z2719 21) 37),Z3670⟩,⟨(R u92 Z1035 92),(R u36 Z2017 36),Z2899,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R Z2062 u100 100),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z287 78),Z4030,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1282 u91 91),Z2299,Z3302⟩,⟨⟨(R u27 Z532 27),Z4149,(R u27 Z532 27),(R u27 Z532 27)⟩,(R (R Z1605 u91 91) u127 127),(R (R Z2567 u52 52) u58 58),Z3540⟩,⟨Z901,(R u101 Z1894 101),Z2791,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),Z2126,(R u121 Z2978 121)⟩,⟨⟨(R Z352 u69 69),Z4082,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u27 Z1355 27),Z2382,Z3325⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3579⟩,⟨(R u27 Z944 27),(R u101 Z1935 101),Z2813,Z3775⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3978 u15 15) u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,Z2170,Z3099⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1470,(R Z2429 u127 127),Z3432⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R Z1761 u100 100),Z2684,Z3651⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),Z2863,Z3817⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4008,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u96 Z1222 96),Z2221,(R Z3183 u58 58)⟩,⟨⟨(R Z484 u14 14),(R Z4130 u60 60),(R Z484 u14 14),(R Z484 u14 14)⟩,(R u96 Z1530 96),(R (R Z2484 u80 80) u110 110),Z3495⟩,⟨(R u12 Z795 12),(R u36 Z1822 36),(R u101 (R u85 Z2745 85) 101),Z3707⟩,⟨(R u21 Z1050 21),(R u36 Z2023 36),Z2908,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u57 Z2070 57),(R u121 Z2939 121)⟩,⟨⟨(R u78 Z293 78),Z4037,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1305,(R u101 Z2320 101),(R u96 Z3306 96)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4154,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u96 (R u92 Z1643 92) 96),Z2586,Z3551⟩,⟨Z922,(R u101 Z1901 101),Z2795,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R (R Z2141 u44 44) u58 58),(R u121 Z2982 121)⟩,⟨⟨Z378,Z4086,Z378,Z378⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u63 Z2388 63),Z3333⟩,⟨Z656,(R u36 Z1725 36),Z2641,Z3598⟩,⟨(R u27 Z954 27),(R Z1957 u110 110),(R u63 Z2824 63),Z3782⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3983,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1195,(R (R Z2194 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z446 65),Z4117,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1482 85),Z2439,Z3437⟩,⟨Z764,(R u36 Z1771 36),(R Z2694 u100 100),Z3656⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1996 101),(R (R Z2881 u52 52) u64 64),Z3823⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4013,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u96 Z1226 96),Z2255,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z502 78),Z4135,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u96 Z1539 96),Z2488,Z3508⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u36 Z1841 36) u52 52),Z2765,Z3713⟩,⟨(R u85 Z1062 85),(R u36 Z2030 36),(R u57 Z2923 57),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z2943 121)⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,(R Z1313 u58 58),Z2332,(R u96 Z3310 96)⟩,⟨⟨(R u12 Z576 12),Z4158,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1659,Z2591,Z3568⟩,⟨Z929,(R u37 Z1907 37),Z2799,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3970 u15 15),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),Z2152,(R u92 Z3087 92)⟩,⟨⟨(R Z403 u80 80),Z4090,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 (R u92 Z1433 92) 96),(R Z2404 u15 15),Z3341⟩,⟨(R u78 Z702 78),Z1729,Z2645,Z3613⟩,⟨Z972,(R u37 Z1961 37),Z2839,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3995,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1213 96),Z2201,(R u121 Z3138 121)⟩,⟨⟨Z459,(R Z4121 u60 60),Z459,Z459⟩,Z1500,(R Z2457 u44 44),Z3447⟩,⟨Z768,Z1791,(R Z2699 u100 100),Z3663⟩,⟨(R u92 Z1029 92),(R u101 Z2000 101),(R (R Z2885 u52 52) u64 64),Z3827⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4021,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2274 u76 76) u100 100),(R u63 Z3226 63)⟩,⟨⟨(R Z509 u76 76),Z4139,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u78 Z1543 78),Z2537,Z3514⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1876 37),Z2769,Z3719⟩,⟨(R u85 Z1068 85),Z2047,(R u57 Z2927 57),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1077 21),(R Z2058 u100 100),(R u121 Z2932 121)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4027,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 Z1268 121),(R u37 Z2285 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z521 12),(R Z4145 u60 60),(R u12 Z521 12),(R u12 Z521 12)⟩,(R u63 (R u27 Z1571 27) 63),(R (R Z2562 u52 52) u58 58),Z3522⟩,⟨Z897,(R u101 Z1890 101),Z2777,Z3735⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2112,(R u121 Z2975 121)⟩,⟨⟨Z344,(R Z4047 u60 60),Z344,Z344⟩,Z1339,Z2346,Z3321⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3575⟩,⟨Z936,Z1931,Z2806,Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3975 u15 15),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),Z2167,(R u92 Z3096 92)⟩,⟨⟨(R u1 Z415 1),(R Z4097 u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1449 21),Z2417,Z3399⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1757,Z2678,Z3644⟩,⟨Z990,(R u37 Z1974 37),(R Z2858 u127 127),Z3811⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u96 Z1219 96),Z2218,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z474 12),Z4127,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R Z1526 u14 14) u32 32),Z2478,Z3475⟩,⟨(R Z774 u80 80),(R Z1813 u100 100),(R u37 (R u21 Z2720 21) 37),Z3677⟩,⟨Z1038,Z2019,Z2902,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z2063 u100 100),(R u121 Z2936 121)⟩,⟨⟨(R u78 Z288 78),(R Z4031 u60 60),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1288,(R u101 Z2313 101),(R u96 Z3303 96)⟩,⟨⟨Z551,Z4150,Z551,Z551⟩,(R u96 (R u92 Z1633 92) 96),Z2568,Z3545⟩,⟨Z903,(R u101 Z1895 101),Z2792,Z3745⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3915 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1141 21),Z2135,(R u121 Z2979 121)⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,(R u27 Z1358 27),Z2383,Z3327⟩,⟨(R u78 Z647 78),Z1712,Z2630,Z3591⟩,⟨(R u27 Z945 27),(R u101 Z1937 101),(R u63 Z2814 63),Z3776⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3979 u15 15),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,Z2188,Z3105⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1475 85),(R Z2432 u127 127),Z3433⟩,⟨Z761,(R Z1762 u100 100),Z2686,Z3652⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1987 101),Z2869,Z3818⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4010,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u96 Z1223 96),Z2222,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z491 78),Z4131,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u78 Z1536 78),(R (R Z2485 u80 80) u110 110),Z3500⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z1831 36),(R u101 (R u85 Z2746 85) 101),Z3708⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2025,Z2909,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z2940 121)⟩,⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2322 101),Z3307⟩,⟨⟨(R u12 Z566 12),Z4155,(R u12 Z566 12),(R u12 Z566 12)⟩,(R u96 (R u92 Z1645 92) 96),Z2588,Z3563⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2796,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3964 u15 15),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1154,(R Z2142 u58 58),(R u121 Z3027 121)⟩,⟨⟨Z379,Z4087,Z379,Z379⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u63 Z2390 63),Z3335⟩,⟨Z657,(R u36 Z1726 36),Z2642,Z3601⟩,⟨(R u27 Z956 27),Z1958,(R u63 Z2826 63),Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,(R (R Z2195 u44 44) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1490 85),Z2444,Z3439⟩,⟨Z765,(R u36 Z1773 36),(R Z2696 u100 100),Z3658⟩,⟨(R u92 Z1017 92),(R u101 Z1997 101),(R Z2882 u52 52),Z3824⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4014,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1227,Z2261,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z503 78),Z4136,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u96 (R u78 Z1540 78) 96),(R u57 Z2490 57),Z3509⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2766,Z3715⟩,⟨(R u85 Z1064 85),Z2031,(R u57 Z2924 57),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R u121 Z2944 121)⟩,⟨⟨Z333,Z4043,Z333,Z333⟩,(R (R Z1314 u28 28) u58 58),Z2335,(R Z3311 u127 127)⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z4159,(R (R (R u12 Z588 12) u28 28) u44 44),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,(R u37 (R u1 Z1666 1) 37),Z2592,Z3569⟩,⟨Z930,(R u37 Z1908 37),Z2801,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3971 u15 15),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),Z2158,(R u92 Z3088 92)⟩,⟨⟨(R Z404 u80 80),Z4092,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u92 Z1435 92),Z2409,Z3384⟩,⟨(R u78 Z703 78),Z1732,Z2646,Z3620⟩,⟨Z981,(R u37 Z1969 37),Z2842,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3996,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2205,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z462 12),Z4122,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1507,(R (R Z2458 u44 44) u64 64),Z3449⟩,⟨Z769,Z1808,Z2700,Z3665⟩,⟨(R u92 Z1030 92),Z2009,Z2888,Z3828⟩⟩,⟨⟨⟨Z173,Z4023,Z173,Z173⟩,(R u57 Z1242 57),(R (R Z2275 u76 76) u100 100),(R u63 Z3227 63)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,(R u78 Z1545 78),Z2541,Z3515⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1880 37),Z2770,Z3721⟩,⟨(R u85 Z1069 85),Z2051,(R u57 Z2928 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R Z2059 u100 100),(R u121 Z2933 121)⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,(R u121 Z1271 121),(R u37 Z2287 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4146,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u96 Z1582 96),(R (R Z2563 u52 52) u58 58),Z3524⟩,⟨Z898,(R u101 Z1891 101),Z2778,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),Z2117,(R u121 Z2976 121)⟩,⟨⟨Z346,Z4048,Z346,Z346⟩,(R u27 Z1352 27),(R Z2351 u14 14),Z3322⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3577⟩,⟨(R u27 Z941 27),(R u101 Z1932 101),(R u63 Z2811 63),Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u15 15),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R Z2168 u110 110),(R u92 Z3097 92)⟩,⟨⟨(R u1 Z417 1),(R Z4098 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1452 21),Z2421,Z3401⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z1758,Z2680,Z3645⟩,⟨Z992,Z1983,Z2859,Z3813⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4004,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1220,Z2219,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u12 Z475 12),Z4128,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u96 Z1527 96),(R Z2482 u110 110),Z3488⟩,⟨(R Z775 u80 80),(R Z1814 u100 100),(R u101 (R u85 Z2736 85) 101),Z3680⟩,⟨(R u21 Z1046 21),Z2020,Z2906,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2064,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z290 78),Z4032,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1294,(R u101 Z2316 101),Z3304⟩,⟨⟨Z556,(R Z4151 u60 60),Z556,Z556⟩,(R u96 (R u92 Z1637 92) 96),Z2579,Z3546⟩,⟨Z906,(R u101 Z1896 101),Z2793,Z3746⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R u121 Z2980 121)⟩,⟨⟨Z359,Z4084,Z359,Z359⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 Z2385 63),Z3328⟩,⟨(R u78 Z648 78),(R u36 Z1723 36),Z2636,Z3593⟩,⟨Z946,(R u101 Z1938 101),(R u63 Z2815 63),Z3778⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1189,(R (R Z2191 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1478 85),Z2435,Z3434⟩,⟨Z762,Z1765,Z2688,Z3653⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1988 101),Z2875,Z3820⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4011 u60 60),(R u12 Z155 12),(R u12 Z155 12)⟩,Z1224,Z2250,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z492 78),Z4133,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u96 Z1537 96),(R Z2486 u80 80),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2753,Z3710⟩,⟨(R u85 Z1060 85),(R u36 Z2028 36),Z2910,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R u121 Z2941 121)⟩,⟨⟨Z300,Z4040,Z300,Z300⟩,(R (R Z1311 u28 28) u58 58),(R Z2325 u110 110),(R u96 Z3308 96)⟩,⟨⟨(R u12 Z567 12),(R Z4156 u60 60),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u96 (R u92 Z1650 92) 96),Z2589,Z3564⟩,⟨Z925,Z1905,Z2797,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3967 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1156 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3028 121)⟩,⟨⟨(R Z400 u80 80),Z4088,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R u27 Z1367 27) u59 59),(R u63 Z2394 63),Z3337⟩,⟨Z660,(R u36 Z1727 36),Z2643,Z3603⟩,⟨Z959,(R u37 Z1959 37),Z2829,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3991,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1203 u32 32),Z2197,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1493 85),Z2450,Z3445⟩,⟨Z766,(R u36 Z1774 36),(R Z2697 u100 100),Z3660⟩,⟨(R u92 Z1020 92),(R u101 Z1998 101),(R Z2883 u64 64),Z3825⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4017,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u96 Z1228 96),(R (R Z2271 u76 76) u100 100),(R Z3209 u110 110)⟩,⟨⟨(R u78 Z504 78),Z4137,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u96 Z1541 96),Z2511,Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2767,Z3716⟩,⟨(R u85 Z1065 85),Z2045,(R u57 Z2925 57),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 Z2945 121)⟩,⟨⟨Z334,Z4044,Z334,Z334⟩,(R u92 Z1316 92),Z2340,Z3317⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z4162 u60 60),(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,(R u37 (R u1 Z1672 1) 37),Z2593,Z3570⟩,⟨Z931,(R u37 Z1910 37),Z2802,Z3763⟩⟩,⟨⟨⟨Z87,(R Z3972 u15 15),Z87,Z87⟩,(R u85 Z1167 85),(R Z2164 u110 110),(R u92 Z3091 92)⟩,⟨⟨(R Z405 u80 80),Z4093,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 (R u92 Z1438 92) 96),Z2412,Z3394⟩,⟨(R u78 Z705 78),Z1737,Z2674,Z3632⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),Z2851,Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1216 96),Z2206,(R Z3155 u127 127)⟩,⟨⟨(R u12 Z463 12),Z4124,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1518,(R (R Z2460 u44 44) u64 64),Z3471⟩,⟨(R Z771 u80 80),Z1809,(R u37 (R u21 Z2710 21) 37),Z3666⟩,⟨Z1031,Z2011,Z2889,Z3829⟩⟩,⟨⟨⟨Z179,Z4024,Z179,Z179⟩,(R u57 Z1245 57),Z2276,(R u63 Z3231 63)⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4142,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R u78 Z1546 78),Z2548,Z3517⟩,⟨Z883,(R u37 Z1885 37),Z2771,Z3722⟩,⟨(R u85 Z1073 85),Z2052,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1079 21),(R Z2060 u100 100),(R u121 Z2934 121)⟩,⟨⟨(R u78 Z284 78),Z4029,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3301⟩,⟨⟨(R u27 Z528 27),Z4148,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u96 Z1587 96),(R (R Z2565 u52 52) u58 58),Z3525⟩,⟨Z899,(R u101 Z1892 101),Z2790,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),Z2124,(R u121 Z2977 121)⟩,⟨⟨(R Z349 u69 69),Z4081,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1353 27),(R Z2354 u14 14),Z3323⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3578⟩,⟨Z943,(R u101 Z1934 101),Z2812,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3977 u15 15),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R Z2169 u110 110),(R u92 Z3098 92)⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,(R u21 Z1456 21),Z2426,Z3417⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R Z1760 u100 100),Z2682,Z3649⟩,⟨Z1001,(R u101 Z1985 101),Z2862,Z3816⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4007,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1221,Z2220,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,(R u96 (R u78 Z1529 78) 96),(R (R Z2483 u80 80) u110 110),Z3491⟩,⟨Z776,(R u36 Z1819 36),(R u101 (R u85 Z2742 85) 101),Z3684⟩,⟨(R u21 Z1048 21),(R u36 Z2022 36),Z2907,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1085 21),(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z291 78),Z4036,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1296,(R u101 Z2317 101),(R u96 Z3305 96)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4152,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,(R u96 (R u92 Z1639 92) 96),Z2580,Z3550⟩,⟨Z908,(R u101 Z1898 101),Z2794,Z3752⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3962 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),(R (R Z2140 u44 44) u58 58),(R u121 Z2981 121)⟩,⟨⟨Z376,Z4085,Z376,Z376⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2387,Z3331⟩,⟨(R u78 Z651 78),(R u36 Z1724 36),Z2639,Z3596⟩,⟨(R u27 Z953 27),(R u101 Z1941 101),(R u63 Z2823 63),Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R (R Z2193 u44 44) u59 59),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z443 65),Z4116,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),Z2437,Z3436⟩,⟨Z763,(R u36 Z1770 36),Z2691,Z3654⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1995 101),(R (R Z2880 u52 52) u64 64),Z3821⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4012 u60 60),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u96 Z1225 96),Z2252,Z3206⟩,⟨⟨Z495,Z4134,Z495,Z495⟩,(R u96 (R u78 Z1538 78) 96),(R (R Z2487 u80 80) u110 110),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u36 Z1840 36) u44 44),Z2764,Z3712⟩,⟨(R u85 Z1061 85),(R u36 Z2029 36),Z2911,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4041,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1312 u28 28) u58 58),Z2330,(R u96 Z3309 96)⟩,⟨⟨(R u12 Z570 12),(R Z4157 u60 60),(R u12 Z570 12),(R u12 Z570 12)⟩,(R u96 (R Z1656 u80 80) 96),Z2590,Z3566⟩,⟨Z927,(R u37 Z1906 37),Z2798,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3968 u15 15),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),Z2145,(R u121 Z3039 121)⟩,⟨⟨(R Z401 u80 80),Z4089,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 (R u92 Z1431 92) 96),(R u63 Z2399 63),Z3339⟩,⟨(R Z670 u69 69),(R u36 Z1728 36),Z2644,Z3604⟩,⟨Z969,(R u37 Z1960 37),Z2838,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u32 32),Z2198,(R u121 Z3137 121)⟩,⟨⟨Z455,Z4120,Z455,Z455⟩,Z1496,(R (R Z2456 u44 44) u64 64),Z3446⟩,⟨Z767,(R u36 Z1775 36),(R Z2698 u100 100),Z3661⟩,⟨(R u92 Z1023 92),(R u101 Z1999 101),(R (R Z2884 u52 52) u64 64),Z3826⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4020,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1235,(R (R Z2273 u76 76) u100 100),(R Z3210 u110 110)⟩,⟨⟨Z505,(R Z4138 u60 60),Z505,Z505⟩,(R u96 (R u78 Z1542 78) 96),(R u121 Z2516 121),Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2768,Z3718⟩,⟨(R u85 Z1066 85),Z2046,(R u57 Z2926 57),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u121 Z2102 121),(R u121 Z2973 121)⟩,⟨⟨Z335,Z4045,Z335,Z335⟩,(R u92 Z1325 92),Z2341,Z3318⟩,⟨⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z4163,(R (R (R u12 Z590 12) u28 28) u44 44),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,(R u37 (R u1 Z1677 1) 37),Z2594,Z3572⟩,⟨Z932,(R u37 Z1911 37),Z2803,Z3764⟩⟩,⟨⟨⟨Z88,(R Z3973 u15 15),Z88,Z88⟩,(R u85 Z1168 85),(R Z2165 u110 110),(R u92 Z3093 92)⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2413,Z3395⟩,⟨(R u78 Z714 78),Z1755,Z2675,Z3635⟩,⟨(R Z988 u91 91),(R u37 Z1971 37),(R Z2854 u127 127),Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1217 96),Z2211,Z3158⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,(R (R Z1521 u14 14) u32 32),(R (R Z2461 u44 44) u64 64),Z3472⟩,⟨(R Z772 u80 80),Z1810,(R u37 (R u21 Z2716 21) 37),Z3668⟩,⟨(R u92 Z1033 92),(R u36 Z2016 36),Z2893,Z3830⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4025,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2278 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u12 Z516 12),Z4143,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1553,Z2551,Z3519⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z2773,Z3724⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2053,(R u121 Z2930 121),Z3876⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
