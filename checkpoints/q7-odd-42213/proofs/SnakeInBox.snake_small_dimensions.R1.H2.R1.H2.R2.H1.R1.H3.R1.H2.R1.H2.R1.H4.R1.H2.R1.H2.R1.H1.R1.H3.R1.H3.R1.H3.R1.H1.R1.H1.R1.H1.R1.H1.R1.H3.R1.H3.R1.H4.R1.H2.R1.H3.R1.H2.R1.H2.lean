import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2693023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126459138850916) (lf 57349) (lf 57349)) (lf 385069) (lf 15906480325) (lf 2023635)) (node (lf 9731940485) (lf 106114751766697) (lf 52232641470535) (lf 3178773)) (node (lf 117110136316053) (lf 139101174472891) (lf 1827035) (lf 3195235)) (node (lf 14966841499) (lf 125908377247941) (lf 860261) (lf 16912449571))) (node (node (lf 2483101701) (lf 1417261) (lf 14027448519) (lf 136905708339416)) (node (lf 927837190414786694) (lf 29140480991253) (lf 9076798002144061472918) (lf 3227941)) (node (lf 118207768879251) (lf 4362592315) (lf 140752388292816) (lf 9664225296)) (node (lf 319523) (lf 98531217821735768159698950) (lf 1941739) (lf 13087703092))) (node (node (lf 1105927) (lf 8707709976289488437388) (lf 14027432081) (lf 68727664902204)) (node (lf 1812111379) (lf 4161159190) (lf 6376087635) (lf 3260721)) (node (lf 119307280507029) (lf 35738289143840) (lf 130307766132901) (lf 13087473688)) (node (lf 125906229469349) (lf 647245) (lf 139104127393965) (lf 15772155968))) (node (node (lf 1122313) (lf 11745419407) (lf 51132995624981) (lf 141304224751809)) (node (lf 46732801155093) (lf 12550824091) (lf 1810651) (lf 3260747)) (node (lf 10403094669) (lf 811075) (lf 495453140528185382) (lf 1597475)) (node (lf 127005338427527) (lf 1794243) (lf 7449747505) (lf 16644595832)))) (node (node (node (node (lf 1106053) (lf 138553766936676) (lf 1106053) (lf 1106053)) (lf 876591) (lf 15906480269) (lf 2056371)) (node (lf 11610988677) (lf 864788446912544912) (lf 51682885648454) (lf 3277079)) (node (lf 117110136283269) (lf 106115557138605) (lf 14967070935) (lf 3178861)) (node (lf 14966841487) (lf 1026937276964839618) (lf 128108608659625) (lf 1376323))) (node (node (lf 4630814725) (lf 4094009381) (lf 14966972615) (lf 8389615707)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 119311441764505) (lf 3211559)) (node (lf 14429642899) (lf 4362592303) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 1368227) (lf 127008023044231) (lf 1941613) (lf 126455917625396))) (node (node (lf 4764917767) (lf 7449485359) (lf 6107603027) (lf 1153060609606910172)) (node (lf 14161191059) (lf 4228358203) (lf 14967087323) (lf 3350935)) (node (lf 972861642219094152) (lf 141300197744817) (lf 1062977070778040484) (lf 126454038577176)) (node (lf 6641602578041397330052) (lf 647235) (lf 909415) (lf 14228676692))) (node (node (lf 1140924421) (lf 16040452239) (lf 50583239802900) (lf 3162371)) (node (lf 10182981059645083369476) (lf 35738222026805) (lf 16980353237) (lf 3277139)) (node (lf 14832607387) (lf 1859779) (lf 8781695141208057757862) (lf 14228414548)) (node (lf 97318121824393) (lf 5436448837) (lf 60480388137008) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 6376005711) (lf 1126035161941164210)) (node (lf 9731956871) (lf 3557187603) (lf 122610110881991) (lf 3293467)) (node (lf 47830433718291) (lf 139101174472877) (lf 14832836817) (lf 3252619)) (node (lf 122058542629006) (lf 1630279) (lf 128108541542568) (lf 15302197348))) (node (node (lf 13221568645) (lf 12685025453) (lf 14966972559) (lf 16980599003)) (node (lf 792713258540826760) (lf 103366241173652) (lf 16711885013) (lf 3162411)) (node (lf 18143619768341) (lf 12953575599) (lf 55531981545509) (lf 136349106503696)) (node (lf 55528894341157) (lf 5436399685) (lf 8389501005) (lf 138550545711156))) (node (node (lf 13355786375) (lf 4228243471) (lf 102157552558725185994768402) (lf 1153060608667254972)) (node (lf 12013756563) (lf 4501284810151336230938) (lf 68725718605909) (lf 3342661)) (node (lf 155037179535378) (lf 140750441922748) (lf 1892455) (lf 138548666662936)) (node (lf 3154436103) (lf 12175328519692063703106) (lf 909359) (lf 15302418532))) (node (node (lf 84122371432583) (lf 3288719377) (lf 121510599237829) (lf 3252619)) (node (lf 12147925139) (lf 68723839311925) (lf 2072797) (lf 3162463)) (node (lf 103364428988556) (lf 5167947781) (lf 1908841) (lf 15302156388)) (node (lf 128104447385737) (lf 7315497029) (lf 1007699) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 5302181903) (lf 2039929)) (node (lf 113811198713999) (lf 12148170899) (lf 9076798002144061571270) (lf 3293473)) (node (lf 5838659603) (lf 16980091061) (lf 1153043565163249872) (lf 10939924496)) (node (lf 158333969637400) (lf 5839052807) (lf 893035) (lf 16644374648))) (node (node (lf 11074183301) (lf 15906218149) (lf 663631) (lf 2072701)) (node (lf 936845489248256136) (lf 4228276263) (lf 1117012018962530456) (lf 3309867)) (node (lf 17593863946260) (lf 35738356260897) (lf 3984965149814424109092) (lf 11275534360)) (node (lf 10773348923200854310916) (lf 43985163288584) (lf 110016824868412175078228012) (lf 117660629778496))) (node (node (lf 11208417415) (lf 12819243183) (lf 14698602707) (lf 8188182590)) (node (lf 46730922074131) (lf 16845873339) (lf 1567320846287716428) (lf 3342663)) (node (lf 1794203) (lf 1597507) (lf 61029808136231) (lf 12080930868)) (node (lf 10847144907794593103878) (lf 1925325) (lf 131407344877742) (lf 1925187))) (node (node (lf 92918464454789) (lf 11215908654132681342992) (lf 972894631594852500) (lf 3326211)) (node (lf 12147957909) (lf 11658900736126696767532) (lf 6376087639) (lf 3293535)) (node (lf 120958896734348) (lf 55531042086981) (lf 8121032807) (lf 1335403)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 679987) (lf 14362173526))))) (node (node (node (node (node (lf 155653) (lf 15301697636) (lf 155653) (lf 155653)) (lf 483373) (lf 13758931085) (lf 2023603)) (node (lf 95117487743109) (lf 97318390276241) (lf 52232641470487) (lf 3227925)) (node (lf 12147925125) (lf 12685107381) (lf 14967038159) (lf 3228003)) (node (lf 12819030159) (lf 117111747289221) (lf 8121032805) (lf 16912769148))) (node (node (lf 4630585349) (lf 3288703013) (lf 14966989007) (lf 140754200363224)) (node (lf 1187857) (lf 33538661720085) (lf 9076798001593970114710) (lf 3309861)) (node (lf 10268893319) (lf 4362592315) (lf 140752254075088) (lf 13087408144)) (node (lf 417827) (lf 127008023109831) (lf 1958123) (lf 116560312827956))) (node (node (lf 2617319431) (lf 1433647) (lf 114912791199888) (lf 68727664771132)) (node (lf 3025491222364862709779) (lf 3355754518) (lf 8255168603) (lf 3178813)) (node (lf 84122707067016) (lf 35738289045536) (lf 128108474179749) (lf 116558433779736)) (node (lf 125905424130181) (lf 630851) (lf 1067481769849749676) (lf 136352327729216))) (node (node (lf 13745036271623) (lf 16040452263) (lf 46734814781461) (lf 17249050817)) (node (lf 46732801122309) (lf 16845856923) (lf 14832853205) (lf 3293515)) (node (lf 12684845205) (lf 1614019) (lf 131407277777095) (lf 1335363)) (node (lf 783718705347707014) (lf 1925339) (lf 7315726385) (lf 16912449603)))) (node (node (node (node (lf 1204357) (lf 15435915366) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1859795)) (node (lf 13758472325) (lf 1466419) (lf 51682885648406) (lf 3293463)) (node (lf 7822230218758660702340) (lf 12953559221) (lf 14967038159) (lf 3309933)) (node (lf 104463940632718) (lf 954875284410613892) (lf 136904835915945) (lf 1597608))) (node (node (lf 9463472261) (lf 7315234853) (lf 16040714439) (lf 8389615675)) (node (lf 114908697059469) (lf 32988905898004) (lf 16711885015) (lf 3227943)) (node (lf 14429642887) (lf 516155) (lf 15504023779) (lf 126453501706256)) (node (lf 1466531) (lf 963883583311200390) (lf 8389501029) (lf 12080472116))) (node (node (lf 4765048839) (lf 4228243495) (lf 5704933395) (lf 1153060609606910140)) (node (lf 10403111059) (lf 4094124083) (lf 14832853203) (lf 3178821)) (node (lf 118757524684936) (lf 141300197728433) (lf 1044961022799544484) (lf 10201423896)) (node (lf 8412490009117514285188) (lf 876623) (lf 7449927759) (lf 14362001475))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 46734747664404) (lf 3187075)) (node (lf 10268876947) (lf 68723839311931) (lf 1810645) (lf 3178845)) (node (lf 12684796045) (lf 1613893) (lf 9076843046387410583718) (lf 14362001443)) (node (lf 128104984289447) (lf 6241787981) (lf 60480119504944) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 16643981419) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 7449747535) (lf 16712130791)) (node (lf 113809185431687) (lf 483379) (lf 119311441649815) (lf 3326235)) (node (lf 1677910023) (lf 16980123837) (lf 17248788697) (lf 3187075)) (node (lf 122058542596238) (lf 5839118407) (lf 136355080093864) (lf 15436415078))) (node (node (lf 10000375941) (lf 15906250925) (lf 16040714383) (lf 16980598971)) (node (lf 936828446616682632) (lf 99517749035156) (lf 14564368537) (lf 3195179)) (node (lf 13745439023113) (lf 105565935583406) (lf 59930162274341) (lf 138548129792016)) (node (lf 55528357404677) (lf 4765294601) (lf 8389500973) (lf 12885450816))) (node (node (lf 10134610055) (lf 7449600047) (lf 14430150867) (lf 8255168575)) (node (lf 7748434236364146507923) (lf 12819341499) (lf 68725718556749) (lf 3211591)) (node (lf 155037179789339) (lf 1153027620231151792) (lf 57731273252903) (lf 1376291)) (node (lf 6912598055) (lf 1695949) (lf 7449927759) (lf 15435874371))) (node (node (lf 92918464454791) (lf 4362477613) (lf 119311307415701) (lf 3260675)) (node (lf 14295408787) (lf 68723839311917) (lf 14832804045) (lf 3211615)) (node (lf 120956615032972) (lf 6778691653) (lf 7047274597) (lf 15435874339)) (node (lf 128104984289417) (lf 7315628109) (lf 1007667) (lf 138552693194836)))) (node (node (node (node (lf 873787397950718084) (lf 138555109113976) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 7449862223) (lf 1153058410315186392)) (node (lf 11745222791) (lf 12550824083) (lf 8191327264458147414166) (lf 3326241)) (node (lf 5838659591) (lf 16980091053) (lf 122060556402896) (lf 11275468816)) (node (lf 158333969637392) (lf 6912794631) (lf 909419) (lf 16912810108))) (node (node (lf 13221666949) (lf 12684992653) (lf 663629) (lf 68727731888189)) (node (lf 936845489248239752) (lf 4228276247) (lf 1794139) (lf 3326251)) (node (lf 13745371906056) (lf 35738356162593) (lf 468429893160960036) (lf 98966247473176)) (node (lf 99517413531813) (lf 57179302821896) (lf 139104127590605) (lf 125357211287616))) (node (node (lf 13355901063) (lf 11879702671) (lf 14430134419) (lf 8188051518)) (node (lf 46732801122323) (lf 12819325107) (lf 1567320846287667276) (lf 3162443)) (node (lf 14698111123) (lf 565315) (lf 495453140528414790) (lf 12885426211)) (node (lf 96218610196615) (lf 1695939) (lf 131407344681134) (lf 1597547))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 990909030104334484) (lf 3350935)) (node (lf 14295441557) (lf 11658900734477227950124) (lf 6376054863) (lf 3318163)) (node (lf 10403111055) (lf 46734412128261) (lf 860263) (lf 1925283)) (node (lf 1044928033423917192) (lf 15906513101) (lf 67076786634802) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 15772450916) (lf 155655) (lf 155655)) (lf 876589) (lf 15906611405) (lf 2056419)) (node (lf 11611021453) (lf 106114751766673) (lf 47834326425623) (lf 3277077)) (node (lf 14295408773) (lf 139100906021045) (lf 1827031) (lf 3309923)) (node (lf 14966513807) (lf 125907840311429) (lf 991337) (lf 12080971828))) (node (node (lf 2483200005) (lf 4094042157) (lf 16040730831) (lf 2056315)) (node (lf 26940249612297) (lf 32988906012708) (lf 14564384981) (lf 3326245)) (node (lf 14429659287) (lf 4362592303) (lf 1859683) (lf 116557896908816)) (node (lf 811043) (lf 118211393151111) (lf 1925347) (lf 117659824472116))) (node (node (lf 4764803079) (lf 3288719399) (lf 1728595) (lf 68726725247036)) (node (lf 10134659219) (lf 4161060886) (lf 6376087579) (lf 3277117)) (node (lf 972861642219094152) (lf 35738154827808) (lf 130307497435301) (lf 117657945423896)) (node (lf 125906229502117) (lf 745549) (lf 1135037413930401964) (lf 138551351017536))) (node (node (lf 1140924423) (lf 12819226767) (lf 51132995510293) (lf 17249018049)) (node (lf 10182836929063844724740) (lf 9224227824150620029082) (lf 16980353243) (lf 3342667)) (node (lf 14832328853) (lf 1630403) (lf 9076870068535266394310) (lf 1597603)) (node (lf 1035923583015338118) (lf 1053962173398220994) (lf 7315529777) (lf 16913031292)))) (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 1695823) (lf 1859763)) (node (lf 918828891648401540) (lf 434227) (lf 47834259308566) (lf 3195163)) (node (lf 1237015) (lf 139101174472885) (lf 14967054545) (lf 3342701)) (node (lf 122056126677134) (lf 1026932878448541828) (lf 136904835899561) (lf 14228455508))) (node (node (lf 10000343173) (lf 7315365933) (lf 13893165199) (lf 1007707)) (node (lf 97316511015049) (lf 99517816152213) (lf 14564384921) (lf 3309863)) (node (lf 963853893275631750) (lf 516143) (lf 1876069) (lf 9664552976)) (node (lf 1859747) (lf 1035941177349128326) (lf 7315693645) (lf 15772057652))) (node (node (lf 10134560903) (lf 3154436111) (lf 6107619411) (lf 1153060609606779068)) (node (lf 12013723795) (lf 8254890043) (lf 9224371956933029675162) (lf 3227973)) (node (lf 118757524668552) (lf 106115624304816) (lf 1062975421309026468) (lf 15771828248)) (node (lf 8412526040113556504708) (lf 745539) (lf 7449927727) (lf 14362894422))) (node (node (lf 1677860873) (lf 1450033) (lf 50583239688212) (lf 3195139)) (node (lf 99516071190675) (lf 68723570860085) (lf 16980353229) (lf 3277149)) (node (lf 14832279693) (lf 5704884293) (lf 9076870068535266164902) (lf 14362632278)) (node (lf 128104447402121) (lf 7315529805) (lf 59380607877168) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 16644923512) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 6375989319) (lf 16712130775)) (node (lf 11745239183) (lf 417811) (lf 135804250415255) (lf 3178785)) (node (lf 47830433718279) (lf 12685058221) (lf 17248788689) (lf 3219847)) (node (lf 35736342700049) (lf 6912860231) (lf 136355080077480) (lf 1376363))) (node (node (lf 11074117765) (lf 12684992677) (lf 8781650092566125265038) (lf 16846119099)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 136903762026649) (lf 3244331)) (node (lf 18143619768329) (lf 1581121) (lf 486445941139456068) (lf 10200834072)) (node (lf 55528894275589) (lf 5436399625) (lf 68726792429645) (lf 13087801408))) (node (node (lf 11208351879) (lf 4058562945784431820814) (lf 14698586323) (lf 7449862207)) (node (lf 1220629) (lf 12685107379) (lf 12839492372788973043788) (lf 3260743)) (node (lf 1269907) (lf 140750441922736) (lf 61029808365607) (lf 1376419)) (node (lf 56628003266567) (lf 1679555) (lf 7449927727) (lf 15436636262))) (node (node (lf 92919001325703) (lf 3288702993) (lf 990910679573217476) (lf 3293443)) (node (lf 117110136283283) (lf 68723570810925) (lf 16980353237) (lf 3244383)) (node (lf 120958896783508) (lf 5704818693) (lf 66527500755045) (lf 15436374118)) (node (lf 792726454291169416) (lf 6241755149) (lf 811091) (lf 125358687682646)))) (node (node (node (lf 1089541) (lf 1925307) (lf 7449731087) (lf 140754200477928)) (node (lf 13892706439) (lf 837768498751226002) (lf 9076798002144061571222) (lf 3178789)) (node (lf 10256777027746147745798) (lf 9298023808194401697964) (lf 140752388325592) (lf 98965710602256)) (node (lf 1335331) (lf 56630687948871) (lf 876643) (lf 105565196386356))) (node (node (lf 13221798021) (lf 15906349229) (lf 663569) (lf 68726792364093)) (node (lf 1204243) (lf 4228177943) (lf 6376104027) (lf 3178801)) (node (lf 17593863946248) (lf 35738221944865) (lf 486445941139210276) (lf 105563317338136)) (node (lf 125905692598437) (lf 57179973926920) (lf 139104127590573) (lf 126456722931776))) (node (node (lf 13356032135) (lf 16040468655) (lf 14698569875) (lf 7382745150)) (node (lf 29138736029701) (lf 12819325083) (lf 14832853205) (lf 3195211)) (node (lf 12550627475) (lf 581699) (lf 495453140528414758) (lf 12886237248)) (node (lf 127005338443943) (lf 1794255) (lf 7449976913) (lf 1925315))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 990910679573102740) (lf 3178761)) (node (lf 99516071190661) (lf 106115557187765) (lf 1576312102422495310) (lf 3342687)) (node (lf 12819062935) (lf 55531042021381) (lf 8121032807) (lf 16643981347)) (node (lf 1044931881915957384) (lf 14027432077) (lf 2056439) (lf 136353804124246))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136354743648356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 14832738445) (lf 2056403)) (node (lf 13758505101) (lf 106114751733905) (lf 52232641372183) (lf 3227927)) (node (lf 14295670933) (lf 16980091067) (lf 1827023) (lf 3342691)) (node (lf 14966841495) (lf 125908377182341) (lf 136904835916005) (lf 12886278208))) (node (node (lf 4630683653) (lf 7315267629) (lf 14027448463) (lf 1024123)) (node (lf 44532435656713) (lf 32988906012692) (lf 136903762043093) (lf 3162407)) (node (lf 118207768879239) (lf 532543) (lf 6913040483) (lf 117657408552976)) (node (lf 1351843) (lf 127007486173319) (lf 2056427) (lf 125356405981236))) (node (node (lf 2617434119) (lf 4228259887) (lf 5839167571) (lf 141304224653501)) (node (lf 10403094675) (lf 34088216215574) (lf 4501428942933745877018) (lf 3309885)) (node (lf 118757524684948) (lf 106115691421873) (lf 1062977070778040516) (lf 125354526933016)) (node (lf 125906229436549) (lf 876621) (lf 1957999) (lf 14227767363))) (node (node (lf 1677795335) (lf 16040583343) (lf 50583239802948) (lf 141304157634752)) (node (lf 10182981044251920580612) (lf 1548349) (lf 14832804045) (lf 3227987)) (node (lf 12684845197) (lf 1728707) (lf 9076870068535266394278) (lf 14227767331)) (node (lf 97318121824421) (lf 1679437) (lf 60480388137040) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 5436465223) (lf 1728691)) (node (lf 1216014783430647814) (lf 3959857203) (lf 51682885550102) (lf 3277083)) (node (lf 1677910035) (lf 12953559213) (lf 17248805081) (lf 3285391)) (node (lf 122058542629014) (lf 1026937276495052932) (lf 136355080093924) (lf 14362673238))) (node (node (lf 11074084997) (lf 11879686309) (lf 16040845519) (lf 1007675)) (node (lf 114908697043081) (lf 103366241173668) (lf 136903762043033) (lf 3326247)) (node (lf 1253401) (lf 12953575611) (lf 59930162520101) (lf 15771762704)) (node (lf 1351717) (lf 1035945575395639430) (lf 7315693613) (lf 136351522422836))) (node (node (lf 11208302727) (lf 7449468967) (lf 5839151123) (lf 1139548160517701820)) (node (lf 14161207443) (lf 4228341787) (lf 1810525) (lf 3293509)) (node (lf 155035032051730) (lf 1153027620231151792) (lf 1062977070777794724) (lf 136349643374616)) (node (lf 1368103) (lf 876635) (lf 909391) (lf 15301640259))) (node (node (lf 9739988966106397196292) (lf 4362477615) (lf 119311307530437) (lf 3227907)) (node (lf 117108257235091) (lf 35738221977645) (lf 1810637) (lf 3293533)) (node (lf 14832607373) (lf 6778626117) (lf 9076870067985174806694) (lf 15301640227)) (node (lf 128104984289445) (lf 6241755205) (lf 1007715) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 7449731143) (lf 16577781975)) (node (lf 13892722831) (lf 12550840499) (lf 122609976533143) (lf 3244321)) (node (lf 5838675991) (lf 139100905971885) (lf 17248755921) (lf 83572547584016)) (node (lf 158331889188880) (lf 6912925767) (lf 1925227) (lf 1925288))) (node (node (lf 13221601413) (lf 11611185293) (lf 1712209) (lf 1135045110511911098)) (node (lf 936845489248256140) (lf 103366241058964) (lf 16711884953) (lf 3260715)) (node (lf 18143619751945) (lf 35738356260913) (lf 486445941139456036) (lf 10939990040)) (node (lf 10773132750418740527108) (lf 57179973926980) (lf 68726792429613) (lf 116561118134336))) (node (node (lf 13355835527) (lf 11879702695) (lf 14295916691) (lf 8188182622)) (node (lf 29138736029715) (lf 12685107355) (lf 1567303803656110156) (lf 3293511)) (node (lf 1532059) (lf 140750441906352) (lf 56631493189671) (lf 12080021539)) (node (lf 6912532487) (lf 1794253) (lf 131407143362735) (lf 876611))) (node (node (lf 84122371432581) (lf 4362477585) (lf 990910679573217428) (lf 3318163)) (node (lf 10268876933) (lf 11658630518499585720364) (lf 1826911) (lf 3277151)) (node (lf 120958896783500) (lf 6778560517) (lf 7047274597) (lf 1925155)) (node (lf 1044931881915957412) (lf 14027432133) (lf 811059) (lf 126458199326806)))) (node (node (node (lf 1409359877) (lf 1053944579064430754) (lf 4058707078566841466894) (lf 140754200477912)) (node (lf 13892968591) (lf 1482805) (lf 9076770979996205891734) (lf 3195173)) (node (lf 10268893331) (lf 1564735) (lf 140752388325584) (lf 105562780467216)) (node (lf 303139) (lf 56630687883271) (lf 1007723) (lf 12080144436))) (node (node (lf 7231862348606289805445) (lf 15906218125) (lf 14027448465) (lf 68727664902236)) (node (lf 1543675923) (lf 4161159206) (lf 6241869907) (lf 3211569)) (node (lf 17593863929864) (lf 35738289143856) (lf 130307766132933) (lf 10201096216)) (node (lf 99517145063557) (lf 57179973910536) (lf 130307497500845) (lf 12885778496))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 1744981) (lf 17249050873)) (node (lf 46730922074117) (lf 16845889723) (lf 16980353243) (lf 3244363)) (node (lf 14698111123) (lf 680003) (lf 468430992672604198) (lf 548899)) (node (lf 127004935774343) (lf 1925327) (lf 7449976881) (lf 16643981379))) (node (node (lf 756688309476966532) (lf 106114751783057) (lf 1761367) (lf 3244303)) (node (lf 117108257235077) (lf 12953559227) (lf 14967070935) (lf 3162467)) (node (lf 12819062927) (lf 97926681115943859833552900) (lf 8121032805) (lf 16644333688)) (node (lf 1044931881915941000) (lf 14832738501) (lf 2023651) (lf 138552827412566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a40ec3970911 0x6fc15b481f89ea 0x189c32d48218206 0x2096223848a9047) (w 0x209e11a823702e1 0x20a631f85f108cd 0x16ac1b985810a79 0x20b62f8865a9057)) (q (w 0x141c0c9805b0869 0x232417c25904ba 0x38415348318806 0xac241ac28d1067) (w 0x1a740dc48378616 0x20e600386690cd6 0x4e241dc1e90699 0x172432c483d822e))) (q (q (w 0x2106036813c907f 0xf92421c5f30581 0x122a422c5070a02 0x181c23b48478bf2) (w 0xa3416048498c92 0x213622384689097 0x213e08f81230035 0x126e24d86010941)) (q (w 0x128632f86650f89 0x21461978331043d 0x11da429c5270ab5 0x1c5436e48558202) (w 0x2166259878c90af 0x17aa42dc4470911 0x16343dd485d8af2 0x195a42fc7870f86)))) (q (q (q (w 0x141424e48618c4e 0x21962f8865690c7 0x111c23548678912 0x21ae313865890d3) (w 0x6ec0e08805043d 0xc9c32d486d834e 0x17a438c62710df 0x1c54346487383be)) (q (w 0x21d630182b08d1b 0xaa243bc281043d 0x93415f4879851a 0x1024327424d84a2) (w 0x19de33b868a90f7 0x2172345c1cf057d 0x1bec371487d8b92 0x21fe10583d10d72))) (q (q (w 0xac2440c6150c3d 0x107443348838532 0x6ec15b44198832 0x219e186864c883b) (w 0x133c442c2e70c99 0x82c33d86ba910f 0x222622984768d77 0x1932445c5f70a75)) (q (w 0x18cc10f488d8632 0x1a1e3888686911f 0x224607c80fb0f45 0x11da449c5c90cb9) (w 0x8bc10f489589ea 0x1dfc3f0801a912f 0x22660aa801a8fc3 0x226e0d381a903f5))))) (q (q (q (q (w 0x126a44ec5a90ca1 0x4340a5489f8a0a 0x228e31884cc9143 0x82a452c5f908d5) (w 0x13c444646b98d72 0x13241ff83e4914f 0x22a629085230852 0x56e22e815b0999)) (q (w 0x532455c5fd0c99 0x1f3442748ad81f2 0xb12427c1250eda 0x1840a648af864e) (w 0x22ce31386429163 0x22ca45ac327057d 0x3dc0a648b785e2 0x22ee20085c49173))) (q (q (w 0xeda45ec6350c21 0x17cc43748bf86d6 0x1882461c8b51183 0x1c4433748c58c26) (w 0x232600386b5118f 0x151c2a582390b89 0x8cc11c81fe9197 0xc5c10f48cd8b8a)) (q (w 0x231c36f4305860a 0x1902463c3d1000e 0x73c16148cf85e2 0x234e14682a491a3) (w 0x14da46ac0610771 0xb9c32048d78bde 0x236e1b9846691b3 0x23760ac84e50999)))) (q (q (q (w 0x152246fc1590999 0x17dc15f48e18b76 0x239614682be91c7 0x87a473c581076d) (w 0x102a183c3070636 0xcca18dc5c10076 0xb760c9818d05ba 0x22ea2e0c67b0cf1)) (q (w 0x15240ff854b0466 0x35423646798382 0x22ee2fa85348cf7 0x32c09648e988ce) (w 0x220e0788882825b 0x2392475c6270c7d 0x18c430848ed864e 0x23c6309861c91df))) (q (q (w 0x1eea479c2f10c85 0xd941d548f586e6 0x23e608b82c491ef 0xd121d5c4290755) (w 0x45c24748fb85e2 0x23fe2d9864091fb 0x2142480c5df0c81 0x240e1ab8355061e)) (q (w 0x11b2482c2ff06a1 0x16ac31f490786e6 0x20d2485c6271213 0x19bc003490d85e2) (w 0x17e4234466f8ce2 0x95c1a946718552 0x116445e490f84be 0x24461b987a6917b)))))) (q (q (q (q (q (w 0x1e9a489c3f10c7d 0x55c0bb49158b56 0x24660708878922f 0x82a48dc0e108d9) (w 0x245431f48c99192 0x24762f982a6922b 0x23ce47982f101c2 0x82a48fc7870f0a)) (q (w 0x17bc29a46b58d6a 0x1b7e36f83d09243 0x87a491c2fd043d 0x1f0418ac3150606) (w 0x249e2f88642924b 0xd0a473c37311cd 0x8d4158492984ee 0x24b607082a89257))) (q (q (w 0x5e214ec0d10539 0x55c172492f8102 0x24c6036871a85cb 0x11aa499c5bd0a91) (w 0x17cc32d493586d6 0x19ac3348006926f 0x19ae08b848c8cd3 0x24b249cc2e70699)) (q (w 0xf9249dc19f0346 0xa34161493d82b2 0x11ec1b583b8927f 0x250e33087869283) (w 0x152a4a2c1170585 0x17e42464947870e 0x252e06e813e9293 0x23da4a6c4a70c41)))) (q (q (q (w 0x5540ba494f80ba 0x254e13b834492a3 0x22624aac085016d 0x11c40bc81750102) (w 0x2240bc447188e6 0x255e1c3847c9133 0x4b60c8812d0325 0x188203bc0770165)) (q (w 0x12bc3104959896a 0x25760ac817492b7 0x11a24afc0c70319 0x114c24e496181aa) (w 0xb8c170861092c7 0xd9424b83aa85c7 0x16cc17a86408757 0x25960308142892f))) (q (q (w 0x215e1e888570de5 0x63216bc2d70639 0xc24491431d82aa 0xbfc187821e8613) (w 0x259e25b86229247 0x24f24b4c4470cd5 0x21140c9818f085a 0x141428d493d86ca)) (q (w 0x25b62f8846a92d7 0x25be2a584010a91 0x12324b8c4b70c41 0xdac23e4973888e) (w 0x25de210851a92eb 0x14da4bcc45308f1 0x17d42ad497b8bee 0x180423a497d891a))))) (q (q (q (q (w 0x25fe25884e90c3e 0x26063258541055d 0x188c30f85fd0c06 0x220625588809307) (w 0x192c304822f055d 0x10f41de422f8466 0x261e04a80b8930b 0x187a4c4c5c90cad)) (q (w 0x14ac2b5498b8962 0x22024c6c6130b0e 0x140c24c498f8cca 0x116427f84989323) (w 0xc3440c83089327 0x265e1b5854c932b 0x15724ccc8f508d5 0x72c157499b8a4e))) (q (q (w 0xada4cec211052e 0x10ac2ed499f835e 0x174c2ea887e9343 0x26962fa855e9347) (w 0xaca4d3c5c90ab9 0x26a607e814d005e 0x192a4d5c5ef0ab5 0x1eb442249ad8b52)) (q (w 0x141429048458f42 0x13fc270851c935f 0x26ce2d586409363 0xdcc4dac5ab0a79) (w 0x52c0168146936f 0x184c2c386209373 0x26f607c82b69377 0x21424dfc25706a9)))) (q (q (q (w 0x27061a88357050a 0x14f24e1c6090561 0xac40d78609135a 0x8cc1ab49ad856e) (w 0x192c32684050b86 0x26964d2848c938b 0x258a4e3c4f10c99 0xbc15b4963894a)) (q (w 0x3544cf49c9805a 0x27360ab81749397 0x273e12f805903c5 0x12324e8c5c90fd5) (w 0x198c45349d3872e 0x225e12c889693ab 0x225a4ebc0510ad5 0xd5c15882b7052e))) (q (q (w 0x27660808478912f 0xefa4edc60d055d 0x183415949dd887a 0x278630b856e93bf) (w 0x1a4f1c3fb0a45 0xc7c1a845c18b82 0xe5c2b049e585ce 0x27a60e382b293cf)) (q (w 0x27ae21e85c90bd5 0x17a2495c92b0565 0xb9c4cf49ed8b92 0x27be1cb87bc933f) (w 0x279a4f8c43d0bd9 0x21441aa49f38b92 0x27de1cb897293eb 0x15924fcc43d0e2d))))))) (q (q (q (q (q (q (w 0xc423c49fb8a56 0x18242d0864a93fb 0xc341a882b1112e 0x27fe1b98808912f) (w 0x280601a82370395 0x273a418c0371061 0x69c50049cf8352 0x18de2d386369403)) (q (w 0xeb22ecc5a30bb1 0xd8c1c443ad86ca 0xe2e1b1838a8713 0xe3a1c6c3630719) (w 0x6a40f1438f86c6 0x7960d481e483c7 0x176a1d7c365075d 0x16842e145db8b46))) (q (q (w 0x17162d085c48b87 0x7220e5c1a70395 0x69c0e641c9834e 0xa76170829c839b) (w 0x2682170c6151299 0x3e441b494d8b46 0x16e62cc85b8906f 0x11420ecc1a103b1)) (q (w 0xd6c1bf445186be 0xe861ae83a086ff 0x14a20dbc19f036d 0x67c0dc45298b3a) (w 0x24963ae89248373 0x8ba4bfc65f12fd 0xd8c454422f862e 0x22a62d088cc862f)))) (q (q (q (w 0x1062466c21b1339 0x15ec4f9441989f6 0x26862cd89a2933b 0x11c2417c25b105d) (w 0x15ec4f5447186c6 0x271633189c49347 0x1a41cc19f1071 0x19b400346758cea)) (q (w 0x1e33980068cdb 0x82a339c6b10415 0x1adc10546b18d66 0x1ace36d83d08417) (w 0xf4235bc6dd07a1 0x1b8c1e846db8dc2 0xf4637283d08dbb 0x1142370c6e708a1))) (q (q (w 0x1c0c29444518dd2 0x1b9638385288dc7 0x14a2373c7010a51 0x1bfc29446e98e0a) (w 0x1a9e38986a68a53 0x19ca378c7130de1 0x1c4c35946738e26 0x14a638985288d67)) (q (w 0x19b234fc7150d3d 0x1c54358466d8e2a 0x1ade38a86b68d63 0x1a0a373c7150dcd) (w 0x1c4435046838e22 0x1aae38886aa8d43 0x1b82366c7110d99 0x1c4437146e18e22))))) (q (q (q (q (w 0x1b0638786c08dc7 0x1a36ac70f0da9 0x1c3c10540078e1e 0x1b6e38786da8417) (w 0x1a62348c6fb0d21 0x1bec36746998df6 0x1b5e37d86d68d9f 0x1be2377c6fb0ddd)) (q (w 0x1bec33a46f98df6 0x1b7637d86dc8ceb 0x1a4a352c6c90d49 0x1b2435746938d92) (w 0x1a6e364869a8d5f 0x6a364c7dd0035 0xd9c00d43db87b6 0xd8e1b1801a86cf))) (q (q (w 0x6a37dc7610035 0xd6400d46ff8fb6 0xd961b2801a86b3 0x6a1b4c3690035) (w 0xf8400d43d587aa 0x1c063c5801a87c3 0x6a381c7d10035 0x1ed400d47058f92)) (q (w 0x1c3e3f2801a8e0f 0x6a388c7cd0035 0x1d0400d47138faa 0x1d063d0801a8e2b) (w 0xf9200dc7230035 0x1d941f240198032 0x3e00783e48e47 0x1c8a00ac01507c9)))) (q (q (q (w 0x1dec36443e58ef6 0xa760d5829c8d93 0x1bfa37dc19d0df5 0x1d8c1ac46ff8ef2) (w 0xda60d6836886b3 0x1ba2372c1a50dc9 0x69429446e9834a 0x1b9e0d286e68a53)) (q (w 0x1c02371c1a50dc5 0x1dc438147018eaa 0x1c163b487048e07 0x1c3a383c75d0e0d) (w 0x1db4388470f8f06 0x1c4e3ba87128e23 0x1d0238ac7370e29 0x1c6400d47238eb2))) (q (q (w 0x19e62c686788037 0x232238cc5a90a99 0x72a3a0c291051e 0x1d86159892b005e) (w 0x3c00a80190fc1 0x8f43264765902a 0x1004303878b8b86 0x13a4424847708fa)) (q (w 0x1ed614682a68f43 0x1f260e082990565 0x1f3607780ff0e01 0x1f4613b85ab13e1) (w 0x19ba3eac3970f51 0x122c247844f0732 0x1f762e487a88fb7 0x1fa23f2c1bf0565)))))) (q (q (q (q (q (w 0x1e2c32449eb8b06 0x27ce22b83628f17 0x19624f8c58513e1 0x18942b78a038b8e) (w 0xa2c1604a058c0a 0x282601c82ae940f 0x87c466c8cd052e 0xd5c1a8822f04b2)) (q (w 0x28040bc4a0b912e 0x17bc31f4a0d856e 0x11244634a0f8a6e 0x25ec16048c78896) (w 0x28460d7853a92f7 0xabc20282390b85 0x17f4301864b0c9a 0x285645282a69427))) (q (q (w 0x19443268233111d 0x1854253861e911f 0x282e1868a0a942f 0x233614b88cd0561) (w 0x2866142827f043d 0x1c1250dc10f0cdd 0x166c2f44a1d81e2 0x116446e4a1f8b32)) (q (w 0x34a46ec6310a12 0x55414c845b0252 0x281c15a4a2181e2 0x16e2511c0d50262) (w 0x11a2385c6dd0e16 0xa541604a258892 0x11aa514c10f144f 0xa42364a2b81aa)))) (q (q (q (w 0x192c20285c2945b 0x28c62fc82c0945f 0x1b12519c6330c99 0x1a1217dc2fb0416) (w 0x4241ac4685800e 0x41c23b4a3581ea 0x11da51cc4f5146f 0x14243b24a3b8212)) (q (w 0x17242ad4a3d8a16 0x1c1a520c527147f 0x290e00780150032 0xafa522c0810175) (w 0x16a42f34a478be6 0x16642cd85e69493 0x69429b876e9497 0x44c50d4a4d833e))) (q (q (w 0x293e2e485e69437 0x1f8c528c5ab0a69 0x294e1ad83610f9e 0x16642cf8641102d) (w 0x295e31389b294ab 0xbda52cc7f30fd2 0xc7c1a94a5b8d86 0x100c01b838c94bb)) (q (w 0x297e083817908f6 0x17ea530c59f0c7d 0x18ac3214a638526 0x4a409587e094cb) (w 0x91c124865894cf 0xd7c1ad846694d3 0x91c124865c94d7 0x9145238a6894db))))) (q (q (q (q (w 0x98c1824a47848e 0xb12537c1a90b46 0x2982538c247048a 0xde44744a618b32) (w 0xbac5324a738b6a 0x29d6490863e94cb 0x3a253bc5b507d2 0x1242af40e98d0a)) (q (w 0x11b41bc88c68abf 0x156a342ca6b08d2 0x157a53cc4150836 0x17dc160455f808e) (w 0x29f6293853494f7 0x14f253fc3050569 0x1932540c3ef07e6 0xc34541c2b50c12))) (q (q (w 0x167c2cd8656950b 0xc8c317865a950f 0x2a2e2fb85349513 0x157a546c3f30a69) (w 0x114c23d4a8f8a4e 0x2a4e2d486489523 0x2a562db82250c81 0x190254bc3230681)) (q (w 0xf41b14a999242 0x54634681509537 0x2a762db88d71529 0x3c00c80150e05) (w 0xc343c18994953f 0x2a86083847a932b 0x69c54d4aa388a6 0x2a96086849a9537)))) (q (q (q (w 0x290a553c4f70935 0xfb44744a438f82 0xe445534aa987d2 0x16642ce8534954f) (w 0x2ab631786589557 0x2a5a557c2f31191 0x543884a9785d6 0x2ac63fd8019001e)) (q (w 0x126a559c44908cd 0xb0251eca67147a 0xffc1c648c19182 0x3d41ffc47708f2) (w 0x3c1c64ab58016 0x114c2538476956f 0x6ac0d382ae9573 0x4341c884a29577))) (q (q (w 0x128c305856a957b 0x2b0615d85fa957f 0x2aea561c30b056d 0x28040b84ac58616) (w 0x23bc1f24a01856a 0x2b1e1b483650356 0x78a564c3271181 0x2b2e2b5856504c6)) (q (w 0x20fa504ca090561 0x116c1b34acd8c4e 0x2b460438178959f 0x2c2569c095016d) (w 0x10942ed4ad58122 0x2b6635281b695af 0x2b6e1b785b50a69 0x6da56eca6b0f8d)))))))) (q (q (q (q (q (q (q (w 0x10041c64adf8d42 0xd741ad83b695c3 0xedc03383a095c7 0x2b9e1ca83b695cb) (w 0x20a2572cae5077d 0xafa574c5b506f2 0x2bb61928aeb83a6 0x286c577c1d70585)) (q (w 0x2bc635c86b50cea 0x2bce209840f0ab5 0x17ea57ac391076d 0xac05b4af78516) (w 0xfdc3b2402b8172 0x2bee314864295f3 0xeb257ec22b036d 0xd922b1c5630856))) (q (q (w 0x139c26e80c5001e 0x2bfe02d847508f2 0x187a1d5c05b0755 0x762580c615095e) (w 0x3e41584b038236 0x63413280a0960b 0x17244304b07831e 0x2c2e32f861e9613)) (q (w 0x17a2586c16d0165 0x198c44b4b0f8b56 0x2c4e274847c9623 0xeea3b0c7610299) (w 0x4944314b1586e6 0x13c4eb4b17895a 0x2c66027856e93af 0x187a58dc5a90a69)))) (q (q (q (w 0x10a41d64b1d8cc2 0x185422d849f093a 0x2c7e091814a8853 0x2c862e583950ab5) (w 0x72a591c0ed0e01 0x532592c03d0a86 0x51a593c147009a 0x24ac0e54b29824a)) (q (w 0x115423d492b8566 0x161c29585469657 0x2cbe0788700965b 0xbfe17f8a191205) (w 0x122a598c26d0bd1 0x161c30e4b33822e 0x195a59bc613166b 0x106420f4b398b9e))) (q (q (w 0x107e2e783930833 0x1b7a59dca1906ad 0xbfc4e04b3d8d42 0x27061b9853a85ff) (w 0x277259fc4a51111 0xdcc2354b4180da 0x2d1603689849687 0x11aa5a3c10313d1)) (q (w 0x15cc29b4b499176 0x40c5974b4b8a4e 0x12f42608468965f 0x6840d182be969b) (w 0xd7c1ae866a969f 0x1f3c2bf8a5296a3 0xd7c070846a94a7 0x189c3f14b5386b6))))) (q (q (q (q (w 0x17ea5aac51d0cc6 0x199428e4b578c4e 0x11d401d847696b3 0x2d7603d88b896b7) (w 0xadc15882991535 0xee25b0c47b16bf 0x11ac3e343b9886e 0x2d965a887ca96c7)) (q (w 0x19625b3c0c706b1 0xa342fd49019202 0x2dae1b0835f16d3 0x2db632f84b70a39) (w 0x294a5b3c0ff16cd 0x2d542fd4b6f8c72 0xeda5aac36106be 0x2dc61ad835d0b0a))) (q (q (w 0x2d9242ac4b310a9 0x19ac3e54b73894a 0x2dc621b8b7096eb 0x70415b4b778a36) (w 0xd7c1668a6296f3 0x2d9c23b42cd86c2 0x146a5bdc4ad08a6 0x140c4bb4b7d886e)) (q (w 0x146c03083b892ef 0xd740928505028a 0xd7c51584ad06b6 0xee65bd87c706b6) (w 0x2dee1af835d0919 0x21a406a88d50289 0x51246ac35b06ba 0x1f1c5b3847d0062)))) (q (q (q (w 0x235628d843711aa 0x3540a1807b0f11 0x235425987c710d2 0xd7c1ae848909ee) (w 0x1f2c5bd810d06b6 0x5541ac43b98772 0x79c2b343b98772 0x64007835891ab)) (q (w 0x2dfe27583b896cf 0x29aa5c0c1bf0f11 0x2e0e3e38a6b899e 0xeea1dcc3b916fe) (w 0x13ac3e34b7f80c2 0x185c24f4a6b94d6 0x2e1e1898650970b 0x1e225c4c54508f5))) (q (q (w 0xc3415b4b8b96f2 0x2e065c08358971b 0xc345c080d10561 0xc2c5c540d1971a) (w 0x2d8a068c0d114a6 0xd7c06880d5146a 0x18942fd40d186b6 0x6e251ac36106be)) (q (w 0x4141ac4b818d42 0x129423b4b8b818e 0x1f1c22984f51716 0x2e365a887cb16a6) (w 0x1f8c1b0835f16ad 0x3443cf828d171a 0xada068c3b90e7e 0x71c1c38a9102d2)))))) (q (q (q (q (q (w 0x156c2f0834482d3 0x2b8c1dd87d3026e 0x152c31d85710b12 0xd74145860d0bf6) (w 0x27a41b0835b06be 0x1c8231dc789038e 0xeec21b806d0166 0x16141ad835d15c6)) (q (w 0x5e40078315013e 0x18ec0188037070a 0x11ac26787d90ec6 0xd640b487c715ba) (w 0x1f2c1ad835f02aa 0x5a63d9873f16a2 0x5a4063810306b1 0xe1c252847882d3))) (q (q (w 0x114c5c5815506b2 0x5a43cf8b530f8e 0x2dbc39f8b510f96 0x3443f183b902b2) (w 0x1f4c2bc8a3e82d3 0x12945ba463b8c2e 0x2b8e1af835d16b6 0x13a4571845316c9)) (q (w 0x9cc17d4ae386b2 0xd0c1a0862f04de 0xc9c1458a230bf6 0x40c3c481bf056a) (w 0x2d4c3cf846b0632 0xd6c3eb875f06be 0x218a5b7c63906c2 0x2dbc3e34863821a)))) (q (q (q (w 0x1cfc571873f0f66 0xd640b480d10772 0x89417d40d182aa 0xd0c1a08a47059a) (w 0x13d455c8b7482d3 0xb361af835d1716 0x13d423e80310299 0xb3439f84b501fe)) (q (w 0xc9c19f42cd86b2 0x141c1fd800e95c7 0x12dc5b68b6f8a46 0x28d43244b758cbe) (w 0xa3441a873f16ea 0xb9c27883190f3e 0x147251ac65f0fb2 0x12ac5b24b6f96de))) (q (q (w 0x2dd439f8b6f16cb 0x197c3ec84f10ca2 0x1b409f4a35946a 0xb3451a87c696df) (w 0xd6406887df02b2 0x229e32f88a6859b 0x51a51ac43f0a41 0x129c24e4b75896e)) (q (w 0x197c4e34b8b8c2a 0x2e3603e8142938f 0xd025c7c6130c35 0x12c444a4b91864e) (w 0xb360aa82cc9727 0x13dc28284890f95 0x2e5e5bd87ca972b 0x12dc5ccc6650c45))))) (q (q (q (q (w 0x2e7627b88709737 0x1f4c5cfc58b0f11 0x19943d98327107e 0x1f2c30a88810c42) (w 0x2d943f1862716a2 0x2e3e2c38b8e9743 0x1cfa5d1c4cf0a35 0x1f7c16683b91742)) (q (w 0xc9c41f40d181a2 0xee62c68788859b 0x2e8624c805b0939 0x2e9609583a50935) (w 0x1e242c68a410f9d 0xd742b88b9f0fa6 0x114c2538ba0974f 0x18544ad4ba98c2a))) (q (q (w 0x12ac30a862092b7 0x128a5d3cba71757 0xe2c2a54bad8256 0x2e7c4624baf91c2) (w 0x2ec6309861e973f 0x2ece25b8b510e7d 0x2ed61af835d0911 0x2e9c3e58bb3173d)) (q (w 0x2ee631382cc976f 0x197c33287e30f66 0x2ef627b85189777 0x17f41c684010c91) (w 0x2eec274861f12fe 0x2ecc00483b90fa6 0x17f40b1864c8773 0x2eec5d983b90c36)))) (q (q (q (w 0x186a1dcc4e90fa6 0x212458986010a7e 0x2ecc1dc8b930f42 0xee627487d31776) (w 0x1f1c1ad835f1455 0x13dc5b6873e9093 0x1f1c1ae885b16a2 0x64a1dcc3b91706)) (q (w 0x13dc584497f8246 0xee43f18a6b0a3a 0x1f2c3e98bb31776 0xee65db8ba701a2) (w 0x128a5b6c07503f9 0x3ec44a4b83874a 0x5125c9c4530952 0x2e9e1ad835f1456))) (q (q (w 0x21ba5d9c0750f11 0x20bc05c4bb789ee 0x1f5c3af8168905f 0x13f44604169864e) (w 0x1bac37881690262 0x2d4c56e846b09b2 0xd6c1af83c908be 0x5a619383cd0786)) (q (w 0x1f1c229863b1741 0x18e41b0835d02d2 0x181c5d043c38f96 0x278c32843c98bfa) (w 0x18ee331851c879b 0x2e4042827d043d 0x1b439080910166 0x2dc42c283bb00c2))))))) (q (q (q (q (q (q (w 0x1f643b1835d0f12 0x1d7e0ab86f186b6 0x1f5e0868127172d 0x5145d380fb0f8d) (w 0x1d7c39f87d71766 0x3543eb81429183 0x12cc3e3835b10d2 0x1cfc46084ad0f96)) (q (w 0x3441dc87df0ebe 0x3443af873f1766 0x50a068c3b90fbe 0xc2c0ba43b98246) (w 0x12940b487c68ebf 0x63a0b4cb510f96 0x4f418f87d7821a 0x1c840ca806d0682))) (q (q (w 0x288437883590102 0x5cc1738303173a 0x5a45a887cb02ea 0x41c5b1416981a2) (w 0xd7c0b486f181aa 0x1f1c5a9879f06b6 0x1e7a0b4ca6b16e6 0x2d4c26780d50ebe)) (q (w 0xd6c1af8add08d6 0x3445b988c18f8e 0x25920b4c1690f66 0x2dec1dd80d5021a) (w 0xd6c1af835d08d6 0x12cc3e384ad0f96 0xaca0b4c1690e7e 0x35443449658382)))) (q (q (q (w 0x5a62c2816896a7 0x2d9a5b1c45708ed 0x17125b3c7d9002a 0x14ac2a54b73847e) (w 0x2e9e27f88a2972f 0x344278831902e9 0x22cc1738b789767 0x2eee2298477099e)) (q (w 0x1ecc2678b9d0a35 0x2dc45dd88c115ba 0x2d4452987cb0f12 0x5a40688bb30fc6) (w 0xd7445883ba9183 0x1cfc0b4858506b6 0x198c43348b19182 0xd6c1ae83ba9183))) (q (q (w 0xd7c37888b094a7 0x140c5b346f186b6 0x13dc24487cb09fe 0xd7c1ae8b710a36) (w 0x1c8413b8ae29163 0x5d417388b1010e 0x34456e84cf02e6 0x2daa390c1691092)) (q (w 0x5d418987e30c4e 0x1bc4424879f01a2 0x1c8653587210f66 0xd7c1ae8b9516a9) (w 0x22c2424c4eb051a 0x3ec23e81730806 0x5a439084eb01a2 0xf0c079835881a3))))) (q (q (q (q (w 0x114c282889516b6 0x34439f866b0f96 0x1ecc275835f06ba 0x1e7c0b487211092) (w 0x2e745bb40d18de2 0x21243d980d10fc6 0x13ac378879f02d2 0x181c32440d18e42)) (q (w 0x5a61fb83fb08ea 0x5da1e1c4ef0a35 0xbcc47f46f1810e 0x34430f87de8e43) (w 0x184c51f87d29093 0xd841ae85711092 0xb02424c0d10fbe 0x29ae14688b1864e))) (q (q (w 0x21243114add822e 0x17aa424c0d10fbe 0x17125a8c277087a 0x2b343f14b55847a) (w 0x2d9c5cf87d296cf 0x197c33287b3064e 0x1ece06887df1092 0x1882424c4e10999)) (q (w 0x2d9439f4b678b16 0x3443ef87b3096e 0x1cfe17882a481a3 0x5123d9c1af0a9d) (w 0xeb424c4b65824a 0x2dc60ef81fa96d7 0x12725bbc10d0585 0x16a42f64b9588b2)))) (q (q (q (w 0x10dc28f4b9f8c9e 0x2eee25a861e9767 0x2a4e29a84cf1525 0x11d25dfc2f114ad) (w 0x4041594bc189d2 0x70407682b29787 0xd841ae8a3e978b 0x2f1e2be855a947f)) (q (w 0x15aa5e4c0570325 0x152a5e5c567129a 0x211c1614bcd88e6 0x3c00c8704979f) (w 0x2b3a5e8c7ef002a 0x185c24d849d0752 0xea40488872959f 0x3ac07b870490e7))) (q (q (w 0x13bc043817297a7 0xc8405f88c897ab 0x232615f8aed0586 0xaba5ebc25d0bb5) (w 0x21da5ecc1c1052e 0x185c47b487784f6 0xf425edc5670ad2 0x21fa5eec3f3097a)) (q (w 0x186a5efc32b065a 0xf40e44be18962 0x18fc1f783b68393 0xbe25f1c5b10876) (w 0x94c164820b0d8a 0x2f9e08382b297cb 0x1702590c57b1641 0x1c525f4c0db01c6)))))) (q (q (q (q (q (w 0x1d3400780150032 0x257e062895e97d7 0x2e9e26f8459174d 0x45c423c8470581) (w 0x2fbe169821e97db 0x5123a0c741054d 0x12b424d4bf18246 0x2e065c086b497e7)) (q (w 0x46c161804b0919 0x2fde2c6875297eb 0xb0a5fcc0d516e9 0x4345fdc1a30342) (w 0x6844d34bf997f2 0x12d44ec4bfd834a 0x29362d58a4c97ff 0x1bea3f2c1090fc9))) (q (q (w 0x283a600c0ed01fa 0x21942454a0f8b56 0x68c0d088b490cb 0x301630782b29807) (w 0x228403a8c01028d 0x2f644e248a1821a 0xd5c43b835105be 0x1d4c601875b061a)) (q (w 0x1d6a4e2c777033a 0x6844e28663116a 0x71449949c58346 0x301e18f8b4e9803) (w 0x2fea439c07310e5 0xfc41db4c09822e 0x1dbc2d585369817 0x303e200838a981b)))) (q (q (q (w 0x13dc4c44c118062 0x300c4c7875a9827 0x184c4ce8772982b 0x305e33281a10c3a) (w 0x303460a876b17ee 0x6940cf8c170ae2 0x30543b589c50f02 0xb1c450875297ef)) (q (w 0x68c0d084b7064e 0x1cd2163cbf70eb6 0x68416388a1928a 0xb1e60a876b0346) (w 0x251609289b9159d 0x2fde601834d0eb5 0x1e043b7857f1499 0xb1e163877d138a))) (q (q (w 0x1dbe2b4842117b5 0x2fda17ec2fd17b1 0x301c601875b0616 0x300c3ad82fd10ee) (w 0xb1c3a98777033a 0x271622485fa858f 0x29362b3842b11ed 0x2fec08684b3028d)) (q (w 0x11da5fbc76701f6 0x2fdc4504bfb89d6 0x151a450c1a30342 0x68c5ab4bf787f6) (w 0x22864508447034a 0x2d5e163893b0ead 0x300e204823f0b85 0x67c0d188850549))))) (q (q (q (q (w 0x1d6a603c2c70eae 0x301c331875b91da 0x22843c081a109e2 0x6940d185fb0c4a) (w 0x1e0622382c70eae 0x1d5c0cf81a30551 0x2fe439a48a1858e 0x67c0d1893b0552)) (q (w 0x23f25fcc2c70eae 0x3544ba48fd872e 0x301e173835092eb 0xa6c22b815d01a5) (w 0x1ec03a88770df6 0x1ddc0ce8143069a 0x35415282e70ea6 0x1d9c0cf81a31142))) (q (q (w 0x1cd416387570f02 0x67613e898682bb 0xc7c086815d0eb5 0x68c0d08b4f0586) (w 0x148a0aec2c70eae 0x18b42fd419f8846 0x1d6e2bc8bfc8df7 0x188a0aecc0902b9)) (q (w 0x15c417047778956 0x1daa3c0c15d0ed6 0x1dca4c3c15d05c2 0x1e044c3858b134e) (w 0x6960d281a10ea6 0x6960d28bf90ecd 0x1df23a9c07b0299 0xe2a0d2c1a50eb6)))) (q (q (q (w 0x13b41e6475b807a 0x114c2528894879b 0x1e0627588888efb 0x18de0ac86370c21) (w 0x1dac49d84a50ecd 0xb1e163875702ba 0x1dac16384ad0e69 0x218c16142c782ba)) (q (w 0x114c16381a30342 0x5743b58b570ece 0x1dac0d287730c2e 0x4340a3873502ba) (w 0xb1c0d181a10586 0x1ba20aec8a101aa 0xd8437141a186c2 0x6961b086e48347))) (q (q (w 0x1b9a163c3610a51 0x10245b9436186c2 0x1b8e2298b8a8a53 0x5a2372c575151d) (w 0x4ac439416987f2 0x1ba62cc8bdc8dcf 0x1f4239ac5731481 0x134c57447578b02)) (q (w 0x4600884288ecf 0x2942214c5990e15 0x17f4502470b8afe 0x1dce1118a9c8ed7) (w 0x15b220fc4fb083d 0x2f122b4c5690bfe 0x115c55a456d8532 0x218e2698a728fa3))))))))) (q (q (q (q (q (q (q (q (w 0x29da439c3eb1551 0x10e420f488987d6 0x2a0c3038b88883f 0xc6427a864d0ca2) (w 0xf457048a1820e 0x2a0c328860708f6 0x13d40838319111a 0x261e60181789277)) (q (w 0x6942fd49a78ca2 0x46415d85c1140b 0x122c4118399072e 0xdd40ae80d10912) (w 0x111c233844706e6 0x29de0da82a89483 0x2092541c44711b5 0x13944464a8f822e))) (q (q (w 0x10dc1de44e58c62 0x2a761cb8968911b 0x2aa622781110919 0x12e428e4ab5872e) (w 0x19d42e886b895d3 0x17cc148828f0cae 0x5742d785330552 0xb2416582be969f)) (q (w 0x238e471855c96af 0xe32123c249048e 0xe5c2ad4b738a86 0x4ea5c5c5271713) (w 0x201454f4bc5822e 0x2f762fa8468953f 0xdbc5fcc5ad0a69 0xa541614bfd8bea)))) (q (q (q (w 0x244c2334c038232 0x9c557491389a6 0x57423484670c86 0x19a434080e4955f) (w 0x10441de40e582ba 0x48407681469813 0x3056259814c981b 0x27c260bc1010285)) (q (w 0x235c4d94c198b56 0x6400d48d78b56 0x306e3978015001e 0x3920cfc19f0a39) (w 0x307608b81190236 0x11a42368375118d 0x307e0ae863d0b62 0x17aa610c4f10c9d))) (q (q (w 0x2ce2611c245049e 0x12945e04b398be2 0x17ac1138428984b 0x13042284c278bce) (w 0x99411d8bee88a3 0x63c0c6817302ea 0xafc023811c8477 0x17424d42658582)) (q (w 0x14424d4bef80b2 0x4a45674c29809a 0x30ae00b800b0a0a 0x14dc1f885af10fd) (w 0x195a1f8c15d0a76 0x1962616c62d09f2 0xdec2354c2f9086 0x13e427d887e9863))))) (q (q (q (q (w 0x160c1db4c3382ba 0x20ce1478832986b 0x30de220843f001d 0x19a24d0c15d1341) (w 0x574003466982ba 0x19b60ae866c800f 0x1702463c15d118d 0x57433745c182ba)) (q (w 0x19d60ae86748cdf 0x1aea35cc15d0d71 0x57435a46bb82ba 0x19ce0ae86728d6b) (w 0x82a358c15d0d61 0x5743ed420b82ba 0x1a160ae86848fb7 0xbea43fc15d10fd))) (q (q (w 0x57407442fb82ba 0x286e0ae8a1a81d3 0x2322578c15d15e1 0x5745f248c982ba) (w 0x2f7e0ae8bde97cb 0x2fa23a0c15d0e81 0x5745c04be982ba 0x2e06079870082bb)) (q (w 0x30e62c5858d1001 0x30ee43f836f0a69 0x30f607580f70fc1 0x30fe33a86ad03b1) (w 0x1ae2620c6db0dd9 0x1f40fa4c438cea 0x311e27d865c988b 0xf42624c4ab1615)))) (q (q (q (w 0x17dc2ae4c4b8b82 0xcb44724c4d8586 0xbc0fb4c4f83a6 0x8f40bc4c5183fa) (w 0x30a40a24c53847e 0x1bac26b4c55824e 0xeb424d4c578d66 0x9441c4c59959e)) (q (w 0x239262dc2a5054e 0x2f7c43f886b049e 0xbd417684d309a2 0x195c20885e698bb) (w 0xa8c29e4c5f8b9e 0x31861b9858308d6 0xe640ea85d50ac1 0xf4436f8be90346))) (q (q (w 0xe4c24441d590fe 0x2fa40d24c6389f6 0xa92632c3970732 0x2fc0724c678362) (w 0x10141fd851a81cb 0x31a61b68c4a880b 0x1874635c58b0f2d 0xb02636c6130692)) (q (w 0x31c61468c6f822e 0x1e5a639c1e30add 0x169c3254c75850e 0x1d6c2a44c778b42) (w 0x16942d083d90a8e 0x31e602888f68eb7 0x151c2b4836b15e9 0x16ac40282bf039e)))))) (q (q (q (q (q (w 0x16842d1828d13e2 0x2a7a57ac43d0b4a 0x9b457a85891832 0x31b440a8585063e) (w 0xf8c1ef82871836 0x13c43284af587b2 0xd1c2d08af51032 0x31ba57ac7970692)) (q (w 0x1e5a63dc2af0516 0x19ac1c8856903de 0xb0416285f9039e 0x31f663d85a3022e) (w 0x12cc3fd8c7f97d6 0xf8c1ef83d9094a 0xd1c57a87ad063e 0x2d7c30789d89903))) (q (q (w 0x27660808b270562 0x16942d181ef11a9 0x159c02e856491ab 0x2a6c46a8b2516bf) (w 0x180c307829908f2 0x168c10982b70562 0x168c5af4b258b4a 0xc7c3454c838b4a)) (q (w 0xea463d87fa8d17 0x31ec345856e98f7 0x168c301828b055a 0x1e5a156c31f0b4a) (w 0x31f43fd468b91aa 0xab4157868b0c2e 0xf8c4ec8beb063e 0x42436483d907be)))) (q (q (q (w 0xd1c6408b2501ea 0x2faa156caf50f5a 0x1fec0a584470cd6 0xe441d4805100b6) (w 0x1fbc1f183df07b2 0x27660f587968d17 0x168c3458b258ade 0x50a345cc830b4a)) (q (w 0x16c25c8c7b81f2 0x27642b783a900a2 0x16942d18c830d16 0x2ecc1db468b8f5a) (w 0x184406486c89767 0x16942d38a090562 0x32060f581e29413 0x9b41438c191835))) (q (q (w 0x30661f183df07b2 0x2822642c0f90e99 0x1eb41a382ad0d16 0x3212345cc6d15ea) (w 0x185c15887fb18fa 0x1eb41a3831f0d16 0x23540e5468b95ea 0x3e463f41cb8426)) (q (w 0x68c29681cb056e 0x13e42fd89130dbe 0xf8c1ef83d9088e 0x242a887d90b2e) (w 0x208c31386590836 0x28261d48bac8397 0x208c27b81cb1562 0xc7c1f183df07b2))))) (q (q (q (q (w 0x183c14582ad0fde 0x192c40c8af50f5a 0x16841a485a7068e 0x31ca0e5c68b0c06) (w 0x50c0a688d50926 0x8642d180fd056e 0x762156c9c90b4a 0x1ab44358bad849e)) (q (w 0xb0451480470cea 0x154418f87d9057e 0xd1c32588190516 0x742d083490b4e) (w 0x2fac14c81cb0d92 0x1a2c1ec83df07c6 0x180c1568af50f5a 0xa640e586c9068e))) (q (q (w 0xab657a87ad0d16 0x23540f188f70add 0x31bc3a680fd056e 0x72c36482ad0ff6) (w 0x1a2c301828b0532 0x8642d18af50f5a 0xd1c18f85a507be 0xab618f8acc8397)) (q (w 0x31da0e5c1cb101a 0x20621a3c3470692 0x2c3a0e5c3470396 0x31d439743478b92) (w 0x2bd6070813a8d17 0x18545d4845316d5 0x31b62d9887e96d7 0x3052639c6550589)))) (q (q (q (w 0x180c41b4c7d81fe 0x1b7c025866e98ff 0x306c13689a2990b 0xf641f183df050e) (w 0x12f443f4c878f2e 0x322e1cb83b69913 0x32366438c6b1019 0x320c47b86650eed)) (q (w 0xf7c2d18c8d0aca 0x321c40686130b4a 0xa1c050812c8eef 0x72c1ef821903c6) (w 0x15402c8192825b 0x4b627b812d191b 0x2f3a647c3910ad1 0xa1c3974c91822e))) (q (q (w 0x16141de879700da 0x2f3a649c777102a 0x185c3fd8117025a 0x16942b48565039e) (w 0x168c0e58c87101a 0xf641ef83e317d6 0x324c21e868a825b 0x4b464bc391192b)) (q (w 0xf641ef83e317d6 0x78c27b8c8c825b 0x8640e781eb179e 0xaca646c1170396) (w 0xcb461f4c998c06 0x1f6463880d701ba 0x32760368bc49937 0x745b94c9b9936))))))) (q (q (q (q (q (q (w 0x1eb4074847b1932 0x2f1406a8c9b09d6 0x321c3ec83d900da 0x113c5e7804b0c02) (w 0x123c41287ef0916 0x147a074c68b022e 0xf7c25c84eb0886 0x3a427b8c7507b2)) (q (w 0x169423f8c8d0ade 0x4b42d18c87101a 0xf7c1f18beb0eee 0x185c59240e987b2) (w 0x20342d280e91562 0xf8c09685a3190e 0x20d2074c3d907be 0x325c074468b980e))) (q (q (w 0xf641ef83e317d6 0xf8c64a8bea81d3 0x2062592c3d907be 0x2dce26784e911d6) (w 0x2f7a603c3911649 0x2064459822d0b62 0x148c5b984e9099e 0x209424587ef089a)) (q (w 0x1f642cb84f717da 0x110a5b9c521022e 0xf641c98b7318ea 0x2fbc6404b7387be) (w 0x2ac430b85050ade 0x8646038b2516e6 0x168c643880d0b4a 0xf7c1f18beb025a)))) (q (q (q (w 0x2062074c0e907b2 0x162454f8c190cc6 0x1ddc40a80e90f2e 0x20341ec83df07c6) (w 0x45c49f412d990e 0x185c15787fb0f5a 0x15940e781e70c06 0x10f464983910ad2)) (q (w 0x16942d182871836 0x2034074812d0696 0xf7c1f18beb190e 0x19aa074c79707b2) (w 0x151a096c2c30bf2 0x31da3bbc5a50b42 0x2c9640c8219132a 0x7262a481c90a8d))) (q (q (w 0x2e6c5b9c5851029 0x79c2a44bef81d2 0x10f41db83910ad2 0x16842d1877706d6) (w 0x306c643880d0b4a 0xf641f183df050e 0x50c06a8a768eef 0x46c19586b90cea)) (q (w 0x165c30b87fb1806 0xb0c08682bf0fb2 0x12a44bc4c07851a 0xdac5a787ef01aa) (w 0x239c32a806500d2 0xe4447b83bd076e 0xafc1298c070aca 0x73c0f481df051a))))) (q (q (q (q (w 0x321c40687d90b2e 0x17ac07485a30b4a 0x306c21e85ed0b5e 0x1ddc54f826d050e) (w 0xf7c1ec83e317de 0x240e681fa83d3 0x7a42b48bdb00a2 0x16941ef85a30426)) (q (w 0x2fbc3bb8c87101a 0x1ed20f4c797053e 0x3dc0a1477781aa 0x35429982a8969f) (w 0x4341c88143076e 0x168c60382c30ade 0xb025f7c28d0b4a 0x3540a1810d17ca))) (q (q (w 0xa3419a8879054a 0x301e08c848a97cb 0x1adc3fd844f09f2 0x15bc35486170cda) (w 0x30d4032839103b2 0x2f940da8533077e 0x168c2e885cf17de 0x20343ec85a50b2e)) (q (w 0x16ac2d785ad087a 0x20540f981eb01d2 0x10f42f685eb0b16 0x9b42b882871836) (w 0x7a43cb8589153e 0x20341ef83d907c6 0x16c5e441e9990e 0x2840568c7a87c7)))) (q (q (q (w 0x72c1ef82190326 0x30341b240ad81d2 0x49405684911372 0xf7c47b80e90ef6) (w 0x2b40f487ac815b 0x216c27b83e2815b 0xea43fd83910396 0x72e643880d015a)) (q (w 0x3a40f48c170f59 0x1fbc056805b00a2 0x1640f140ad8396 0x15bc4ec85648397) (w 0x168c0f487ad18fe 0x321c40680e90b4a 0x15c16e40ad815a 0xe4447340e980b6))) (q (q (w 0x16842d3864883d3 0x2014436854887c7 0x16942d0821d0432 0x276649b82be8923) (w 0x22d4173828b055d 0x9b40e781e715c6 0x2f2605687c10f2e 0x2f9608b8a310cd5)) (q (w 0x2f242b480e917b5 0x16941ef82190b46 0x308440c4bc9815a 0xcfc1738bef85e2) (w 0x1f0413685a10b4e 0xc9c5e487ad015a 0x1fea5e4c0ad0f82 0x1d34256814316a6)))))) (q (q (q (q (q (w 0xeec21b81350a36 0x207c3f7837311ce 0xb0440c810d09e2 0x16842d3828d05e2) (w 0x2f943fd4b5385ce 0x3e41b2874d0752 0xe443bd882101e2 0xe445a987ad056e)) (q (w 0x16942d188d50ade 0xd0c0f581f30ae2 0xcfc1738589100a 0xc9c13687971792) (w 0x1eb23bdc0ad0f82 0x7bc30182af17de 0x2f2419f82e70ef6 0x1e5c13685a10b4e))) (q (q (w 0x1dee05687c1064e 0x309246ac4ab11ed 0x114c5ad4b5388a6 0x2e325f7c4e91793) (w 0x1fbc08b874d01f6 0xa24244848f088e 0x1e5c05682190426 0x1dec1d5839109ee)) (q (w 0x1ac2144c3a90ff6 0xfc41d5c6a90452 0x17442f7862d03b2 0x197443780470b9e) (w 0x27645648ae31512 0x9b43ec8597064e 0x15c43bd84f70aa2 0x2b43e08589100a)))) (q (q (q (w 0x230c3e04c178f2e 0x73c3bd84f7015a 0x185c2d185a50ace 0xf7c14488f7182e) (w 0x168c60b85688513 0x305c0e788c2982f 0x1dec27b80ad0f82 0x2bb443f42898512)) (q (w 0x18b41f6822d15e6 0x17ac55685f30bde 0x15e42e4883f13da 0x203413687d90b2e) (w 0x2b43e083270512 0x2b43e0826d15c6 0x20fc2f78b888ef7 0x9b45714c178b92))) (q (q (w 0x309608689d29833 0x122263ac025036d 0x8b429b4c7b889a 0x1cd44024c818452) (w 0xe5c144880d0eb6 0x12ac144880d0ff6 0x321e3bd88150962 0x32360bb803302e9)) (q (w 0x188c32f8acd1031 0xd1a649c289101a 0xc9c64943478ae6 0x1dec40a8c870f82) (w 0x170436c40ad815a 0xe7c08d89a4990f 0x324e35086b4934b 0x325631484d10c7d))))) (q (q (q (q (w 0x206264bc4f10c91 0x201413683471892 0x203405687970b1a 0x2e2264cc6150512) (w 0x163440285270ae2 0x203405687970b92 0x49424d40ad8512 0x2b464c87fa8513)) (q (w 0x2b43bd8814815b 0x1dee30182ae815b 0x1eb264cc4910f2d 0x189c320491b9236) (w 0x172408b897c9937 0x25f2650c397193f 0x15ec651c3970b92 0x1fec478880d194b))) (q (q (w 0x2d0a653c6230956 0x45c6534ca981c2 0x259c3a684ab0ff6 0xdcc4344ca78c46) (w 0x329a656c0e11957 0x197c6534caf8cca 0x32c64d98c98994f 0x168c64188d50ac9)) (q (w 0x2e2a641c5a507be 0x320c4068cb38b92 0x188425587fb0b02 0x2efc40c4c839932) (w 0x326665787c1194e 0x1d6c65ac4b10c41 0x320c3d68c99100a 0x184c166880c8eb7)))) (q (q (q (w 0x32bc3e086270eb6 0x31ac3adcca71032 0x320e1898c7698d7 0x16343cb4c998cc2) (w 0xe5c39a4ca7900a 0x32de2938a50995f 0x15c41b98c6b101a 0x1fbc64c88190eb6)) (q (w 0x14d2635c6651316 0x326629385ab06e6 0x18544068cb30ff5 0x1d6c2b88c6b0c26) (w 0x246a635c75b194e 0x1fbc3a683730632 0x32cc3fd8a171602 0x169c63b8649099e))) (q (q (w 0x162c40685710b42 0x246e3ad858d100a 0x206263bc0e11429 0x1f0448d8ca79772) (w 0x1d6c2c5880d18d6 0x183c3f2838c9237 0x32ee03e872e9973 0x246a65ec0fb08f9)) (q (w 0x203465387970cbe 0x1f043ad87970b16 0x3ec0a3475b98d6 0x16bc2d6887e9237) (w 0x329e02b83ac98d7 0xc7c6384cbf8326 0x330e50d86b49983 0x1ad2662c2e7054d)))))))) (q (q (q (q (q (q (q (w 0x286c43c82a70452 0x1f642cb806b0266 0x43c09c4cc7851a 0x14ec57e85349993) (w 0x332e14782a495fb 0x33362e086d106fd 0x285607083731429 0x333e28284a50a35)) (q (w 0x13e46254cd189d6 0x33562688ab299a7 0x13e42444cd786e6 0x4ea66cc397089a) (w 0xc8c5564cdb81b2 0x169c18c8c2099bb 0x134c31f4cdf8b42 0x17aa671c5b119c3))) (q (q (w 0x1eb2672c4110b9e 0x12f431f4ce799be 0x4542e04ce98c52 0xbb432041118222) (w 0xbbc6734ceb8c56 0xf8e27483e299db 0x2b41a7c313069d 0xc9c3e0866319df)) (q (w 0x3082678c819063e 0x169c19f8cf385ce 0xb9c3284cf58b42 0x24dc23482a7099e) (w 0x1eb43f780e1105a 0x1f043318b2507c6 0x1d342d08cf119ea 0x11c0ec4cf19032)))) (q (q (q (w 0x1ac435489d91086 0x196c32e8a890b92 0xc9c13782730b2e 0x198c18f8cee99eb) (w 0x33de112887e99df 0x18bc15385cf07de 0x197423584690c5a 0x33bc416865b126e)) (q (w 0x1eb43f780e114da 0x1f043318b2507c6 0x1f642cb8cf119ea 0x201249bc8190e9a) (w 0x15c42c486b717fa 0x20340ec85690d52 0x165c2d189891672 0x17c40e787970fb2))) (q (q (w 0x92c0258391089a 0x45c5e7848f0916 0x29b63a68bed0e9a 0x134c26885b317bd) (w 0x1f642cb88b30c82 0xc7c05689390c4e 0x22cc2678b5a964b 0x30ac5d086c91272)) (q (w 0x2c943f78453094a 0xc9c3e0831f015a 0x20342e786170a0a 0x1fec31389890cae) (w 0x32c249cc93714da 0x26cc3d688050b12 0x29b63a68797106a 0x11ac36480d5125d))))) (q (q (q (q (w 0x1cbc26785f50dce 0xdcc3ab863f0e16 0x1d6c40a87970b56 0x20142c48490925f) (w 0xbc43d68a21125e 0x12463cb8a6d05ce 0x162440283730e15 0x17bc15f81cf0ace)) (q (w 0x16942d184910be6 0x12463cb875b102a 0x434160828b0c21 0x16942d3845312c6) (w 0x2014436854c8c23 0x24be139833e8e17 0x208c49b4a6d85e6 0x89c2f349379272))) (q (q (w 0x2dca658c5eb1273 0xb9c47f4b738eb6 0x33be0708ce691ff 0x1b6e36d86ed09b1) (w 0x21a21b7c36f076d 0x1bb64b98bc50766 0x1d3408b881919de 0xc9c6388ce692e7)) (q (w 0x1fbc1f186630f82 0x25ce40c874d12e6 0xfbc2f6833d18ed 0x1ae2673c3eb07e6) (w 0x3394556827304de 0x1bac37786b30b9e 0x1f642cb8ce709b2 0x1eb46778937169a)))) (q (q (q (w 0x339e40c874d19be 0x33b42e786851071 0xa9c32c80470052 0x1eb415f82c1125a) (w 0x11b466f85f90be2 0xc9c5148ce708d2 0x206467787d90b2e 0x198c64146858e9a)) (q (w 0x1a14673c7c11907 0xba466346859032 0xd0c5238cdf0f5a 0x4e409f83270682) (w 0x1a14673874d19de 0x1cc56a46859032 0x1cbc0b580f30d92 0x1e5c3a680ad032a))) (q (q (w 0x11dc17387c11722 0x114c327866317de 0x1fbc27483e3094a 0x169c4b987fb0d0a) (w 0x21fa1f1c8190b42 0x10c096468584de 0xf8a096c117008a 0xf8e3ad88150b0a)) (q (w 0x13e44898c850589 0x1f642cb8627064e 0x105408b844707c6 0x1d3406f80d9126e) (w 0x16ac1b5870a8e5f 0x86425e8ce91566 0x1e5c2d285a1043a 0x19aa385c3e3126e)))))) (q (q (q (q (q (w 0x1cbe3a684470e5e 0x21b418f85ab12f5 0xc2c15b834d035e 0x86406a872f0f82) (w 0xf8c3cb80ad043a 0x54a10ec74d022e 0x28a414a80c3059e 0x8c1e886930b82)) (q (w 0x21345e284d3025a 0x19ac20a821d10d2 0x24dc3ec8597022e 0x1fec1f1870b088e) (w 0x1aa210ec7ad0e9a 0x76414982cf8d62 0xb042e8804b0d27 0x2f94566886b058a))) (q (q (w 0x165c31383270e42 0x17b2397c74d07c6 0x23fc1a6486d87d6 0x1f642cb831f17be) (w 0x23fe1f18627015a 0xb142e8804b03b1 0x23fc5f28acd10d6 0x1f642cb83d10d5e)) (q (w 0x13e427d874d07c6 0xc7c5034973926e 0x1cba4bdc34d0562 0x25ea397c74d022e) (w 0x16c432082e7020e 0xf8c056862712e6 0x1cbc3e0874d022e 0x1fec3d6821d0fde)))) (q (q (q (w 0x18fc1f585e6843b 0x125c5ef472f8b62 0x13ec27c86550e5e 0x24dc3ec85970c4e) (w 0x1fec3a68c7107c6 0x12443f7421d843a 0x24dc27b86170c22 0x2032248c32707c6)) (q (w 0xf8c1938491159a 0x338c35b4491843a 0x19642e784fd0de6 0x1c2c185834d063e) (w 0x24dc05687d90b2e 0xeda385c3e30c4e 0x10dc1b58973882a 0x12f4667847511fe))) (q (q (w 0x1cbc17388b3099e 0x2b418f8655069a 0x12941f18627126e 0x185c40648ff88a6) (w 0x23fc308cacd0c22 0x24dc27b870b0fde 0x87424887c108fe 0x10444b9470b87c6)) (q (w 0x18f451681b891ff 0x19cc62f869d0b56 0x189c2cb832d164a 0xb3c0ec497387c6) (w 0x11c4bdc5d1059f 0x239432c8acd0582 0x38417a82ed12e6 0x1d342cb88351232))))) (q (q (q (q (w 0x1d3614683e30c4e 0xa9c26780d508ed 0x110a4b9c3e30c86 0x1d343e04a2d8146) (w 0x124638587ad0922 0x17ac35e8a2d04f1 0xf6419686550ce6 0x10dc49b859707be)) (q (w 0xbb4275851b0c22 0x125c146897305e2 0x12443f784a508a6 0xf8c49b84f70c4e) (w 0x87638587ad043a 0xf6619483230d71 0x1d6c40a85850439 0xf8e4d5883e843b))) (q (q (w 0x244a248ccdf1031 0x1d40504611888e 0xf7c10c8b8d0286 0x87416e80f9043a) (w 0x6fc0fa46bd8432 0xb1436481cf00f6 0x1af4086811f0246 0xc9c10e80ad0f2e)) (q (w 0x12443e0887109ee 0xc7c185834c8d7b 0x15ba3a6c0ad0e17 0x168c0f188f718fe) (w 0x8742d283df0432 0x50c0288b188433 0x16942d180f918fe 0x3e410e475b843a)))) (q (q (q (w 0x15bc0f68564902b 0x1d6c63f821911ee 0x11fc2d283df0b46 0x7b610e88150286) (w 0x46c08c83750b81 0x20341cb89d30776 0x111c30883d103da 0x50c25980610fde)) (q (w 0x8743ec8597028e 0x267c4d941ed902a 0x20143ec859707e2 0x17dc149824f13d2) (w 0xb0416286c90516 0x7b4086811f0246 0x196420d84f9102a 0x874313874d1046))) (q (q (w 0x1b220f6c4910d7a 0x8740a589b91852 0x303428281250433 0x8740f687fb095a) (w 0x1ad421e8c2283db 0xd0c67682e9032e 0xc9c097859715c6 0x7b43d6821d11da)) (q (w 0xfc6317883e87bf 0x9bc13981d90d6a 0x19bc34a86a907be 0x1f642cb86690cda) (w 0x7b43d688ed064e 0x38c1ba886887bf 0x87425987ef07be 0xc9c16081190236))))))) (q (q (q (q (q (q (w 0xf7e0f687ad051a 0x35413b8cbb0289 0x43410e87b515c6 0x33cc14683270582) (w 0x16842d383df0923 0x1e5c0f687ad1032 0x25ec32e43df8f82 0x16842d384908b47)) (q (w 0x7b43d6821d095a 0xf7c3fd87c10f2e 0x2fa462b43df9032 0x106c25e86e9008e) (w 0x21c43da82c10cb2 0xfcc146832711da 0x189c17886411166 0x1f642cb87c107be))) (q (q (w 0x2e1a1efc1ed0f5a 0x255a248c66309e2 0x2fd462545a1820a 0x111c26880db18c6) (w 0x1f642cb84b30fde 0x1b222d2c28d043a 0x2c9c0a6811f00f6 0x942d28797028e)) (q (w 0x190415280d507e6 0x189c10e86430f6a 0x1eb46418819051a 0x13e40ea45a583da) (w 0x317442688db1482 0x111c30885fb18c6 0x1f642cb84b30fde 0xbd41468627043a)))) (q (q (q (w 0x7560f687ad05da 0x20c4364807117e1 0x5d40bc8155006e 0x84c27580fb08fa) (w 0x93c6194213843a 0xc7c41188e50cb2 0x84c3f78611069a 0xb9c17a82ed03aa)) (q (w 0x2b43ec85970b4a 0x1eb464188190c4e 0x49410e40ad83da 0x51c075821883ab) (w 0x1fec256850503aa 0x2b610e83df015a 0xa920eac1cf0589 0x2dcc05641ed8446))) (q (q (w 0x84e2f7855c815b 0x19ba10cc07b169d 0x75c4d2421d8236 0x994003868887bf) (w 0x996018838a800f 0x17b22cbc37508d9 0xa8c29d45a5845a 0x169e46d89070bea)) (q (w 0x1c0a344c0e30cdd 0x24a235ec10301e2 0x12f455946c9832a 0x1d6e20b88608e9b) (w 0x28323cbc4d115f5 0xf423d6c31909e2 0x12241c987c199ae 0x1f663ca8789088e))))) (q (q (q (q (w 0x30243ca87890f81 0x1e6c43187d9090e 0x14b409981110f5a 0x32ac06f878901aa) (w 0x1f062e087c08fb3 0x1f023f7c5b70c81 0x1eb43cd88630732 0x1f64412848d082a)) (q (w 0x37c06a852d088e 0x32ac3ca878901b2 0x28342678a0e8f83 0x14b418582b7035e) (w 0x198c2788ae88fb3 0x2f7c64087ee8ff7 0x18ac32047ef89f2 0x20361368352900b))) (q (q (w 0x309a40ac3270cb1 0xf442cc859b11d6 0xecc09d481989f2 0x111c2358117091a) (w 0x1e6c1218aae90c7 0xa4c1588319062a 0xf4426185fb0516 0xe6433a85c10342)) (q (w 0x1e543c48447072e 0x2b43c384150eaa 0x241e2ac82c490d3 0x1234412836d10d1) (w 0x3543e08465088e 0x45c43180d901be 0xf441cc85c090d3 0x123420a87950f12)))) (q (q (q (w 0x10fc21a4929897a 0x87c2e3809b002a 0x55c04685e70e02 0x5d40bc815902aa) (w 0xc6415b81c7038a 0x134c1f583f30f36 0x119c267892907ce 0x1f043c8875510d2)) (q (w 0x218c06c80df01aa 0x12341c8882509ee 0x21a60568447022e 0xec41cc85c11031) (w 0x36406f878908ca 0x2094223848d082a 0x206643187c1022e 0xad40aa81c70e01))) (q (q (w 0x17040208bf50516 0x133c25e875f07a2 0x1e543c4881908ce 0x123420a80d901be) (w 0xc2c08b8825088e 0x1f043c8886301aa 0x20661b687c190d2 0x134c3cd866315d1)) (q (w 0x1f0440c8467099e 0x111c23f845f0c32 0x45c41284f7025e 0x18f415547c190d2) (w 0xbe410586c49033 0x189c30883d08d8b 0xaaa434c4f909f6 0x218a494c2ef0362)))))) (q (q (q (q (q (w 0x1f043c2893781c2 0x255e17588048f83 0x25ce1ba83931895 0x267e186866306ad) (w 0x269628f8437077d 0x196c20b862d07a1 0x319437d49ab8cba 0x111c1b9836d12e6)) (q (w 0x174432e4a0f81b6 0x2abe048805e945b 0x2b5631782c90cb5 0xe4c1cb86dd0341) (w 0x16e2592c5fb1633 0x134436f4b4f87e6 0xbb46654b7389a6 0x23e128808e970f))) (q (q (w 0x1e743ae8a7f0f89 0xe644b94251815a 0xfcc436497386da 0x21b667284bd0db6) (w 0x30a53fc5a91661 0x4645134b318232 0x2fc600f83be944f 0xc5a10fc0ad043d)) (q (w 0x2b44284317815a 0x240e056890290a3 0xc1a33cc0ad0cf1 0x2b418a4307815a) (w 0x232e05688ca862b 0x248a184c0ad0611 0x2b449e4923815a 0x27d605689f4927b)))) (q (q (q (w 0x3a182c0ad0609 0x2b4505400f815a 0x223e056888e9417 0x5250cc0ad1431) (w 0x2b400c4015815a 0x2ade0568ab68033 0xbfa57fc0ad15fd 0x2b459d42ff815a)) (q (w 0x21de05688769677 0x8ea604c0ad186d 0xae42fd40ad815a 0xae608f870e8477) (w 0x18ac5314c27828e 0x30de612814294c7 0x1c8a632c26d0699 0x19cc52d4c7f801e))) (q (q (w 0x320e00c870e94b7 0x3c00c80150e25 0x1f063e08738990b 0x2fa465dc28d17e9) (w 0x31fe00a8c7e998f 0x1941de4ccb8032 0x6ac0d382b280cb 0x338e136890299bf)) (q (w 0x1fea44bcac5112d 0x21dc1a64ac588be 0x1c02676c85119cf 0x28ba677c00f0032) (w 0x21dc44782fd0c66 0xc344cf827b045e 0x331e2238cc6945f 0x1912678c081007d))))) (q (q (q (q (w 0x17cc1524cf385e2 0x33e62c48b9699eb 0x320e00780151905 0xa9462d8223067d) (w 0x33f62ab81d899f7 0x33fe17482ef0d71 0x1232680c9d30f51 0x341608d8d038732)) (q (w 0x2002683c5270a75 0x3843a34d0993a6 0x21c2e14d0b8f4e 0x170e0bc864f010a) (w 0x532686c11b13a5 0xbac1a04d0f80fa 0x1eec0d789b49a23 0x33e2689cb79056e))) (q (q (w 0xdac47a8d158382 0xc1c13e80b09a2f 0x2040b9817902f6 0x346604a80b082f7) (w 0x21468dc157043d 0x3476183817902ea 0x339a67eccfd0bf5 0x7042e14ce782ae)) (q (w 0xc6415882b70c12 0x193c204808c9a3f 0xadc30481bb0b86 0x20845828b7902f2) (w 0x2092582c31901f2 0x8d43284d21821a 0x122468b89ee846b 0x348e223846713df)))) (q (q (q (w 0x1c8a692c1550159 0x2b403d807502aa 0x319a056c7590286 0x2dcc2334d2785de) (w 0x10fc2208c829a53 0x33be00a8cee9907 0xd0a695ca490a8d 0x87a696c32504de)) (q (w 0x7624e6c307139a 0x300c5138d2f8496 0x20dc58c8af69a63 0x13e406a848d0fb2) (w 0x189c30884470f82 0xdd41dd4af78f12 0x50c2e080611a67 0x2bdc0868487017e))) (q (q (w 0x341406a878910d2 0x2c6257bc4470f82 0xaec26885fb0fb2 0x196c41284891482) (w 0x1e6c3138af70c22 0x1d543c480d51622 0x274c69842bb888e 0x1ab468285c10232)) (q (w 0x1e2427c86dd07a2 0x1e6c07c8b108fb3 0x122408c897309a2 0xfbc1ba87d9104a) (w 0x318c15d846b08d2 0x1d543e087870f0a 0x21ea15dc4470f12 0x347c0dd808d0c12)))))))))) (q (q (q (q (w 0x208415b81790562 0x1f6608c89728f83 0x26d2088c11110d1 0x1d1c0d7890908ca) (w 0xc2c06a8b79056e 0x339c0ba487b8c4e 0x37c68285c09483 0xaec223887b01b2)) (q (w 0x1eea57bc0d110d2 0x17dc16287ef12ca 0x17045fa804b0516 0x45c33580d901be) (w 0x3444348af70e7a 0x13ec15d844701aa 0x63a3f7c6270c22 0x7d2029c19100a6))) (q (q (w 0x77c2b783a718f2 0x55c6764af78b8e 0x1d7c15b81bb1623 0x2144029475f8616) (w 0x2bdc3a440539622 0x276c3bd8acd0cb2 0x8840dd828117be 0x1d7c078871500a6)) (q (w 0x218c39b830b1042 0x13e427b82bb08fe 0xd6c313861109f6 0x1fbc23484cf08d6) (w 0x218c39e475f888e 0x1d7e3f7875f15ef 0x17023f7cb1102e9 0x36406f81111a06)))) (q (w 0x1cec3cf8869088e 0x1d7c39d88630ebe 0x101c143808c8223 0x21443f78171069a) (w 0x6ec0df875f9622 0x2c4618582b7034e 0xc7981aa 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,212945636320730506980732485636),(7,119860593524869),(8,9187514495383337353363),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(21,936845489248256133),(41,67102504278595670371483783),(50,468418346409402375),(59,7674534665130284777605),(71,1216014784571498502),(86,549711875004376705654991257652),(104,67),(114,19949194593124084025966596),(116,999908531569541255),(136,25257867520727387922607798881102594100),(150,47830433603591),(168,216060074876946),(173,1126021967399051411),(174,32040223829836485148057604),(180,9445872495206566863053),(189,5131994374424251488502492041379973),(206,936844941103079560),(207,140752254075087),(208,222108194734179),(209,218259904036963),(210,224307217989731),(219,1315079681447600132),(220,1315106069726666756),(228,71335183677961894102401192),(229,95668787273879),(230,1026919682631049348),(234,11207688214),(236,1324114368627269638),(241,95668787273862),(242,126455515504774),(244,109408185655376),(246,270245118056210477),(261,1806001728584532012),(265,554003234286264358),(268,92919001432197),(270,14647106643978392584196),(271,102266259734690),(279,1153060604975915181),(282,9445872506202152607909),(285,549493036112404519),(291,468430989384081446),(294,3355828239),(296,475422778704764485921533329460),(306,116561924366473),(324,999917878962077849),(334,12081062043),(342,12818817127),(348,9297848146914723266684),(349,415984427117109280720772661300),(355,213861857525859),(358,8188125249),(359,32040297616812779986280454),(363,9298023808193998979227),(366,999904682070687886),(368,136904768676053),(369,1108009767241474203),(370,1126004373065261234),(381,37480611392548597437677612),(382,1031430430090764457),(383,140750441693329),(386,1139514621721690274),(387,139100905914530),(388,869298644079460514),(394,103915996954786),(395,1153040265822920901),(397,626464158473250091408106291333),(398,122055858217102),(419,68726389776432),(423,1153060605781328048),(428,80273342496835),(432,216060880781411),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(439,468429891953074246),(447,11953940565911115702276),(452,125358554316997),(453,116561924366468),(454,125358017388676),(455,125358554259588),(464,12027736550504854511622),(469,10884056418588134064165),(470,126457663250566),(471,126458200121478),(476,84122572750983),(481,122060287901901),(484,1130525566757953671),(486,1153060607324954812),(488,15053020595190753755202),(490,923326993851793540),(492,1819512527936544812),(493,932334193106534532),(495,57181517570055),(496,986377388634980484),(497,495453140528185406),(498,119860593524899),(504,6912720955),(511,8412688192243149996164),(514,130307027828941),(524,4058707082415199346758),(526,846776247359185044),(527,712783),(532,307042076661112988414421516332),(552,14757823148216879308818),(568,65592084914381524554621062),(584,16980476097),(587,68727664451629),(589,999917878962077846),(592,141303955292224),(626,140754468692149),(660,16913375373),(687,468430992672219143),(689,131407277514886),(692,1071984270166769830),(694,1031423831812808851),(715,50583239294981),(720,1031445275444158597),(721,262474119405167932245652332550),(722,468418345805676589),(723,31435797966661147397955637),(732,13429788191944442740780),(736,1842008532686258180),(737,76473782489603824013181073),(738,138554371571884),(748,16040902830),(749,16040706222),(776,563017029469773901),(795,76171403451734880096239771),(797,1139532766281138369),(820,1751936540138848260),(821,47834259308569),(822,1769950938648330244),(823,1787965337157812228),(824,414377898519330836),(825,1751958533056086060),(826,1823994134176776196),(827,3318039),(828,76171514145718916993065096),(829,81919790981188),(833,3252501),(834,2150158270771006118245676664365100),(835,3252503),(836,119989023840511190087385094),(837,9445602264926682259481),(838,3219739),(840,3318043),(841,32040297585287582594686982),(844,3318049),(845,3350817),(847,3219749),(848,3252517),(850,3350821),(851,3186983),(853,3252519),(855,3350823),(856,1769972931565568044),(857,14352044320389790793794),(858,1783483730447679532),(859,14499618272979467206722),(860,1819512527466643500),(861,1842030525603495980),(862,1026920230843105380),(864,3285297),(866,37480611406061045989883948),(868,35738288857105),(870,3252549),(871,3318085),(874,3285319),(875,3318087),(877,37480611536681379444654146),(878,14942340130748496445506),(879,14610298737421724516418),(880,14647120165776485146642),(881,1121518367436087446),(882,544992186538844167),(883,1040449722765156487),(884,15053034108739421585474),(886,391859898503315476),(887,3318109),(888,990904630581084305),(892,3318111),(893,53882177339442),(895,80273342496875),(896,92368775725188),(897,1026900988382969956),(898,954843394345042004),(899,864771401797632064),(901,106115020226623),(903,1134987379439861884),(904,963850593599782998),(905,1035908187637710950),(906,684627416702812184),(908,1031448572636463213),(912,68727664549933),(913,810728206269186100),(919,563017031013433421),(922,6913040454),(927,562985691106394148),(928,2150098844208105591415719610859524),(934,52232909922372),(937,972870438513442949),(939,68726255263761),(941,68725785616455),(943,58337607546889627984101508),(944,68916741526723105849024660),(946,1117012568181407864),(947,68726255427661),(949,1130530513351917630),(951,71939646596776409890603142),(953,563007134804353069),(955,9999712309),(957,135802303979684),(958,139102651064468),(960,118761685950612),(965,9445872513899271258316),(971,68725584339004),(976,9445872501803837989012),(982,1139536062198382740),(985,1062977070777794597),(986,4026966036),(992,9335043396581295726740),(996,1031423831812767891),(998,959359089875525766),(1000,1026939476591943827),(1002,1035926876180766772),(1003,122058542628887),(1004,262470492369558261266127536151),(1005,14647138180723541983236),(1006,126455917699124),(1008,1116972980930379896),(1010,959366238378991749),(1015,66498041368788355784130708),(1021,76473708675602634486849688),(1026,68726724984891),(1030,1153027620231151665),(1034,8188182593),(1036,4612176961917619044372),(1038,56631157776466),(1039,1139548160517644476),(1040,103366241099909),(1041,8389378110),(1042,51682885672982),(1043,95118830026900),(1044,563009333223923780),(1045,68726255427620),(1046,6308913214),(1047,62871780360216891752513671),(1048,108313439240333),(1049,382838957635182617),(1050,46733271146521),(1051,106115020243097),(1052,30225580658762184805892100),(1053,7121298999746523095177),(1054,47830903496724),(1055,8188125246),(1056,17593863946257),(1057,8254898198),(1058,122609238179892),(1059,51682885484566),(1060,1126021967331868826),(1061,4161183766),(1062,50583374045204),(1063,84122774044758),(1064,106115691282594),(1065,495453140528439366),(1066,990909030104211609),(1067,12950091770787864870978),(1068,119308287156308),(1069,51682885673030),(1070,544996034964226096),(1071,1049444274347475008),(1072,8389509214),(1073,47834460266516),(1074,60479448473622),(1075,9445872513898734166197),(1076,123315045764144396350693442),(1077,8389509182),(1078,37480611586223725131350064),(1079,8188051521),(1080,8389378113),(1081,468429892288651341),(1082,135802303979668),(1083,869296994543542434),(1084,3557064724),(1085,3914953238881717951404957046603797),(1086,66527366348848),(1087,262470492037476332793191841836),(1088,17181909207),(1089,12617949331),(1090,1153060609606778941),(1091,1153060609605738557),(1092,563007134804615245),(1093,468429891147554852),(1094,114905944997896),(1095,77380587498732848208527522),(1096,84122639433780),(1097,6912983102),(1098,1139529467276443796),(1099,1153060605781254292),(1100,990895283725566085),(1101,127554691555464),(1102,1153060607593250925),(1103,118761685827734),(1104,1153060608197435573),(1105,9335052421375286984858),(1106,46733808001044),(1107,139105000169653),(1108,9298226493818341236872),(1109,1153060609405452476),(1110,118759403757704),(1111,4362387478),(1112,4362485782),(1113,8389361724),(1114,4362485798),(1115,68725651284021),(1116,118757524570245),(1117,486445941139333188),(1118,9076816018191838306482),(1119,108308875313222),(1120,1139548159443738805),(1121,6308765734),(1122,136904768807128),(1123,262468981064678267941168398340),(1124,17614360195767043513140630773060124676),(1125,9298203974172413624516),(1126,1026924081684324520),(1127,563017030878896181),(1128,11207589910),(1129,4026966052),(1130,1121515618052923526),(1131,563007134804443172),(1132,103912238432364),(1133,55531511914578),(1134,16980336855),(1135,1126021967399051474),(1136,9335097462319832735908),(1137,495453140528119846),(1138,4161183782),(1139,55531042111558),(1140,3984965149814021595204),(1141,8389492828),(1142,4362510374),(1143,9335160511064878760114),(1144,140754200363239),(1145,4612100396326712680473),(1146,1026926273861558336),(1147,117661570228358),(1148,47832916869145),(1149,562985691106377760),(1150,56631157776409),(1151,57180980633668),(1152,563017027791847473),(1153,140750441808034),(1154,140750441922747),(1155,499956188252192790),(1156,68727664844892),(1157,8389435484),(1158,562996687028002841),(1159,1153027620096827559),(1160,1026919676791791668),(1161,563017029335531597),(1162,8412526014272146997300),(1163,120958897053836),(1164,46732801245209),(1165,118761551241366),(1166,67623992074260),(1167,58035080926042198874169369),(1168,554002134774620228),(1169,106115557081250),(1170,864795044452089920),(1171,68725651431484),(1172,454899300049461268),(1173,8412530547011919970436),(1174,382835108740366361),(1175,35738289143853),(1176,92368640614409),(1177,9335097462319832473764),(1178,108307600261140),(1179,47834460495897),(1180,495453138984509485),(1181,1153060608130326709),(1182,112163542253718),(1183,3557081110),(1184,66498779337617295855370248),(1185,1157564209166614592),(1186,8523395679932774629529),(1187,8560320698775009263749),(1188,47833453846550),(1189,238708374114467845),(1190,16040648878),(1191,117661570228391),(1192,120958896734355),(1193,35738154696721),(1194,936845491127328910),(1195,68726725025851),(1196,1121531562716471449),(1197,136904768675993),(1198,120960977436820),(1199,122055791108238),(1200,81919790981202),(1201,1108007568553975958),(1202,1031423832416919700),(1203,140754200363161),(1204,47834460635161),(1205,120960776331472),(1206,67625669918740),(1207,1044961022799618212),(1208,136905708339353),(1209,262470492369558261266127536146),(1210,990910679572062229),(1211,990910679707410631),(1212,972895731307806868),(1213,33551602663448636805144582),(1214,4058752127208035762198),(1215,999903581149708423),(1216,633901773896626827518304231602),(1217,77380587629359780008001717),(1218,57179302404104),(1219,1067478470777864340),(1220,8188125278),(1221,140754200477909),(1222,1121523316177813670),(1223,16711868609),(1224,9076770979996205965510),(1225,1108005919353659590),(1226,869298644079460476),(1227,1062975421308764229),(1228,8412580035474758303764),(1229,495453140528439334),(1230,6912925734),(1231,139101174407344),(1232,33551491928950896100589612),(1233,6912606225),(1234,9445732885809825611784),(1235,9445872501804106219668),(1236,972877037260972165),(1237,123314344733815953424924734),(1238,633901771608996330661837840452),(1239,140751985631440),(1240,140752186966231),(1241,68727664844860),(1242,563007134804508708),(1243,563007134804647972),(1244,118757524684933),(1245,136904701681880),(1246,103366241058969),(1247,1153027620231045287),(1248,468429893161099300),(1249,138001327235220),(1250,549493036716564530),(1251,139105000169660),(1252,103366240837765),(1253,103366240018453),(1254,9335043388884110295188),(1255,105014636109975),(1256,126458065182804),(1257,56630687973398),(1258,139104999710901),(1259,9076843046387410083975),(1260,6308741158),(1261,124807187701924),(1262,57179168186376),(1263,124806717800596),(1264,8781690634858913120422),(1265,1153051811500458189),(1266,140750440882237),(1267,495453140528324646),(1268,1031423832416747653),(1269,1026937271394050132),(1270,59380608065584),(1271,3894670829275926287521228085829696),(1272,66527701630993),(1273,7859263343234412232836),(1274,1153027619291496610),(1275,56630687997974),(1276,83572548050968),(1277,9076870068535266418886),(1278,7969952822021810364549),(1279,1135032458745126981),(1280,68915708509054978114142356),(1281,16040017982),(1282,15053092659383337893938),(1283,12012994582),(1284,9076838537839242788999),(1285,77380587534764394274947234),(1286,8412706192895818137748),(1287,17614035724256920669063082248016928774),(1288,743151119899574340),(1289,9445872512250003554485),(1290,454910295635566617),(1291,140754200223957),(1292,869296994543485073),(1293,1787965337627713540),(1294,7822234720708013883476),(1295,7181500464),(1296,14429888659),(1297,56826191981866680032894997),(1298,50583642480660),(1299,5838979091),(1300,4160954387),(1301,81919321194564),(1302,6308741167),(1303,9445872482560035332258),(1304,5570543638),(1305,1153060607593251003),(1306,1153043564894740625),(1307,990910679573217461),(1308,1139529467276443829),(1309,8117540287063797440645),(1310,74961370777932934717407352),(1311,6980165699),(1312,66498041377804351131893908),(1313,981897982156210240),(1314,936845489248206981),(1315,401455),(1316,130299510718544),(1317,7181500496),(1318,609136625549358436973200851078),(1319,59380608065616),(1320,563007134804754500),(1321,6979870728),(1322,16912310332),(1323,8389435452),(1324,1135032464650698812),(1325,32038895677780574549164076),(1326,1153027620096835647),(1327,8412706206641659805877),(1328,8389484636),(1329,68726054076475),(1330,68725651284027),(1331,1117010915222388856),(1332,8187682863),(1333,4362510358),(1334,68723839320109),(1335,1139542110049312935),(1336,3288719382),(1337,4612154448320146350157),(1338,4612172464368527310916),(1339,454892702778163205),(1340,468430992672809039),(1341,6644285462),(1342,486445941273698372),(1343,130304007061608),(1344,468429892825489444),(1345,55531511930965),(1346,77380587498735597255950484),(1347,876638),(1348,6308765755),(1349,486445941139210291),(1350,3837377684776262672452),(1351,51682885672985),(1352,990910129817288852),(1353,633901773896045792791588741188),(1354,563017030409003053),(1355,68723839295520),(1356,4612172464368527114300),(1357,108312969494662),(1358,56630687997977),(1359,1026940575633997924),(1360,990909030104334517),(1361,990910129817288885),(1362,999917878962077719),(1363,972895727079120967),(1364,47833453633555),(1365,58830852235332),(1366,7382483003),(1367,7305658333200229924999),(1368,981902380337037398),(1369,50583642480708),(1370,56630687506451),(1371,1026940575633998021),(1372,1121517267924459668),(1373,12617949347),(1374,9076798001593969074199),(1375,609136625549340423124380074134),(1376,549493036112404503),(1377,106115020128404),(1378,76473708675602633211445333),(1379,5132058759699407531524040141357188),(1380,6308765718),(1381,74357498236005667501834374),(1382,8389451838),(1383,69823657410009289765077124),(1384,990904630581035153),(1385,936845491261546636),(1386,6308732987),(1387,16040730798),(1388,1842000837849948164),(1389,563007134804754509),(1390,47833118318617),(1391,1787957642321502212),(1392,130307430326404),(1393,4362567728),(1394,807168341448901064183173906457),(1395,468430991464718404),(1396,77380403040316905037136024),(1397,56629009989679),(1398,56629211316271),(1399,56628204453895),(1400,17614360195764927892965315670062546948),(1401,468430992672694351),(1402,382835107062530056),(1403,7084234319282288721940),(1404,9150566960191495512184),(1405,68725651497020),(1406,88255422209552704338296836),(1407,534854480019739119655786397847),(1408,140754200223897),(1409,10847144930335051276311),(1410,1139531664151879833),(1411,8191282194922742087814),(1412,8389451870),(1413,139104933036248),(1414,8154397711225463095432),(1415,563010433540988976),(1416,106115020169364),(1417,1139529467276329108),(1418,468429892288561160),(1419,135254360342681),(1420,262473515126851682402793218114),(1421,1067410293070250052),(1422,1139547611432943809),(1423,118757524570247),(1424,6913015887),(1425,6678478043542895771780),(1426,20272877118753166036968185995280793650),(1427,118757524668551),(1428,118761685459092),(1429,990912328840544404),(1430,1121526065091354820),(1431,99517077823622),(1432,3210102791484442050579),(1433,51682885648409),(1434,1153058410315178213),(1435,140754200355045),(1436,6308913231),(1437,9445602263833949520017),(1438,10810269458237556883522),(1439,120960709206164),(1440,57179168251921),(1441,55531042127892),(1442,57179302469649),(1443,125906229543045),(1444,3984965149813551693844),(1445,59380540940324),(1446,52232909922324),(1447,13429788191944442880044),(1448,60480119382033),(1449,139102651064516),(1450,138554371571901),(1451,4094124070),(1452,1121518367771656385),(1453,990910679573217413),(1454,118758598451333),(1455,9076870068535266394247),(1456,66498779337639292866560134),(1457,990910679572709523),(1458,972895727280881800),(1459,1121531562649387177),(1460,67076786634805),(1461,75264118773202451481403598),(1462,8560081976655523029127),(1463,17593863929873),(1464,8560329674634894049415),(1465,119688268305299409180672066),(1466,136899466543252),(1467,10133848102),(1468,1031427680908943508),(1469,5839020054),(1470,122060556402769),(1471,75323526398020),(1472,959359089606967428),(1473,74357129229057803783684231),(1474,8523368657784919343254),(1475,68723436593188),(1476,495453140528414807),(1477,495453140528439383),(1478,761192459732680849),(1479,1153058409308528856),(1480,4362567712),(1481,139102651064473),(1482,9076798003793396162710),(1483,1044962122512498852),(1484,136904768684225),(1485,136904768495769),(1486,14966300737),(1487,76473782453557429170470960),(1488,9076798002144061571207),(1489,122060287901789),(1490,999917878962151559),(1491,139102919516314),(1492,1121518367436087431),(1493,16712007895),(1494,1324119320187691014),(1495,76473118411324070242320516),(1496,140754200355032),(1497,9445732885809825628228),(1498,6308945987),(1499,14966276161),(1500,8389451841),(1501,1153058410315030681),(1502,1153042465383120991),(1503,68726255263797),(1504,1139529467276443844),(1505,959366238378950809),(1506,47830433693704),(1507,544996034964373574),(1508,990910679707459717),(1509,9076843046387410387110),(1510,70126147164367078200475797),(1511,51682885287958),(1512,981901280825409620),(1513,954847243642388564),(1514,112710277824657),(1515,16040706225),(1516,1031427681311695017),(1517,71939646596776409689276550),(1518,54432000286740),(1519,32039854985043497655459884),(1520,1153058410315186389),(1521,563017030610559046),(1522,47833453936665),(1523,117110136520868),(1524,15089819494550180372486),(1525,981897982155882520),(1526,51682885484569),(1527,1139529467410686085),(1528,468418346275217413),(1529,999917328065044630),(1530,47834259144711),(1531,8560320698774741164228),(1532,468429893161033796),(1533,118761551708308),(1534,57181383319629),(1535,9187437930889862357145),(1536,9335097462319832539309),(1537,5838782483),(1538,116010624778388),(1539,51682885648403),(1540,119860794368133),(1541,490949539357368390),(1542,972895729159970963),(1543,130306356584580),(1544,130306356584585),(1545,14966276199),(1546,117108257226888),(1547,57181517570110),(1548,11878801468),(1549,981897982155816976),(1550,3210030734989714432004),(1551,2535571103424693533490597085741062),(1552,139105000063164),(1553,57179973738535),(1554,83020040822866),(1555,76170296318293596374597756),(1556,999917878961578119),(1557,127008090284179),(1558,7382720599),(1559,7382482966),(1560,382851053470777349),(1561,262472003526792244406432153644),(1562,544991085618315332),(1563,5645370294073677242450),(1564,1121524411662123108),(1565,147019596890410258641206522568857549652012),(1566,1116976830227726456),(1567,30830043577577798159613956),(1568,12876304794493026664514),(1569,262463237744553761983627837444),(1570,6494015113553259995281),(1571,60478978646078),(1572,139104933036247),(1573,262470492037476332790507159556),(1574,495453140527923222),(1575,6912647215),(1576,1044931881915957381),(1577,130306893258900),(1578,8191327264454321799303),(1579,32039965719555534293139522),(1580,549710667369995814319500083332),(1581,247607957346947703477347958790),(1582,309517049787042102961597030453),(1583,67077457903695),(1584,36573990994972750910038069),(1585,5839142991),(1586,106115624304689),(1587,454896551270432813),(1588,2150158272886700103058918511525892),(1589,269902968825080357342314709038),(1590,2535571103424878000936832075251758),(1591,47832916967449),(1592,47832916992025),(1593,61029270994966),(1594,1315079681447600149),(1595,382843355748802585),(1596,106115020169237),(1597,51683154124870),(1598,117108257128581),(1599,8043708269822869651508),(1600,468429893160902701),(1601,1135026966891733116),(1602,1035947774888738918),(1603,1472713363241877508),(1604,2150170654704944627616125928456236),(1605,468430991934488644),(1606,120958896783493),(1607,1071984270166507591),(1608,51682885287961),(1609,1319612968828518444),(1610,68726725238869),(1611,140754468946156),(1612,563007134938996821),(1613,8389492796),(1614,47830433693713),(1615,468430991934406681),(1616,57181517570073),(1617,57181517570070),(1618,6912925718),(1619,126457663250575),(1620,454910297111961625),(1621,55531176370196),(1622,454911396824915993),(1623,6913040471),(1624,60480119504941),(1625,57181517684823),(1626,136905708339413),(1627,563007134938996804),(1628,68916630981380948010377385),(1629,47834259169287),(1630,990910679573102745),(1631,8486502186286723874966),(1632,105009199357977),(1633,262463237744553761984097738756),(1634,103907406004244),(1635,15089828512195668254741),(1636,17593863929875),(1637,981897982156111924),(1638,247613398103503846055725809668),(1639,120960709206224),(1640,14430150864),(1641,2150170652891555898194179481714692),(1642,68725584339012),(1643,68726255476821),(1644,6912958551),(1645,382819713698390024),(1646,7382507579),(1647,12148039828),(1648,563017030879060045),(1649,140750441693233),(1650,57180980633648),(1652,68726725271643),(1653,68726724976693),(1655,119860593524904),(1656,7231862348606625349765),(1657,563009333223759925),(1658,67623992074276),(1659,2150158270771006118243477641109550),(1660,1040457421158686884),(1661,2028404388097684947838993942331398),(1662,727945618362887658983301373958),(1663,14905446628856040955950),(1664,8486312969673579593750),(1666,5839142919),(1667,468430992873914404),(1668,8486529149602854748182),(1669,8412526029114077519893),(1670,56630687973383),(1671,972870438513442961),(1672,562985691710447648),(1673,3894688164066021028041589608972352),(1674,1040457421158785193),(1675,69822550447713586298527808),(1676,792729751416569992),(1677,95669055668379),(1678,9335043388883439091857),(1680,83019436843093),(1681,475423685214346473393594474560),(1682,8191345249715571818643),(1683,454899300049502253),(1684,980486293956976729561779175490),(1685,70126147164355526415679568),(1686,4362461216),(1687,1324114369768120326),(1688,1324114371378569222),(1689,468421095188398085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693023,get4 s2693023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339e18c84f10f81 0x31e606a8c790f8a 0x1d44517c663145d 0x2d0c4044ced8e6e) (w 0x31e44318cec9a07 0x31e457b82bb0222 0x1ec2431c1110576 0x11fc431879d158a)) (q (w 0x44608884f70c32 0xb0c329832d19f9 0x2a3c43d48638582 0x2b165478cec90f7) (w 0x21ee15d811110f6 0x11ac244835b0fb1 0x111c426882509a2 0xaec43d8ac50fb3))) (q (q (w 0x2a3c39e487b8222 0x1cea43dc11110f6 0x446088887b151e 0x123243dc1a114c5) (w 0x46414a8ac5964a 0x2bde1ba83730b82 0x44415d80f91621 0x2de447a8d129623)) (q (w 0x30cc61b887a98f3 0x26942d585b300c2 0x1b7431c84f70cce 0x21ee06884fb09f2) (w 0x34921dcc0750771 0x345c43d49a5823e 0x1c1c03d8c370f7a 0x133c12183b9134a)))) (q (q (q (w 0xb9c4598641124a 0x13dc30c844718f2 0x3e431386110eba 0x6fc14c870690f7) (w 0x14f2492c2b70562 0xc644924c378b52 0x3e443d87c50772 0x21ee08882bb1622)) (q (w 0x236c26788990fdd 0x170414a85fb1632 0x47c2468723003a 0xee43ac80d1021a) (w 0x2b244cc4471a0a 0x19bc1ba8467099e 0x50c03d8723017a 0x3442238d051132))) (q (q (w 0x16ac59240bd8772 0x741cc85c1052a 0x26940868723091a 0x22cc32084cf015a) (w 0x184436f80bd05ce 0x344223862710d2 0x1d6427d84f909ee 0x44415d83b90f3a)) (q (w 0xa0442840ad90f6 0x27d205ec35106ae 0xc06188830110ee 0x22663318311817a) (w 0x3ac391804115ed 0x21a4308846b01ee 0x1ec431380ad01aa 0x21ec3ac879d1132))))) (q (q (q (q (w 0x34415d844709f2 0x2aec51740ad8222 0xefc21e871e90f7 0x11940a1806100fa) (w 0x1f644128d23021a 0x2c4415d8111015a 0x1d46908142945f 0x28bc3e28319124a)) (q (w 0xaec08880ad1622 0x111c4f7846a924b 0xaec588892501aa 0x7cc2b44925815a) (w 0xc7c2e3834d1076 0x1ec20f9c82310c2 0x1d640f9883b9132 0x22cc23289dc83e7))) (q (q (w 0xb9c41d80ad0fb2 0xe443ea871d03e6 0x50c244806100fa 0x1d642238825021a) (w 0xaec08880ad0f3a 0x1f6441d4111924a 0x1d643ce811101aa 0x2b615d80ad124a)) (q (w 0xdec233827310d9 0x1adc33686b110d2 0x12c0ec86a90d5e 0xb142ac824f0526) (w 0x111c2468c2f0582 0x11ac00f83ba8223 0xdd463441f386ea 0x1f661f586da8577)))) (q (q (q (w 0xdec235843b17e1 0x76435486b70cda 0x18b420b8559049e 0x21bc08c865d13b2) (w 0x111c2448049064e 0x37c2e04049904a 0x99c0c9437b81b2 0x156615d846a882f)) (q (w 0x11ac41dc35b0575 0x13ec27c811090d3 0x4461938a2701a2 0x1962436c3eb076d) (w 0x5c4d249258ba2 0x7cc60e846a93b3 0xc9c51384470576 0x444243811b015a))) (q (q (w 0x2b427c84fb01a2 0x189c2688b248223 0x1bea4f7c35d088e 0x7045cb46fb834a) (w 0x12241ae8048945f 0x2b605684470222 0xcfa088c22b0549 0xf641aec6590bbe)) (q (w 0x189c1788641092e 0x2c46534833e95ef 0xd6c4b9829113dd 0x17442f4435b86e6) (w 0x2dca58cca6913df 0x119c06d80e30cde 0x1aec5024b2588d6 0x2c94268835a940b)))))) (q (q (q (q (q (w 0x111c63186270c22 0x2e5e11481b886b7 0x319a5f8c31f18c9 0x1ba42fd81a518c2) (w 0x92c329832b0d62 0xb0c16086a90d5e 0x111c243839710c6 0x1abe27d80d1051a)) (q (w 0x170415d886d07a1 0x1abc24681f30232 0x2b406884471976 0x14f20f9c4fb09f2) (w 0x1ad40d285af0362 0x18b4196832b0bf6 0x34414686db1356 0x23945d6865c8d5f))) (q (q (w 0x2a411281ec90c7 0xcb4195808f0d6a 0xfd41df806f10c6 0x1aa40cc86af07d6) (w 0x19b433f86970cfa 0x38c663866f0cd2 0x318c024828d08d6 0x32ec42d835b072e)) (q (w 0x2b44128119088e 0x170437d404981a2 0x1241ba83730576 0x32ec1468c63072e) (w 0x46442d80d1088e 0x7cc54780ad104a 0x13e427d82ba8093 0x36c0688cbb08ce)))) (q (q (q (w 0x2b4223804908d2 0x1bc507885a80df 0xa34024846708d2 0x2b406884471976) (w 0xdcc68a88028093 0x16742cd8b891016 0x1be1b580490f2a 0x11ac40180d512c9)) (q (w 0x17ec145806f1556 0x111c3ca859d0b3e 0x2da2037c0490f56 0x1bc2ce84470b3e) (w 0x9ec49140498092 0x23e526856a80df 0x162c5e540a98b16 0x6663ea8852815b))) (q (q (w 0x296a0f6c9f70f51 0xd6e12981f3845a 0x23c21fac9f71021 0x6f4499467d8b16) (w 0x1abe3ab87308cff 0x274c40746fb84fa 0x1bec0fa81dd10b7 0x6fc410807b062a)) (q (w 0x1dfc08f81230fc2 0x18e433346fb821a 0x26ae036873092cb 0x259428e84cf1505) (w 0x1bec25c887109ee 0xcd4223847f08be 0x48c3f046fb8092 0x28ac15b4965823e))))) (q (q (q (q (w 0x208420e875e941f 0x111c515841d8616 0x1f0c1b980490efe 0x1bee02486fb0ebf) (w 0x1abe07c8b8d0d5d 0x1912410c4e10ec9 0x16ac28e8a4d899e 0xcd431c82e70cce)) (q (w 0x111c5088a0e975b 0xb042fb8bad06e6 0x12e408b887109ee 0x11fc22f86af0e9e) (w 0x1abe37d8049064e 0x1d7a37dc0d51955 0x1d92357c0490d5e 0x1f023afc43f0882))) (q (q (w 0xc6422383731456 0x1f0626780491036 0x2a0a507c5070ec9 0x2b12357c6af0f82) (w 0x134426984470c4e 0x3e4159828b0f83 0x2ba2508c8070382 0x117c333887109ee)) (q (w 0x284419a863908fe 0x284602480d1099e 0xada541c2e71165 0x111c5088a8312c2) (w 0x284602488070382 0xee40a1807b0fc1 0x2eb61f683b6958b 0x1d3c2b680f91589)))) (q (q (q (w 0x284460ec10d022e 0x28463578049100e 0x35414587c11099 0x70418582b7055e) (w 0x1abc0688049100e 0x30740248a110f86 0x284602486af100e 0x182446088b10f85)) (q (w 0x13c418c82af0516 0x73c4ce880e983b 0x201c0e08c1c933b 0x26f260ec0491036) (w 0x16f410f49bd8632 0x318e0e089bc98c3 0x87a633c2590325 0x318c3a74c699266))) (q (q (w 0x284440d8c1d022e 0x1abe02486af100e 0xc145ec89db18d1 0x28460fd81ff04ae) (w 0x1c1c1f087571835 0x1f41ed83d50e1e 0x534593830b0532 0x2d7466f82b70566)) (q (w 0x2c7a5ecc4b701f2 0x20ac1fa4b1f80ea 0x4340f886210c26 0x12dc07c8147029a) (w 0xee4613482b835e 0x1abc4158bd89837 0x1ec03a870e9057 0xa2c3e088b297b3))))))) (q (q (q (q (q (q (w 0x1f0615b82b305ce 0x1f0260ec11f0e05 0x43407c8c1d0382 0x12dc5ba8b2716ba) (w 0x10042e247c181f2 0x1abc06887c0984f 0x303c2a447c19056 0x3e418a82b698c7)) (q (w 0x2f640ff81fb04ae 0x20242c681c10ada 0x1abc41587c10f06 0x20ae25b8b0a8f83) (w 0x278e3c589e30c91 0x2dc661c8b711001 0x31a6357882b0f81 0x31e632c85c70acd))) (q (q (w 0x31a43e0831910e9 0x4344be4c698df6 0x188c0f885c90292 0x20041cb865f096e) (w 0x31a441580f90c26 0x5263e086af137a 0x26f60e0889b1421 0x1ec03a8369175d)) (q (w 0x16340e0856d137a 0x1f04357845f0292 0x32bc52b88108293 0xb023e0c2b705ce) (w 0x1bec3e04a119516 0x2a2e1cb866a8f83 0x111c3e088010e8e 0xc9c63747c18292)))) (q (q (q (w 0xa2c52b87510942 0x1bec15b82b305ce 0x1f042c588f10292 0x281c15946fb8d5e) (w 0x9742b44a07822e 0xabc0fb8051062a 0x1af414581cf16e2 0xc9c50382c1058a)) (q (w 0x1dc43a387bb022e 0x162c47886650df6 0x52435787c10aa2 0xf442d6853c8d7b) (w 0x20941bd839309f2 0xdcc2238d050cd6 0x26dc3a8846b022e 0x524068844706e6))) (q (q (w 0x30fa37dc6bd035e 0xac418a82431a0a 0x111c16282c10516 0x25cc33547c1822e) (w 0xc9c4e987c092e7 0x36406f841d0f76 0x1f0608b844701aa 0x196403585d1187d)) (q (w 0x28a44b9846a936f 0x1eec193887109f2 0x30e440088f10cca 0x111c3e089d3088e) (w 0x1bec4048747022e 0x69c0a486af01a2 0xc644d646bd8d7a 0x111c32f846b01aa))))) (q (q (q (q (w 0x2d9a37dc6af06e6 0x1bec35e47c18c26 0x229c18c89c28df7 0x197c33e8d0891e3) (w 0x1bec3a38447022e 0x1af60a486af0d7a 0x28bc33c8c110a91 0x19e60e0858d0a56)) (q (w 0x152437dc23d184d 0x16344ef82b70a96 0xec60749738382 0x2e2201dc54b0a92) (w 0x270e3a489ad8b92 0x13e415d80410e25 0x11ac5a380f109f6 0x1ef419388711452))) (q (q (w 0x35406884471022 0x199422389c31516 0x17fc30685250c3a 0x7042c689730076) (w 0xaca4b9c45f0cf2 0x270e2ff86030076 0x270c30e865f12e5 0x117c35e858d0382)) (q (w 0x87a0a4c1490d5e 0x6ec10f46af8486 0x1af615882b7052e 0x74c2ae4973862a) (w 0x16c463645cd8b9a 0x28be08f8722940f 0x12dc5ae8b750772 0x1243d784471456)))) (q (q (q (w 0x2d1e0a4873b1222 0x2412457c117115d 0x2416140887710a2 0x2d9e27084ef0031) (w 0x16ac3ce83271421 0x45c680867d0cca 0x1ec43d38911168e 0x111c0a480490f5e)) (q (w 0x1e745dc87a89423 0x163425b8b9b1376 0x1ebc50887b10e76 0x7b25a3c0490292) (w 0x15c20b41ed822e 0x2b4054856700b6 0x7b4309852b131a 0x163423f88af039e))) (q (q (w 0x1243d7887109ee 0x176c2b240ad8292 0x2b43d841ed83ba 0x2b60a48a11168e) (w 0x1e74332867d1a01 0x1243d78447015a 0x2b60a48b47022e 0x188c2c687350f4d)) (q (w 0x19f43ea87a9096e 0x19ac39d44178cbe 0x197c33e87d5082e 0x5243d780ad088e) (w 0x2a4c23340ad8092 0x105e189879c8293 0x2102457c38b1195 0x13c428e4841832a)))))) (q (q (q (q (q (w 0xe7427d84889423 0x7044e1861c9527 0x13bc4104b478b1a 0x2de44ed803a9043) (w 0x13845b38c7e96e3 0x137c2768cca975f 0xd442de8850981f 0xc061808c118c96)) (q (w 0x17ec23582a10a75 0x14ee27d88708543 0x2a62588c3291621 0xbc4613c5ab06e6) (w 0x24744674c69815a 0x206c634880698db 0x9bc4f74c6f8092 0x31fe033813a93df))) (q (q (w 0x2f6260dc7531835 0x12dc0a58b7501d6 0xae609182b8998f 0x33b625b8b5d198e) (w 0x340a67ec5c70ad1 0x33b43a880e1088e 0x33b60568c6f18d2 0xee425b8b5d1839)) (q (w 0xa9c06a8d0b16ea 0x2b4178829f051a 0xee66378ced1012 0x2b14289850f1349) (w 0x7ea4d2c77f028e 0x27dc407858911a2 0x70c056828d0092 0x3843a7896500f6)))) (q (q (q (w 0xa341788049054e 0x1d3a637c10d015a 0x33b606a80e1134a 0xbc41468c6f054e) (w 0x33ea637c049015a 0xc9c535811b0232 0x1f7c680c28d05e2 0x340e02480ad0a5a)) (q (w 0xee40248c6f1035 0x342653580ac98df 0x24d42a54d13821a 0x2b40688d00926b) (w 0x46c67d4d018a5a 0xbc406d828d064e 0xbc43da4d1781a2 0xee668083b89a3f))) (q (q (w 0x1d42680c10d14d5 0xee46898cc715ba 0x152a1dcc0ad18de 0x95c0f24c6f8bfe) (w 0x331e075870683cb 0x5f6520817d02e9 0x77440381c303e9 0xb9c1a58923184e)) (q (w 0x144c4fb880f02fa 0x4343bf80f716ba 0x5f6024896500f6 0x13ec27c81190ab1) (w 0x189c223898913ee 0xa041a580528ab3 0x16245a1880680a7 0x203c0ef805316da))))) (q (q (q (q (w 0x1d40a5850f0ab2 0x269407587e10082 0x1f0c0be821919da 0x12405684470efe) (w 0x2d74383405381a2 0x199425b8123023e 0x51a0bec3b900a6 0x52c03d8075198e)) (q (w 0x2c9210cc665096e 0x13e408c811b0576 0x111c4c489f709f6 0x269631380d10ab3) (w 0xee4029817d0431 0x162c4fb87bc80a7 0x111c296899882fb 0x14a40bc421981c2))) (q (q (w 0x134c268887e9333 0xcb417a8a049483 0x32b463888350656 0xa34313844713ee) (w 0x16343104a05815a 0x281608b8a04964b 0x11aa298c53108d5 0x19cc34e81b90052)) (q (w 0x124502874e96db 0x152401d8998940b 0x14ac17381af0a26 0x1ef441a89191376) (w 0x8644fb817d0f76 0x2b41dc866508be 0x2814332873d022e 0x206a029c0530772)))) (q (q (q (w 0xee402480530942 0x5f641f880e80a7 0x1246348d03100d 0xee6024881b0f86) (w 0x254e398819512a5 0x67c28087650882 0x281625c85230a3a 0x1dfc482877f1205)) (q (w 0xee602480530772 0x345a482c58b0c45 0x347c0568a6b18d2 0x23d465b4c69815a) (w 0x162c2c6885f0f7a 0x31a439e84b70c46 0x217e1dc80530092 0x16344ff8a2b1835))) (q (q (w 0x217c3a884b70c46 0x217e1dc8053088e 0x2b2515ccad0159 0x2b442f8219121a) (w 0xb0c1258b6c8433 0xbb417a891918e2 0xa3408b8219106a 0x2b442f80e1088e)) (q (w 0x31c419c883c8433 0x38410c87c5106a 0x187210cc0ad10be 0x1bc481483d8b1a) (w 0x19f43ba806f817a 0x12dc5bf814a90bf 0x14c64c885e96db 0x73242fc3b90432)))))))) (q (q (q (q (q (q (q (w 0x184c05441cd98a2 0x2b44d28c388153 0x2e6c2ac8748934b 0x217c06889a50cfa) (w 0x2b402983b90432 0x163431145598c4e 0x20d44f282c090bf 0x14c4d2c28d022e)) (q (w 0x2b42ac80538432 0x204465988088ab3 0x1d445cd858b0b1a 0x14c2ac83b90432) (w 0xe4467e4053815a 0xee608682c08433 0x344c6764559851a 0x14c05686630f86))) (q (q (w 0xdcc223846b0092 0x11ac66c82ba93cb 0x2a4c4e9811b0232 0x2c5624a93888e) (w 0x152c470803b0716 0x14ac2c48879035e 0x117c6768a93101e 0x2b402988070fbe)) (q (w 0x1f0c19383b90092 0xa3402480530cc6 0x1244f2874f015a 0x279621d83d08773) (w 0xaec1e8886d08cd 0x342408d848717d2 0x36c27c84fb088e 0xdb436d42bb815a)))) (q (q (q (w 0xaec562c46b08d2 0x13ec0298639088e 0xc9c43142bb89f2 0x46c071866d0d52) (w 0x207405688250232 0xbbc0dc4863888e 0x2b125bfc2a70552 0x18e422384fb09f2)) (q (w 0x12402980e10fbe 0xee454780ad0772 0x2a3e44c87c28773 0xdcc5d94c1b8efe) (w 0x342424384f709e2 0x1241dc80531836 0x13c418989a69767 0x1f7c43149a781aa))) (q (q (w 0x2ece0248bb31837 0x14c5d989a70f85 0x32ac024852d0772 0x1243ef82ba8773) (w 0x5e24d3c0491836 0x6bc49a4bb385ce 0x203c43c852b0b12 0x1f7c22389a71526)) (q (w 0x12405683b9100e 0x1243bf8053151e 0x1b1611486c48773 0x14e029865f0771) (w 0x24d608f81230e0d 0xaea4d3c36b19f1 0x19f43a442bb81a2 0xaec0688862951f))))) (q (q (q (q (w 0x2a3e4b38a8e90c7 0xaec40e8cab1872 0x218c02983b9088e 0x52215dc0ad15ba) (w 0xdcc29382a10c4a 0x221c1534149888e 0x20f42fe83008543 0x1cdc05681490e8e)) (q (w 0x1cf4029867d0e92 0x188c2c689e28603 0x13c441584b70bfa 0xc06180805310c7) (w 0x221e05680531349 0x133c17388ab1079 0x52442688350f76 0x14c18080e1110e))) (q (q (w 0xb9c05e4149815a 0x5243de8775106a 0x14c33e80ad0602 0xc061d581d88293) (w 0x27dc1b9810d16d9 0xc4c60843ab872e 0x221e41585fd0eaa 0x1e42150c2a11099)) (q (w 0xeae39c83ab110e 0xeaa426c259111d 0x184c41543ab8292 0x22ae3c98739110f) (w 0x63a1d5c3ab0292 0x10cc16e49a590a2 0x1e1a219c5d7085e 0x21421d5c1490756)))) (q (q (q (w 0x2db64cf8351045e 0x87c31982971301 0xeaa4c0cabb045e 0x1e421d5c1491286) (w 0x111c30e85871686 0x1e4a4a1c0e10cc2 0x250e4a184471516 0x267c1a883311301)) (q (w 0x1d5430e8a0b061a 0x5244a186610f0a 0xa3415049438756 0x17f433083ab01c2) (w 0xc3450942a19286 0x1d541868c110cc2 0x250c2fe82a10f0a 0x5243c386610292))) (q (q (w 0xa865a188028293 0x1e521d5c4b71639 0x111c5a18803107a 0xeac3a580e10cc2) (w 0x225e06a88968757 0x2d0c4018b470f29 0x1984223845f112e 0x225c1d587aa912f)) (q (w 0x21d21d5c1490f7e 0xc3443384cf12c2 0x167c2238b690f56 0xeac2fe86610b3a) (w 0x1ef20a4c1490f7e 0x197c30e43ab8af6 0x1e4a433c1490ae2 0x198430987750622)))))) (q (q (q (q (q (w 0xeac43381490af6 0x5260a488670c26 0x1e621d5c09b043d 0x219e0a480490772) (w 0x5243bf83110f31 0x160440348758cc6 0x250e02c856a912f 0x226e44d887703f9)) (q (w 0x219e43a858510cd 0x204c43ac5850091 0x122433c14910ce 0x2e5c41a49618afa) (w 0x7045b849819232 0x282e2bd880e933f 0x52443388750f85 0x8660e782188293))) (q (q (w 0x318211fc23f02e1 0x18140e446338c66 0xfb421448678c92 0x1e2e1fd878a8853) (w 0xc1c32686330ca1 0x1e2e3c586488c67 0x24ca442c6251109 0x1e4211ac5bd046a)) (q (w 0x1e4a499ccab166e 0x1e243ca89331526 0x14743128bb69267 0x12dc2788b8f13c6) (w 0x278e07087390292 0x207427b84b71421 0x38439c89e30f26 0x33fa499c4471266)))) (q (q (q (w 0x197c49949e384de 0x2a2e27886329267 0x1e64499c9330f09 0x2c7607d8bd29527) (w 0x2fba5b8c6151891 0x16045fe4b97894a 0x231e1af88c6976f 0x2daa5e9c57913d9)) (q (w 0x185c55f4b6b894e 0x39606880e4957f 0x25ca598c2951661 0x2aec35e497399be) (w 0x251628289448d7b 0x31aa503c599140d 0x74c1234bef8b32 0x2ff60028d30848f))) (q (q (w 0x5ea608c32b1559 0xc64441417b801a 0x2d840048ae09107 0x193c307847b0a8a) (w 0xadc27a82b10c12 0xe322a2c319020e 0x1004311853f16b6 0x1924258860108ea)) (q (w 0x197c4c585fd09d2 0x1926450893a8a7f 0x2cc2450c5771715 0xc3443d493b889e) (w 0x2b862788b0490f7 0x27624a2c4ad1289 0x166460f49d981d6 0x15062a08650960b))))) (q (q (q (q (w 0x17aa598c4210ac9 0x10fc67744298852 0x1394328851f0b76 0x13dc38d831909e2) (w 0x2d0c41288410f22 0x52432f8447022e 0x22ae2a888ab104b 0x51c38d80711645)) (q (w 0x43413b814b1352 0x260c17389d3067e 0x20ac3018cab0f22 0x197c4128739096e) (w 0x24cc19388ab0f26 0xaea412c149088e 0x160415d42a18542 0x260e4d3846a9157))) (q (q (w 0x64a4d3c19516dd 0x16c133819d0a1a 0x2a44c6856713ae 0x14ac30981dd012a) (w 0x15c42c682a0833b 0x19f43d442a1888e 0x52456e865f153a 0x260e223898293af)) (q (w 0xaec2bd865f151d 0x275c32f89670e96 0x275e0a488250542 0x197c30e85fd114d) (w 0x209415089d7114f 0x140450742a18292 0x6bc4c18a0a904b 0xa3440983b90552)))) (q (q (q (w 0x1ebc65582a1100e 0x1e624c1c2a11526 0xa7c4098581015a 0x283e11685e893af) (w 0x34544de88e104c9 0x15c42bd880f0a56 0x201c3cc83b90382 0x260c409845f13ae)) (q (w 0x35447842658542 0x23c621f851e8543 0xa8649982a104c9 0x147a499cc6705b9) (w 0x27c0f14983904a 0xa861508798813f 0x342a4ebc74b1155 0xa843d580ad0b02))) (q (q (w 0x1c72547c26501c2 0x1ea44208b8f033a 0x45c5478a8b0af6 0x1eac3ac80ad0ae2) (w 0x524150847f01c2 0x522547c2650cbe 0x275e54782a113ae 0x19d413b8cff15c5)) (q (w 0x2a40ce80410e2e 0x1d242958b8f03ba 0x1d1c54582430af6 0x36c071857113ae) (w 0x1cdc3a5873b0576 0x52432f8a8f01a2 0x67613282a108fe 0x218a38bc57b0575))))))) (q (q (q (q (q (q (w 0x676150819d0cbe 0x22844014863914e 0x15c415d859b1016 0x197c5a3867d10c6) (w 0xa840ce845f0292 0x9cc13786ba833b 0x218e18286bc8577 0x90c6828c3f11d9)) (q (w 0x1dfc3ef8447139a 0x19fc27880e301b6 0x201c2bd880f0a56 0x204c1dc85710b02) (w 0x52413280d50542 0x339a0a4c19d0f5e 0x524150826501aa 0x67619c891c8293))) (q (q (w 0x1472132c3f70715 0x522150c4df0a02 0x13b41c5414990ea 0x19fe2be87a88773) (w 0x229e1828a33043d 0x193248ec5830ee1 0xba462d49d78c0a 0x48c5174a338406)) (q (w 0xf6451686b8945f 0xaac0da8740951f 0x197c5f047419252 0x2a4e0b488449253) (w 0x2252591c43f0a35 0x11f25b0c0f308ae 0x9fc4474b6f8072 0xd0a5c5c31306a6)))) (q (q (q (w 0xf644f1c34113c6 0x204082817897c3 0x141c04b81929837 0xd444268356983f) (w 0x30e612c821e909b 0x1aba624c43b0bcd 0x5e467f81570112 0x74082867502ea)) (q (w 0x1986330867c8113 0x5ea357c27307b1 0x70c4a3417b80f2 0x33fc3a04c518a56) (w 0xd0435783448e83 0x113431684c68d5f 0xf442d68c48898f 0xddc4454c49985a))) (q (q (w 0x1b7a445c1b514ee 0x122c3ed844d176e 0x31861fb838c8fb7 0x131a633c2e71099) (w 0x1b7461984db029e 0x33fc21d86910dde 0x193c2d489ef0bda 0xb9c17782e9067a)) (q (w 0x33fa0a7c1490c72 0x131e5f086af0402 0x122c262868d02a5 0x1b7421d836e89b7) (w 0x2e7a1b7c48709f2 0xa9a346c2e7067a 0x4b41804691851e 0x1ed4196832b0f7e))))) (q (q (q (q (w 0xb041618a6b178a 0xc0608b828d10f2 0xb1451389b71789 0x210c0688be50732) (w 0x323c5f246af822e 0x75408b8c2f0b8e 0xc9c35749b7822e 0xc062a883010f3a)) (q (w 0x113c49d84db0d51 0x1ac1648c3f03b2 0x2f143da824b00ce 0x3441468c710586) (w 0x1d645c544db822e 0x1544357493b8cc6 0x24ee274893a8d5f 0x24ea5c5c44f187d))) (q (q (w 0x1b438e86af063e 0x136c3d18301178a 0x2192180c1490aa2 0x3cc39142198432) (w 0x219607989508d5f 0x2e2a49dc43f17a1 0x2fb45e7848b065a 0x6424a8c11701a2)) (q (w 0x1094211826b1a36 0x2fac1f3887e84d7 0xe9c27c84fb049e 0x18c43b5886f0cb2) (w 0xc9c3a580d10c4a 0x27bc1674b8b839e 0x2e2c61085a90b0a 0x46c08c80890e2a)))) (q (q (q (w 0x15444328a6b11da 0xb9c3a5873701a2 0x1d0c27a82ef05d2 0x1cf43a787b50292) (w 0x2e2e17787b48113 0x1cea2d1ca890b45 0x1ed2044c3010112 0x13a439d873718ce)) (q (w 0xc040a487430cc6 0x12c24740898112 0x24a42c58738973f 0x22430981490e86) (w 0x2c0c47640898602 0x8d4433430194d6 0x18143128c78846b 0x10942b748678bfa))) (q (q (w 0x2c0e2c285e69253 0xf9400a801906c5 0x11ea5f0c3870702 0x3c55b801906ce) (w 0x2dea5f6c3e5002a 0x1c12529ca530266 0x5d40bc808102aa 0xdac2c283ba98cf)) (q (w 0x2fd4025844508f6 0x1edc61f84f5025a 0x31c453582c3065a 0xa3406881170292) (w 0x18c422a88de825b 0x29ac3e14bf589ea 0x35408b8551025a 0x14e2096c0d701ba)))))) (q (q (q (q (q (w 0x1e9c5f78027004a 0x16242fb8293187e 0xb14513892509f2 0x26dc20f83990582) (w 0x15442c28be51592 0x45c193884301a2 0x4b43d7879d0f0a 0x25043fd412d8112)) (q (w 0x198c278851f086e 0x12c222848f09ee 0x11fc61f8cbb0086 0xa3408b82c301a2) (w 0x37406a8c71065a 0x198c426453981ae 0x14e24a0c3130ff7 0x31a6044812d0aa2))) (q (q (w 0x45c5e78b9f12a1 0x1e143ac889892a3 0x1e82096c12d18d2 0x1e8632f84b1171e) (w 0x2e7e096808901aa 0x29ac3db86610f19 0x5245cf8117025a 0x5243d087a28cc3)) (q (w 0x1984044812d01aa 0x19860ad8018825b 0x2ca5cfc15f0e45 0x30fa634c0370062) (w 0x2b8c476811b04de 0x226439c4c6b94d6 0x19263cc73d0e6e 0xe640cb8065887a)))) (q (q (q (w 0x1a0434186690d2e 0x1daa34bc0d101ce 0xa941dd814f0722 0x1a5c0138025003e) (w 0xc9c4768119039e 0x344044828d14d6 0x5243a184e90e96 0x1cec3a7841f0b0a)) (q (w 0x250439e414f825a 0x1d0c2748737029e 0x122a0a7c12d0292 0xc0234bc4f9089a) (w 0x9bc180c6b50d56 0xd041a182e905de 0x1cec3a58551064e 0x4b463c814f025a))) (q (q (w 0x19a434080e6829f 0x94152494181a2 0x113c6034c799282 0x5243d08742889f) (w 0x4b4044814f01aa 0x1dc218851a8113 0xdc1c38c0917da 0x11dc22a847d0706)) (q (w 0x10bc28d40778966 0x1e863318786829f 0x246a5f6c0910165 0x148a603c0890966) (w 0x1e74331863b1526 0xfdc21280149527 0x32ce6808c06991f 0xa340c38cc506a1))))) (q (q (q (q (w 0x48c38386630c76 0x13a406a80ef01fe 0x73c4944cb78966 0xfdc14682c3001e) (w 0xe4431d851b126a 0x434245848d09ee 0x11143008b1309d2 0x12cc44a84550c16)) (q (w 0x301c0448cb3196e 0xd0c346833e8c77 0x1c742c28277087a 0x3fc5ad80770c0e) (w 0xc9c08f81230e46 0x1ebc54984b309d2 0x13a42598c070c76 0x9463540778112))) (q (q (w 0x46414687b5054a 0x31e43da463b94d6 0xe345e0468d851a 0x2a4e29f80769253) (w 0x2d44624869b032d 0xdbc67f84c70ba2 0x27ac0cbc4fb01a2 0xdbe3f6812f0fd2)) (q (w 0x16a4180858513dd 0xdbc2c488670c9e 0x73c3f6878d0b46 0xbbc17482e711da) (w 0x29ac08d868d09e2 0x15440978327144e 0x1fc43d180890292 0x22621b7c1491526)))) (q (q (q (w 0x265a263c1490ed2 0x131c3c648678b52 0x524549836f0f6e 0x12dc3e0878c86df) (w 0x2240a48a9306de 0x131e22a847686df 0x1e124cbc45508e9 0x32e4589483d907a)) (q (w 0x13a425988550202 0x13a45ad89289527 0x2f06259819e9253 0x1c6a494c6071251) (w 0x5a449440b5816a 0xd9a494c4e90f16 0xcac35c4c0787ca 0x105e18c84169893))) (q (q (w 0x31ae4c485f11039 0x1d6252ec26d14b9 0x261c40f4c799576 0x19a4365498789ea) (w 0x197412783008d97 0x1a34476832705de 0x1f6a346ca871512 0x16244de43938726)) (q (w 0x311400d47db80fa 0x3400981a70352 0x46410e49bd802e 0xc9419082ce843b) (w 0xdfa543c84b0586 0x31161de83b70046 0x1702659c6050add 0x156a65bc0dd01ae))))))))) (q (q (q (q (q (q (q (q (w 0x1d22240c5f50902 0x160c3dd4cb98112 0xfec1fb8546998b 0xe5c1938be4998f) (w 0x33b6657879099cf 0x2c0a67ec4f718d5 0x149421b82350b52 0x172427b8b890a3e)) (q (w 0x1e1c3318ced18d6 0x18642c985850f26 0xa84642423589d2 0x2f04259852302d2) (w 0x192411a42a189d2 0x17bc16642358f42 0x16142e482cd9712 0x8ea11ac793046a))) (q (q (w 0x274a11dcc2f0ca6 0x88c5e947a19462 0x4541cf897c9463 0x25f415e8560822b) (w 0x15f41cb85c9073f 0x28ca5c4c57d182e 0x4445e94a33851e 0x27ba088c27305de)) (q (w 0x806100826f0852 0x1d243de86630541 0x65c2d142a19712 0x29ac19382ef008e) (w 0x202c3e9863b11da 0x65e5c488010542 0x76c1738c1903f9 0xe0c1ea82b100ea)))) (q (q (q (w 0x1f4458988630c1e 0x1ea408088551526 0x8d430c858f032e 0x1d2425984e90eea) (w 0x8020cbcb890542 0x1a3418084f90ba2 0x11c08c82e905de 0x107c4768a6b0c76)) (q (w 0x202c3e981490c72 0x2e240cb82a10a5a 0x21543078bc28233 0x65c08c87a90382) (w 0x2e2427482350e92 0x186429c84da8233 0x21ec3d44197825e 0x4645c48235032e))) (q (q (w 0x65c56e87bc832f 0x1ea208ccb890232 0x4665c481190a8a 0x4620cbc5011909) (w 0xa1c1a641198b0a 0x15944a7856683fb 0x8d61c9848e8403 0x1da150c327136d)) (q (w 0x261a03bc1190c32 0x151403b41198c0e 0xc0629f879880ef 0xe4e317832b0cb5) (w 0x6d435882e90549 0x349c0ec8c3f0d52 0x239451382c10236 0x129424c4429851a))))) (q (q (q (q (w 0x13dc32e453988a6 0x187e332861e8b47 0x2f1a31dc4450945 0x19ba346c59d0b36) (w 0x281c32047d181ba 0x19bc5b9894090c7 0x137428d494181a2 0x141c591494f8a02)) (q (w 0x2c4e1bb89b49527 0x78a591c1d31335 0x1762b3856500ba 0x2e262fe860305c9) (w 0x29f24dfc25f137d 0x2f1e1b98bc18aee 0x1ee260cc4df0a39 0xef2676c7b700ee))) (q (q (w 0x2ba255ec13d157a 0x2fd426f861911ba 0x1edc188885895d3 0x306457484b30ed2) (w 0x1e2c3ed885897eb 0x305c22187eb06de 0x137c31883d707ba 0xc9c25984ad0fce)) (q (w 0x2ba42c28bf50a3e 0xcca3c5c4df1832 0x5243d247db84ce 0x1dc3c648598f46) (w 0x1dc0a4870495d3 0x340e1b98a7c97eb 0x22ea684c1490f1d 0xb9c328846b0b52)))) (q (q (q (w 0xcc04648bb98ee 0x1e32019c17702ea 0x5243b4408d9a12 0x5245e84d098eda) (w 0x182c2b74d139562 0x348630b84991a2f 0xeb2691c60b0931 0x33ba692c421002a)) (q (w 0xa22698c4df09da 0x137c33185211a4a 0x34c269ac4ad09da 0xa2269acd350a06) (w 0x34d469885030746 0xf346774d31895a 0x13fc331819f0626 0x34c433184ad0a3a))) (q (q (w 0x34d62208cee9a63 0x641f2836316a5 0x11046048bd1002a 0x28d62818a349a6f) (w 0xf3260cc4ff1831 0xf3633184ad0626 0x30641e683e50621 0xc462568d310cc6)) (q (w 0x140c29084210511 0xa2633184ad0622 0xeba188c57b1915 0x7c09c43af8926) (w 0x6cc29b43cd827a 0xbcc1758c328367 0x1e9405688909833 0x139c23a4c8b8f56)))))) (q (q (q (q (q (w 0x277c4a34d3197c2 0x2b042454d39838e 0x281c35a84bf0346 0x26241c985cf04a6) (w 0x16cc31388611046 0x298c24182c0897f 0x2b340d186b90526 0x2f7c36f86dd124a)) (q (w 0x189c25f84fb097a 0x21fa25fc5b307e6 0x41c59f4ac18452 0x29c65388342967f) (w 0x4f414980431885 0x29c416082c5079a 0x183c24c43cd9452 0xd9c24c4a718c06))) (q (q (w 0x13ec62b4c4386ca 0x34ee024882309f2 0x34f667680490f71 0x16e23c5c5010f15) (w 0x281a69fc6bb0e1a 0xd426a0c62b0c52 0x2b6c43f4d439246 0x22a601888a89a8b)) (q (w 0x2162184c3090d79 0x342235ec7a500ee 0x1c4a684c53f16e2 0x6a44f04d478b92) (w 0x16045a849e1835a 0x6a45e587749a93 0x2ee430a8215035a 0x4c00680170e0e)))) (q (q (q (w 0x1dd42c587009a97 0x4c00680171772 0x3400b87071a96 0x16343804d4b8026) (w 0x352c5b887829a9b 0x2ee468487829a97 0x34009877f0e0e 0x4c0544d4f802e)) (q (w 0x1dd438081ad0352 0x5c3bf8d4b1a9e 0x1c026a5c013001a 0x353e009800d002e) (w 0x6a40d3807d03f5 0x5c2c28b510036 0x343808013001a 0x159c2e38013002e))) (q (q (w 0x1e0c5fa87110c2e 0x4c00681ad0352 0x11041e14d51802e 0x15ac10a894c9aa7) (w 0x6a40d686170ace 0x4c047494d8eea 0x146a047c1ad0352 0x1dbc2598d5589d6)) (q (w 0x21ac41185c709ee 0x1dbe00981ad0352 0x1241c58c6f1239 0x1dbc5ed876907a6) (w 0x23c193886b0b8e 0x69c6a8894d0eda 0x1dd438381ad0352 0x23e00b8013001a))))) (q (q (q (q (w 0x3400b85890e01 0x13ac23a476f8026 0x1d6444882b4929b 0x69c0d582e705e2) (w 0x21b61f7886c97b7 0x162438187730d09 0x4c00680170eaa 0x1a163bc87630ae2)) (q (w 0x31be2d585e51889 0xc9c32083f31a75 0x1e0c5ed86271166 0x1d8c3b68bf50092) (w 0x4c00687070ef2 0x34ee0478571002e 0x208c27b884f0939 0x1c14254845308fe))) (q (q (w 0x12760098017001a 0x12745c9cb930f05 0x4c00b800d0e0a 0x3400b8707064e) (w 0xc9c383449d8026 0x354600b8013001a 0x355e17382f118f1 0x994473854d0ee1)) (q (w 0x13b4202851b086e 0x12b42828b9507ca 0x6b40d3800d0f06 0x117c1d183910c2e) (w 0x199c132831689db 0x6b40d3800d0a9a 0x215e42b84fc862f 0x101418b870319ae)))) (q (q (q (w 0x2e5422283e51226 0x4c00b84ad162e 0xe8c30b87790ec6 0x11fc006884f08be) (w 0x208c20d84f70c72 0x213c276862710d6 0x278424e847f0c32 0x3469d87750c2e)) (q (w 0xc9c43543179aa2 0x16ac2c48770893b 0x1272276c5e70eaa 0xc9c61749e18b8e) (w 0x141424d810d1a77 0x171c0478563095a 0x3400b8707062e 0x15c427645638026))) (q (q (w 0x2014314868489db 0x1c0c2d589b30bd2 0x13b421d84390ede 0x15c4009800d002e) (w 0x1243c18bdb0b8e 0xc5c2b1876d17ea 0x5c383808f0ae2 0x23e3ba8013001a)) (q (w 0x2f0a18bca4d08f9 0x1522276c1a70356 0x1e0a2b1c1ad034e 0x5c0098bf50b56) (w 0x87436f4685801a 0x18a44e984890836 0x29f432083770be2 0x149c4508adb0d0a))))))) (q (q (q (q (q (q (w 0x2f6c1cb87790ec6 0x2fd43c1857d0092 0x1a1600680170026 0x158c2a583810b89) (w 0x69c10786850ee2 0x15f40248705035a 0x3400b801317ea 0x2fd464d87828ac7)) (q (w 0x1a1600680170026 0x133c27b84b30a35 0x17bc2fa86430912 0xdac1db84370ab6) (w 0x2f6c34285a90a9a 0x1c143b881ad034e 0x2fd43c1857d0092 0xe5c00680170026))) (q (q (w 0x15341b583b70bba 0x69c3b886850b52 0x1245ed8397035a 0x23c5fa87830afa) (w 0x3400b87071a96 0x163a342c7370026 0x1c1c2b186850a5a 0x1864009800d002e)) (q (w 0x352c39b808f0aa2 0xdac29983168ac7 0x1a165798ae6862f 0x35423b84cf1165) (w 0x12a42298bdb0f6a 0x4c00b800d0e0a 0x5c00687051726 0x5c38387110026)))) (q (q (q (w 0x1d623b7c013001a 0x5c382876f09da 0x1d62276c013001a 0x3e43ac476f99be) (w 0x15323b7c7370ede 0x11641f248058b76 0x36c0718006949b 0x105443f4007851a)) (q (w 0x224c2f7862d0ab6 0x1d8c193883f0b92 0x1ed417482ef0ef2 0xa342be8aed07ce) (w 0x19d40eb88ec95cf 0x2bce3bc876319fe 0x6e40eb86e50585 0x1d8c35a86a10cde))) (q (q (w 0x75c00346a18ef2 0x1a8419086e591ca 0x2bcc46987630446 0x2bb457380db01c6) (w 0x13b4383808f051a 0x1cdc6a585630ede 0x2b8c00b8013001a 0x2b9c06d80e315e6)) (q (w 0x1dbc276828d15da 0x1cdc6a5808f0ac6 0x4c00680170e0e 0x1d8c37287b48d43) (w 0x158c3b7832709da 0x5c3838d4b011e 0x23e39b8013001a 0x126a276c8dd07c9))))) (q (q (q (q (w 0x13b428189770ab2 0x1c1c256832709e2 0x13b600b8013001a 0x1e0a344c0db0d11) (w 0x1dbc04782f109da 0x1cdc2b187110d42 0x4c00680170e0e 0x75c1cd8560811f)) (q (w 0x158e568801a89db 0x64c24d842d0759 0x154400984ad0a0a 0x25dc1d646a18e6e) (w 0x59435081810936 0x6320b2c0130aa2 0x141424d8b07085a 0x1cdc427871102ca))) (q (q (w 0x12b400680170026 0x3400b87370e22 0x12b40a341658026 0x1cdc427871102ca) (w 0x59600b8013001a 0x59405182871379 0x59604787370eaa 0x1cdc259891b0e6d)) (q (w 0x1b960098b1c8d43 0x26f60478b9b0e6d 0xe5c4be8655091d 0x1a84086828d0582) (w 0x6a350c57102ca 0xe5c1438061130a 0x15f43aa81f71136 0x69c009800d002e)))) (q (q (q (w 0x226e047821b0352 0x1a8444d89bd0efd 0x326438146a182ca 0x26f42b8858d1137) (w 0x1e0c009800d002e 0x1da40b28d4f0292 0x1da44b0877f0d42 0xeb20b2c1650d42)) (q (w 0x249c23446a18842 0x5960b2876e924f 0x17140d681a712dd 0x2934563496f8a92) (w 0x3400b856f0746 0x26f60d681a90026 0x6ae0d381ab17cd 0x6b40d3820f12dd))) (q (q (w 0x1ac435f827892df 0x17b42f38249149b 0x25ba124c5ab05da 0xb9c41a4ac79a9a) (w 0xdb42d8882895cf 0x1db465787129053 0x5c4c58a170c26 0x28aa50bc013001a)) (q (w 0x340c3894a2b8ef2 0x1c4425586230b16 0x1e0c2d585811456 0x199450b87691a12) (w 0x285e00b8013001a 0x5945cd858b0ee9 0x1c0c3aa8a170e6e 0x285e009800d002e)))))) (q (q (q (q (q (w 0x2b1a515c4eb08f9 0x4c0068a171a12 0xfe428e4a17802e 0x27b62b989ec95e7) (w 0x285c3838d5714ad 0x1e0c009800d002e 0x285c5638770942f 0x285e009800d002e)) (q (w 0x2b1e27489290a45 0x247250bcd09142d 0x147248ec57112de 0x99428f496f89ba) (w 0x16a42a686670a0a 0x69c49384cf1936 0x285c19a8639035a 0x1da46138771001a))) (q (q (w 0x249c06a8cde924f 0x1d741858c78924f 0x2aea493c29f124e 0x31e2493c92705ce) (w 0xa7c49387830632 0x285c2c287e0924f 0x2aee0098017001a 0x249c58ec4eb167d)) (q (w 0x1bbc26b49279576 0x24045714b3f8b62 0x1c12480c627064e 0x2fd448e80490356) (w 0x285c3f089270eda 0x6ae0098017001a 0x3450b891d0fc1 0x190248ec013002e)))) (q (q (q (w 0x1d8c4d98643097e 0x2fd43c186270ef2 0x5c0068a170fc2 0x1f441849278026) (w 0x12cc60a817908fa 0x1c14275820f0dca 0x83e0098017001a 0x254461986550e5d)) (q (w 0x31c426d832d01ba 0x1d8c3aa820f0e2a 0xb9c02486270ef2 0x247449382ed05ea) (w 0x2fd43c181ab0e46 0x5c0098a170fc2 0x92c4f3420f801a 0x2b34584872f1866))) (q (q (w 0xbb410786e58b92 0x189c48e892705ea 0x6ac39187790ec6 0x285c3f08bf50f06) (w 0x83e0098017001a 0x153248ec453162d 0xf9420283c304ca 0x213c24d8b950746)) (q (w 0x185c25681ad034e 0x4c00b800d0e22 0x1c442828617123a 0x249e00b800d0026) (w 0x24244f3cc5f18b9 0x1c0c2d58c27142f 0x189c48e8769124e 0xa243ba87830c2e))))) (q (q (q (q (w 0x1de43b1873702ca 0x1c4455d81ab0e46 0x4c00b800d041e 0x1d8c2d58a168e6f) (w 0x2aec0d587230ef2 0x189c0098017001a 0x1d8c31e89e6923b 0x2aec0d587230ef2)) (q (w 0x189c0098017001a 0xb0c021813a924f 0x112c01488390226 0x2474493846908da) (w 0x1d8c41a891901c2 0x1c8c3138497051a 0x4c00b800d0356 0x2f842fe88de923b))) (q (q (w 0x6c1c8843f0a72 0x11d41b58b41076e 0x114c25285051576 0x1c44668843709d6) (w 0x4c00b800d041e 0x1b412489b2924f 0x185c2b78391077a 0x16ac2f385c90eea)) (q (w 0x6b40d489270e06 0x189c24b83350ef2 0x1c146688ad7086e 0x6ac3918737123a) (w 0x3410787111576 0x6a610a8013002e 0x14d2124c4a5158d 0x11b42fa84cf113a)))) (q (q (q (w 0x3841b98b4305ce 0x9243b4889d906a 0x4c00687230a5a 0xee42a64249802e) (w 0x44c42543b98ca2 0xa4206883917be 0xf94224844b06da 0x133c26f846908da)) (q (w 0x8a407087790ec6 0x351a26fc8351232 0x2b5c2fe85e7137a 0x137c28f864d086e) (w 0xb9c1dc85a90b76 0x6b40d38769106a 0x9243b88505042a 0x1c8c10787111576))) (q (q (w 0x6ac0098017001a 0x198c1248771124e 0x6ac39b81a90f06 0x3410787111576) (w 0x19020d4c013002e 0x9262d485291766 0xe2c2018bb318ed 0xb9c2b143b986d6)) (q (w 0x6ac3918c771682 0x4c00b800d1576 0x158e178890089bf 0x6a40d587230e0e) (w 0x1cde0098017001a 0x307c1dc880507c9 0x237449387690216 0x1b24086801b09e2)))))))) (q (q (q (q (q (q (w 0x69c199832714d6 0x4bc10d8215035a 0x1c8c10787110e0e 0x3439b87830356) (w 0x6a40478013002e 0x42c1b984de834f 0xf942208ccf0ed2 0x6c27888dd183e)) (q (w 0xc9c53586c9021a 0x4bc10d82150666 0x1c8c10787110e0e 0x3439b87830356) (w 0x6a40478013002e 0x5c00681a70e06 0x12ac24c400d8026 0x15bc38940138c2a))) (q (q (w 0xb142e385c9039e 0xda4251810d185e 0x5e006836706ca 0x130c53c81311589) (w 0x224c61785ef0be2 0x185c38985c9107e 0x4c3f08585002e 0xd941ac86ff0a0a)) (q (w 0x2d4c382863906ce 0x227a047c00d06c6 0x2fac0d3c4ad024a 0xf6c1b283e1011e) (w 0x1c4a047c00d07aa 0x5c56681a98c2e 0x1414047870f0357 0x6b628284a2811f)))) (q (q (q (w 0x190a047c327011d 0x16cc6a0887f09a2 0x85642784a2841f 0x18fa10dcd4d1195) (w 0x13dc00943b98b62 0xf96006836706ca 0x171c389858b0ac9 0xd941b4865d1126)) (q (w 0xc9c38083e5001a 0x105427e43e58c2a 0x130c35c855b0df2 0x224c41f8aad0bde) (w 0x185c38985790b92 0xf3408685050946 0xc9c1a1827304de 0xd9c1b283590dfe))) (q (q (w 0x1f84047847f001a 0x134c414408f87ca 0x23c2568bea879b 0x341f083db07aa) (w 0xd94092849e87cb 0xf540478beb06ce 0xf9400683e107b6 0x185c449871287cb)) (q (w 0x2fca1f2c4f707ca 0x20fc2f982c1021a 0xf540478beb06ca 0xf9400683e107b6) (w 0xd9c1b28214893f 0x127c389421588fe 0x2fac1f282150c2e 0xf841ed83d5011e))))) (q (q (q (q (w 0x69a047c327001a 0x9e210ac00d06ca 0x1afc1de83e580da 0x89c5ef86b1082a) (w 0xcac2f3885d07e6 0x12f42bc85c9065a 0x10ec21c8856893f 0x127e25e849f09bf)) (q (w 0x38439183090e01 0x25442b8b4d01aa 0x10ec21e84390036 0x290c23f83590dfe) (w 0xf541f083db011e 0x37c33a401b801a 0x2c8427e473781b2 0x1be439b8b4d17ba))) (q (q (w 0x179c42e82270d72 0x64c276849f0036 0x1bfc24a84a50e0a 0xc7c047847f06b2) (w 0x85438a832d0656 0x172430a87e10af2 0x6e27b86170e26 0x2f7409d83b30ab5)) (q (w 0x107439143b388da 0xece1d980d501c2 0x1c041d9894d0e09 0xd8c1ac86ff093e) (w 0x23c521847f06ce 0x1c541ea83e107b6 0x18543f08579042a 0x43430b87130b92)))) (q (q (q (w 0x341b2801b0936 0x384562401b89ee 0x2d4c43d87050e46 0x1c3c1b183590dfe) (w 0x17bc2f8862d1642 0x2c244c48701092b 0x290c30b87130036 0xf541f083db011e)) (q (w 0x6e10a8715001a 0x127c58484951311 0x1c1408687010766 0x172428285390946) (w 0xd9c1b283590dfe 0xf6c0478a4308fe 0x6c00683d507c2 0x15ba1d9c2150e2a))) (q (q (w 0xb9c0e7835317ae 0x1c8c14688350586 0x12561b4866310f6 0x14f20f6c1ed0ad5) (w 0xdcc3b38c5f1582 0x1c0c2d58c2719ae 0x1c3c0f686270b12 0xd6437f8369092a)) (q (w 0x1c0400683db06ca 0x14e42518705021a 0x290c1b383650a0a 0xf541f083db011e) (w 0x1c5400d831f001a 0x7b6196832b042a 0x15ac2b282630bb5 0x8542b881ec842b)))))) (q (q (q (q (q (w 0x341b283db0036 0x1414009401b86d2 0x7b6006836706ca 0x7b43f085790765) (w 0x2a7a00dc01b0e26 0x25449142638e32 0x125625284748767 0x1c3c41184f70355)) (q (w 0x13dc00b41ab8036 0x6c2fe86250cb6 0xf6c0478a4313aa 0x6ac00683d507c2) (w 0x15e410a8712802f 0xf6c1b283690ae2 0x1f842bc81a9001a 0x129424d41a983da))) (q (q (w 0x19642f982c1021a 0x172444984f706ca 0x6c30b8713001a 0x28a407088688357) (w 0x6ac38282890e2a 0x23942ad81d7082a 0x1c8c2f785f10c5a 0x1c3c00b88930cb2)) (q (w 0x185c38985c910d6 0xf6c0478a430dfe 0x6c00683d507c2 0x4340d6408f8352) (w 0xd9c1b2828d0582 0x1c8c047801b001a 0x6c467a4017802e 0x2a8200dc49705ea)))) (q (q (q (w 0x3454380408f899e 0x15ec2c08713153e 0xf541ed836307c2 0x162c10a41a9801a) (w 0xf6c1b283690c26 0x328c38941ab801a 0x2ffc38a81170356 0xa7c37f80ad0e0a)) (q (w 0x2ac41b183670352 0xf841ea83db002e 0x2cb454f41a9801a 0x1c020d5c5a90b56) (w 0xda410d41a98352 0x5c558814906c6 0x341f083d507b6 0x524387857b1136))) (q (q (w 0xf541ed80171562 0x2a620d6c00d07c2 0xdcc5a1853d0546 0x6a4391858103db) (w 0x6b438981ab088e 0x5c55881490e1e 0xf841b183db07aa 0x161c46541ab801a)) (q (w 0x6b438981ab153e 0x2ac40a4836306d2 0xf841ea83db002e 0x12c44a641ab801a) (w 0x86e267863e835b 0xd9c0d581ad0e09 0x98a0d5c00d06c6 0xaac4d98641035e))))) (q (q (q (w 0x5c26d8ab084c7 0x341f083d507b6 0x125c13182ed0dca 0x13ac23d80d50c4e) (w 0xd8c1ac86ff06d2 0x1614024870506ce 0x5c5588bf50e1e 0x341f083d507b6)) (q (w 0x98e38a81ab0fc2 0x1f841acc5851941 0xf6c00b8ab10356 0xda600683e107aa) (w 0x3454381808f1211 0xd8c31383690e26 0x1614024870506ce 0x5c5588bf50e1e))) (w 0x341f083d507b6 0x98c39181ab0fc2 0x47c7150e02 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,212951378866001688197838577670),(6,163),(7,119860593524869),(8,9187514495383337353363),(9,1121518367436062918),(10,119860593524871),(11,118207298977924),(12,119860593524883),(13,68726255165485),(21,936845489248256133),(25,8117486230121823289488),(29,8560320698774942154901),(36,66527433515093),(41,9482387620504831451221),(46,74357719601440902301991080),(50,57179302404103),(55,140750441750690),(59,139102516093015),(68,1139537711398584407),(70,139102583947432),(71,83572682702980),(79,932337493050777734),(84,75264155684703894810968198),(86,6235476935654773530676),(90,62870636630557474967060496),(94,1153027620096778402),(104,67),(114,1918569482702643314692),(116,999908531569541255),(136,4464575972337015734317),(138,4058752127208035393543),(140,9335079439124223459476),(150,9335092931777203462169),(164,16979255381),(167,1076481271717822671),(168,216060074876946),(173,1126021967399051411),(174,32040223829836485148057604),(178,10939588632),(180,9445872495206566863053),(189,76472675419209087589687429),(190,1117019159613341758),(203,1035950523667808358),(204,569506823791909711975434346548),(206,4538191810746502094868),(207,140752254075087),(208,222108194734179),(209,218259904036963),(210,224307217989731),(211,14430027929),(212,1121495822816559236),(213,136898996650116),(214,136903493566660),(217,3984965149814423920645),(219,1315079681447600132),(220,1315106069726666756),(228,71335183677961894102401192),(229,95668787273879),(230,574473093641755076055350427813),(234,11207688214),(236,1324114368627269638),(241,95668787273862),(242,126455716831366),(244,109408185655376),(246,37782916828106975261376565),(249,32947139582506186584784942),(254,869299194304995473),(256,74357719601440902302318798),(261,1806001728584532012),(263,20771398479255089426400010074128334894),(265,554003234286264358),(266,9076843046387410649286),(268,70126220356796744439488534),(269,121504424476780),(270,1787976885251268612),(271,102266259734690),(279,1153060604975915181),(282,32040260885476760617140228),(285,4058725101211889229846),(287,1067456477390913684),(291,57181517258799),(292,9298226487217513013370),(294,3355828239),(296,475422778704764485921533329460),(306,116562259910788),(309,517521505343009488080813179022),(324,139102650900633),(334,12081062043),(336,1044962112981966873),(342,12818817127),(348,1134991228871409788),(349,1842030526073356337),(355,213861857525859),(358,495453140528324673),(359,32040297616812779986280454),(363,9298023808193998979227),(366,999904682070687886),(368,136904768676053),(369,1108009767241474203),(370,1126004373065261234),(381,37480611392548597437677612),(382,1031430430090764457),(383,140750441693329),(384,139102516478072),(386,1139514621721690274),(387,139100905914530),(388,7121258459653295325332),(392,56630687957060),(394,103915996954786),(395,534854477731978009061391564837),(397,626464158473250091408106291333),(398,122055858217102),(419,68726389776432),(423,1153060605781328048),(428,66527366406169),(429,274855635860936928313903366196),(430,549499082285498428),(432,216060880781411),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(439,139103724535895),(445,15089819494548301324294),(447,11953940565911115702276),(452,125358554316997),(453,116561924366468),(454,125358017388676),(455,125358554259588),(457,770107),(463,4058752127208035762239),(464,12027736550504854511622),(469,837764099563708551),(470,126457663250566),(471,1035947224662728838),(473,869298642804154511),(476,68727664771149),(481,122060287901901),(484,1130525566757953671),(486,8389304397),(488,15053020595190753755202),(490,923326993851793540),(492,1819512527936544812),(493,932334193106534532),(495,57181517570055),(496,986377388634980484),(497,495453140528185406),(498,91880723694654925561864201),(504,6912720955),(506,9298194909239469318166),(511,8412688192243149996164),(514,130307027828941),(523,139100905013300),(524,4058707082415199346758),(526,869294245227544724),(527,712783),(532,2150187988283678258526013876510766),(537,1076487318427664534),(551,6308945939),(552,14757823148216879308818),(568,65592084914381524554621062),(576,4058752127208572772435),(584,16980476097),(586,990910129817403588),(587,68727664451629),(589,999917878962077846),(590,8389509185),(592,141303955292224),(607,37782953730601772716318786),(611,990912329042010260),(621,459414994304573460),(623,3911137635074820415554),(626,140754468692149),(630,60480119693319),(660,16913375373),(664,3726688205987186515988),(668,1108007568553976006),(669,68725315854401),(671,16980582613),(672,77380587557302186238509221),(674,16980287669),(684,10133946421),(687,468430992672219143),(689,8389140533),(692,1071984270166769830),(694,1031423831812808851),(715,50583239294981),(720,1031445275444158597),(721,14966177854),(722,468418345805676589),(723,31435797966661147397955637),(732,13429788191944442740780),(736,1842008532686258180),(737,76473782489603824013181073),(738,138554371571884),(742,57181517660207),(748,16040902830),(749,16040706222),(776,563017029469773901),(783,136905708208321),(793,9445872502353861918882),(795,76171403451734880096239771),(797,9076798001593164415059),(804,140754468642997),(816,9224371956932157210771),(820,1751936540138848260),(821,47834259308569),(822,1769950938648330244),(823,1787965337157812228),(824,414377898519330836),(825,1751958533056086060),(826,1823994134176776196),(827,3318039),(828,76171514154727767595720873),(829,81919790981188),(830,140754200354985),(831,1035926878462746676),(833,3252501),(834,468430992672677956),(835,3252503),(836,14647097636781151133702),(837,9445602264926682259481),(838,66527634972742),(840,32989308690452),(841,32040297585287582594686982),(843,6107619350),(844,3318049),(845,3350817),(847,3219749),(848,126457864577158),(850,3350821),(851,3186983),(853,3252519),(855,7859123705255805616180),(856,1769972931565568044),(857,14352044320389790793794),(858,1783483730447679532),(859,14499618272979467206722),(860,1819512527466643500),(861,1842030525603495980),(862,1139528365549494324),(864,3285297),(866,37480611406061045989883941),(868,35738288857105),(869,1463706163987136516),(870,3252549),(871,3318085),(874,3285319),(875,3318087),(877,37480611536681379444654146),(878,14942340130748496445506),(879,14610298737421724516418),(880,14647120165776485146642),(881,1121518367436087446),(883,1040449722765156487),(884,15053034108739421585474),(886,391859898503315476),(887,3318109),(888,990904630581084305),(892,3318111),(893,138554371514557),(896,92368775725188),(897,1026900988382969956),(898,954843394345042004),(899,864771401797632064),(901,106115020226623),(903,1134987379439861884),(904,963850593599782998),(905,1035908187637710950),(907,6235476935105017716801),(912,68727664549933),(913,810728206269186100),(919,563017031013433421),(922,6913040454),(923,14942245541958624911366),(927,562985691106394148),(928,8194355953691415560143200380420102),(934,52232909922372),(937,972870438513442949),(939,68726255263761),(941,68725785616455),(943,1117012568382251128),(944,68916741526723105849024660),(946,1117012568181407864),(947,68726255427661),(949,1130530513351917630),(951,10939170840),(953,563007134804353069),(955,9999712309),(957,135802303979684),(958,139102651064468),(960,118761685950612),(965,1153060607525593172),(971,68725584339004),(976,56630687809558),(982,1139536062198382740),(985,1062977070777794597),(986,4026966036),(992,136904701575337),(996,1031423831812767891),(998,959359089875525766),(1000,119988322805674200805818374),(1002,1035926876180766772),(1003,122058542628887),(1004,37480611536681379645997122),(1005,131404525985978),(1006,126455917699124),(1008,1116972980930379896),(1010,959366238378991749),(1015,66498041368788355784130708),(1021,1139531664957341858),(1026,9335083949870273822884),(1030,1153027620231151665),(1034,8188182593),(1036,4612176961917619044372),(1038,56631157776466),(1039,1139548160517644476),(1040,136354274590840),(1041,8389378110),(1042,136354408792184),(1043,95118830026900),(1045,139104933036185),(1046,6308913214),(1047,62871780360216891752513671),(1048,108313439240333),(1049,382838957635182617),(1050,46733271146521),(1051,106115020243097),(1052,30225580658762184805892100),(1053,32039855016569794759639046),(1054,9445854497301805301812),(1055,8188125246),(1056,35735805804561),(1057,8254898198),(1058,122609238179892),(1059,51682885484566),(1060,1126021967331868826),(1061,4161183766),(1062,9445872497404247769250),(1063,84122774044758),(1064,106115691282594),(1065,495453140528439366),(1066,990909030104211609),(1067,32040039506532928642973762),(1068,1139528367697461300),(1069,9150620954450769625110),(1070,544996034964226096),(1071,1153058409174204585),(1072,8389509214),(1073,309521885379608565241174507566),(1074,120960574783635),(1075,1031448570488528965),(1077,8389509182),(1078,57180846399558),(1079,8188051521),(1080,8389378113),(1081,468429892288651341),(1082,8120885333),(1083,869296994543542434),(1084,3557064724),(1086,66527366348848),(1087,262470492037476332793191841836),(1088,17181909207),(1089,16980025491),(1090,1153060607592718397),(1091,139104932913305),(1092,563007134804615245),(1093,468429890140667909),(1094,114905944997896),(1095,77380587498732848208527522),(1096,84122639433780),(1097,6912983102),(1098,1139529467276443796),(1099,136354743648361),(1100,139101174309026),(1102,77380586976267456502734873),(1104,60480052568151),(1105,9335052421375286984858),(1106,46733808001044),(1107,77380587498728999716487330),(1108,76171071437359853291774085),(1109,6235476934005506089025),(1110,118759403757704),(1111,76170886956420412948971652),(1112,4362485782),(1113,8389361724),(1114,4362485798),(1115,68725651284021),(1116,118757524570245),(1117,42540427859472084889041532142311645204),(1118,9076816018191838306482),(1119,108308875313222),(1120,1139548159443738805),(1121,6308765734),(1122,136904768807128),(1123,32039670540121858879045636),(1124,17614360195767043513140630773060124676),(1125,9298203974172413624516),(1126,1026924081684324520),(1127,563017030878896181),(1128,11207589910),(1129,4026966052),(1130,1121515618052923526),(1131,563007134804443172),(1132,103912238432364),(1133,55531511914578),(1134,16980336855),(1135,1126021967399051474),(1136,9335097462319832735908),(1137,495453140528119846),(1138,4161183782),(1139,55531042111558),(1140,3984965149814021595204),(1141,8389492828),(1142,4362510374),(1143,9335160511064878760114),(1144,1153043565163176081),(1145,4612100396326712680473),(1146,1026926273861558336),(1147,117661570228358),(1148,47832916869145),(1149,562985691106377760),(1150,56631157776409),(1151,57180980633668),(1152,8389140540),(1153,140750441808034),(1154,1153058409308422313),(1155,499956188252192790),(1156,68727664844892),(1157,8389435484),(1158,562996687028002841),(1159,1153027620096827559),(1160,1026919676791791668),(1161,563017029335531597),(1162,8412526014272146997300),(1163,120958897053836),(1164,46732801245209),(1165,118761551241366),(1167,58035080926042198874169369),(1168,554002134774620228),(1169,106115557081250),(1170,8187789359),(1172,9445872501803837989073),(1173,8412530547011919970436),(1174,382835108740366361),(1175,35738289143853),(1176,92368640614409),(1177,999904682272014478),(1178,864775251229179968),(1179,47834460495897),(1180,495453138984509485),(1181,8043735294171023548500),(1182,112163542253718),(1183,3557081110),(1184,2535563671855190409825249164050436),(1185,74357498236005667501695111),(1186,127008022741145),(1187,8560320698775009263749),(1188,47833453846550),(1189,238708374114467845),(1191,120411020501200),(1192,459418844876972036),(1193,9150233644881339187225),(1194,936845491127328910),(1195,68726725025851),(1196,1121531562716471449),(1197,136904768675993),(1198,120960977436820),(1199,122055791108238),(1200,66527366406229),(1201,1108007568553975958),(1202,1116976830361927800),(1203,140754200363161),(1204,47834460635161),(1205,120960776331472),(1206,67625669918740),(1207,1153043565096141013),(1208,136905708339353),(1209,99517480640660),(1210,990910679572062229),(1211,990910679707410631),(1212,972895731307806868),(1213,33551602663448636805144582),(1214,4058752127208035762198),(1215,999903581149708423),(1216,10773348945741916348420),(1217,9445849979407117680760),(1218,57179302404104),(1219,9335178526562497036436),(1220,8188125278),(1221,140754200477909),(1222,1121523316177813670),(1223,16711868609),(1224,9076770979996205965510),(1225,1108005919353659590),(1226,869298644079460476),(1227,990912329042010308),(1228,1135037412990746772),(1229,495453140528439334),(1230,1117019162633240663),(1231,8560320691076750287017),(1232,33551491928950896100589612),(1233,6912606225),(1234,8191223658023996309654),(1235,35735805788177),(1236,972877037260972165),(1237,1116971880478351369),(1238,57181517660247),(1239,140751985631440),(1240,140752186966231),(1241,68727664844860),(1242,563007134804508708),(1243,1044962112981942297),(1244,118757524684933),(1245,136904701681880),(1247,140750441799847),(1248,468429893161099300),(1249,9113736533434378395812),(1250,549493036716564530),(1251,139105000169660),(1252,103366240837765),(1253,103366240018453),(1254,9335043388884110295188),(1255,105014636109975),(1256,126458065182804),(1257,56630687973398),(1259,1153060608063275196),(1260,122060555886739),(1261,124807187701924),(1262,57179168186376),(1263,124806717800596),(1264,16040042561),(1265,14905446628856108064800),(1266,15053020595190955098178),(1268,1031423832416747653),(1269,1026937271394050132),(1270,59380540940336),(1271,59380607754287),(1272,66527701630993),(1273,7859263343234412232836),(1274,1153027619291496610),(1275,56630687997974),(1276,83572548050968),(1277,9076870068535266418886),(1278,7969952822021810364549),(1279,1135032458745126981),(1280,68915708509054978114142356),(1281,16040017982),(1282,42540326447457316186207768835021832217),(1283,37782953658532082238308398),(1284,9076838537839242788999),(1285,136354877866089),(1286,8412706192895818137748),(1287,495453137709432877),(1288,140754468716760),(1289,9445872512250003554485),(1290,454910295635566617),(1292,869296994543485073),(1293,1787965337627713540),(1294,7822234720708013883476),(1295,7181500464),(1296,14429888659),(1297,56826191981866680032894997),(1298,50583642480660),(1299,5838979091),(1300,4160954387),(1301,118761551593620),(1302,6308741167),(1303,810732055700734004),(1304,544994935452311589),(1305,30225580753349873957486598),(1306,1153040266292748433),(1307,990910679573217461),(1308,1139529467276443829),(1309,8117540287063797440645),(1310,74961370777932934717407352),(1311,6980165699),(1312,2535563671855448907461402672087084),(1313,981897982156210240),(1314,936845489248206981),(1315,401455),(1316,130299510718544),(1317,7181500496),(1318,32038895664264827462058000),(1319,59380608065616),(1320,563007134804754500),(1321,468422194498838549),(1322,16912310332),(1323,8389435452),(1324,1135032464650698812),(1325,32038895677780574549164076),(1326,1153027620095909937),(1327,8412706206641659805877),(1328,8389484636),(1329,68726054076475),(1330,68725651284027),(1331,1117010915222388856),(1332,8187682863),(1333,4362510358),(1334,68723839320109),(1335,1139542110049312935),(1336,999917878962077875),(1337,4612154448320146350157),(1338,4612172464368527310916),(1339,454892702778163205),(1340,468430992672809039),(1341,6644285462),(1342,486445941273698372),(1343,130304007061608),(1344,468429892825489444),(1345,12684599388),(1346,77380587498735597255950484),(1347,262474118335216239175805353990),(1348,6308765755),(1349,1153060608197116066),(1350,3837377684776262672452),(1351,14905446644799228035116),(1352,990910129817288852),(1353,120960776265873),(1354,563017030409003053),(1355,68723839295520),(1356,4612172464368527114300),(1357,108312969494662),(1358,56630687997977),(1359,1026940575633997924),(1361,990910129817288885),(1362,999917878962077719),(1363,972895727079120967),(1364,47833453633555),(1365,58830852235332),(1366,7382483003),(1367,7305658333200229924999),(1368,981902380337037398),(1369,50583642480708),(1370,56630687506451),(1371,1026940575633998021),(1372,1121517267924459668),(1374,4990022472863264538348699038982152),(1375,70126220933327874010955926),(1377,106115020128404),(1378,307041169597790880169370075156),(1380,6308765718),(1381,74357498236005667501834374),(1382,8389451838),(1383,69823657410009289765077124),(1384,990904630581035153),(1385,936845491261546636),(1386,6308732987),(1387,16040730798),(1388,1842000837849948164),(1389,563007134804754509),(1390,47833118318617),(1391,1787957642321502212),(1392,139100369002649),(1393,4362567728),(1394,807168341448901064183173906457),(1395,103909553512473),(1396,1139503072822354004),(1397,56629009989679),(1398,56629211316271),(1399,56628204453895),(1400,17614360195764927892965315670062546948),(1401,1153043564894757069),(1402,382835107062530056),(1403,1819522976048488501),(1404,9150566960191495512184),(1405,68725651497020),(1406,88255422209552704338296836),(1407,534854480019739119655786397847),(1408,140754200223897),(1409,66527836340304),(1410,309517956186227376959327993862),(1411,8191282194922742087814),(1412,8389451870),(1413,139104933036248),(1414,8154397711225463095432),(1415,563010433540988976),(1416,67074571862063),(1417,563007134804246533),(1418,468429892288561160),(1419,135254360342681),(1420,67077457903663),(1421,1067410293070250052),(1422,14430150837),(1423,118758598451335),(1424,6913015887),(1425,495453140528439343),(1426,1121531562515169449),(1427,118757524668551),(1428,118761685459092),(1429,990912328840544404),(1430,1121526065091354820),(1431,99517077823622),(1432,74357719601440902302277839),(1433,51682885648409),(1434,1153058410315178213),(1435,140754200355045),(1436,6308913231),(1437,9445602263833949520017),(1438,10810269458237556883522),(1439,14942425709587783696468),(1440,57179168251921),(1441,55531042127892),(1442,57179302469649),(1443,9445854487954815623337),(1444,3984965149813551693844),(1445,59380540940324),(1446,52232909922324),(1447,13429788191944442880044),(1448,60480119382033),(1449,139102651064516),(1450,138554371571901),(1451,4094124070),(1452,1121518367771656385),(1453,990910679573217413),(1454,118758598451333),(1455,9076870068535266394247),(1456,139102718173331),(1457,990910679572709523),(1458,972895727280881800),(1459,14832746643),(1460,67076786634805),(1461,9187514498681872752846),(1462,9445872482560505192610),(1463,8117540287062857785477),(1464,16980582615),(1465,119688268305299409180672066),(1466,136899466543252),(1467,10133848102),(1468,1031427680908943508),(1469,5839020054),(1470,122060556402769),(1471,88255274473445787856699396),(1472,959359089606967428),(1473,74357129229057803783684231),(1474,8523368657784919343254),(1475,68723436593188),(1476,135802438254779),(1477,35737685041172),(1478,761192459732680849),(1479,1153058409308528856),(1480,4362567712),(1482,9076798003793396162710),(1483,139102651064453),(1484,136904768684225),(1485,136904768495769),(1486,14966300737),(1487,8080484637438855118900),(1488,9076798002144061571207),(1489,122060287901789),(1490,999917878962151559),(1491,139102919516314),(1492,1121518367436087431),(1493,16712007895),(1494,490949539155984452),(1495,995408781038223412),(1496,140754200355032),(1497,120956212314173),(1498,6308945987),(1499,6778675277),(1500,8389451841),(1501,1153058410315030681),(1502,1153042465383120991),(1503,68726255263797),(1504,59380540940356),(1506,47830433693704),(1507,59380540940373),(1508,990910679707459717),(1509,9076843046387410387110),(1510,70126147164367078200475797),(1511,51682885287958),(1512,981901280825409620),(1513,66527702081584),(1514,112710277824657),(1516,9297920205609078169724),(1518,54432000286740),(1519,32039854985043497655459884),(1520,1031444175731146949),(1521,563017030610559046),(1522,47833453936665),(1524,15089819494550180372486),(1526,936828446482432135),(1527,32946955232168386186657838),(1528,106115489062961),(1531,8560320698774741164228),(1532,468429893161033796),(1533,118761551708308),(1534,161635055099923),(1536,9335097462319832539309),(1537,5838782483),(1538,116010624778388),(1539,65894242622850078675615876),(1540,119860794368133),(1541,490949539357368390),(1542,972895729159970963),(1543,1139532215585505332),(1544,901179),(1545,14966276199),(1546,117108257226888),(1547,57181517570110),(1548,2535563672459985595237813312790574),(1549,990909028627521669),(1550,8412404431376664789092),(1551,113812205387921),(1552,139105000063164),(1553,57179973738535),(1554,83020040822866),(1555,563007134804647996),(1556,999917878961578119),(1557,127008090284179),(1558,7382720599),(1559,7382482966),(1560,382851053470777349),(1561,262472003526792244406432153644),(1562,544991085618315332),(1563,1067410293070004260),(1564,860289795288826018),(1565,147019596890410258641206522568857549652012),(1566,1116976830227726456),(1567,30830043577577798159613956),(1568,12876304794493026664514),(1569,609133602681357510002217107588),(1570,97926828761958442332684358),(1571,60478978646078),(1572,1819512527802187820),(1573,262470492037476332790507159556),(1574,495453140527923222),(1575,6912647215),(1576,8560329707623531487365),(1577,130306893258900),(1578,8191327264454321799303),(1579,32039965719555534293139522),(1580,549710667369995814319500083332),(1581,247607957346947703477347958790),(1582,309517049787042102961597030453),(1583,67077457903695),(1584,125358352932996),(1585,70126147164364328347664516),(1586,106115624304689),(1587,66498742345049960996716628),(1588,936857034120347781),(1589,6912983127),(1590,4612172442925298786324),(1591,802222928410648003910860062769),(1592,47832916992025),(1593,61029270994966),(1594,1315079681447600149),(1597,51683154124870),(1598,117108257128581),(1599,13745371906055),(1600,468429893160902701),(1601,1135026966891733116),(1602,1035947774888738918),(1603,1472713363241877508),(1604,2150170654704944627616125928456236),(1605,64684172938441655950573620),(1606,120958896783493),(1607,1076480171736342663),(1608,51682885287961),(1609,1319612968828518444),(1610,68726725238869),(1611,140754468946156),(1612,563007134938996821),(1613,8389492796),(1614,47830433693713),(1615,468430991934406681),(1616,57181517570073),(1617,57181517570070),(1618,6912925718),(1619,126457663250575),(1620,454910297111961625),(1621,55531176370196),(1622,454911396824915993),(1623,6913040471),(1624,60480119504941),(1625,9261373541367915528358),(1626,136905708339413),(1627,15089733919008555704326),(1628,9334863232799689334808),(1629,47834259169287),(1630,990910679573102745),(1631,8486502186286723874966),(1632,105009199357977),(1633,262463237744553761984097738756),(1634,1026926276277772352),(1635,1044961022799651021),(1636,17593863929875),(1637,981897982156111924),(1638,247613398103503846055725809668),(1639,120960709206224),(1640,14430150864),(1641,2150170652891555898194179481714692),(1642,68725584339012),(1643,68726255476821),(1644,6912958551),(1645,382819713698390024),(1646,7382507579),(1648,563017030879060045),(1649,140750441693233),(1650,57180980633648),(1651,56630687834137),(1652,68726725271643),(1653,68726724976693),(1654,9335016377178527531072),(1655,119860593524904),(1656,7231862348606625349765),(1657,563009333223759925),(1659,2150158270771006118243477641109550),(1660,1040457421158686884),(1661,2028404388097684947838993942331398),(1662,14966120535),(1663,14905446628856040955950),(1664,10133970997),(1665,486445941273698389),(1666,5839142919),(1667,468430992873914404),(1669,8412526029114077519893),(1670,56630687973383),(1671,972870438513442961),(1672,562985691710447648),(1673,9335034403677772824780),(1674,1040457421158785193),(1675,9076870067984168173734),(1676,792729751416569992),(1677,95669055668379),(1678,9335043388883439091857),(1679,68723839246356),(1680,71939609662750368669941926),(1681,9076820523440800456902),(1682,1035947775090065607),(1683,454899300049502253),(1684,980486293956976729561779175490),(1685,70126147164355526415679568),(1686,4362461216),(1687,1324114369768120326),(1688,69219046926248289211367629),(1689,468421095188398085),(1690,981899631557673105),(1691,76472601839430265340043348),(1692,8560320691626036068485),(1693,7382507542),(1694,9335016377178527694912),(1695,307042076882518952194490089516),(1697,1153027620231037090),(1698,170158797841034074156715995874217788031020),(1700,60479918055441),(1705,122060287877265),(1706,122060287942864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693023 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98e2268ce90911 0x1c1404784b31979 0x6ac3f085850092 0xf541ed80171562) (w 0x13ac006836307c2 0x2ac42c280490e0a 0xf841ea83db002e 0x5e0d587e1001a)) (q (w 0x2e82047c4b31455 0x17c424641ab89fe 0xf565fb88ca86d3 0xf8667285cf10c1) (w 0x122631f85f111b5 0x127e07680fd0e21 0x1b9603a807b0e21 0x2dba37fc0d70cd9))) (q (q (w 0x109c0584715807a 0xb9c46947198176 0x1de606b8c3e8ec7 0x10be215842f0935) (w 0x2b2a3e8c0d70fa1 0x138c00748299286 0xe8c4c8486989e6 0x89c1a2487b8c2e)) (q (w 0x44c09e489b845a 0x32c0b8489f80ce 0x137459540cb818a 0x1cfe146873e923b) (w 0xb5e0b982d702f1 0x1f621f4c3e906fd 0x13fc5ca47d98872 0x250e2848be0924f)))) (q (q (q (w 0x11da047c0fb011d 0xaaa4a6c45701ea 0x31624c8c2250446 0x2f643cd49bd8a0a) (w 0x12dc0a5814701de 0x1c3c09189d58a7e 0x279e29f80ff01de 0x275408f8bd90299)) (q (w 0x275629f84b713ce 0x53423b803113e5 0x279e275808f164e 0x275629f89d50f35) (w 0x132421183f91995 0x285e4dd87a893e7 0xd1c13688d906ad 0x1e121a3c6270b56))) (q (q (w 0x189c48a4357815a 0x110421f8cca91b3 0x2a862c689669457 0x1ec458089d510b1) (w 0x2a8655087849563 0x1e7432f8bb90f61 0x1e12550caa10cca 0x2a8450b4abb8f82)) (q (w 0x12dc55d4a17896e 0x7ec0d78b4a9543 0x266c0e7878500f6 0x1e9c3ee85ab0ae6) (w 0x2aee55087a9142e 0x185442c84e916b5 0x1ec432f861b0c02 0x2ac230dc4b71576))))) (q (q (q (q (w 0x1e8a558c7b10cbe 0x1e9430a85391a06 0x15c439a8caf0722 0x2ac450b87a70b56) (w 0x1e1430d858b0f52 0x162c3d486271826 0x186e558861b0f0a 0x12dc3ac80fb13cd)) (q (w 0x2aee2e78a409563 0x1eac05685050f49 0x2ac43d187850b02 0x14d2558ca170f4e) (w 0x4843914ac19222 0x1cd43d44ac7824e 0x2b1c24d8acf0722 0x15cc0cc4b018eb2))) (q (q (w 0x2c043d287a90fba 0x285c3d3861b1562 0x310a0cccaa1096e 0x186e567812b0252) (w 0x216250bcb710f61 0x21663d88a170a7e 0x28aa50bc5050a39 0x2a8628e852309fe)) (q (w 0x138451a84ef1995 0x24143c24aa19542 0x1854332883c9563 0x19941a387a8907b) (w 0x20f642c883d0f4e 0x1e142c683470f4d 0x2c0633288590f52 0x188c25889690f45)))) (q (q (q (w 0x66439d86650faa 0x20f6580883d0f4a 0x8ea4b4c06d0e75 0x88c5a5423b8aae) (w 0x22a2580c5af17a6 0x70c2a4854b0802 0x2dbe2d58bc09153 0x2e4e27783f70a3d)) (q (w 0x2e56195832d14b5 0x6425e0c12907b5 0x12ac5584bc382b2 0x2ac63d7883d0cca) (w 0x1e8c3d3858106ad 0x19943d5898b166e 0x1e943d7883d0c26 0xb8c31b43579562))) (q (q (w 0x18de6988cca85c7 0x151c41ec5890f09 0x1ac033866e9563 0x1e9402487a297af) (w 0x51a5edc4ad0966 0x1e8c077800b145e 0x2f9e0cc87af0092 0x2fae1a683b30321)) (q (w 0xb0c16086a91a5d 0x2ebe43d8bae97e7 0x26fc09e81950f39 0x1e9c2c4810d0396) (w 0x34842b2849b00da 0x1094210871d11b6 0x114c6658a2b0f46 0x2ebc222860b08b2)))))) (q (q (q (q (q (w 0x133c30b85150a22 0x72e39d83f913e6 0x1e9402484eb0f45 0x2c5a0e5c5850396) (w 0x1e8c02487a50c2e 0xfe466584dd0996 0x3512265c1cb0b0a 0x18a4315827104ea)) (q (w 0x16ac48485ed0bde 0x2f9c62883da84e3 0x185c3d280490f46 0x16242b4856503be) (w 0x1e7c13887a70a56 0x103421b87590f56 0x10fc38e8421084a 0x133c28884cb0f0a))) (q (q (w 0x72c27887b10b0a 0xc7c406879c8397 0x2b341738b510bd6 0x28ac38e88b30fba) (w 0x133c21b851509c2 0x1ec40e587a90b0a 0xc9c5ca41cb89e2 0x1ea45c7891484e3)) (q (w 0x28ac38e82771346 0x189c2888515099e 0x1ebc42c83570f3a 0x12620e5c4e10396) (w 0x9d630a84a708a6 0x9bc35a86cd1889 0x1e7c53289a110ba 0x16cc25d84370f56)))) (q (q (q (w 0xf6e2d5857b0b62 0x12661ee84ff16d5 0x10dc25888bf132d 0x1eba265c57b0396) (w 0xf6e3d184cb07b6 0x1b742e483d910d5 0x16cc2d883db072a 0xf6e25d87ab0f3e)) (q (w 0x15e41ed8437149d 0x1e943ea83b687b7 0xdac2a884370932 0x15ec0e584b1132e) (w 0x1e8c1ed87af0933 0xf441398ad887b7 0x2b6c59085ed0052 0x149c2d58b4b14fa))) (q (q (w 0x10dc3d5879f0f4e 0x2a82265c5790976 0xc443d284a50cce 0x18e419a843706d6) (w 0x12641eb83dd0886 0x19c36545158f46 0x21b41de8c450046 0x1e943ea8ab50622)) (q (w 0x11d45ed84a50e76 0x1e7c265852d0a2a 0x154422a81cb086e 0xf6c24c87af0af2) (w 0x17241f140238f46 0x58c524864e8623 0x17242528ba7112a 0x18c422a81cb086e))))) (q (q (q (q (w 0x21643d786bd0af2 0x8e3d180230f62 0x2bba1edc2e71835 0x142c66543e38abe) (w 0x4a439144998a12 0x14262f888148997 0x2fb228ac08b0815 0xe44429462b80e2)) (q (w 0xefc02283a08d97 0xd6c430480d876e 0x208c45982c90c7e 0x1e4522435b8c4e) (w 0x5345638c8a917f 0x1d42c28bdb0296 0x147248ac3570012 0x64a4dfc5210396))) (q (q (w 0xea45c249f38256 0x27f607f89fc948b 0x1aba524c0fb0289 0x3141b246af820a) (w 0xd9613a8ba90dc6 0x332a371c12b1489 0x4ac2654a6589ce 0x2a86114853c8997)) (q (w 0x334255acb7d076d 0x215a563cb5307ee 0x2c244848b21097a 0xf9c23f87ab0f3e) (w 0x1e9c52287a90a4e 0x18dc56387b10c4e 0x1abc1eb845307a6 0x4ac35746378f02)))) (q (q (q (w 0x237a31bc7810c6e 0xe9466588df89c6 0x1264095849b0792 0x18dc3c084530d5e) (w 0xe44095849a8933 0x24405b4637876e 0x286449189168f03 0x129424c491784fe)) (q (w 0x29161c38a908933 0x129c5ad83651571 0x4ac5c1436588a6 0x2ae65eb86de9523) (w 0x146a532c4dd14c9 0x176a1fec3fd080e 0x100c1c5440784ce 0x16ac5a44037806e))) (q (q (w 0x37437f4ac786e6 0x2b66092814a8dff 0x8c616982311871 0x252c06e802110f1) (w 0x2bbe498813a9297 0x2d263f180770f8d 0x7142a4823d0569 0x152c4a38362838b)) (q (w 0x2dac0e3801696d7 0x23be22c88ee96d7 0x71c00783851009 0xfe081803e900b) (w 0x2e0e0ac85010319 0x2e160788103002d 0x1d125cac0370a99 0x151a5d4c7430292))))))) (q (q (q (q (q (q (w 0x16143cc4baf97c2 0x1e3c024878c97b7 0x1ebc02487a497cf 0x5243fe4bf58f46) (w 0x33a443f4bf78fe2 0x23a25ffc87113de 0xd744674c1386e6 0x33ba1aec2f10c4e)) (q (w 0x7ca61cc4dd09ce 0x198c5b641f38592 0x17cc45a4b6d861a 0xb1434982c09887) (w 0xefc4368487008a 0x5a1f5c3eb07de 0xadc0e382b10532 0x1a4e0988340890f))) (q (q (w 0x31161608d2f0585 0x19a439b844b1685 0x19c035869d0d46 0x281c1f588ea98ef) (w 0x1c8448082eb1832 0x106c27c83270ba2 0x1e7c3d5862710de 0xfae35e87b10f4a)) (q (w 0x19d447583711759 0x17544d086b910da 0xcfc113864086e3 0x155415f4bad85e6) (w 0xdc4241829314c6 0x208c51387a109f2 0xf7c1cb80d10b36 0x207422683708907)))) (q (q (q (w 0x120c1958655089e 0x3442cd839707be 0x23ac1f68c0a86e3 0x55c0c843df90da) (w 0x113e2c48c5087db 0x1aba1d7c05b075d 0x42469c4483820e 0x6ae22c81aa8aab)) (q (w 0x237a357c4b31491 0x160c58a481d88aa 0x292621f8d3691bf 0x186a531c5991a7d) (w 0x15ec4d6461b8c2e 0x7ce2cc81f2935b 0x9aa58ac57b182d 0x178c637426b884e))) (q (q (w 0x8d65da8234884f 0x22ea003c0d1000d 0x2b8c3dc45e381c2 0x1d4407087b09177) (w 0x14a462982d6976b 0x1384280851e9817 0x31be3378d2898a3 0x5a63cc03103fd)) (q (w 0x5640aa8c8b801e 0x34540e08c62997b 0x8ac4694c638a56 0x23aa66fc2f51936) (w 0x1acc3758a0709ae 0x342662b88ea99eb 0x34a631484bd0c85 0x34be3fa81490fd1))))) (q (q (q (q (w 0x4fc09e811306f5 0x17041bd8cc89a63 0x3326698806b00ce 0x34c6278831902f1) (w 0x1f0c3db88750f71 0xb2c16482c09a6f 0x34e607e82b68597 0x5da1a7c663069d)) (q (w 0x21444918d3f810a 0x3cc5b14d418662 0x154e2a9866a96c7 0x2bce2828af3135d) (w 0x12b44dc8b1f1379 0x1444de4d45824a 0x69c25689b90296 0x110464249bd824a))) (q (q (w 0x26c451a85231a8f 0x14fc3f54d4b8956 0x197c6a587f70292 0x1dc3f54d4b89e2) (w 0x26c45244d4d8292 0x333a6a7c4f10a46 0x1fdc3f584f11492 0x35343fb88dd1a9a)) (q (w 0x52446e87f69aa3 0x351e21f8d469aaf 0xdac6acc5bb0815 0x1b6c46d84671002) (w 0x1974416862d0b9e 0x18e440587d30cb6 0x351c4b548db87ce 0x5243fb84f11aae)))) (q (q (q (w 0x21c19388da92d7 0x355e53185e691b7 0xdcc137827319ba 0x23fc21c8ce50b9e) (w 0x38469887a89ab7 0x2d3442b4d5d81aa 0x161446d8d5b1abf 0x13c431c880b0fa6)) (q (w 0x203c0438d5d07ce 0x25ac25687490956 0x147a3e9c1490fee 0x1f4c3de86630a0a) (w 0x1f4e0a487f709e2 0x64c21a82670bb1 0x34c22ecc12b074a 0x288400b8b850102))) (q (q (w 0x434118819291b7 0x1840168af502f2 0xae040802b0166 0xac38981290639) (w 0x25c2ec88db0f52 0x351c3e98c850a06 0x12b43a484f10eea 0x23740a487f712d6)) (q (w 0x146a015c1490fee 0x203a389c43f0a06 0x12946a7865f1aa2 0x203a3e9c02b0fd6) (w 0x1f4c3fb80771a96 0x1472015c02b0fd6 0x12c4278819f032e 0x1fac6a6880f0cbe)))))) (q (q (q (q (q (w 0x197c0b487f70292 0x1fac6a6880f0962 0x197c29187f70292 0x353440784b109e2) (w 0x5a63fb81490fd6 0x5a20cbc4f1142d 0x14140b447d396e2 0x1b2250bca1112d7)) (q (w 0x69c3a48d47864e 0x237428d8c850842 0x5a4015872b09e2 0x352e50b86630f7a) (w 0x352c28184ff1909 0x58c6104d4b82d2 0x15c0c68c550792 0x10140d381250d42))) (q (q (w 0x352c4b581690786 0x1b46ae813e82c7 0x1fac0b18749032a 0xf0c1fe83f716a6) (w 0x198c3de8d4b12d6 0x5a4015872b142e 0x4fc07082fa82c7 0x226c1918329068a)) (q (w 0x65413b89f10686 0x203c31c880b05f7 0x1b425287eb0fa6 0x5a40b184ad0e92) (w 0x20021a2c02b0e56 0x2d0419883730c66 0x16144f8826d069e 0xd143de84910b52)))) (q (q (q (w 0x1cac27887750a2e 0x1fac3e9880f0056 0x58c2568749094a 0xbec3de434582d2) (w 0x1b431c880b0cc6 0x13c41a2851e85f7 0x1fac256874905f6 0x203c0b18169094a)) (q (w 0x1414015872b0fa6 0x10543ad402b82d2 0x5a61f783b882c7 0xbee209841110c1) (w 0x5540b882310321 0x2ba43cd417192be 0xef41f483ba868b 0xe3e1c7840a8787))) (q (q (w 0x12b43f988750ffd 0x14044b743e98966 0x1f04449881087fb 0x101627b84b1064e) (w 0x14a209c4eb06c9 0x1c5c40846338b02 0x27543e087c50fe6 0x1e6c40b84b71736)) (q (w 0x45c3a846a18ffe 0x2022350c7ff0d42 0x162c2c68811195e 0x1a863ff879b0d42) (w 0x1e6c25b87c107e9 0x1ec21fac6a10ffe 0x14ac4548c6315ba 0x128402985811012))))) (q (q (q (q (w 0x27dc408858b0cfa 0xfd43a8879b102e 0x14e3ff86a10fe6 0x1ffc1cb857b12f9) (w 0x12c43e088110b92 0x14e350879b00a6 0x172420286cb0025 0x15c444084a108a6)) (q (w 0x163440487c11022 0x14c25586150c42 0x16bc4f640138f36 0x25cc12186b904e6) (w 0x2d0c06a8bb50e6e 0x214c1cd85091822 0x205c09780130fe6 0x15c444084a10fc6))) (q (q (w 0x18842c688090b92 0x12ac3e088110c2a 0x2d42009c79b00a6 0x1f456c43f58b92) (w 0x4c3a883f50e66 0x1f0425085711022 0x185425588810c42 0x2122009c79b00a6)) (q (w 0x21dc0fb405382b2 0x5321fac1c105fa 0x21d440d43e987d2 0x2445744058026) (w 0x14ac10a8acb07a6 0xdc0de82d68d43 0x14ac6058b2d0a92 0x27f430789a885af)))) (q (q (q (w 0x4041f481470572 0xae6009881b0966 0x1ffc0a68c0d17b1 0x12b415c87f3080a) (w 0xae43f984050ffe 0xfa6009881a8573 0x1b2e224844b1075 0x11a215cc0f90571)) (q (w 0x1cca365c46d0d96 0xae43cd4717887a 0x1f4e27a8aa28eb7 0x231a424c57514f9) (w 0xdcc2368b4307e6 0x16dc6408c9a90a7 0xe601c854c8b6f 0x312a440c4cf11d5))) (q (q (w 0x16d4670426384c6 0x4f402188f89137 0xe5c0ec48a9822e 0xd0c13786b50d56) (w 0xbcc3d588a91a22 0x216430c83570f3a 0x22a64a482c08687 0x45c16281170686)) (q (w 0x18641ab879d0682 0x249456682ce8687 0xe324a4c627058a 0x16c02c87a9131a) (w 0x28ac5c18023132e 0x12c4275851b0882 0x18641ab879d08be 0x1e9a011c0910012)))))))) (q (q (q (q (q (q (q (w 0x1f542c081df131a 0x2b4223848d0722 0x21c427b80230f46 0x21643c281170f56) (w 0x1e741a181950e3a 0x1c8a246c61906ae 0x12c42758b6307b6 0x1e8c2238d0487b7)) (q (w 0xbcc24683db1292 0x216408b87ab05d6 0x1e741a181950e3a 0x2a21edc61906ae) (w 0x15ec3d4852b03aa 0x295c3d380ad08fe 0x1e143d5811707b6 0x28aa0eac48d10b2))) (q (q (w 0x8c28d8483098e 0x1e8c5ce84eb0962 0xd0c0ca871d03aa 0x18641ab879d10b2) (w 0x7561c1847c8047 0x8e0cc80230e75 0x18641ab83270f39 0xb12011c0230333)) (q (w 0xc9c08b84470aa6 0xb5c2d4821a8687 0x186c0e1803b0a92 0x14ac255858d0c72) (w 0xe0e39b86b88437 0x86c1edcacd0f51 0x216431387590a0a 0x1e943c281990932)))) (q (q (q (w 0x66630c83570046 0x10dc51581e91325 0x133c3d385050a36 0x1e9c3ab871d11b2) (w 0x18641ab879d0332 0x1e8c42c84ab0c2a 0x8e01187a50932 0x190a0ccc3fb0a9d)) (q (w 0x7a631388eb03e6 0x317c5b9822915bd 0x242c4d989b501be 0x1eac3138ac70b56) (w 0xe8210dc3730f3e 0xeec1df86d9081e 0x2bf21abc13306f6 0x2d0c0358c770bea))) (q (q (w 0xf4c49e440f827e 0x16143d74483997e 0xe4431d448d8046 0x154e4738b43098f) (w 0x12b43d188750f49 0x18ee01187af0966 0x25b23eac90717c9 0x34ec32c811306ae)) (q (w 0x1ac1df4859864e 0x239e0898c7e91b3 0x24543c249078d96 0x252604b8b66922b) (w 0x1f7416281cf1a41 0x34ec28283270b8e 0x1af431d82890f3a 0x29324b5c0230f5e))))) (q (q (q (q (w 0x25b62f385eb044e 0xc7c2488a7f069d 0x161469d8c2f0f3a 0x1e9a4b7c0230f5e) (w 0xb0c54585f71582 0x16a42b781cf121e 0x105c331849113ae 0x171c27887590f3a)) (q (w 0x16144b787dd0c2e 0x1ec435e84990f46 0x5ea20bc0230f5e 0x1e9c2658b4301aa) (w 0x15bc305852b0946 0xb0416285f9039e 0x1414193871d0f0a 0x1f7430b84171a8e))) (q (q (w 0x25ac39d896f0b8e 0x1ebc35e84990f46 0x5ee3d884f10046 0x15bc39181eb117d) (w 0x128c305845b0aca 0x171c3ee86170dce 0x1c7446e8a2b0f0a 0x126c256873b1a8e)) (q (w 0x1af40bd810d0a0a 0x7ae01187af0f62 0x2afc42c85891221 0x1cec23f879f0aa2) (w 0x141424d84ad0f0a 0x310c0e7817b021a 0x12643d181eb102a 0x1ebc3d885850d7a)))) (q (q (q (w 0xdec37e44178046 0x29e427e8ac50997 0x17bc31684170f52 0x7ac28488150cba) (w 0x126c256873b0226 0x1e7c3d58505064e 0x1af424c87a308fe 0x8c3d787b10b0a)) (q (w 0x17b20bdc17b021a 0x141428f843719c6 0x1e7433184910b52 0x1af42c284f102f6) (w 0x8c3d787590f62 0x162410d87a682f7 0x7ac4fd87a683d7 0x171c0bd87850436))) (q (q (w 0x1cec24c87a30c2e 0x51a0f5c48d034e 0x1cec20bc63b1122 0x122c284c10d022e) (w 0xe4c1f38cf5089a 0x1e7c3d584f7108a 0x1e9443a85cf0ba2 0x5ec01187af03d6)) (q (w 0x3be0778146908b 0x1c8c07f87530f09 0x21d43d1891501de 0x15ba077c0230f5e) (w 0x29943008435013e 0xe1c23e84790396 0x28bc09180ff0ea6 0x1e8c42285c701de)))))) (q (q (q (q (q (w 0x1ebc0f587a510ea 0x15a204fc52b0046 0x3fe2e380ef907a 0x73c0e5cc731921) (w 0x27c39d811701fe 0x72a04fc1eb0f4a 0x73c07740ff822e 0x27c259873b01fe)) (q (w 0x1e9443a87a30b8e 0x27e01187af03d6 0x17b429e83b10cd5 0x16dc3b982290bea) (w 0x1cec08b82cb14b6 0x295c43a87a30966 0x8c3d787ab0b56 0x296c28482ca81df))) (q (q (w 0x146c21b85ed152a 0x16ac48484cf01de 0x211404f87a714ae 0x1e740bd86270f56) (w 0x7ac3d288750ba2 0x1ebc2c280230f5e 0x13440f4409f8046 0x854206885701df)) (q (w 0x1e9c29587850b12 0x185c0d3873b0436 0x1eac22f887517ea 0xcb4313872f0f3e) (w 0x5ec246886110d6 0x72e01187af013e 0x30b427d85b31a11 0x1e8c24c87a51866)))) (q (q (q (w 0xcb443081cb0437 0x1234435872f0656 0x189c3cf87ab013e 0x1eac10d409f82f6) (w 0x189c39781cb8f3e 0x2184435832d0656 0x8c3d787dd0cfe 0x3be19680ee8437)) (q (w 0x11e609d80a50271 0x1ae435f873704f2 0x16cc15e81d70d62 0x58c62f8ce50ac2) (w 0x69c39d80ef10ae 0x86c22f887517ea 0x1cbc195832d10c2 0x1ea43ee867f10d6))) (q (q (w 0x1ebc3cf87ab013e 0x27e0bd86270046 0x27c19383db02f5 0x21ac0f583ea8437) (w 0xc9c10d8551091a 0x8c3d7817b013e 0x1cec0868416813f 0x1e9443a8be51152)) (q (w 0x8c3d7809f0722 0x7ae31d8b6482f7 0x2f5c09982cb0d69 0x7ac39d421b9452) (w 0x3541de80610436 0x2d3469485b30bba 0x1e7c3d58857192a 0x11fc41185cf0ba2))))) (q (q (q (q (w 0xe4424c87a307be 0x220428d421b813e 0x5ea1edc4370bba 0x29041ad417b8436) (w 0x17443cf87ab0b66 0x12b439d421b8b9e 0x17b40cd83db1992 0x21fc34d822513e2)) (q (w 0x86c64d8c9507a2 0x1eac22f8bf50a0a 0xf7c2e785d10f3e 0x27c1c880230f5e) (w 0x126463d87a48437 0xf7c10d87a319ea 0x27c1c8879f0f56 0x195419585cf0ba2))) (q (q (w 0x1ebc2c2817b064e 0x72c430417b8046 0x72c19380ee8397 0x1cbc435832b065a) (w 0x3be0bd848d0c4e 0x18ec0f580390c35 0x317c2d484f70eb2 0xbec1de806106d6)) (q (w 0x23fc488852b0722 0x1eac43a80ef10ae 0x117c5fa88610f3e 0x21ac195832d0396) (w 0x5ec3d786270e5e 0xe604f8023091a 0x1afc01c83e50e75 0x33941de85b30d62)))) (q (q (q (w 0x3bc42b82fb18be 0xcb443081cb10ea 0x21ac39783270656 0x1e7c3d5862702f6) (w 0x27c1c880230f5e 0x23bc5154039891a 0x1b4488871d0a56 0x63c1de83b7053a)) (q (w 0x26fc28f8493086e 0xc9c3ce86630a0a 0x303c30b8391063e 0x12643d1809f0746) (w 0xe43d8848d0d7a 0x2e9a077c0230f5e 0x33e451581c3173e 0xdac48887850e3a))) (q (q (w 0x10dc1de83b700da 0xea41c885050a3e 0x1e8c04f83a3181e 0x1ebc24686bd0932) (w 0xe43d886630046 0xdac6ac891082f7 0x21c42b84bd1566 0x23746658a2b07ce)) (q (w 0x11fc6178ac90b9e 0x3bc04f83a3181e 0x5ec3ce8d470e3a 0x1ec435e84990f46) (w 0x1e7c01187af0072 0x57c5d340ef8f56 0x70c2dd87231996 0x14ac2c4854b0a8e))))))) (q (q (q (q (q (q (w 0xea41d1836b1222 0x12643d18785013e 0x1ebc01c87b10d7a 0x231c235415f8046) (w 0xd5c2e7843b00d6 0x57c42c83b70776 0x5ec3ce80ef0226 0x27c1c8879f0f56)) (q (w 0x12643d1847f0aa2 0xe43d8848d0d7a 0x2df2077c0230f5e 0x18ec04f83a3181e) (w 0x1af4077873b0a0a 0xe43d880230f5e 0x110c1fd8ab082bf 0xedc488852b06d6))) (q (q (w 0x141428d839102be 0x303c24684990f46 0x8c3d786bd0746 0x18ec01c87b1013e) (w 0x23ba0bdc0ef0e76 0x5ec5158ba7053a 0xedc488852b0a36 0x1cec31d850502be)) (q (w 0xe8c3d18c0f01de 0x1ec435e84990c2e 0x8c3d7848d0072 0x293201cc09f0722) (w 0x308c2f78227102a 0x156c608885d0bce 0xe443d580a30ac2 0xe433f87dd0f52)))) (q (q (q (w 0x27c21b80230f5e 0xef46a289688147 0x10dc3c284210eb2 0xe7c3d280a30e3a) (w 0xe442ad85ef0cb2 0x19fc3d487dd013e 0x28e01187af0072 0x20542b081d303d1)) (q (w 0xe442ad85ef0cb2 0x19fc3d487dd013e 0x3be01187af0072 0x215c1d7840d197d) (w 0x3bc26784d10a36 0x28c3cf87ab07be 0x1e8c4c484f7063e 0x19641cf87a50932))) (q (q (w 0x27c1c8855b0bde 0xe433f87a90fba 0x1ec2051c0230f5e 0x196415e80a312de) (w 0x19fc2b0855b0bde 0xe4401c87a90fba 0x8e01187af013e 0x8a01cc42d194d)) (q (w 0xc34011409f85fa 0x162465088108147 0xae43a8878307ea 0x3d40ed870e81df) (w 0xabc15987e5132a 0x3bc0e782c30516 0x1dc15c8751022e 0x3d43e440ef8382))))) (q (q (q (q (w 0xfd40ff804f0e1e 0x21dc07785710aaa 0x1dc3c181c105fa 0x1ccc06a8c9c81df) (w 0x1e0c13d82870612 0x1dc38582b90ea2 0x5ee1bb853482bf 0xa4c4928bef187e)) (q (w 0xb0442183990bee 0x32bc5138be5058a 0x45c077880902be 0x1dc3ad87510fc6) (w 0x3be2c284fb09f2 0x1dc3c181070611 0x45c385884682bf 0x9ec077875b0ea2))) (q (q (w 0xb42077c07702be 0x57e31782930656 0x72e4ed8bcd056d 0x7ae03b88750fd1) (w 0x86e49189171a31 0x34a14ec1231839 0x87c381845505aa 0x25c04a8091153e)) (q (w 0x87a15cc7710316 0x25454f881d05b2 0x2143b88097030a 0x141c54f4185810e) (w 0x6140c882d18a02 0x20404380850572 0x24720c2c16702d6 0xae621f8a9f071a)))) (q (q (q (w 0xe3438180cf08f5 0x21c15c80b9009a 0x6340b7816b0102 0xb4c199809505a2) (w 0x59c0c288510462 0x33e04380850ee2 0x20ba057c0af0869 0x540268185887e)) (q (w 0x13ac43282b98e06 0x21c04080cf012a 0x14405742d582b2 0x17c21080b8815f) (w 0x97c1338259015e 0x56400a82d50326 0x13ac43281750e06 0x2540678081010e))) (q (q (w 0xb56271895c80bf 0x17e04382d100bd 0x87c0ab84eb02e9 0x33c042877100be) (w 0xd34143879080bf 0x9ac05c40cf819e 0x136381804d00b2 0x43453580cf0f75)) (q (w 0x41c01181610316 0x17c07987030122 0x15640c640cf8102 0x58404382d104d7) (w 0x1c0c04881070046 0xc7c040805f01e6 0x21c168405f819e 0x28640268a9e819f)))))) (q (q (q (q (q (w 0xfb40c9815902aa 0x33c04080870322 0x1363b8808510a2 0x1c0c31a829b05c9) (w 0x24454f821f1246 0x21440268097012a 0x20404380850ee2 0xa6c0b782e4809b)) (q (w 0x87c381863502b6 0x25c04a8091153e 0x20404380850ee2 0xae410f415b819e) (w 0xfb40c9815902aa 0x2143b8815b0322 0x56e0678081010e 0x964057843f0171))) (q (q (w 0x2be3b8821f0fb6 0x189c21f8a030869 0x4ac3fa81491012 0x2bc10b80e905ba) (w 0x20ec63740af863e 0x13ec37680d901be 0x524223880910e2 0xa7409587470fea)) (q (w 0x12ec0ac818d021a 0x200c02080af153e 0x1fa404080870f9e 0x1343dd80cf00be) (w 0x1e42057c08502b6 0x2b64018343015a 0x10fc47b8cb30cc1 0xc0c11887db0172)))) (q (q (q (w 0x273c03f8a0102de 0x1fe0668081010e 0x99c2b483911151 0x1fc2c5897304be) (w 0x1dc405688010c26 0x4340408703063e 0x21d44038d0b01c2 0x1bb43fa87470f76)) (q (w 0xa7409487470fea 0x257c0aa818d021a 0x17c3f480af0e06 0x56c02680cf0102) (w 0x34c0b684cc809b 0x1c0c22e82df05b6 0x2440bf8a9f043e 0x1340c18097012a))) (q (q (w 0x21c04080cf02b6 0x14a026c771010a 0x2543b8821f05be 0x249443f405f8312) (w 0x1fe41186590836 0x134c3e788031066 0x189417387bb11e6 0x19840bb8d411012)) (q (w 0x17c1108b671146 0x1343b88a9f0976 0x62404b831f02aa 0x1d1c07987e90192) (w 0x17e078802301d6 0xb4c10f823d071d 0x17c5b3844102ee 0x554026877101e6))))) (q (q (q (q (w 0x5ca02fc095012e 0x13404b805f16ce 0xb440c6405f82aa 0x110416840ad89de) (w 0x2b40bb8231016e 0x1343b8805f031a 0x10fc5b3405f82aa 0x2be1988922815b)) (q (w 0x5c40b980ad016d 0x17c0c18187018a 0x17e0aa804d0ee2 0x2d9c04b85070321) (w 0x55402680c502e6 0x25240c540ad80be 0xc1c43888088193 0x63c0c584f7012a))) (q (q (w 0x17c0aa8771015a 0x13241fc8a9e815b 0x2dc062842302e6 0x25413f81910316) (w 0x1dc405687bb1246 0x2b602f8155009a 0x3364168b3917bd 0x2b406580c902ed)) (q (w 0x17e026815500be 0x2b64a68b5b0e0d 0x1fca064c11f002d 0x5a065c7ff080a) (w 0x14a067c10501e6 0x91c12a40538a02 0xcb412685d503a6 0x3664a58a1a81a7)))) (q (q (q (w 0x2baa074ca4704a9 0x92c36240f1865a 0x56e16182c10596 0x5b60c784310315) (w 0x1eca0b7c0e10ce1 0x1faa0b8c5a906d6 0x21fa0c1c7f710ea 0x8ac155418799d6)) (q (w 0x1e6a10bc2f51936 0x3be3ff80cb01de 0x1faa123c75b0ea1 0x35343fb424b81c2) (w 0x7ae0f587f484ab 0x8fa13fc665166d 0x8f64138549047a 0xe2c2a481c70391))) (q (q (w 0x23dc1e988cb0b8a 0x159c2b2820d03c2 0x64a02ec52b00ba 0xba441941e180b6) (w 0xa9c06b8c5a847f 0xa762e281c88537 0x3a15cc4ab1375 0x10ac46a42d1870a)) (q (w 0x1ee431987ba85a7 0x219400b42d98f7e 0x16ac24442db9836 0xbf6332890485bf) (w 0x2512184c4410a45 0xbcc35d430d801a 0xd0e07c87608663 0x5e21abc4b70e71))))))))) (q (q (q (q (q (q (q (q (w 0x21a45ad435b862a 0xe3e0818a1c870b 0x31121d7c0e10dd9 0x12ac17e43db821a) (w 0xa6407a82b487cb 0xfae332867c81eb 0xfb60ee827b03ed 0x9d61d1850b04e9)) (q (w 0x2b0a1fac5ab14e9 0x7521fcc023020e 0x2f20eac00f10d2 0xe6424743fb9246) (w 0x12c43e044178236 0x91421444238e86 0x46c01286748853 0xa941538d2707b2))) (q (q (w 0x34447282c31806 0x184c4b8411b851a 0x10b63a183d98b16 0x184c21689590845) (w 0x125c0c344238b16 0x10b65cd8744830f 0x10c6006866500dd 0x8a064c1230191)) (q (w 0x2c9c60e445d977e 0x3545ba89bb16ba 0x22cc26782d68913 0x162c24482d78e8e) (w 0xbc431c843108be 0x1226211802301aa 0x162c24484b705ad 0xbc431c843108be)))) (q (q (q (w 0x1ed4211802301aa 0xb5e22e802305e2 0x1d2c3a288ab0e8d 0x184c16b89710cf2) (w 0x18e4211845f0b16 0x12dc4dd82d885af 0x162c16b873d12ce 0x2ea216bc4310846)) (q (w 0x117c16b801307b2 0x11c00342d78846 0xb5c25587c0800f 0xb0400382be85af) (w 0x8840ae4007851a 0x11840f642d98b8a 0x16042d583f5158e 0xb5c186873887b3))) (q (q (w 0xbfc4ee871a861b 0x1841b9800d0cca 0x1e3c65580d5029a 0x1ce433286230ae2) (w 0xb5c1ab82d7061a 0x12dc59a8746861b 0x1b2a1abc6650c26 0x6940d18be916e6)) (q (w 0x1e42211c0d116d2 0xb5c3328357171e 0x2eec3c6430d861a 0x17b21abc6650c26) (w 0xd5c39c443194ba 0x1ce2186c30d05ae 0x320461d435785ae 0x12261738a5688bb))))) (q (q (q (q (w 0x53414c81a91392 0x12dc07c8343164e 0xb5c44380130f22 0x6a61ab84b71376) (w 0x6a40118bbf0f21 0x221c00984b71376 0xc343c382d706ae 0xc5c46b41a985ae)) (q (w 0x5a16bc5ab1532 0xdcc3c6430d80be 0x3e0078c06862f 0x30121a1c7c10e01) (w 0x42651d81090e2a 0x24aa1a1c94d0686 0x1f0408383ff0c1e 0x18842c383430012))) (q (q (w 0x322a1a1c0230c26 0x13ac1a14357802a 0xffe5db86da8687 0x13bc5b384e106ad) (w 0x6600c8356891b 0xc2618489b1146a 0x21ea1abc4410a35 0x3545064499888a)) (q (w 0x13266138ac705ce 0x6a42b880d1081d 0x1e342c38791062e 0x1322207c3430f82) (w 0x4c1fa84e3899e 0x15c420780d50f5a 0x1e441a183170f1a 0xfd601187c10b0e)))) (q (q (q (w 0x236c00984e31215 0x1c6c282861b0012 0x15c400683f5032a 0xd0c0d4878d0f0e) (w 0x8c3e085870f22 0x133c2b884c887eb 0x1f042c3879105be 0x1e341fa808d0f36)) (q (w 0x23601187c10686 0x110a16fc8290935 0x2465e81730102 0x23604688c48687) (w 0x10ba1fac62d10ad 0x187a207c3a31052 0xb7a046c08d0c26 0x5243dc42df9a46))) (q (q (w 0x101c0c9442f8f6e 0xb4c02d842b00ae 0x143c33c86a100ba 0x8c3098b370cbe) (w 0x2342558587011a 0x1762c5861c80af 0x272a169c4ab0119 0x309c56389b505ce)) (q (w 0x10ae011858106e6 0x197c0a4805d0f1d 0x176309842b0026 0x17ec14989250d75) (w 0x1c8436e83d10342 0x21c429d84f91226 0x3442a88627064e 0x111c0a484051006)))))) (q (q (q (q (q (w 0x15c02e87bb0fea 0x1c840db405d85a6 0x2b6c29b83d10d4a 0x189c2c080d10bee) (w 0x16ac2c0817b0b56 0x13ec27c82c10bee 0x197c009832710e2 0x45c3c6858b0c3a)) (q (w 0x1edc3f687e70fd2 0x184c02b82d300ba 0x12ac3dc40578352 0x5ee18a802280bb) (w 0x15a0d0c5450045 0x1e4202bc08d0962 0xb4e3328b370cfa 0x233459d8b410e35))) (q (q (w 0x18742b883730616 0x3433e82d30c26 0x8c02b8665166e 0x234258878d0352) (w 0x15e02b86650cfa 0x281a007c015001d 0xb3c45a40158b9e 0x160427885e2811b)) (q (w 0x4b43fa87e706e6 0x197c258812f053e 0x2cda096c0570352 0x2ec4255812d0cbe) (w 0xb3c1218bca825b 0x4b2169c551039e 0x31c1b1412d8cbe 0xc5623a8b5b099a)))) (q (q (q (w 0x2ada17ec2fd0f19 0x2bfc26e84e717c2 0x184c29c896306ca 0x1414229887b001a) (w 0x129c13a838486c7 0x7341f6427588a6 0x73610681dd04f6 0xe8c5528a3515dd)) (q (w 0x26c45798cef0a06 0x12ac0d4805701c2 0x2e3a1c2c3e50cca 0x148a1f2c4ab0cca) (w 0x13ac0d6827518c2 0xbf213ac4ab08a6 0xf9433282750956 0x66c6644275870a))) (q (q (w 0x1edc47a83d885fb 0x243452c43858f76 0x4c0d4838505e2 0xd8c13a8057025a) (w 0xfea13ac2b90956 0xa7c3c7858b039a 0x9d402b86650eda 0x1f9a15cc665166e)) (q (w 0x1ee417881a9106a 0x9d43ff80570572 0x2efc02b4363825a 0xae43dc812d0ffe) (w 0x27845af438584ea 0x14ac2c385a10e22 0x12c45b183850fea 0xae43dc836309d6))))) (q (q (q (q (w 0x4b413a87ff0c26 0xae6196892484eb 0xbc43df86650179 0xd8e52a805705ce) (w 0x26ea1c2c6ff17e5 0x4b41b143e58962 0x73433283fa86c7 0x1eec2c58057053e)) (q (w 0x9d40d4805715ba 0x2a20e6c791001a 0xf943db40a98082 0x6a413a8057126e) (w 0x15c0e6827f15ba 0x7b20e6c1a904ea 0x2b743db41ed888e 0xf9652b81cc84ff))) (q (q (w 0x184c0e780a905a5 0xbb4161827508fe 0xa341b183e505ea 0x9d4006811700ae) (w 0x32d43c640a98352 0x15c0d48613195a 0x2a41b1c1cd04ea 0xf962c08a508153)) (q (w 0x7341f2836b0359 0x2a605485250c16 0x9d402b827f0351 0x32b41b180a907d6) (w 0x6a402b8275039a 0x6a456e80568153 0x7b43c6427f84ea 0x162c13a80570962)))) (q (q (q (w 0x11f41fb801883db 0x13ac1fe8523033e 0xd8e06a80e10f1a 0x67c00c844115dd) (w 0x45c27583fd0a46 0xf94655878c87cb 0x15c33281ed06c6 0x16042d581a904ea)) (q (w 0x162c13f8787039a 0x15e09680130152 0x215a054c5050fe9 0x19941a3412d882a) (w 0x7362758b628353 0x1c6a0f6c6151325 0x240c17f826d1346 0x1e4c3aa878704eb))) (q (q (w 0x5240098bb900ae 0x1e1a13fc0570f26 0x1e4c13f86651772 0x9fe0a4801300ae) (w 0x9d217fc30b0045 0x199402b87930eaa 0xd1e5f0847484eb 0x29a42f543639872)) (q (w 0x19d4351898087cb 0xa5c19782e487d7 0x2c9c38042e58616 0xcbe45680f91392) (w 0x8a1f6c36b16dd 0xc2e173830b106a 0xfee03580dd0275 0xe0e0e981d70705))))))) (q (q (q (q (q (q (w 0x1e4a253cc571215 0x8ec62644c9959a 0x17244c48c9f0902 0xcb467a423b822e) (w 0x21ac608872f09f6 0x12063138c2d10c2 0x17dc2fa85311259 0x4145c044cd81c2)) (q (w 0xed4554826289c7 0x2ca2131c06b00ce 0x1ce2254c7cd0952 0x2c74011450981f6) (w 0x14de08380228a63 0x8a2a2c78705e2 0xa64011455581f2 0x18842a1892a8533))) (q (q (w 0x180423e8109180a 0x42601184770c1e 0x2c60c882310161 0x64c6a980911979) (w 0xd6a2a1cc1f031e 0x2aa46694107820e 0xf921adc3df091e 0x295c14d43e58ba2)) (q (w 0x189c24b82ed051e 0x205c03b87ec8537 0x1da45b6836e8ab3 0x2f4a2b0c04900ee) (w 0x2cfc45945878456 0x189c17888cf15ee 0x16de48087f28b17 0xe3c055812b1705)))) (q (q (q (w 0x16dc173817502ee 0x12ec0ac858b0046 0x147c220843f17a2 0x1fcc3f683350cce) (w 0x3502055c5050c32 0x2144142895502fe 0x5dc11880b6850b 0x6240c08019010e)) (q (w 0x606549851b0a02 0x6261b78b150fd5 0x2f4446e858b8fce 0x1da454981810882) (w 0x6220c0c4f1063e 0x12e20c4c7e7053e 0x8c18c81751122 0x2374628865f0312))) (q (q (w 0x16de278831f02b2 0x55c05b82590665 0x8c18c817702fe 0x21c3b484f1050a) (w 0x3474016810a8667 0x5fc05b80b304b2 0x99c21a425982aa 0x5c68e8bd1074a)) (q (w 0x9640408161010e 0x5fe3b4817f02aa 0x21c5e8809704d5 0xc1c1188ad284b3) (w 0x12e40bf825902ee 0x145c278831f0ed2 0x5fe32f829f0a1e 0xc7c0bf84ad0b15))))) (q (q (q (q (w 0x1c40c2417f853e 0x1da407c8d1d18ce 0x1c604b831909e2 0x4ac2ec84330869) (w 0x1c425c88db074a 0x8c1998bd1012e 0x197c28b850f02fe 0x4ac0c980718cc6)) (q (w 0x292446d851f0122 0x3e6278850511ba 0x197c287897f0971 0x8c6220893a82ff) (w 0x21c02b862b0971 0x141c63580190fd6 0x96611887e709ee 0x96428f807102fd))) (q (q (w 0x8c07c84f10462 0x145c2db40f98122 0x14040ac84e50322 0x3e6011809101f2) (w 0x3e4135cb8518cd 0x3e627880230632 0x5fc62882590a3d 0x27ca0bfc09109e2)) (q (w 0x5fe048817f0a0a 0x1c428f850504b1 0x5fe278817f0b6e 0x11141b789d30fd5) (w 0x2e0c45187e7021a 0x1434118815911ba 0xa7c278809102fe 0x254058417f81f2)))) (q (q (q (w 0x2041a18307005a 0x19843f88017138e 0x8c465e86310f16 0x110428b843f0a1a) (w 0x2c60bf84f10ed2 0x3e446e83270311 0x13c428f86630f6e 0x1bc400c41898162)) (q (w 0x64404a8097060e 0x87c18d801884b3 0x20404a80971a3a 0xc6c68081928637) (w 0x9640ab8155002e 0x5fc3b4818900e2 0x13c428f86630f6e 0x1faa038c0f90162))) (q (q (w 0x14143f3836f18d6 0x3e414f807109ee 0x1d0c0308bc480e3 0x9ac06a889117da) (w 0xdbc14f83191a62 0x1f9c0438c6b0fd6 0x140428282310032 0x13c40388a9309ee)) (q (w 0x15bc1ac87ea8163 0x1d0c02d8059080e 0x2444488b830322 0x8c18c826b02ea) (w 0x147432f87f11526 0x182c30088dd0fce 0x146c11881591146 0x16605884f100e2)))))) (q (q (q (q (q (w 0x6043f58c250a85 0x111402c829f06de 0x56446e88a30fce 0x1c4058851b0462) (w 0x31942f6405989e2 0x61c178843b0f6e 0x208c18f86270fda 0x2b542268a0705ce)) (q (w 0x16e3e38585083e 0x1e34038c589133d 0x11743f4805b0046 0x1f1c2fa844d140e) (w 0x17444e8841f0fda 0x16e2c28ad505ce 0x2c60b4843b077d 0x8a07cc1bb0045))) (q (q (w 0xacc011417f855e 0x62615880228303 0x8a080c1010045 0xadc01141bb856a) (w 0x42e14f810a84b3 0x8a081c1030045 0x3f401140ed81da 0x6fe0df802281fb)) (q (w 0x8a135c2970045 0x70401142978606 0x71e0e380228383 0x247a157c3190045) (w 0x8bc01142b1853e 0xace1828022845f 0x8a15ac9e90045 0x277c01142b793b6)))) (q (q (q (w 0xc1651c80228607 0x8a18cca210045 0x288c011431b9426 0x10ce52f80228667) (w 0x8a272ca850045 0x2cbc011450d94de 0x162e5bc80228a87 0x8a2dbc8c10045)) (q (w 0x15b401145e390aa 0x184e60680228adb 0x8a30fc6490045 0x20dc011462b8ef6) (w 0x18ee68a80228c67 0x8a324cae10045 0x270c011441d883a 0x19c65a380228cc3))) (q (q (w 0x8a0e4c29f0391 0x220c01146799802 0x19fe45380228cfb 0x32e21b7c29f06dd) (w 0xa7c04446bd853e 0x1b7614f8bb48113 0x8a01fc03f0045 0x201401146ed96d6)) (q (w 0x7160e280228de3 0x8a37fcc630045 0x121c0114703970a 0x1c1e6988022890f) (w 0x8a385c75b0045 0x3014011470f8fa6 0x1c5669c80228e23 0x8a38ec8db0045))))) (q (q (q (q (w 0x2b40114247848e 0x127e24f8022815b 0x8a077c0ef0045 0x3d401141cb8396) (w 0xe3e1c7802281eb 0x8a14ec29f0539 0xb94011429f946e 0xcbe197802285cb)) (q (w 0x8a083c1070045 0x229453b402380e2 0x17e4496407186fa 0x15c3f5437d88d6) (w 0x1db442647238fe2 0xc4e18984f10cc6 0x317c64a8b19030d 0x1cee3b386270b56))) (q (q (w 0x10ac3fa82ff0b15 0x1f9c18980cb0aaa 0x19cc2e48c108eb3 0x6e42fd869d058e) (w 0x295c12180e308c2 0x248c3da88d30c86 0x337c313828d05ce 0x161447f8b088eb7)) (q (w 0x17ec34e82c70d66 0x11940dc84d109a6 0x234c32180e308c2 0xa343e587f90f6a) (w 0x2c0a163ccdf0c4e 0x317431e82fb0b9e 0x11963e587f908c3 0x3dc5ae85130fdd)))) (q (q (q (w 0xd441a6884f0502 0x1db4086884b063e 0x2842878b1e8d67 0x55c0b6818b031e) (w 0xd340fe887704f6 0x2d3403f40a1817a 0x28418f8823000e 0x189c09787cb0ff2)) (q (w 0x1db435980cb19be 0x16c43f387590626 0xb1c176846511d6 0xc4c06587590eb6) (w 0x1fe3fc876d0fce 0x1fe403f857f0e75 0x1d643f380cb0f96 0x44c167407f8626))) (q (q (w 0x212c4728925159a 0x21f462240a18c4e 0x66c03180a5014e 0x11b2031c1390276) (w 0x18c50d802908c2 0x19cc35a86950d56 0x1fe419a80a1065a 0xbb414680e10f96)) (q (w 0xc4c065883505ea 0x1f9c03f87451232 0x28606a841c80c7 0xdac0e082b70a99) (w 0x23ac23687f50b52 0x106c42b40a79216 0x189c32c8823017b 0x9c411289f082db)))))))) (q (q (q (q (q (q (w 0xc7c0fe87270c7a 0x29c26884d302da 0x28418587f90f96 0x1f9c18980cb0eda) (w 0x26cc031807f0e8a 0xd3443b809f0fea 0x1344269816d063e 0x189c050830b014e)) (q (w 0x1fe403f874500c6 0xc4c06587cb0eda 0x61a031c78f0fce 0x1fe3138c9518be) (w 0x340a04fc4f30031 0x1fda050c64b0b52 0x1462053c057159a 0x13d425889290b46))) (q (q (w 0x15ec296889d0fce 0x2ee43ff83270b92 0x20544428cfa830f 0x239469d81d7021e) (w 0xc9c2e4828d0f96 0x1ee45dc87ff09d2 0x1be40e986b88317 0x224c08884c309fa)) (q (w 0x239459088151822 0x172414687f90ffa 0x2b9c3264111864e 0x13c441f862503fb) (w 0xc9c0c3818b0fce 0x62e3dc8bb90ffe 0x44447285570621 0x62a088c3270af6)))) (q (q (q (w 0x2ee43ff81110cbe 0x33a425341118f72 0x62e31385ab18be 0x33a41648a6919ed) (w 0x21ac64d8c5f0bd2 0xb1e313872f10c2 0x118639181490fed 0x32545208a7310fd)) (q (w 0x114c1a344658b56 0xc0c2a54347894a 0x168e25989e68a33 0xb1a198c2eb0661) (w 0x172469d464b8b56 0x1ace48588008d2b 0x864247473b9022 0x15e411d4219979e))) (q (q (w 0x123e32a82188477 0x11723acc117136e 0xb2c27c865514f6 0x117402d848a88bb) (w 0x16243f48a590b56 0x1fb42e885cf0eb2 0x1e3408b86390f8e 0x1fac3e387ed0902)) (q (w 0x1f9c2c286270476 0xc9c2b087b680b7 0x11765ef886a8477 0x6fc03c8c6919e1) (w 0x1c141c78097087e 0x1c9405586e7091a 0x18e41ae83190d92 0x1e343f5832700b6))))) (q (q (q (q (w 0x15444e8886a8157 0x2ae19380ab071f 0x130437086f509f9 0x1012260c5fb0cb6) (w 0x1d7430d44058292 0x19c4464561894a 0xcb419582cf19a2 0x337c2c1884b127e)) (q (w 0x2e5c22787c50f76 0x4342a887bf0ac2 0x185c29c839112c6 0x290a227c0570f86) (w 0x1e1a26ec4e709ba 0x2e8426e80ad089e 0x114c252887b0a0a 0x10e455c40ad8c2e))) (q (q (w 0xeec1db84d10896 0x602227c46d08d6 0x10844d744dd8c06 0x261c30384328ac3) (w 0x1b86157853709ea 0x28cc67d82ef059d 0x343c3ab87268dcf 0x1c162bd8c988deb)) (q (w 0xa34161810d0289 0x1bd406a8c6c8587 0x1bd625b82f10b56 0x17f468185a9192d) (w 0x275432f8b0b0fce 0x1e3c2bb86f50ffe 0x15c3fb87f5096e 0x352439346f58ffa)))) (q (q (q (w 0x1fdc2e484b71a1e 0x2c7c24f475780ae 0x1e3c3fa84b70eae 0x1ffa24fc7fd0dea) (w 0x1db43c781a91132 0x1ee43fa80570fee 0x1ffa24fc7fd093e 0x188c3dc865f1772)) (q (w 0x127c3c7858d085a 0x15c3fb812f096e 0x94c472442d8ffa 0x15540a6424f849e) (w 0x1e3c2aa858a84a7 0x2ddc5c6449f85ce 0x9dc0fa8727039e 0xa2c2b686e504da))) (q (q (w 0x9de0e085550302 0x9dc24f83351175 0x162c3c742778f1e 0x9dc3dc855505fe) (w 0x127e4638ca884ef 0x3e22b8455001d 0x190a2b6cb5504b1 0x1e5464d8627097e)) (q (w 0x12fe22f83450f12 0x20521a2c4050689 0x189c08b83270faa 0x30a40a5458b868a) (w 0x129428281250952 0xc541b586368953 0xc5622985fd08ea 0x6418a8ba109c5)))))) (q (q (q (q (q (w 0x2bbc66784370882 0x30e425284530eaa 0x2ad218ac50501aa 0x126c1c8847506d6) (w 0x114c2828315021a 0x1ce42c28c39094a 0x114c61c84770952 0x17645e04315894a)) (q (w 0x132418f8c1f012e 0x138e21f85030eaa 0x18de22984a517f5 0x2bbc086893d0935) (w 0x25c0168b0c8deb 0x1bd4389843f09c6 0x140c1e984c9063e 0x21ec254873901aa))) (q (q (w 0x18dc18a8453094a 0x2d04389871a805b 0x1e6c5a984e906d6 0x1ce42c28315005a) (w 0x3552016c4a50952 0x305218ac43f0a0e 0x23c1b589dd00c2 0x25d409d44a981f6)) (q (w 0x1ce449881171682 0x1c6c016878f0952 0xc562c284eb062a 0x11f41fb800f08ed) (w 0x19545138c3e87ef 0xe5c240895101fe 0x4ec035806706b6 0x117c3c48795022e)))) (q (q (q (w 0x189c2c283e5083e 0x10dc016878f068a 0x30e41fb850901aa 0x2ecc16b4067862a) (w 0x3c5f084030f22 0x30e423e847708aa 0x1e3c1a28585062a 0x45c39c400f805a)) (q (w 0x62c226848b01f6 0x117c3c48795094e 0x1e3c1a28585083e 0x2cca035c00f005a) (w 0x3ec28d873909ee 0x1ac3c88363088a 0xc5461c83e707ae 0x3c033802d0f1e))) (q (q (w 0x3c4a78018801f 0x23e2007c067062a 0x1041938243059e 0x8dc0ab8701043e) (w 0x5d44328259006a 0xbac2a282f102f2 0x1ce43aa879505ce 0x162c39089010f0e)) (q (w 0xd143c384eb0c4e 0xb43c784b30e72 0x98c09e4035801e 0x27c42f6819b0876) (w 0x1ab411285b30d32 0x174407f81d9059e 0xb2c1ac841f0902 0x117c3c48795022e))))) (q (w 0xb43c78345066a 0x3c2598739006a 0x2f7c1168d08806b 0xf7c5f284f909f6) (w 0x161401a8399082e 0x1ce422f87890f2a 0x1e3c1a2800f0966 0xf805a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,3173222820734786797589),(6,163),(7,117109263638589),(8,9187514495383337353363),(9,16913473660),(10,37783027531083367066320942),(11,9798992004),(12,14631420108),(13,68726255165485),(17,8523427202929331085364),(21,16980426854),(22,118211795550329),(25,8117486230121823289488),(27,14228693133),(28,15436669071),(29,8560320698774942154901),(31,7231862344207974834228),(36,66527433515093),(38,125354057506916),(41,16779010258),(43,2040039),(44,139102449180756),(45,7896161295396288233497),(46,1121515617112473664),(47,1026901538876981348),(49,963886881442832470),(50,57179302404103),(55,140750441750690),(56,454910295165534213),(59,139102516093015),(63,2535568627545315970535543536001070),(68,1139537709519003701),(70,262474118335238757174076604422),(71,14295793817),(79,121510666346702),(80,633901773896424096809890914389),(81,139101174472756),(83,1121513963348738110),(84,125359291662422),(85,7821982503732362354713),(86,8523364153084571287577),(87,106115691421858),(88,563017030610558984),(90,62870636630557474967060496),(94,33551602631941034418470978),(100,10268893316),(101,138552828133500),(102,32040002613043131822129196),(103,14295408774),(104,67),(105,57181517266991),(108,14647012061239996260375),(114,1918569482702643314692),(116,495430047025643534),(118,84122639949876),(119,9298122889581065871412),(120,6912622639),(122,959370085729984564),(124,95119098552372),(126,84122639835188),(128,117108257234996),(129,10000310324),(131,8117526754821217026100),(132,75263749811297727104057396),(133,7822104116319625445429),(136,7896071211306763853849),(138,4058752127208035393543),(140,9335079439124223459476),(141,32040260853939468195242022),(150,32040039506532928508715074),(164,16979255381),(167,1076481271717822671),(168,216060074876946),(173,37480611406061045452939286),(174,32040223829836485148057604),(175,4027015194),(177,8389255239),(178,10939588632),(180,68727664648261),(182,37782842978072038698663998),(183,414377898519330841),(184,1044961014946766885),(189,103915527094324),(190,1117019159613341758),(191,103366039732276),(192,97867541938228),(193,1035945576267456614),(194,7637740256174667792519),(195,5192913417355723581480086834421785),(196,103366039601204),(203,140754468667607),(204,8560320689428623818916),(206,4538191810746502094868),(207,140752254075087),(208,16980287540),(209,218259904036963),(210,224307217989731),(211,14430027929),(212,1121502418476785765),(213,1108005919353659527),(214,136903493566660),(217,3984965149814423920645),(219,1315079681447600132),(220,1315106069726666756),(221,846774597487591476),(223,92919806599220),(224,125905424130100),(226,70126147164345635039248436),(227,125905155432500),(228,71335183677961893565497397),(229,70126147123832480853164084),(230,14497259667),(234,8043753310768690528389),(236,1324114368627269638),(240,999908531435061383),(241,95668787273862),(242,126455716831366),(244,4612100384781706362926),(245,1139536064412590180),(246,1121516718235771078),(249,4021678473083544305710),(254,77380587633858423040679961),(256,74357719601440902302318798),(261,1806001728584532012),(263,20771398479255089426400010074128334894),(265,554003234286264358),(266,9076843046387410649286),(267,68723033874452),(268,1044962113451909142),(269,66498041373286456242569352),(270,1787976885251268612),(271,102266259734690),(279,1153060604707446836),(280,981901281026252884),(282,3911164658871674519556),(285,626467483166449643922001657919),(286,8560320698772324827284),(287,382841706414252057),(291,138546787024920),(292,9298226487217513013370),(293,8486457093106046279701),(294,3355828239),(295,7449518127),(296,475422778704764485921533329460),(297,118757524570164),(298,1139537163924217958),(300,103365100077108),(306,116562259910788),(309,12550823988),(312,477416199211614252),(314,16711688360),(315,1031441972680376372),(319,136900472660053),(322,8117504247270386974865),(324,139102650900633),(331,12685107252),(332,12013690932),(333,4611983288441944350726),(334,623991905946996018477782073397),(335,990910679573217332),(336,1044962112981966873),(342,12818817127),(343,16980090932),(344,58034638010511503456116761),(345,1139514621251829812),(346,1031422181135917108),(347,124807187562548),(348,999471),(349,1842030526073356337),(353,7969682571958501679142),(355,4612181473767140950082),(357,4094124054),(358,495453140528324673),(359,32040297616812779986280454),(360,1031444175261311109),(361,4990047236500343829218177858199558),(362,120410818969748),(364,5111754065357970177566575505481732),(365,990909028627521670),(366,999904682070687886),(367,609136625549340423675277000872),(368,136904768676053),(369,9298267022916855414939),(370,137451907014708),(381,8389271631),(382,123623290763024546320818192),(383,12953559092),(384,139102516478072),(385,124805576818740),(386,1139529467276443700),(387,139100905914530),(388,1153042465383178385),(389,106115556352025),(390,1026900438627156068),(392,57181517430846),(393,139102583791702),(395,116559507660869),(396,14429610036),(397,9445872512250003554356),(398,122055858217102),(407,7969840208941717536820),(408,15089999660526313381934),(409,56825564333195514358210581),(417,8117508758017712226437),(418,92367299223639),(419,8449599697538193727694),(423,139101174481072),(427,999920078052499601),(428,66527366406169),(430,68723839320117),(432,216060880781411),(434,9187478468785342161058),(435,950348591616016516),(436,67625804152854),(439,139103723774005),(440,4612185975167543599148),(445,15089819494548301324294),(446,3136252766444759228436),(447,11953940565911115702276),(449,2150190459327278751536607739977749),(450,252559717245821283000756903942),(452,125358554316997),(453,116561924366468),(454,125358017388676),(455,954831847392182334),(457,770107),(463,4058752127208035762239),(464,12027736550504854511622),(469,837764099563708551),(470,126457663250566),(471,391859900382388246),(473,869298642804154511),(476,68727664771149),(481,97926828761958441661038596),(484,1130525566757953671),(486,8389304397),(488,15053020595190753755202),(490,9298203974172413665476),(492,563005484463325237),(493,1324141310420336646),(495,68726456688710),(496,68726456705072),(497,468430992672440327),(498,67077189271599),(500,16912449656),(501,247613699965951788104802156548),(502,108310284787813),(504,6912720955),(506,37178380090782722382463042),(508,117110941712436),(509,29138736037893),(510,140752186966229),(511,307041170003655282986381328450),(514,8322211925),(515,16040706239),(519,4990064567963310287405249015177384),(521,1121518367436087458),(524,4058707082415199346758),(526,869287647687901236),(527,712783),(529,20771662150585075644546163999555100678),(531,97927603565741934511702065),(532,17614340000019892293845105676376219687),(533,68726255427636),(534,117658012811350),(535,1139528367697559616),(536,77378373745284829621649471),(537,8412706206641659805748),(551,20771337627074518240433220340089561108),(552,14757823148216879308818),(558,309518259192499581506028060716),(560,9335088446873300566118),(562,20771337627079354275789099880530952236),(568,65592084914381524554621062),(572,220690127113060369),(576,37782990624092118755999810),(577,1035949973442117782),(579,1031427678694064180),(580,12684599397),(582,1810638),(583,8560329642743888863254),(584,16980476097),(586,990910129817403588),(587,68727664451629),(588,1040450275608485971),(589,999917878962077846),(590,8389509185),(591,2150185507567564412943017328033796),(592,141303955292224),(607,7859069646664832311356),(608,302086991441431671422023254034),(611,9076798001589942640711),(613,12949997181997993336838),(614,454917993894682649),(621,459414994304573460),(622,135800693096500),(623,3911137635074820415554),(626,77380587498735596114968628),(630,60480119693319),(646,1139542110049198132),(650,8707854109071898083461),(652,8560320682279046381620),(660,16913375373),(664,14430150708),(667,14295408692),(668,1108007568553976006),(669,68725315854401),(671,16980582613),(672,77380587557302186238509221),(673,92368977051700),(674,7859177758897701101629),(681,609133602644171254339820191764),(682,10268876852),(684,558512881428783188),(687,468430992672219143),(688,1153040266292748487),(689,8389140533),(692,1071984270166769830),(694,9298226478422493921332),(707,544992182982254629),(715,50583239294981),(720,1031445275444158597),(721,117108861247636),(722,468418345805676589),(723,31435797966661147397955637),(731,1139548159443738676),(732,13429788191944442740780),(736,1842008532686258180),(737,76473782489603824013181073),(738,138554371571884),(742,57181517660207),(748,69521425950598187573166215),(749,16040706222),(753,990909030103982132),(776,563017029469773901),(777,972895727280873524),(781,8523395679932774629508),(783,140754468642868),(789,135802303840308),(793,106114818711604),(797,1040457421158686772),(804,139099563565108),(805,4612181472667495080002),(816,9113736533434378256436),(820,1751936540138848260),(821,47834259308569),(822,1769950938648330244),(823,1787965337157812228),(824,9445854487954815524916),(825,1751958533056086060),(826,1823994134176776196),(827,3318039),(828,9335097462319832473652),(829,81919790981188),(830,16979746868),(831,77380587498725151291490356),(833,3252501),(834,468430992672677956),(835,3252503),(836,14647097636781151133702),(837,9445602264926682259481),(838,66527634972742),(840,32989308690452),(841,2398355985746165424149),(842,6912745494),(843,6107619350),(844,3318049),(845,3350817),(847,3219749),(848,623996137298067665866867654824),(850,3350821),(851,3186983),(853,3252519),(855,117108257243272),(856,1769972931565568044),(857,1035953267010224220),(858,1783483730447679532),(859,14499618272979467206722),(860,1819512527466643500),(861,1842030525603495980),(862,9334737104521325355032),(864,3285297),(866,37480611406061045989883941),(868,35738288857105),(869,3911124121526621863942),(870,3252549),(871,3318085),(874,3285319),(875,3318087),(877,37480611536681379444654146),(878,9297843628468399939605),(879,14610298737421724516418),(880,139103523479604),(881,1040450275608510599),(882,7895967656007152246870),(883,1182078347344515516690720959719303668396343302),(884,15053034108739421585474),(886,574473397570477062181033656372),(887,3318109),(888,76473007717344430653481012),(892,3318111),(893,138554371514557),(895,70126220964851420188672052),(896,92368775725188),(897,10000318516),(898,68726389776469),(899,139098154172468),(901,138548733771828),(903,1139528917520515124),(904,116009483796532),(905,990910679707410577),(906,846766900167876660),(907,138548129792081),(908,932341889620869256),(910,1139528912956604468),(912,68727664549933),(913,116556286443604),(919,563017031013433421),(922,6913040454),(923,14942245541958624911366),(925,1135033565236215900),(927,68723839246372),(928,8194355953691415560143200380420102),(934,52232909922372),(937,972870438513442949),(943,1117012568382251128),(945,12684009508),(946,1117012568181407864),(947,68726255427661),(949,1130530513351917630),(951,10939170840),(955,9999712309),(956,2068969203677620439441654931308548),(958,139102651064468),(960,936845489248239751),(971,68725584339004),(976,56630687809558),(986,4026966036),(1000,14647012061239526465542),(1003,122058542628887),(1004,4575269962973801226306),(1005,131404525985978),(1008,1116972980930379896),(1021,1139531664957341858),(1030,98531291680774055686422596),(1034,8188182593),(1036,4612176961917619044372),(1039,1139548160517644476),(1040,136354274590840),(1041,8389378110),(1042,136354408792184),(1045,139104933036185),(1046,6308913214),(1048,108313439240333),(1049,382838957635182617),(1050,46733271146521),(1052,30225580658762184805892100),(1053,32039855016569794759639046),(1055,8188125246),(1056,35735805804561),(1057,8254898198),(1060,544994935452770372),(1061,4161183766),(1064,106115691282594),(1065,269902968825057839341090422788),(1067,32040039506532928642973762),(1069,9150620954450769625110),(1070,544996034964226096),(1071,1153058409174204585),(1072,8389509214),(1073,309521885379608565241174507566),(1074,120960574783635),(1075,1031448570488528965),(1077,8389509182),(1078,57180846399558),(1079,8188051521),(1080,8389378113),(1081,468429892288651341),(1082,8120885333),(1084,3557064724),(1085,1040450275608510671),(1087,262470492037476332793191841836),(1092,563007134804615245),(1093,468429890140667909),(1095,77380587498732848208527522),(1097,6912983102),(1098,1139529467276443796),(1099,136354743648361),(1100,139101174309026),(1101,563017030409297997),(1103,2147688455),(1104,60480052568151),(1108,47833453936662),(1111,76170886956420412948971652),(1112,4362485782),(1113,8389361724),(1114,4362485798),(1115,68725651284021),(1116,118757524570245),(1117,963875879145406512),(1118,9076816018191838306482),(1121,6308765734),(1123,32039670540121858879045636),(1124,17614360195767043513140630773060124676),(1125,9298203974172413624516),(1127,563017030878896181),(1128,11207589910),(1129,4026966052),(1132,468418346275250181),(1134,16980336855),(1135,544991085953859592),(1136,9335097462319832735908),(1137,495453140528119846),(1138,4161183782),(1139,1677885447),(1140,3984965149814021595204),(1141,8389492828),(1142,4362510374),(1143,9335160511064878801074),(1144,1153043565163176081),(1145,4612100396326712680473),(1146,1026926273861558336),(1147,117661570228358),(1149,562985691106377760),(1150,56631157776409),(1151,57180980633668),(1152,8389140540),(1153,140750441808034),(1155,3911124121526621904916),(1156,68727664844892),(1157,8389435484),(1158,562996687028002841),(1163,8117436684477937098892),(1164,46732801245209),(1165,118761551241366),(1168,554002134774620228),(1169,106115557081250),(1170,8187789359),(1171,1108005919353659542),(1175,35738289143853),(1176,92368640614409),(1177,999904682272014478),(1178,864775251229179968),(1180,495453138984509485),(1182,112163542253718),(1183,3557081110),(1184,2535563671855190409825249164050436),(1185,8449613206687674122437),(1186,127008022741145),(1187,8560320698775009263749),(1189,29139205824517),(1191,120411020501200),(1192,459418844876972036),(1193,9150233644881339187225),(1195,68726725025851),(1197,136904768675993),(1200,66527366406229),(1201,1108007568553975958),(1202,1116976830361927800),(1206,272378849014286538640978198544),(1208,136905708339353),(1211,990910679707410631),(1212,972895731307806868),(1213,33551602663448636805144582),(1214,4058752127208035762198),(1216,10773348945741916348420),(1217,9445849979407117680760),(1218,57179302404104),(1220,8188125278),(1221,140754200477909),(1223,16711868609),(1224,29140346839060),(1228,1135037412990746772),(1229,495453140528439334),(1230,1117019162633240663),(1232,33551491928950896100589612),(1234,8191223658023996309654),(1235,35735805788177),(1237,1116971880478351369),(1238,6913015895),(1241,68727664844860),(1242,563007134804508708),(1244,118757524684933),(1246,118211325739161),(1248,468429893161099300),(1250,549493036716564530),(1254,9335043388884110295188),(1256,126458065182804),(1257,56630687973398),(1260,122060555886739),(1262,57179168186376),(1265,14905446628856108064800),(1266,15053020595190955098178),(1269,1026937271394050132),(1271,59380607754287),(1272,66527701630993),(1274,1153027619291496610),(1276,83572548050968),(1279,1135032458745126981),(1282,42540326447457316186207768835021832217),(1283,37782953658532082238308398),(1284,9076838537839242788999),(1285,136354877866089),(1287,495453137709432877),(1288,140754468716760),(1290,454910295635566617),(1293,1787965337627713540),(1295,7181500464),(1298,50583642480660),(1299,5838979091),(1300,4160954387),(1302,6308741167),(1304,544994935452311589),(1310,74961370777932934717407352),(1311,6980165699),(1312,2535563671855448907461402672087084),(1314,8449599695888791535749),(1317,7181500496),(1318,32038895664264827462058000),(1319,59380608065616),(1321,468422194498838549),(1322,16912310332),(1323,8389435452),(1325,32038895677780574549164076),(1328,8389484636),(1329,37480722248663321169739820),(1331,1117010915222388856),(1333,4362510358),(1334,68723839320109),(1336,999917878962077875),(1339,454892702778163205),(1340,468430992672809039),(1344,468429892825489444),(1345,12684599388),(1347,262474118335216239175805353990),(1348,6308765755),(1350,3837377684776262672452),(1351,14905446644799228035116),(1352,9076798001593970188423),(1353,120960776265873),(1355,68723839295520),(1357,108312969494662),(1358,56630687997977),(1360,3984965149812410785837),(1363,972895727079120967),(1365,58830852235332),(1366,7382483003),(1367,7305658333200229924999),(1369,50583642480708),(1373,2535576055185145854442073225543724),(1374,4990022472863264538348699038982152),(1378,307041169597790880169370075156),(1380,6308765718),(1382,8389451838),(1383,69823657410009289765077124),(1384,990904630581035153),(1385,936845491261546636),(1386,6308732987),(1387,16040730798),(1388,118761685459080),(1390,47833118318617),(1393,4362567728),(1394,807168341448901064183173906457),(1395,103909553512473),(1398,56629211316271),(1399,756683903913345044),(1400,17614360195764927892965315670062546948),(1402,382835107062530056),(1403,1819522976048488501),(1404,9150566960191495512184),(1405,68725651497020),(1406,88255422209552704338296836),(1408,66527366520877),(1410,309517956186227376959327993862),(1411,8191282194922742087814),(1412,8389451870),(1413,139104933036248),(1415,563010433540988976),(1416,67074571862063),(1417,563007134804246533),(1418,6912925758),(1419,135254360342681),(1420,67077457903663),(1421,1067410293070250052),(1424,6913015887),(1425,495453140528439343),(1426,1121531562515169449),(1427,118757524668551),(1428,118761685459092),(1429,990912328840544404),(1432,74357719601440902302277839),(1436,6308913231),(1438,10810269458237556883522),(1440,57179168251921),(1441,55531042127892),(1442,57179302469649),(1444,558512880086581315),(1445,59380540940324),(1446,52232909922324),(1447,13429788191944442880044),(1448,60480119382033),(1449,139102651064516),(1450,138554371571901),(1451,4094124070),(1452,1121518367771656385),(1453,990910679573217413),(1455,9076870068535266394247),(1456,139102718173331),(1460,67076786634805),(1464,16980582615),(1465,119688268305299409180672066),(1469,5839020054),(1470,122060556402769),(1471,88255274473445787856699396),(1475,68723436593188),(1476,135802438254779),(1477,35737685041172),(1480,4362567712),(1481,140752388202693),(1482,8707894651364618567821),(1483,139102651064453),(1484,136904768684225),(1488,9076798002144061571207),(1489,122060287901789),(1490,999917878962151559),(1492,1139528367697231896),(1493,16712007895),(1494,563017027993190445),(1495,71335183677961896652873934),(1499,6778675277),(1500,8389451841),(1502,1153042465383120991),(1503,68726255263797),(1505,122060489080974),(1507,59380540940373),(1508,990910679707459717),(1509,9076843046387410387110),(1513,66527702081584),(1514,112710277824657),(1515,1787965337627672585),(1517,16644374633),(1518,54432000286740),(1519,32039854985043497655459884),(1520,1031444175731146949),(1521,563017030610559046),(1522,47833453936665),(1523,963886879765110888),(1525,67102504287605068179652753),(1527,32946955232168386186657838),(1528,106115489062961),(1531,1139547059529613432),(1532,468429893161033796),(1534,161635055099923),(1535,20771378196851228172372755615792447532),(1540,119860794368133),(1544,901179),(1545,486445941139406933),(1547,57181517570110),(1548,2535563672459985595237813312790574),(1549,990909028627521669),(1550,8412404431376664789092),(1552,139105000063164),(1553,57179973738535),(1557,127008090284179),(1559,7382482966),(1560,382851053470777349),(1561,262472003526792244406432153644),(1562,544991085618315332),(1563,1067410293070004260),(1566,1116976830227726456),(1567,30830043577577798159613956),(1568,12876304794493026664514),(1570,1324114368895565830),(1571,60478978646078),(1572,1819512527802187820),(1575,6912647215),(1577,130306893258900),(1579,32039965719555534293139522),(1580,549710667369995814319500083332),(1583,67077457903695),(1584,125358352932996),(1586,106115624304689),(1589,6912983127),(1592,47832916992025),(1594,1315079681447600149),(1595,10810246937489835237385),(1596,8560176556096189923461),(1598,117108257128581),(1601,1135026966891733116),(1602,1035947774888738918),(1603,1472713363241877508),(1604,2150170654704944627616125928456236),(1606,120958896783493),(1607,1076480171736342663),(1609,1319612968828518444),(1610,68726725238869),(1613,8389492796),(1616,57181517570073),(1617,57181517570070),(1618,6912925718),(1623,6913040471),(1624,60480119504941),(1627,15089733919008555704326),(1629,47834259169287),(1630,113263389139078),(1632,105009199357977),(1633,262463237744553761984097738756),(1634,1026926276277772352),(1635,1044961022799651021),(1636,1842018981268160537),(1638,247613398103503846055725809668),(1639,120960709206224),(1640,14430150864),(1642,68725584339012),(1643,68726255476821),(1644,6912958551),(1645,382819713698390024),(1646,7382507579),(1647,8389042221),(1650,57180980633648),(1651,56630687834137),(1652,68726725271643),(1653,68726724976693),(1654,9335016377178527531072),(1655,119860593524904),(1656,7231862348606625349765),(1657,563009333223759925),(1658,2535563670948717649267781467062318),(1661,2028404388097684947838993942331398),(1662,14966120535),(1663,14905446628856040955950),(1664,10133970997),(1667,468430992873914404),(1670,56630687973383),(1673,9335034403677772824780),(1675,9076870067984168173734),(1676,792729751416569992),(1677,95669055668379),(1678,9335043388883439091857),(1679,68723839246356),(1682,1035947775090065607),(1683,454899300049502253),(1684,68725852823612),(1685,70126147164355526415679568),(1686,4362461216),(1687,1139536064413335652),(1689,468421095188398085),(1690,981899631557673105),(1691,1117010369560707136),(1693,7382507542),(1694,9335016377178527694912),(1695,990895283725615249),(1697,1153027620231037090),(1699,4362280977),(1706,122060287942864),(1707,2515291169097210935354792943665196),(1711,262472003489939295253937274900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693023 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd140078a57097d 0x1702007c02d0f1e 0x93c32c402d808a 0x19e2798ad0806b) (w 0x3c3cc87550825 0x13ac084406b8a0a 0x13ec194886281ff 0x262466e865919b2)) (q (w 0x1e3c13a87870f12 0x1e4c2e4862700d6 0x1ae007879900ae 0x1ac2a282f101fd) (w 0x1e6425882750f0e 0x3c180406b801e 0x3c035879a801f 0x16dc0fe8738801f))) (q (q (w 0x3c3c682890cc6 0x262407fc62500d7 0xc9c32e41098f1e 0x17a20c5c5c9027b) (w 0xbbc13982a50456 0x17a4116833e83fb 0x62c3c3423784e6 0x2c24202879b0212)) (q (w 0x33ba084c00f0f1a 0x290457d42438b76 0x3844d3426390fe 0x21d413f8798854b) (w 0x98a16bc00f0f1a 0x289400a43019066 0x1fc1808ad50c7a 0xf3410b85d10b9e)))) (q (q (q (w 0x4fa10bc0e110c2 0x196c148833917ae 0x384224862d0bf6 0x136459c84688523) (w 0x1ad40d1829110fe 0xbbc54786ef01c2 0xca451642919512 0xdb421d8ae48603)) (q (w 0x2a3c36b82910782 0xc04544804905de 0x1e6c3fd87868523 0x20d410b82e70522) (w 0x14b43c487550f2a 0x15c3cc800f0f1a 0x85e39c81090f26 0x196c2d484370861))) (q (q (w 0x198c31286510a3e 0x894520429180d6 0xbf218ac8eb0bda 0xc541e8843d0d36) (w 0xcb42e781f3192a 0x1e6c4118861079a 0x1e243ca87870522 0x2f9c3c685050726)) (q (w 0x11aa0f9c2e7001e 0x173c61f883b01be 0x20b4514862d008e 0x21bc4618ac90cba) (w 0x1e243ca8301064e 0x1e6a17ec00f0f1a 0x3fe411865b01fe 0x1894313806b0f35))))) (q (q (q (q (w 0xa460518290862b 0xf34107c20f1935 0x195c2e782910f36 0x7cc07f832d062a) (w 0x141410b82fd0f0e 0x1ce43c487950726 0x3c3c68bdb17ce 0x4243c980570f32)) (q (w 0x204081817881ff 0x2f9c3aa894483e7 0x3fc00780570f32 0x4243c9805717b6) (w 0x42611188d281ff 0xa2c03588b50f0d 0x16ec67788ef0c62 0x2f210bc6170a56))) (q (q (w 0x1e6c1ef82c7192a 0x3fc3c48795042e 0x1e345ed85a908fe 0x2f60e78057001e) (w 0xf7c16385d100fd 0x85e21c85e680ff 0xe8c1c880bd0acd 0x2f630b852b0aca)) (q (w 0xeec21e80610169 0x95c1308bdb076e 0x159c5af805703c6 0xf413285650722) (w 0x151c2a4836b006e 0x185c295800f017a 0x38440c816e807b 0x2d40b8844e816b)))) (q (q (q (w 0x1e545ed83cd00fe 0x1ce407080570f12 0xa7203fc00f0f1a 0x109466385db041a) (w 0x4b205ac4ad0a36 0x1e243ca807f079a 0x3fc39c80e1169a 0x18e405a800f0f1a)) (q (w 0x14ac23f80ff09ee 0x6bc1be407f807a 0x3842a3854906d6 0x16a426f85e6816b) (w 0x1e540708b4d016a 0x2d6007878d0f12 0x8342f385a90391 0x1c4c28d85db086e))) (q (q (w 0xa243c38b510e36 0x2f6c05a8739095a 0x3fc27b807f0f36 0x171c02b852b08fe) (w 0x249c378407f807a 0xea469d810d18b2 0xa2416f840f0f0e 0x185c2958755095a)) (q (w 0x2f6c11b40b58b8e 0x17cc08988b505a6 0x1e5419388151a76 0x2f602b8c110a56) (w 0x194431885d70485 0x28c331806b0cfe 0x2d439c80bd0f0e 0x3fc27b87550cf2)))))) (q (q (q (q (q (w 0xf42e386170a56 0xe8c350407f80fe 0x4a454d40b58c2e 0x16a40c985470a92) (w 0x176c16383a904d2 0x1e243ca8bdb0d42 0x21ac18f86170a56 0x2d402b879b0b8e)) (q (w 0xf407f84f7001e 0x71c272403d80fe 0x24c45778af501aa 0x1ac28f86311812) (w 0x1e3407f84f70cc6 0x2e5203fc739001e 0xc2c08181790492 0x1ce4007878d038e))) (q (q (w 0x239c16740b58f36 0x38466f832d0656 0x189c05a884b127e 0x1ce4380807f0f36) (w 0x1e5409281290256 0x3c3c6852b0aa2 0x17741de407f821a 0x1c841678bff0086)) (q (w 0x1bc430d40bd879a 0x124c05e879b11de 0x73c2b783910746 0x171c20d828b0526) (w 0x210c16082c5124a 0x1e1c1938d3b14d6 0x1d543ca810d00fe 0x154407f84f70f12)))) (q (q (q (w 0xf42b886170a56 0x1c0203fc00f0f1a 0xea41d186f10cfa 0xa2c0e788ef0ade) (w 0x29ac16082c50b8e 0xc9c30b852b1a76 0xe8c37840bd8f0e 0x12b424d8acf124e)) (q (w 0x14ac07f84f70eaa 0x15ba081c07f0c2e 0x64c16e826704be 0x1c6c38e83a90122) (w 0x13dc08187391a8e 0x1fc30b852b01fe 0x189461041038f0e 0xb9c4f789250b52))) (q (q (w 0x4b62968cfb0dce 0xdb438685b913dd 0x11ac35282e9059e 0x112c5bf87b51716) (w 0x11c0968003017e 0x2f408188ed051a 0x14b43c487950f36 0x1e3401e85710aa2)) (q (w 0x2f63c38327001e 0x17ec06a828b0311 0x21fc0d28449169a 0x106c17382eb0662) (w 0x12744808721124a 0x2f41ae83cd0c4e 0x1e243ca8787064e 0x1e342a880ff0a5a))))) (q (q (q (q (w 0x32540b640bd801e 0x1e243ca8a5b0b66 0x24941e6833508fe 0xa4c007878d0c4e) (w 0x106c149820f017a 0x189c49280ff10d6 0x1e24007878d079a 0x271435b41038f2a)) (q (w 0x11c0ec86a906c2 0x40a096c2bf0582 0x249420d812d051a 0x1e541e6862710d6) (w 0x154407f852d0f12 0x1502081c00f0f1a 0x2d3406a81bb0cc6 0x28c07f800f0f1a))) (q (q (w 0x726051818882e3 0x11ac41d80410e05 0x106c0b881c901aa 0x17cc2fc82950cb2) (w 0xf407f87950516 0x1e6c05e800f0f1a 0xe8c67741718206 0x1ac328876b0b76)) (q (w 0x185c29588ef0cc6 0x40c3cd80bd0146 0x5c60b882bf039e 0x2f40b886090b6d) (w 0x1a0b8c1030f36 0xf9c09641c981c2 0x24941d1841b19de 0xc54318876b0cb2)))) (q (q (q (w 0xa3447281cf00d6 0x1e54081879b02e2 0x154407f852d0f12 0x1ae05e800f0f1a) (w 0x198c144868b0e71 0x23fa081c00f0f1a 0x21e4582883906ea 0x4b666f86890f6a)) (q (w 0x4b439c80e111cd 0x2da4222844b162e 0xb1c66f86b50346 0x1e243ca81030f36) (w 0x9e2081c00f0f1a 0x281c1c883e100ca 0x16cc22284490946 0x71c38a80b4825b))) (q (q (w 0xb8c22d836705fe 0x10409685fb0516 0x3c3c6852b0eaa 0x40c03f84f7031e) (w 0x2f418f8653066a 0x68c35886bf0c2e 0x1e2416385b30d6a 0x1e6c07f86550ae2)) (q (w 0xcac1968795007a 0x2d62a8852d00d6 0x4b647f8cd517bd 0x19bc22582950bf5) (w 0x68c05a812d06ea 0xf3416385b30d6a 0x14b43c487950f36 0x1e3401e85710aa2))))))) (q (q (q (q (q (q (w 0x3fc3298655001e 0x2d6035832b065a 0x28c1a9825b111d 0x64c08180b50cc6) (w 0x154427b852d0eaa 0x1fc01e85710c2e 0x194c32a831f017a 0x1ac195832d01fe)) (q (w 0x1ae369880c807b 0x17ac2f382270d61 0x215c27e843b0de6 0x28e256851a80ff) (w 0x11fc3c4879500fd 0x1e1a03fc5c90af6 0xc9c136879b069e 0x151c2d48bd3192a))) (q (q (w 0x15ec1d8855b0a4a 0x12f4559836b0b26 0x3fc2618659063e 0x1724007878d0f32) (w 0x1e1a05ac03d0f26 0x98c1738337069a 0x179c136822714c6 0x196418f80b50bd6)) (q (w 0x1e5403f83c50986 0x3fc2e4857b0f12 0x1e3401e87930a5a 0x1494695407f801e) (w 0x23fc53c843906d6 0x15ec07f859300fe 0x1fe01e87930b92 0x12ac0f681ab0759)))) (q (q (q (w 0xc9c18840bd8c2a 0x1e1c3c9857b082a 0x1c4c69a410384ea 0x13dc27e84bb0a36) (w 0x89c35886f308fe 0x2d442f585e70e36 0x9d43c384ab0f2a 0x1fc255810316fa)) (q (w 0x17242bd80ff09ee 0x1e4a03fc03d0f26 0x84a081c32b07e2 0x4b62e483e51846) (w 0x104421d80b510ad 0x11fc3c48795025a 0x40c03f87930af6 0x17aa05ac0ff007a))) (q (q (w 0x12ac3c3826f16fa 0x15ec27b80b504ea 0x40c03f87930b92 0x339201ec0ff007a) (w 0x1e3a03fc4111272 0x3c3c6803d10ea 0x1e6413f878c816b 0xf43c7800f016a)) (q (w 0x15c1ee80bc807b 0xe8c2e48792816b 0x13c43cd849d034e 0xf427784e119de) (w 0x1f6a05ec2d70f1e 0x6340c9843502ae 0x1444281812b013a 0x71c541825881ff))))) (q (q (q (q (w 0xc6407f85430e02 0xac427784e119de 0xf426784f10f36 0x1ce443a878f066a) (w 0x3fe007878d0f32 0x3542a180410d95 0x40e007878d0f2a 0x1c020b8c5d510d5)) (q (w 0x2a0c12c81c70632 0x1e3c07f83a50357 0xac43cc810310ea 0x103405e8739066a) (w 0x1e6c27784e119de 0x133c007878d09e2 0xac40d540ff807a 0xcd401e84cf0e72))) (q (q (w 0x3fc5d2800f0f1a 0x21d43c785030206 0x1384677840d0f32 0x13c43cd82b109de) (w 0x2f439c803d099e 0x2f6007878d066a 0x2f402b8bb90f25 0x2f601e84f10f36)) (q (w 0x6e4224836d1679 0x5bc234846d0052 0x74452d40ff81c2 0x40e08982cb058a) (w 0x81c5ab8acd187d 0x40c39b86c705ee 0x9c4514890701be 0x14b43c4879501fe)))) (q (q (q (w 0x23ac3138643045a 0x3c3c6803d099e 0x18cc14c832e81ff 0x108a081c7390f0e) (w 0x1ad462787930932 0x1e243ca86cb0d12 0x1e3401e84cf0a5a 0x5be313840d001e)) (q (w 0x6ae47280471095 0xc7c0d381251279 0x40c176816f0356 0x8b407f8739095a) (w 0x190c3c788eb05ce 0x9d43cc862710ea 0x33bc20680bd0f0e 0x13c427784e10f36))) (q (q (w 0xf4267800f0f1a 0x2f633d81ba807b 0x133c278890b0f35 0x11aa07fc03d0f22) (w 0x40e2368b4d07fe 0x255c4f78c5f08c9 0x5be2d586270e42 0x13340db80251685)) (q (w 0x71e29a853d0bea 0x12f40c5c18b05f9 0xf43c883171566 0xc020e8c00f0f1a) (w 0x78e2d68bef10ae 0x78c4f78c93038d 0xe4446f41e38b02 0x71c2928c770aca)))))) (q (q (q (q (q (w 0x1adc03541c78a6a 0x185c0e385ad0bba 0xc8c41f85c70f26 0x1e540f1862f19ba) (w 0x3c3c6847f0f12 0x1ae01e87910b02 0x9cc60987d90bd9 0x62a0e3c5810b5e)) (q (w 0x7440e3806b11fe 0x5bc30c8595062e 0x1e3401e87910b02 0x1ae3ca8789001e) (w 0xc5c2e788ff0279 0x3c01e87910b02 0x2acc25e8656827b 0x17ac1378bef0c5a))) (q (q (w 0x17020b7ccdd0bce 0x844298afd01b6 0x1a7c29289c10a6a 0x185c36986d90aca) (w 0x171c2e48793101a 0xedc022839102de 0x1e343c48795077e 0x1e442c0847f001e)) (q (w 0x1414051416f807a 0x4f40b7843701fe 0x3c30c8595062e 0x1ac39c803d0f22) (w 0x6bc17f825880d7 0xa2439c40a381aa 0x28c1ec80e10f36 0x14d429e85f51686)))) (q (q (q (w 0x1604007878d062e 0x1ac3c3803d0f22 0x16ac248879a801f 0x1ac3c3800f0b52) (w 0x1c2007c03d0f22 0x16445d5406b81c6 0x3c3cc803d00ae 0x17bc58d864e801f)) (q (w 0x8b4550403d8c4a 0x3c16b878e80e3 0x23c2051c27b001f 0x217c00740ff8a0e) (w 0x5be44c800e827b 0x1da40b7418b8efe 0x2aac546849e82df 0xdcc26681b50b4e))) (q (q (w 0x3c0068898838f 0x1d9402b8c8483a3 0x7b62128b3083c7 0x282109c1bf04b1) (w 0x15c30c84610aee 0x284312883e8143 0x10bc67387e7064e 0x186429f846103a2)) (q (w 0xc6c41540a180ae 0x14fc69780a11752 0x88e3248ba88143 0x178c3a280770e9d) (w 0x88c274864d0c0e 0x13dc50842238142 0xdcc278803d10de 0x74421785830fce))))) (q (q (q (q (w 0x21bc1188bbc844f 0x13c432686250c62 0x52408b88410e4a 0x34bc5fb84b9044e) (w 0x88c097861f085e 0x1c92050c1d10142 0x88e6a3805980b2 0x10bc0a486491752)) (q (w 0x18c42e1422783a2 0x40c1ab80d51a26 0x196443785cf09ee 0x1c9c2788a93007a) (w 0x3445d484b91a8e 0x10bc19385830c72 0xdcc3fc8bf703a2 0x89c3248d2f0fce))) (q (q (w 0x28637080a10cbe 0x282081c53f0f85 0x40c21740a1855e 0xdbc657880e8207) (w 0x1fda113c53f100e 0x1d1402b865f030e 0x89c3fa842d0ffa 0x89e0e881030142)) (q (w 0x197c21681870e89 0x61e5fb805708c2 0x61c118c3271629 0x34bc5fb805708c2) (w 0x2840e88103044e 0x246434281c68207 0x149c1f18373142a 0x18bc5784187851a)))) (q (q (q (w 0x6d41938a290982 0x349c0688d070d0a 0xa3457685270ff2 0x160c0c381d11a7a) (w 0x1d0467f8692830f 0x3444258a290cea 0xddc19381c78ff2 0x74469e8aed030e)) (q (w 0x160c146852707c6 0xdcc04787e6830f 0x181c44a422786d6 0x1f9c07d881f0966) (w 0x1fe4153885305ce 0x163c0fc42438b52 0x22ec22b826d0dca 0x92630c84b3112a))) (q (q (w 0x1a2435a8321000d 0xa8c0e782490fce 0x6d412180d51192 0x21246838685035e) (w 0xf8c0c38745044e 0x3442a8852715da 0x34f4050828d1a4e 0x1fe40f581d10b06)) (q (w 0x12c46f41878206 0xc9400342438086 0x36c4768243187e 0x160c69e80d100d6) (w 0x30dc327400783a2 0xb3a035c2e70546 0xc9c31782450356 0x74429785fb1176)))))))) (q (q (q (q (q (q (q (w 0x30fa121c7f9051a 0x34419389ef0356 0x2a1a124c1d11a7a 0x161468005017e) (w 0x90c00281b50491 0x1b94161806b11a6 0x2254303844508ae 0x1c3f384e90966)) (q (w 0x89c3fc8d2701aa 0x7442c18d3d0e8a 0x46423b4005851a 0x1e27884b301f6) (w 0x136447f86ef151d 0x112429a83f30db6 0x1f9c5a1846d0bea 0xa9c17382e9000e))) (q (q (w 0x3443a28227000a 0x2841468d270c72 0x7ac0e885831a7a 0x160c387f90206) (w 0x189432785a913dd 0x6ac167824f102a 0xba4278832711da 0x34f41468d2705ce)) (q (w 0x1e3fc81d10b06 0xc9c12281ab038d 0xa9c06e88ed1176 0xa340c38005000e) (w 0x7ac2c181d11a7a 0x2282002c0a10206 0x1dc1b7825513a2 0x40c0f580050292)))) (q (q (q (w 0x1e00780058142 0x70437f87151751 0x1ae173836f0542 0x1dc2c4823b067e) (w 0x2860e8814919da 0x3c0508c1704a9 0x5246768327000e 0x31e431d40a183a2)) (q (w 0x16241b786ff0382 0x9b419d8b1504aa 0x3c2c280770142 0x7440a48ced000e) (w 0x8ec03583408143 0x52467680770b12 0xc9c676406b83a2 0x95458a81d10292))) (q (q (w 0x3c2c280a100d6 0x1c4423d406b800e 0xd619680348143 0x2fe1ee83d70885) (w 0xbec2e984fb0831 0x4662e488e28207 0x9040a4c1bd001d 0xedc00f802c830f)) (q (w 0x11c072402d877e 0x17cc2f888b508d6 0x19a2072cd3b102a 0x31120dac10f0226) (w 0x6d449f8af50086 0x10e4c0869d0d4e 0x6f61968cdf1891 0x3a0e3c28d0085))))) (q (q (q (q (w 0x34340d1407d80fa 0x1e5c36f852f1282 0x2da446988cf1166 0x111c17886270c22) (w 0x1ed429d80db01c6 0x19c400240db85e2 0x1632f800f0342 0x10b43a283130221)) (q (w 0x1402b87f70c32 0x4460df800e800b 0x3a0dfc1ff001d 0x3e400741ff8426) (w 0x84e03a800e81f3 0x163400742278296 0x77e0ef800e8477 0x1dd20e0c1c1001d))) (q (q (w 0xa640c0416582ca 0x155420e40ed81da 0x606007812f0ede 0x5a120c90b100d) (w 0x1f8203ac9b900ea 0x3a121c121024e 0x77400741f583ea 0x8e011800e83bb)) (q (w 0x3a0ffc0fd03fd 0xbc00b4245964a 0x1ba017cb27029a 0x1994097805702ca) (w 0x4403a406f801e 0x12bc02b812515b2 0x15c090801080eb 0x1d40074011895e)))) (q (q (q (w 0x5c3a9800e80eb 0x3ec091c11f0246 0x168a0b2c4b51236 0x7ec00740fb81f6) (w 0x92621488e483f7 0x1fda12bc2c91559 0x1614407425b80ae 0x21d4392425f8af6)) (q (w 0x8a130c7270e62 0x157c09d402385fe 0xdb436f86cb17ae 0x11b45a68b210896) (w 0x98e2c28bdd08d2 0x66a0fcc1f9001d 0x10145a442658d32 0x9d6202855884cf))) (q (q (w 0x75213dc50b1749 0x2c02f41d5820a 0x17e2ea8b228017 0x61213fc00d0dd9) (w 0x174400a40998132 0x6163138b10802b 0x109a081c39d0205 0x15f41b842898b62)) (q (w 0xa6604e85d88523 0x3a066c35f0199 0xa0c00742818502 0xa1e143800e8507) (w 0x3a14ec589001d 0x9f400741e783ce 0x7be0f7800e84fb 0x3a03dc07b001d)))))) (q (q (q (q (q (w 0x1cc007407980f2 0x76e0ed800e80e7 0x3a0e1c1c3001d 0x7dc00741f183e2) (w 0x7de0248480801f 0x1ca2158c1c10a95 0x16c3f9400b8016 0x1ae23f806a80b7)) (q (w 0x12c1cb83fb187d 0x4ec01082a88587 0x6d40ad42d381ba 0xa0c03c80ba85af) (w 0x15c40540838106 0x2540c842dd9026 0x1d2403787bc8323 0xc0dc406f80ae))) (q (q (w 0x19dc339811d0d3a 0xaa467f82e905de 0x72416081d7054e 0x12520e4c28d057e) (w 0xe4433542df88a6 0x11ec3008445042a 0xb7c3fe83d301aa 0x14ac259874f09ce)) (q (w 0x12c42c285710702 0x152c0e081af10f2 0x282c1c085710a56 0x1ff2171c4b10b0a) (w 0x261217bc525135a 0x26b217ec7311356 0xf4c5d783018a4a 0xb7c3fe880f07ae)))) (q (q (q (w 0x12c420484e70702 0xe0416f82f68617 0x27d217bc4b109ce 0xbdc2a681ef0292) (w 0x10241c0880f0efe 0x329217bc30b0962 0x21441a681670fae 0x1dfc2a681ef0292)) (q (w 0x203c204850f0616 0x139c1c082df0ffa 0x203c18084b105ee 0x139c1c082df0ffa) (w 0x33f40c742f78962 0x31c062877f10a2 0x16fc00b845708f6 0x2ec205807900e6))) (q (q (w 0xb7c3fe82870882 0x31625884e70702 0xe0427382f70815 0xbde3af82fc818f) (w 0x1d3c17183d7018e 0x1ff440783970966 0x12c4273838105be 0x203c1cb82fc818f)) (q (w 0x31c2dd8529018a 0xe0416f87fd05c6 0x203c259874f09ce 0x1b441e140c58962) (w 0x1d3c04382fc818f 0x203c25982e3072e 0x139c1c082df0ffa 0xe5c17b840b0962))))) (q (q (q (q (w 0x1ff4259874f101e 0xb8c273838105be 0x85a17bc3d70962 0x14dc05042178b96) (w 0x28631488cf0382 0x33cc173853702f1 0x117c10b8c570c8a 0x1f0c05087df1026)) (q (w 0x2b4a050c4b11036 0x14a405042fd84fa 0xf9c17b85a90b76 0xe04258880f05c6) (w 0x5e2050c0c509ce 0x6bc43c80d50ec6 0xac42a585bb0a52 0xe041e9829d175e))) (q (q (w 0x28429583d709ce 0x31664d87fe8143 0x45c3358557127d 0x14144d242e38bea) (w 0x16e43a805a85ef 0xc06295829d0a91 0x1d0a185c07b18f9 0x6e218ac75100ee)) (q (w 0xa3c5c382a7004a 0x6e634f86b105da 0x1ef2147c2ef125d 0x8ec4ad40ad815a) (w 0xb8611d82e0862f 0xa7429581c3128d 0xc861c389788637 0xc42191c4830935)))) (q (q (q (w 0xad2197c893154e 0x7940fd40fd81fa 0x36c20241e5837e 0x55c1d5801681b7) (w 0xad60c7819302aa 0x33ea19bc39f10d5 0xcfc5138aed0492 0x926192828d0356)) (q (w 0x9e014802710f1 0x2f7a192c2ed0d21 0x3b400b433b97c6 0x7c6109807b03e2) (w 0x5c21a2c21d0469 0x3e40df41718652 0x13e0ed804f043e 0x1eda194c1d10f75))) (q (q (w 0x5240fa416f82de 0x3e027800e869f 0x16f4027c1490a91 0x84c03d80168293) (w 0x8cc11c81be86af 0xd6e33a89e28473 0x169215dc2bb07a1 0x1f641df435f844a)) (q (w 0x11b423580210892 0x344071802710f2 0x344514835a81c7 0x260416b869c86b7) (w 0x20403c80b285af 0xd8601588108167 0x2c8410b863d17b9 0xd8e30781ba842f))))))) (q (q (q (q (q (q (w 0x2e404380930031 0x10fc00c40938f02 0xd9e04980b98882 0x20d414680d105ad) (w 0x1a44ee42d79232 0xdc603c801680d3 0x36606880d90271 0x2f21bec37917f1)) (q (w 0x153c2a4836b0c1a 0xa1c1a640bd8b52 0x2f617380bc870f 0xd561aa80a31a85) (w 0x21e419282f502b9 0xdcc1ec415d8f6a 0x47e08f83568727 0x154a091c123028d))) (q (q (w 0x19b421c86a907b6 0x29dc2258bb7118e 0xa344ff880908d6 0x38c16b439d902e) (w 0x1614473839d0a5a 0xb5e3a886dd102e 0x152c01d84010ad9 0x14ac14e81c10a92)) (q (w 0x5fe135817e873b 0x21604282830175 0x77c039812b155d 0xe6403242838752) (w 0x17c465d82ce874b 0x6c4d9811b19d6 0x355a00dc2f10b56 0x219c64a411b9342)))) (q (q (q (w 0xadc01d43ab99aa 0xf063818486875b 0xf021e2c26b1179 0x8b431f43c185fe) (w 0x1cc1b8422d8c86 0xdc603d88b880e7 0xf661ab88b9002d 0x29121edca1b127d)) (q (w 0x3dc00b43dd820a 0x21e436287b487c3 0x167c2cd881487c7 0xfc663285ea87cb) (w 0xfde196824f0cb9 0xfc618f865507e1 0x67632b819d0cb9 0x179a1fdc69b07a1))) (q (q (w 0x182432743ff8b9e 0x102611d861c8807 0x5a205c50b1285 0x14141b2440f82aa) (w 0x2ee43914411801a 0x133c5b880130822 0xc9c680832e8823 0x2ee448687488827)) (q (w 0x49c1f0441780ae 0x441ab814b029a 0x2dc400984ab082e 0x2dc400940118822) (w 0x2d843718016829b 0x1fc42528453172e 0x104c40743e18022 0x12941f0841184be))))) (q (q (q (q (w 0x254a1f0c0110fe2 0xcd426786670612 0xbc43f884a50e9e 0xc2600883e11036) (w 0x2cc533831d002d 0xa6604b82990167 0x55c0858083043d 0xc1c68e817702aa)) (q (w 0xa6400c808705fa 0x20e00688dd0ebe 0x1c641b38081002d 0x21c00c410b80e6) (w 0x1cc3af810b0176 0x1cc428280828177 0xc243a7845f054a 0x2ca085c011099e))) (q (q (w 0x21410f40b38a0a 0x5dc0aa815700e6 0x25c1838019010e 0xa0c3af80b3012a) (w 0x1cc2042c00d11ba 0x2160428087854a 0x1d3c18484cf0216 0x243418440958022)) (q (w 0x4404a881b0e9e 0x249c2fe80528023 0x25dc4de409588b2 0x25e00684ad034e) (w 0x912008c4cf0022 0x9f468c40b38c2a 0xef4036896c8217 0xa6014837e84fb)))) (q (q (q (w 0x185c504831b002d 0x1e410d429988a6 0xa960068c1b0102 0x2822184c30f1a7d) (w 0x374154430f8c2e 0xd1a014c37f0052 0x34921a3c4ff0a06 0xf2430b8a3d00a6)) (q (w 0xb7c06783811742 0x129422983dd08ee 0x16ac1ff8c5686cf 0x21ec0ea861a86ff) (w 0x12ec25e8989101e 0x75600684a508a6 0x34921e4c4a51791 0x186c5338a3d012a))) (q (q (w 0x7541bf83e70792 0x117c31387df1026 0x133c252851b086e 0x443e1818b1036) (w 0xd9c4038897001a 0x141425284cf0a36 0x7565738c8c812b 0x17242f3863d1069)) (q (w 0x1f0c0c5881b06ff 0x15ac50d88d08793 0xa3420683a316e6 0x2aec2f343dd8c2e) (w 0x190415c82ed05ea 0x564168854f0b52 0x14ac14e83dd03aa 0x740e183c9101e)))))) (q (q (q (q (q (w 0x189c3ef8813099e 0x443e1818b1036 0x22ba0eac0950fe2 0x2c1a1e4c52b07a6) (w 0x55417bc2f70612 0xf2410a83a9002e 0x185c295829d0793 0x754533837f101e)) (q (w 0x1f0c0c5881b099e 0x3404a87f10022 0x63c00e840e83ab 0x4e4141810d1436) (w 0x1a6c584819b101e 0x2dcc1e88857050a 0x10dc21e84390e62 0x204c267847f03aa))) (q (q (w 0x134c26880e10fbe 0x62c40d80950fe2 0x63e00680110f86 0x2fc22182d10331) (w 0x56410d81768333 0x6643af808100f2 0xd3203cc00d0386 0x214410f82e70146)) (q (w 0x14542d485bf0c82 0x55c0ac8cbd05a2 0x124c17b800d0012 0xf7410a80790a36) (w 0x206c31387df1026 0x185c2b880950fe2 0x1f0c0c5825f0a56 0x240c784cf0022)))) (q (q (q (w 0xf2203cc00d003a 0x185c295807914ce 0x1f0c0c584cf04be 0x63c2b880950022) (w 0x1fc203cc00d0e9e 0x206c40380818726 0x1e400887c30316 0x236203cc505012a)) (q (w 0xe5427e409586ea 0x12941b3851a82ef 0xd341d980b6831f 0x2de0068917050a) (w 0x65a0ccc98f00f1 0x1e425580130942 0x12ac05941978022 0x7541c987ba83ab))) (q (q (w 0x3426783650f6e 0x440cc81970a0a 0x1e6594801180f2 0x3dc61e8243044d) (w 0x1d400884ad00f2 0x308c07440118022 0xca03ac32d049a 0x1ad2019c00d1a36)) (q (w 0xd6a03cc2ed05ea 0x3a61938a6b0226 0x441208347031d 0x63e275818b1036) (w 0x26040cd86990d45 0xa3407082d30272 0x43c2cb83ea832f 0x38447381970333))))) (q (q (q (q (w 0x1b40cc813a832f 0x38448588e7032e 0x1f7c3e1818b1036 0x63c3f8874f0022) (w 0x3410f418f8f86 0x6660068850832f 0xc1a10dc00d1205 0x340bd421f801a)) (q (w 0x89e006847082f7 0xaca120c00d1245 0x344e64243801a 0xace006861a849b) (w 0x26f2168c00d17d5 0x3405742d3801a 0xa160068284815f 0x3ea083c00d020d))) (q (q (w 0x3415a40fb801a 0xbde0068354856b 0x1042006c00d001d 0xd1c0678ba10c2e) (w 0x1fc422984a50efa 0x21a007c4f1031e 0x1d3c28280850106 0x20e0c7845f09e2)) (q (w 0x3184668400f801e 0x1fc2042cb9716a6 0x3e00780850106 0x11da041c8f30fe1) (w 0x114c0c782f10eee 0x206c04184eb094a 0x1d3c0c78011001e 0x20e0cc8350801f)))) (q (q (q (w 0x52c0a380eb06ad 0x51413d8c3c810b 0x12b404b81251042 0xc741ab4087801e) (w 0x14140d380870072 0xd3201cc00f024a 0x2082043c2b50502 0x3c04b81a70746)) (q (w 0xa04041400f8072 0x12ac00740398436 0x5c08283208107 0x20c30a8b0a812f) (w 0x242c3dd40cf801e 0x4c059898f116e 0x3c0088083019e 0x347c1258748801f))) (q (q (w 0x97c65140119772 0x1ff4041c117101e 0x78447b40b3801e 0x85420385db04d2) (w 0x2192067c1ed0402 0x77c0ee87e10482 0xc6c21284210ad2 0x14c5f040eb853a)) (q (w 0x147c06780eb0bfa 0x3ae14e852b001e 0x66412081911061 0x41611e817502e6) (w 0x175c0cb8c53009d 0x1d941d3809d086a 0x5540ab8159002e 0x11bc0758517020a))))))))) (q (q (q (q (q (q (q (q (w 0x284465882508e6 0x62c295831b053a 0xe405782f6809f 0x6640c88196813b) (w 0x14c0ac83090c6a 0x20944c187650886 0xc7c24483528143 0x26ac4ee40eb9046)) (q (w 0x13e44a841058e62 0x4141f7837718ae 0x1f7c409800f0ffa 0x1ff420f80b30aa2) (w 0x11540504105801e 0x13dc28f80b90882 0x62c40d80ff01d6 0x2445e140a1850e))) (q (q (w 0x3ae43282db0176 0x3ac05b816705a1 0x2842878517050a 0x201c44b8105050e) (w 0x12e422f80b3009e 0x13e007874f099e 0x110c64784210ad1 0x14ac1ea8cc7017e)) (q (w 0x146c27b82188143 0x73400b81170142 0x17f406740a18b42 0x14044a7845500a6) (w 0x77c05082870176 0x734295829d002e 0x62c26785a10166 0x1fc2029c00f0ffa)))) (q (q (q (w 0x1ff408b8053075e 0x5545ea4053801e 0x28605d876501e6 0xf5c22a838d08e9) (w 0xa1c1528a930142 0x201c267845f020a 0x14c4038081112e 0x62c40d874f009e)) (q (w 0x310426a404f8f86 0x31ac43684bd09f6 0x101440987df072e 0x224407825f0ffa) (w 0x14e00787fd1036 0x12f462b83f3119d 0x21c431388130fbe 0x2812040c04f00a6))) (q (q (w 0x199c267808108be 0x3c17883350c72 0x13e02780530e9e 0x13c2e784fb10c1) (w 0x13e00787fd00a6 0x14e40d818b0f85 0x1d3c40d80890105 0x862040c00f0ffa)) (q (w 0x2263fe829d022e 0x204313804f0c85 0x13ec5ef8c708143 0x1f7c04480b385ea) (w 0x3c40787fd1026 0x284040874f100e 0x204313804f1212 0x204313804f0772))))) (q (q (q (q (w 0x1d3c08b86968113 0x22600787fd0112 0x2cc503843b149d 0xbb427d84f9189e) (w 0x1f7c635825f1166 0x1d3c00787fd1026 0x20402780890aa2 0x2062d48300809f)) (q (w 0x17b42e880a51499 0x2260d885330bce 0xad2050c281032d 0x259448d40a58332) (w 0x61a059c30b0966 0x2bc0cc834902c2 0xd3a057c193031a 0x90404381990692))) (q (q (w 0x5f202ac0550136 0xc7c0cc8239053a 0x50402a8193015e 0x267202ac0f7187a) (w 0x21e0df81f5053a 0x5e404582810065 0x21c14380a30696 0x1540a189650386)) (q (w 0x143c28989d906ae 0x189c04e800f0ffa 0x1f0c0c5881b009e 0x2141b889648067) (w 0xe4c4034055809e 0x13c05987f10066 0x1543e1818b1036 0x148c0cf8af88067)))) (q (q (q (w 0x2594357405587fa 0x1c5b085a106ae 0xcd400780550cce 0x23c27584b30066) (w 0x36c3f84055809e 0x1ff440987df00aa 0x13c0078033025e 0x13e2bd8ca08067)) (q (w 0xcda02ac42d0e89 0x22e1cb80878b92 0x4a002c0050ffd 0x13c015408f8a7e) (w 0xcc002801300ae 0x8ec0034005801e 0x2ea425b865f0c46 0x4c002808f0057))) (q (q (w 0x22a002c033001e 0x2d643dc87bd0af6 0x12c40028057001e 0x272047c4eb0066) (w 0x3c3dc809b8cca 0x26c3de409d8066 0x199417b40af80ae 0x27447e80ae8167)) (q (w 0x23e04784f70066 0x18040d68b5b18c1 0x12c433285231316 0x12c4332813d09d6) (w 0x23c07d873c815f 0x1fda047c033015e 0xcc02b800f1772 0x2be0478add000a)))))) (q (q (q (q (q (w 0x59402b8bb90e91 0x14019808f015e 0x1edc04d8032811f 0x330405940af811e) (w 0x2a7402b806f0f7a 0x1be057809d0066 0x21409180f71269 0xcc04d873d096e)) (q (w 0x15c008406f80de 0x23c002806f0066 0x1faa007c00f085a 0x23c01980571772) (w 0x2434008c00500de 0x36a047c00500de 0x2ee402b880b01a2 0x1bc007808f0022))) (q (q (w 0x326a002c033000a 0x3e3a487470102 0x1aa410381d916ad 0x43c361866d05f2) (w 0x8a4068815b036a 0xce16783da8023 0x189c176803500f2 0xaa453b82290022)) (q (w 0x46068828d11ce 0xce06880330d69 0x1be146824f00e9 0x35c578822b1461) (w 0xa3446982a7004a 0xf8a03ac0d1000a 0x3044146857d01a6 0xa2040c0050b92)))) (q (q (q (w 0x16ac31e8b4104c6 0x2c24163819b0e5e 0x34406c80810c4e 0x1a6435a86cd00ea) (w 0x34c2e48c110d72 0x1f44002828d0afa 0xa3406980d10d6a 0x1724608857d09da)) (q (w 0x8945074029800a 0x23e12a88108103 0x136c08b889f0709 0x125c19d409d851a) (w 0x19ac1b48b21089a 0x161408b8c7105c6 0x24fa057c397000a 0x258c08681390ef2))) (q (q (w 0x204403786170a0a 0x161444f894b03a2 0x253c04f40b3800a 0x744408887b199e) (w 0x27e21b8453094a 0xb2401940b38166 0x34b45c8835b06be 0x142c2889f1296)) (q (w 0x3342059c0b3015a 0x2ce05980b7886e 0xcac09b808910f1 0xe4461a82c1077a) (w 0x258c29c8809021a 0x185c61585050532 0x161414681d11022 0x27c05684a5000a))))) (q (q (q (q (w 0x4d44254089815a 0xdac3da83bf0672 0x16143be8b5301aa 0xff4641409f800a) (w 0x27c3338cd10e66 0xcd425280050c32 0x2cc04480b7032a 0x71c00888348113)) (q (w 0x27e0b7801181c2 0x252c04f80110fe5 0x252c07440118112 0x27a008c0110167) (w 0x142c2816f01c6 0x185c28282d6813f 0x1404f88110fe6 0x308c21c849e813f))) (q (q (w 0x10c47284cd06fa 0x239c19c82ef0066 0x1614146883501c6 0x10e002823f01c2) (w 0x1fca05bc19500b2 0x4404f80b70086 0x1ee2008c0d10112 0x137a021c3130166)) (q (w 0xae403783f70c5a 0x11c51486e700df 0x22d41938a6b0a5a 0x142c2828d000e) (w 0x1ffc18987b90f96 0x7443df40118022 0x167c2cd8817102a 0x22618987b8808f)))) (q (q (q (w 0xca008c0470021 0x227c4a580350536 0x66a04fc627092e 0xcc34c802700d2) (w 0x161419288e70d72 0x14313803519be 0x12c03282648067 0x24fc1608c3f037a)) (q (w 0xcc06e80d70262 0xa342c28627006a 0x1ba44304033800a 0xa242ef86bb02c6) (w 0x2a5c0c288b30d9e 0xbc457b88cf11f6 0xca032c627092e 0x27c00840338ac6))) (q (q (w 0x344019406981a2 0x9e2034c01100d2 0x10f427e86f70d82 0x292c50f88cf10c2) (w 0x81410483cf0b36 0x1a42cc859f0796 0x4600285850022 0x1ed412b80d90d69)) (q (w 0x104c01440698b92 0x27e25280050b0a 0x27c101808100e9 0x1d62e480050b0a) (w 0x10e421d83f51125 0x1614096832d0572 0x1fcc111816e813f 0x1ed404080688167))))))) (q (q (q (q (q (q (w 0x27c03a80b301c2 0x1a62e480050b0a 0x144c885870555 0x13ac1a38d5480eb) (w 0x1d406a877d1012 0x32c45808081086e 0x12942e480050b0a 0x1a402187fe8167)) (q (w 0x440028585147e 0x1a60b787f28087 0x2054188862d02ed 0x1be405bc5c9064e) (w 0x33740ce86b90177 0x27c2e485850052 0x29ac01440bf800a 0x1fca05fc0bf0262))) (q (q (w 0x1d4070805980b2 0x32c404080b3087a 0x17240028585017e 0x161405b819c80eb) (w 0x1466e86b90df2 0x1cd41e140b38b92 0x35c09b86750736 0x1b3c05980e101ba)) (q (w 0x1466e85850d72 0x9cc45d40b38b92 0xc4c3dc80b30102 0x28fc04f80750ffe) (w 0x442e480050b0a 0x2243ff40438086 0x1ed4178802880eb 0xa2040c627092e)))) (q (q (q (w 0x125c04080e100ca 0x5c405940658c4e 0xa40328627092e 0x161451f8627092e) (w 0xa60088043000a 0xaf46688af50fd9 0x19642ae8437076a 0x16743fc8a4b0d1a)) (q (w 0x44014859f0b36 0x136c008c0050b0a 0xa6002801106b2 0x2982021c0a30141) (w 0x1961e383cf09ae 0x1a3408b8b7b015d 0x66a040c005072e 0xef41d2843b07f6))) (q (q (w 0xcb409b8c3f0586 0x31c404e8697127e 0x35c06e8585022e 0x1420f826704ea) (w 0x226008802915ba 0x25f465b8133018d 0xe5c2e48caf022a 0x4402482670112)) (q (w 0xa406e80050b0a 0x294c019809c8113 0x19a2019c0050b0a 0x1bac39682db0082) (w 0x19421e84cf05ce 0x292c3f68a6114aa 0x35c06e80490066 0x142c28a530c72))))) (q (q (q (q (w 0x20401480110112 0x1cb2008c0110112 0x1d42014ca4b087a 0x2d6c159403383a2) (w 0x141427584a508a6 0x408e8c448093 0x1d0c1c9815d0006 0xa343a287490092)) (q (w 0x1ed403c86ab0d0e 0x189c01a80110e96 0xeea001c0110066 0x842fd8c45090a) (w 0x5740d18001004e 0x1e43558879051a 0x195416040658f6a 0x194445821d046a))) (q (q (w 0x7dc3da803500f2 0x2060028627051a 0x142c280d10006 0xe00880330e96) (w 0x3e46981af001d 0x118c43f88ff0199 0x1d0c5b483cd0892 0xbb403c80490346)) (q (w 0x1d2c2c280d1001e 0x1d2401a84970006 0xcc00287450c4e 0x1243a140898022) (w 0x1d143a480890726 0x33d2044c0110066 0x17ec00f844d0162 0x1e434181a301ce)))) (q (q (q (w 0x1aa45fe800f05da 0xc3a580d10372 0xa3424b841f10ea 0x142c28089006a) (w 0x3e00880330c4e 0x2a040138c330689 0xbb415180790a7a 0x3c52b85ab1216)) (q (w 0xc3a580d1006a 0x2240198627092e 0xe00880050b0a 0x1ed406084c502a1) (w 0xba40af8a890d52 0x6ac03782cf03b2 0xa3445a8327051e 0x10ec01686fc801f))) (q (q (w 0x23fc3a6885709fa 0x3e068800e803f 0xc39e874b0b0a 0xb62016c0050022) (w 0x152c2d4840112ae 0x1d1c295829d0602 0x9240d780250036 0x1d2c0688d1f0e7e)) (q (w 0x1af43a882f10e92 0x44001873d005a 0x1ae405d88928007 0xa34576832703fa) (w 0xcc39e8cdd0e96 0x4400285c90b0a 0x4a404b401b8006 0x9625283230256)))))) (q (q (q (q (q (w 0x1a246af82170f69 0x13b435a80250e86 0x154414680d31822 0x125c58484f70e5e) (w 0x1d1c566831f0c4e 0x1d2c06882c70b56 0x143a285c90b0a 0x6e001801b0022)) (q (w 0xc541cb8585010d 0x14008800312c2 0x18b427e40038036 0xbbc0848ae28023) (w 0x40c148845c8037 0x15f466c839707be 0x2a4400b4025800a 0x114c5f08a450816))) (q (q (w 0x21d403b8068805b 0x112c061403380ea 0x18e03187b880df 0xf6203cc0fb0005) (w 0x21e0428121024e 0x18a044c5850009 0x3a04bc00500f2 0x3e04b80890ff2)) (q (w 0x22625680870005 0x32a007c003001e 0x3c23f8bbf06de 0xa8c58980e6812f) (w 0x1aa43408bfd0102 0xbb42e886b10ce6 0x16ac66f8c9b058e 0x1fb44f5809700d2)))) (q (q (q (w 0x4bc06880790fd2 0x14007800310ea 0x32448d80028103 0xc18d84b3012f) (w 0xd74065409d8102 0x11fc04e832706de 0x9c666409f801e 0x2c413089dd074a)) (q (w 0x34430c806100fa 0x21d4313847f0006 0x212a013c0050b0a 0x9c0a1810d091e) (w 0x161403281f701aa 0xd40dc86a917fa 0x27c034862719be 0x14b414e809d0fda))) (q (q (w 0xc43a80d10102 0x25a013c005001e 0x9c0c184b30616 0xc002800f08fe) (w 0x32a013c551001f 0x9201ac00500d6 0x3c43a8cdf0fda 0x1403c80d1006a)) (q (w 0x134c268816c801f 0x189c0688643004b 0x1f9c3fc832705e2 0x3c031800f00f2) (w 0x2b1201ac00500f2 0x18b453c86b50d12 0x224c66e85ef0be2 0x1fe406885c9107e))))) (q (q (q (q (w 0xa34078801b006a 0x9c19381ab0fee 0x6e03c800f0fce 0x3c400d85750391) (w 0x1fe43f38003025e 0x3c193828d0fee 0x18c002802700f2 0x1603c8005001e)) (q (w 0xe00280890005 0x62002c41b1abd 0x178a007c2d500ce 0x4040e0871109d2) (w 0x6e001870b0006 0x9e0cb80030789 0xd600185310ffd 0x1a54047829d0541))) (q (q (w 0x1d4401a811708fe 0x7041fc40358036 0xd600180350f8a 0xc9c69d810d065d) (w 0x68401a40618b92 0xc29840358006 0x10ec25d885680cb 0xabc1b1830480cf)) (q (w 0xb203cc0030a6e 0x14dc38781bb0c06 0xc07a88dd09ea 0xd4170881a805b) (w 0xc0e0802c80fb 0xc03e82af00fa 0x9340398098805b 0x1e44328227001e)))) (q (q (q (w 0x70400184e9055e 0x14ac14e86790562 0x210439885370006 0x1d3c04181170006) (w 0x206c01687fd0036 0x62c01a87c3006a 0x68400980351036 0x9dc3a2400f8006)) (q (w 0x133c083401b8006 0x171429488eb041a 0xc0415885a90802 0x2b343a4852b053a) (w 0x18e407d873d064e 0xfe400181c1001e 0x152a016c0030382 0x18e414e83010df6))) (q (q (w 0xd600181c1001e 0x1e600183f90f79 0x6ea03ec00307f1 0x25ea040c28b0a6e) (w 0xb142cd82930732 0x205445888a9175a 0x45c3138359064e 0x114404085fa8113)) (q (w 0xbac198820b034a 0x2b34514892505ce 0xc9c48088710e42 0x117c296862707ca) (w 0x206001800f0382 0xc298807d0f71 0x23e05687b880fb 0xc0e0808100f9)))))))) (q (q (q (q (q (q (w 0xc0401a899880fb 0x70400786390a56 0x3a040c0030a6e 0x7da04bc07d0112) (w 0x26606885790b92 0x172c5ef8c570459 0xe7c1b48be3089a 0xe5c3d089d30d1a)) (q (w 0x3204ec58501a2 0x171413f82110466 0xd4158840101ea 0x18e4295829d0602) (w 0x3600181c1001e 0x3422f809d00f1 0x3c03e8117012e 0x3600181c1005a))) (q (q (w 0xc00685310ff9 0x13ac0408082806b 0x36016800d006a 0x704122853709b9) (w 0x1522016c003001a 0x1464181838116aa 0x14dc001800f0c72 0x70411d802d0396)) (q (w 0xa7a006c003001a 0x23aa007c00309d6 0x1ec0f2402d817a 0x5fc0cb4035802e) (w 0x7ec11781db0486 0x1e60018213037e 0x7fc0fd81dd0485 0x1e400b803500f6)))) (q (q (q (w 0x22ca03cc00301da 0x7ea016c003005a 0xeb412c407d83b6 0xc14b817e8103) (w 0xc00680808107 0xc0e0823b0103 0x2760018188812f 0x96204fc0030375)) (q (w 0xc29b40a18006 0x2be00181b6815b 0xaba058c00304d5 0xc0bd40b38006) (w 0x2ee00182b6816f 0xcca05ec0030631 0xc21940bf8006 0x30e00182fe8183))) (q (q (w 0x184a063c0030a19 0xc31540c98006 0x34e0018250819f 0x198206bc00314b5) (w 0xc13840d98006 0xfe001803e81b7 0x1c1a06ec0030389 0xc0f440e18006)) (q (w 0x39e001871081c7 0x3ba074c003048d 0xc17240eb8006 0x3c6001855481df) (w 0x10aa079c0030e05 0xc0f940f58006 0x406001851881ef 0x702081c0030561))))) (q (q (q (q (w 0xc0c041058006 0x39600180e4820f 0x3e2084c0030221 0xc07640f98006) (w 0x43600181f081db 0x31d2088c00304a5 0xc07e41158006 0x476001839c81fb)) (q (w 0xf02011c0030045 0x84c03e40038006 0x3b40408035043e 0x191c0404035820a) (w 0x414180829d00f2 0x1f6006811c80f3 0x20631684bd0cb5 0x21ac2cd80250059))) (q (q (w 0xc9c068800d0156 0x19d45eb8d32804b 0x290435c86b5072a 0x1ef402b8d36805b) (w 0xdc30681028157 0x41400680e1013e 0x35400240e18166 0x189404f886f102a)) (q (w 0xf9c2dd8c210806 0x1605984f101a2 0x18204ec0c30139 0x1fc425687eb0b0a) (w 0x1a403c800d062e 0x186074800d0e86 0x1c242f38b4f08cd 0x21fc339843b06da)))) (q (q (q (w 0x17c4316839503a6 0x8dc41f83110232 0x4662e48c11064e 0x12b401a810d15b1) (w 0x34429681190e7a 0x3a42c2804703a2 0x27a086c36100c2 0x77445a821f0516)) (q (w 0x3942e38567039e 0xdac1c5873d003a 0x40c01d88e100f2 0x4342958617053a) (w 0x3a40e88105001a 0x3f400b406180c2 0xe4424d8a71024e 0x196427b85ef0ab6))) (q (q (w 0x15c4072c5c91126 0x414256803501da 0x1e45b8874f101e 0x2dc43a787c3064e) (w 0xd607481d100c2 0x199c0d3856105a5 0x186431c8107095a 0xe1c4fc83f080c3)) (q (w 0x1cf4566831f0186 0x1d242e48bb910c2 0x18601a858500c2 0x203c193825f01c9) (w 0x12b418b80ed0f86 0x1843a78105020e 0xd431c811d03aa 0x1fc08d4035801a)))))) (q (q (q (w 0xf9408c805880c3 0x3442968bb91a8e 0xdec6184079801a 0x13f437986fd0cda) (w 0x18b42ad841510ae 0x224c08985ef0be2 0x172461786591452 0x35606a80a080ff)) (q (w 0x18b459080c3158a 0xfc2072c5ef0be2 0xc7c06183870e2e 0x1fc3e280e51312) (w 0x27942f340e5808e 0x308456285a906f6 0x17c43168b210166 0x172427686250bde))) (q (q (w 0xdb45a0896c81db 0x1f6403040fd8876 0x3545a682631abe 0x262407e847f0166) (w 0x1fc19680e501da 0x344296804700d2 0x342e48c11020a 0x11fc01a858500f2)) (q (w 0x1bac69484d680c3 0x16cc33980db01c6 0x304406887ed058e 0x1724313872f10c2) (w 0x3560068acd065a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15369511046),(2,626466878445479075458902040641),(3,16980410582),(5,125354191388688),(6,1876181),(7,14497259730),(8,1576327495920828494),(9,16913473660),(10,4612185977915450081338),(11,9798992004),(12,14631420108),(13,125908443381784),(15,2150192938230409862707064747499538),(17,127008962674881),(18,574473395282684457729825185817),(19,9076816018191838199980),(20,9664553064),(21,1139547609285427224),(22,11419163622717781507523483636991801879271179436038),(23,972868239490187410),(25,1139528361791397952),(26,15369691160),(27,14228693133),(28,17181450428),(29,8560320698774942154901),(30,76472675504762084393787460),(31,882795696314450053),(33,12953534641),(35,1015915),(36,15503909077),(38,125354057506916),(39,6912925721),(41,136347764326464),(42,117655797940248),(43,2040039),(44,116556554731536),(45,9298122900026224730137),(46,1121515617112473664),(47,57181517684783),(48,1031442520490319975),(49,963886876610707520),(50,1761493),(51,66192599761533822776754242),(52,116556554731584),(53,16979533911),(55,3136171686807120019475),(56,468429891147636781),(57,9799082121),(58,117656066375744),(59,139102516093015),(60,1031381496185233433),(61,10268778629),(62,16913326309),(63,262474724200227234122952065049),(64,6241869886),(65,1532068),(66,14496768150),(67,14497276057),(68,563016479713796121),(69,68726456901719),(70,262474118335238757174076604422),(71,7859177722609589026841),(73,8043717261626612711559),(74,468421095859625989),(75,16711983292),(76,563016480989175895),(77,2040001),(78,12953469076),(79,103366039732372),(80,12617810068),(81,12953460911),(82,999905231692284036),(83,1121513963348738110),(84,125359291662422),(85,963886881375567936),(86,1745045),(87,160531650748420),(88,1532083),(89,2072765),(90,16711901399),(91,1548462),(92,14631444625),(93,15235252388),(94,1761427),(95,6936714396140755427349),(96,1026941675615436988),(97,1581245),(98,1135024761089998908),(99,139104261480615),(100,118761685459091),(101,138552828133500),(102,3911133131474991677484),(103,16577429668),(104,67),(105,58035007166108946035343424),(106,8449171792893913497664),(107,3910998007541573992492),(108,1112516666679001252),(110,8560320698772660527252),(112,139103792046228),(115,14161313940),(116,16912449560),(117,1135024766794563705),(119,16778797243),(120,1253525),(121,1220742),(122,8389435477),(123,120958896709765),(124,1417381),(125,1745049),(127,140752254001297),(128,1044961020786016404),(129,127558718603460),(130,1876133),(131,1581209),(132,1351813),(133,96216999362696),(136,14496768136),(138,160531650748437),(143,10268893321),(164,1139538264443338925),(166,16711868540),(167,1076481271717822671),(177,8389255239),(180,68727664648261),(182,37782842978072038698663998),(193,1035945576267456614),(203,12483674284),(204,12953575596),(212,1121502418476785765),(217,3984965149814423920645),(232,2072769),(234,16711983319),(238,15503581351),(239,15503515783),(241,981897982155620454),(243,11879637157),(245,1139536064412590180),(247,15637815461),(250,96768164659336),(252,1044931881714614408),(261,1806001728584532012),(263,2535563669437339004807913268527150),(280,6912925761),(283,495453137977983021),(285,16712016101),(290,136905708314840),(301,136903559790678),(303,16644882537),(304,1117010369560313872),(305,2454434036463525772744501475090452),(307,68177841807427),(314,68177841971287),(318,2231327531125035351571790507130905),(320,12953460909),(321,127008022601863),(323,12953460881),(334,15638257893),(342,12818817127),(349,262470492037476332793661702193),(355,4612181473767140950082),(357,4094124054),(358,495453140528324673),(359,32040297616812779986280454),(366,8053940326),(367,120960709206212),(381,8389271631),(382,114360954527884),(390,1026900438627156068),(391,1040453574143393927),(404,139103522553920),(408,15089999660526313381934),(417,8117508758017712226437),(432,15436054630),(449,2150190459327278751536607739977749),(451,106115624304785),(452,125358554316997),(453,116561924366468),(454,125358017388676),(455,954831847392182334),(464,12027736550504854511622),(469,8449626689443103203413),(486,8389304397),(488,15053020595190753755202),(500,16912449656),(502,108310284787813),(514,8322211925),(515,16040706239),(516,140754200477925),(572,220690127113060369),(582,1810638),(611,9076798001589942640711),(613,12949997181997993336838),(630,60480119693319),(671,16980582613),(738,138554371571884),(742,57181517660207),(805,4612181472667495080002),(825,1751958533056086060),(843,6107619350),(845,3350817),(856,1769972931565568044),(857,1035953267010224220),(858,1783483730447679532),(860,1819512527466643500),(868,35738288857105),(874,3285319),(877,37480611536681379444654146),(892,3318111),(898,68726389776469),(913,116556286443604),(922,6913040454),(923,14942245541958624911366),(925,1135033565236215900),(934,52232909922372),(946,1117012568181407864),(947,68726255427661),(971,68725584339004),(1030,98531291680774055686422596),(1034,8188182593),(1041,8389378110),(1055,8188125246),(1056,35735805804561),(1067,32040039506532928642973762),(1069,9150620954450769625110),(1070,544996034964226096),(1072,8389509214),(1077,8389509182),(1079,8188051521),(1080,8389378113),(1081,468429892288651341),(1082,8120885333),(1087,262470492037476332793191841836),(1092,563007134804615245),(1097,6912983102),(1101,563017030409297997),(1112,4362485782),(1114,4362485798),(1121,6308765734),(1134,16980336855),(1140,3984965149814021595204),(1141,8389492828),(1146,1026926273861558336),(1152,8389140540),(1157,8389435484),(1168,554002134774620228),(1170,8187789359),(1177,999904682272014478),(1208,136905708339353),(1223,16711868609),(1229,495453140528439334),(1242,563007134804508708),(1257,56630687973398),(1271,59380607754287),(1272,66527701630993),(1279,1135032458745126981),(1295,7181500464),(1299,5838979091),(1300,4160954387),(1312,2535563671855448907461402672087084),(1322,16912310332),(1323,8389435452),(1334,68723839320109),(1344,468429892825489444),(1365,58830852235332),(1369,50583642480708),(1374,4990022472863264538348699038982152),(1378,307041169597790880169370075156),(1382,8389451838),(1387,16040730798),(1408,66527366520877),(1412,8389451870),(1415,563010433540988976),(1420,67077457903663),(1427,118757524668551),(1429,990912328840544404),(1440,57179168251921),(1442,57179302469649),(1445,59380540940324),(1446,52232909922324),(1464,16980582615),(1476,135802438254779),(1481,140752388202693),(1484,136904768684225),(1489,122060287901789),(1500,8389451841),(1507,59380540940373),(1509,9076843046387410387110),(1513,66527702081584),(1515,1787965337627672585),(1519,32039854985043497655459884),(1522,47833453936665),(1527,32946955232168386186657838),(1528,106115489062961),(1531,1139547059529613432),(1535,20771378196851228172372755615792447532),(1544,901179),(1548,2535563672459985595237813312790574),(1550,8412404431376664789092),(1561,262472003526792244406432153644),(1562,544991085618315332),(1567,30830043577577798159613956),(1571,60478978646078),(1583,67077457903695),(1586,106115624304689),(1603,1472713363241877508),(1604,2150170654704944627616125928456236),(1610,68726725238869),(1613,8389492796),(1623,6913040471),(1633,262463237744553761984097738756),(1634,1026926276277772352),(1636,1842018981268160537),(1643,68726255476821),(1645,382819713698390024),(1652,68726725271643),(1656,7231862348606625349765),(1658,2535563670948717649267781467062318),(1667,468430992873914404),(1675,9076870067984168173734),(1691,1117010369560707136),(1693,7382507542),(1699,4362280977),(1711,262472003489939295253937274900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693023 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x54c087829500dd 0x1cdc5a68263005a 0x82c34786b909da 0x304416385b3005b) (w 0x2b3419685c910c2 0xa4173838680df 0x35403787bf14aa 0x18431c8acd063e)) (q (w 0xd42c280d100f2 0x17fc3058abc8053 0xeac5eb85dd017e 0x5b435a8bff1abe) (w 0x24942e782e705d6 0x24041e68a6d10e2 0x14141b0862710d6 0x11fc06883271452))) (q (q (w 0x202c01a8585020a 0x18600680290fd6 0x1e5c1d582e70175 0x2fe405816c80df) (w 0x1a6c66489f10335 0x2f7c1e8820f044a 0xcb419585cf002a 0x58c17d827c802b)) (q (w 0xcb400a886110ae 0xf3403780bf0656 0x1843de81d11022 0x161401487eb1016) (w 0x41423f80d1001a 0x75c2654029806a 0x10342ae84fd158a 0x11fc46e80050eca)))) (q (q (q (w 0x224c2e48813020a 0x20fc31685f10bde 0x206c0e887c3064e 0x343f8880f04be) (w 0xa40ea80d1006a 0x1860488932800b 0x2409582810149 0x13dc0618003069a)) (q (w 0x172432c8b09063e 0x145dc87c30c4e 0xe01481d5101e 0x160cb80b1013d) (w 0xedc00c80671185 0x159c1c883a3039e 0x11fc2e385cf0aca 0x304466140098c2e))) (q (q (w 0x27bc00482371a76 0x2c40694009864e 0x1c7c0a4810b032e 0x11c5a080090f8a) (w 0xec01a80d10b0a 0xdc1b585a90046 0x10041c58031003a 0x40c00681050a92)) (q (w 0x26001852b053a 0xe8c0ee802703c5 0x185c2a885650ace 0x31c0ee80048033) (w 0x2f2c12e81f8800b 0x206c0a48019000a 0xec30b81d50012 0x1524200838b0062))))) (q (q (q (q (w 0xa74081800d020a 0xafa002c0030a56 0x13442c28c5f17be 0x23ac3df87b709a6) (w 0x189c068800d004a 0x2445a87c28013 0x3745e5828b039e 0x18e42e2820d0442)) (q (w 0x40c2d48401000a 0xa7401d80230a92 0xd4001852b0c2e 0x11fc006810503aa) (w 0x160878cda8007 0x263db898f0fe1 0x663de898f101d 0x37c1dd84c708d5))) (q (q (w 0x96c3fe401d86ea 0x26403e8182804f 0x1ac43a80cb0fda 0xa6001801b001a) (w 0x1f43e18231101d 0xa45fb874f020e 0x6e001800d0036 0xec01280e10195)) (q (w 0x1e40c1852b053a 0x34082800300c6 0x16a012c01b0b0a 0xc006802500d6) (w 0x10fc24640258036 0x13dc290851d04c2 0xcd443886671082 0x32c08b812f0972)))) (q (q (q (w 0x216a014c7fd17ee 0x111c0148d370046 0x943fe87f1022e 0x6e001800d0036) (w 0x8e3a48bb90e79 0x18640138bb900b9 0xc60278722804b 0xbf401b816b0201)) (q (w 0x2104027872b016e 0xd608b8105001a 0x111c01a89d30155 0x8c01281170062) (w 0x197c33285170196 0x364204824512e2 0x15c30c823b012e 0xc00681050036))) (q (q (w 0x4ac03080928007 0x13c405c80f7002e 0x2f403988dd0166 0x41c3a1400d8a0a) (w 0x1d9c0b6401b8f6e 0x1b54406402399ae 0x13f436d86f710e6 0xf443788150836)) (q (w 0xdcc19384cf0102 0x30c0cc834c804b 0xa0407c81f48063 0x5c08480a0806b) (w 0x2b404e403781e6 0xde42d688e88077 0x18641c7872280b7 0x1f0c03b87c480bb)))))) (q (q (q (q (q (w 0x19e075881a80c3 0x3cc01880f90141 0x7ac404406f8186 0x1d1a03bc003100e) (w 0x21d43f4800301f6 0x1f6256808680f3 0x23ac26980650e85 0x1943db40878b6a)) (q (w 0x23e04787b68123 0x11fc08380fb1a6d 0x25e07d874e8127 0x1a4019806700c1) (w 0x302019c87508fe 0xc00340618c1e 0x1d3a04cc01300cf 0xea04ec7c3020e))) (q (q (w 0xc06184eb00c2 0x215c012805a8077 0x21bc41f85cf0e9a 0x1d0c1b9803d102a) (w 0x15fc03280b309e2 0x1f43a3874b0e9e 0x3a4068832700ce 0x12cc28e403d8006)) (q (w 0xbcc2678a410fce 0x17442e784f705d6 0x21ac41180c511d6 0x1f43fa87f90b56) (w 0x18e433380d1064e 0x1860018335007a 0x173c17582f31911 0x326c04388230ba2)))) (q (q (q (w 0x16ac2bf88eb058e 0x1d143a3874b0e9e 0x34401e832700c2 0x1f402a403d8006) (w 0x4a030c03d0c32 0xc9c5b88013959a 0x15402b80610e92 0x200201ec03d0c32)) (q (w 0x1ca202ac0031772 0x202419386c9001a 0xe22030c003066a 0x5c0848cf11726) (w 0x2044039828301e6 0x16403f8505017a 0xcd4333873300ca 0xc01e8d47064e))) (q (q (w 0x16403f8360810f 0x351c193804700ca 0x7c066407f807a 0x11b402d84671566) (w 0x15fc1738071004a 0xb1200fc373008e 0xefc0228135187e 0xdcc5148095186a)) (q (w 0x17944908814804b 0xcfc13780250bc2 0x1641b9801f0682 0x21c03f85510092) (w 0x3441938d471452 0xf4030857f008e 0x351c0068730803f 0x7c01e83e9066a))))) (q (q (q (q (w 0xc34084803e803f 0xa0c026807306d6 0x1cec394800b101a 0x33a404085ab0bba) (w 0xcc436c86fd09fa 0x166c2e885cf1202 0x1614411886b0d92 0x18e401e83271772)) (q (w 0xd0a005c003003e 0x147c07980170882 0x141414180bd01fe 0x2f1c485880f099e) (w 0x18e43338d470e62 0x1fc440385ab066a 0x7c005800300ca 0x1740a6400b807a))) (q (q (w 0x2e8a00bc3270016 0x1cac35985050172 0x15c00b8d470e0a 0x2c0a684ab016a) (w 0x19402a8003007a 0x2e005814d00ae 0x5e00580670ffd 0x8408a833d027d)) (q (w 0x2a0434e85ed015e 0xbcc43f86731112 0x12f42e885cf05d6 0x208c43588eb1936) (w 0x1f2c01e87fd0afe 0x5c2d583270ff2 0x29c001800b0fea 0x2e193800b002e)))) (q (q (q (w 0x3a40e8807d0e79 0xc1948808802f 0x196420a8010803f 0x11e2008c5c91126) (w 0x1afc13c80910706 0x45409d40218d62 0x21741d883b51a0e 0x1d400b8021004b)) (q (w 0x19cc34e87350b92 0x2c042b985270b9a 0xd32010c00b003e 0x84012826d0186) (w 0x1a74008831f057a 0x304435c86730df2 0x149c03a80170b9a 0x266c39a80471602))) (q (q (w 0x1724005801f0ae6 0x3438f401181a2 0x1f1404788f51682 0x7c2bf8075002e) (w 0x2ba006c0030016 0x1ba010c6730d3a 0x2d0439982870506 0x2044024806913fe)) (q (w 0x1d400b800d03a2 0x2c00f857f0022 0x53400580530006 0x192a006c00b00ea) (w 0x15e42e487bb0f7e 0xb43f440118006 0x304419685b300ca 0x2b344018747058e))))))) (q (q (q (q (q (q (w 0x41c2e4857910c2 0x2c00680d10022 0xb9c63240178006 0x5c2d58a5717a6) (w 0x2c566831f0022 0x282008c00d01a2 0x12b407880c9005e 0x5401140178e7a)) (q (w 0x24464a889b002e 0x16ac1638c9b05ce 0x2c3dd87bf198a 0xc00680d10c4e) (w 0xc0248800802b 0x1400e8c86802f 0x2d1403681630742 0x104141812b0e52))) (q (q (w 0x1fa405488010c2e 0x16001800d002e 0x5e06180bd006d 0xc0838747000a) (w 0x5400880d10b0a 0x3d403287ea800b 0x77c1d48d16803b 0x185c2828017061e)) (q (w 0x16ac00e82c70b8e 0x4400a80050afe 0xb7a008c00d01a2 0x4455587ed06d6) (w 0x15fc2d588eb099e 0x1407a800d000a 0x263c3dd4005801a 0x22008c003100e)))) (q (q (q (w 0xfb416f4015978e 0x54008890b099e 0x5600580110b56 0x6402480f50011) (w 0x2c0028011002a 0xec0314005801a 0x26002800b0f72 0x9c3fa81a90019)) (q (w 0x2c3dc80090ffa 0xb34002c003000a 0x1dc01985c90afe 0x2630c800508fe) (w 0x2e00285cf188d 0x36002806b01d1 0xb3c61f8bef0365 0x12c2e885f70526))) (q (q (w 0x1a5c69d88b1058a 0x99c006811717ca 0x2c513800904ea 0x1423f80770afe) (w 0x1401983270c32 0x1e400240098c32 0x4046400b8006 0x2a0429a80210bee)) (q (w 0x166c2e88c3302d2 0x21ac41182eb05e6 0x16ac2bf88eb1936 0x245dc8627000a) (w 0x2240054001864e 0x34400480050002 0x21d401d87e88003 0xc00280010f76))))) (q (q (q (q (w 0x24c01d873c8017 0x1443a86190036 0x35c0b48070801b 0x2c6462f887519ea) (w 0x1400485ab0c4e 0x2fc432c40118afe 0x189c2cd87bf143e 0xb2c00840158012)) (q (w 0x326c00081170d2e 0x5400280090b56 0x15fc64d82e7001a 0x4004800b0b56) (w 0x14fc009400181a2 0x201c02b83271002 0x1a004c0030002 0x1e001800508fe))) (q (q (w 0x24005ccaf0009 0x15c07d8748801b 0x4e00080968023 0x36009800d0021) (w 0x110459583430719 0x13dc07f851f0172 0x2b442088710e62 0x1408b800109d6)) (q (w 0xfa419a86670006 0x360068001000e 0x18840d785711369 0x11f430080e706d6) (w 0x12c427580ad001e 0x1c1f4800d001f 0x1fc2003c0090002 0x11fc20283e90056)))) (q (q (q (w 0x1fc2004c001000a 0x24000880701ea 0x3072004c003000e 0x4440428b2700f6) (w 0xc3a384b701e2 0x44408f8084801b 0x2c3a44011896e 0x2402b800d0022)) (q (w 0x1423f80288013 0x3600480070002 0x46002847f0131 0x1402b804f1001) (w 0x160458740138006 0xbac60c82bb0ba2 0x13ec000800b05ba 0x295c002887109f2))) (q (q (w 0x4c00587eb1136 0x24068862700ae 0x1e003800d0022 0xfa4029853f00d1) (w 0x260008005080a 0x1f0a005c2ad0699 0x3600080070076 0x20a005c0c30015)) (q (w 0x2c0218b4b035e 0x53a005c0090b56 0x15bc267840715ae 0xd4028863f0972) (w 0x3e40ef80bb019e 0xc4037834d041a 0x201c2d5862708fe 0xc06180050002)))))) (q (q (q (w 0x7bc0f38bca8023 0x3bc5c480830c0a 0x4405180430692 0x30c01c800b101e) (w 0x1f0c403812f001a 0x1c0048001013a 0x3c3dd40018006 0xc00380010012)) (q (w 0x15c404580048017 0x12c4004800b1732 0x2002005c0070002 0x1c004800b001e) (w 0x2e001800100ae 0x304406b82291695 0x15cc52b85c900be 0x1eec3df80ab0b56))) (w 0x26c001800508fe 0x1c000800b0012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h27 h28 h36 h44 h56 h58 h59 h63 h64 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2693023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4141,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨(R u78 Z284 78),Z1219,Z2181,Z3412⟩,⟨Z501,Z1530,(R u112 (R u79 Z2412 79) 112),Z3767⟩,⟨(R u79 Z766 79),Z1755,(R u56 (R u36 Z2659 36) 56),Z4013⟩⟩,⟨⟨(R u1 Z38 1),Z1076,(R u101 Z1985 101),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z349 u69 69),Z1296,Z2221,Z3491⟩,⟨Z542,(R u27 Z1554 27),(R u112 (R Z2486 u80 80) 112),Z3904⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R u101 (R u85 Z2736 85) 101),Z4037⟩⟩,⟨⟨Z88,Z1128,(R u112 Z2052 112),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z411 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3548⟩,⟨Z595,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2580,Z3927⟩,⟨Z924,(R u37 Z1873 37),Z2799,Z4074⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2124,Z3303⟩,⟨Z475,(R u85 Z1490 85),(R u112 (R u78 Z2359 78) 112),Z3666⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u59 59) u179 179),Z3990⟩,⟨Z981,(R u101 Z1898 101),(R u56 Z2869 56),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u101 Z1941 101),(R u121 Z2941 121)⟩,⟨(R u78 Z290 78),(R Z1232 u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427⟩,⟨Z505,Z1537,(R u79 Z2421 79),Z3810⟩,⟨(R u79 Z770 79),(R Z1759 u100 100),Z2677,(R Z4020 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1081 21),(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2253,Z3500⟩,⟨(R u79 Z551 79),(R u63 Z1562 63),Z2511,Z3910⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,Z2753,Z4043⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R u57 Z2070 57),(R Z3205 u122 122)⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),(R u101 Z2304 101),Z3613⟩,⟨(R Z615 u92 92),Z1641,(R Z2589 u122 122),Z3933⟩,⟨Z930,(R u37 Z1878 37),(R u63 (R u56 Z2811 56) 63),Z4082⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1171 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3317⟩,⟨(R Z484 u14 14),Z1501,(R u112 Z2367 112),Z3703⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1704 65) 101),Z2643,Z3996⟩,⟨Z1021,(R u37 Z1906 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z331 79),(R u57 Z1245 57),Z2201,Z3447⟩,⟨Z516,Z1541,(R u112 Z2472 112),Z3854⟩,⟨(R (R u79 Z774 79) u80 80),Z1765,(R (R Z2696 u100 100) u120 120),(R Z4026 u20 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1104 85),(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨(R Z400 u80 80),(R (R Z1337 u92 92) u122 122),(R u112 Z2261 112),Z3517⟩,⟨Z566,(R u79 Z1587 79),Z2551,Z3915⟩,⟨Z901,(R u36 Z1819 36),(R u56 Z2767 56),Z4048⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1143 21),Z2086,(R Z3210 u122 122)⟩,⟨(R u65 Z449 65),(R Z1470 u157 157),Z2335,Z3641⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1655 u80 80) u92 92),Z2594,Z3938⟩,⟨(R u27 Z953 27),(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2815 56) 63),Z4088⟩⟩,⟨⟨Z172,(R u56 Z1192 56),Z2154,Z3322⟩,⟨(R u78 Z491 78),Z1513,(R u112 (R u78 Z2371 78) 112),Z3750⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1725 36),Z2647,Z4002⟩,⟨Z1031,(R u37 Z1911 37),(R u57 Z2924 57),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u37 Z1971 37),Z3052⟩,⟨Z336,(R u121 Z1271 121),Z2217,Z3473⟩,⟨(R u27 Z528 27),(R u78 Z1545 78),(R u112 Z2482 112),Z3899⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),(R u36 Z1774 36),(R u37 (R u21 Z2710 21) 37),(R Z4031 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),(R u56 (R u36 Z2017 36) 56),Z3158⟩,⟨(R Z404 u80 80),(R u27 Z1352 27),(R Z2273 u100 100),Z3524⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1609,(R Z2564 u178 178),(R Z3922 u20 20)⟩,⟨(R Z906 u20 20),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2778,Z4069⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R u121 Z2102 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z463,(R u85 Z1482 85),(R (R Z2353 u14 14) u48 48),Z3651⟩,⟨(R u79 (R u78 Z648 78) 79),Z1659,Z2613,Z3984⟩,⟨(R Z959 u20 20),(R u101 Z1892 101),(R (R Z2854 u120 120) u127 127),Z4092⟩⟩,⟨⟨Z179,(R Z1203 u20 20),(R Z2167 u122 122),Z3327⟩,⟨(R u78 Z497 78),(R Z1524 u14 14),(R u63 Z2394 63),Z3755⟩,⟨(R (R u78 Z723 78) u80 80),Z1729,(R u56 Z2652 56),Z4007⟩,⟨Z1038,(R u101 Z1933 101),(R u57 Z2928 57),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨Z285,Z1220,Z2183,Z3415⟩,⟨(R u78 Z502 78),(R u78 Z1532 78),(R u112 Z2413 112),Z3769⟩,⟨(R u79 Z767 79),Z1756,(R u36 Z2661 36),Z4014⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1077 21),(R u101 Z1986 101),(R (R Z3104 u92 92) u122 122)⟩,⟨Z353,Z1305,Z2222,Z3495⟩,⟨(R u79 Z543 79),(R u63 Z1557 63),(R u112 (R Z2487 u80 80) 112),Z3905⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u101 (R u85 Z2742 85) 101),Z4039⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R (R Z2060 u100 100) u120 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3598⟩,⟨(R (R Z612 u80 80) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2583,Z3929⟩,⟨Z925,(R u37 Z1874 37),(R Z2802 u120 120),Z4076⟩⟩,⟨⟨Z146,(R u85 Z1168 85),Z2126,(R u112 Z3306 112)⟩,⟨Z479,(R u85 Z1493 85),(R u78 Z2362 78),Z3668⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1692 65) 101),Z2626,Z3991⟩,⟨(R Z983 u91 91),(R u101 Z1901 101),(R u56 Z2872 56),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4148,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,(R u121 Z2942 121)⟩,⟨(R u78 Z291 78),Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428⟩,⟨Z509,(R u78 Z1538 78),(R u79 Z2426 79),Z3816⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1760 u100 100),Z2682,(R Z4021 u20 20)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1083 21),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨Z383,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2255 112),Z3501⟩,⟨(R u79 Z556 79),(R u63 (R u27 Z1566 27) 63),(R u121 Z2516 121),Z3911⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),(R u56 Z2764 56),Z4044⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),(R u57 Z2074 57),(R Z3206 u122 122)⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),(R u101 Z2307 101),Z3632⟩,⟨(R (R Z616 u80 80) u92 92),Z1647,(R Z2591 u122 122),Z3934⟩,⟨Z932,(R u37 Z1880 37),(R u56 Z2812 56),Z4083⟩⟩,⟨⟨(R u36 Z156 36),Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u78 Z486 78),Z1504,(R u112 (R u78 Z2368 78) 112),Z3742⟩,⟨(R u78 Z714 78),Z1712,Z2644,Z3997⟩,⟨Z1022,(R u37 Z1907 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u121 Z3027 121)⟩,⟨Z333,(R u57 (R u27 Z1248 27) 57),Z2205,Z3449⟩,⟨(R u27 Z520 27),(R u78 Z1542 78),(R u112 Z2473 112),Z3866⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1770 36),(R (R Z2698 u100 100) u120 120),(R Z4027 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨(R Z401 u80 80),(R (R Z1338 u92 92) u122 122),(R u112 Z2262 112),Z3519⟩,⟨Z567,(R (R Z1601 u91 91) u127 127),Z2560,Z3916⟩,⟨Z902,(R u36 Z1822 36),(R u56 Z2768 56),Z4065⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1144 21),(R u121 Z2093 121),(R u63 Z3227 63)⟩,⟨Z455,(R u85 Z1475 85),Z2346,Z3644⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1656 u80 80),Z2604,(R Z3981 u20 20)⟩,⟨(R u27 Z954 27),(R u101 Z1889 101),(R u63 Z2823 63),Z4089⟩⟩,⟨⟨Z173,(R u56 Z1197 56),Z2158,Z3323⟩,⟨(R u78 Z492 78),Z1515,(R u78 Z2373 78),Z3752⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1726 36),(R u56 Z2648 56),Z4003⟩,⟨Z1034,(R u37 Z1913 37),(R u57 Z2925 57),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4165,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R Z3099 u122 122)⟩,⟨(R u79 Z343 79),(R u121 Z1280 121),Z2218,Z3475⟩,⟨(R u27 Z532 27),(R u78 Z1546 78),(R u112 (R Z2483 u80 80) 112),(R Z3900 u20 20)⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u36 Z1775 36),(R u37 (R u21 Z2716 21) 37),(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1110 85),(R u56 (R u36 Z2023 36) 56),Z3168⟩,⟨(R Z405 u80 80),(R u27 Z1353 27),Z2276,Z3525⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1614,(R (R Z2565 u58 58) u178 178),Z3923⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2796,Z4071⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),(R u121 Z2106 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z469,(R u85 Z1484 85),(R (R Z2355 u14 14) u48 48),Z3661⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u59 59) u179 179),Z3987⟩,⟨Z968,(R u101 Z1894 101),(R (R Z2856 u120 120) u127 127),Z4093⟩⟩,⟨⟨Z181,Z1213,(R Z2168 u122 122),Z3328⟩,⟨(R u78 Z498 78),(R Z1525 u14 14),(R u63 Z2399 63),Z3756⟩,⟨(R u79 Z761 79),Z1730,(R u56 (R u36 Z2653 36) 56),Z4008⟩,⟨(R Z1039 u92 92),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4143,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1048 21),(R u101 Z1939 101),(R u121 Z2939 121)⟩,⟨(R u78 Z287 78),Z1222,Z2185,Z3417⟩,⟨(R u78 Z503 78),Z1533,(R u112 (R u79 Z2415 79) 112),Z3773⟩,⟨(R u79 Z768 79),Z1757,(R u56 (R u36 Z2664 36) 56),(R Z4017 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1078 21),(R u101 Z1987 101),Z3105⟩,⟨Z370,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u112 Z2250 112),Z3496⟩,⟨(R u79 Z545 79),(R u27 Z1558 27),Z2488,Z3907⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u101 (R u85 Z2745 85) 101),Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3602⟩,⟨(R Z613 u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2586,Z3930⟩,⟨Z927,(R u37 Z1875 37),(R Z2803 u120 120),Z4077⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1169 85),Z2135,(R u112 Z3309 112)⟩,⟨(R Z480 u14 14),Z1496,(R u78 Z2365 78),Z3670⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1698 65) 101),Z2641,Z3992⟩,⟨(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),Z1958,(R u121 Z2943 121)⟩,⟨(R Z296 u69 69),(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3443⟩,⟨Z512,Z1539,(R u112 Z2466 112),Z3817⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1761 u100 100),Z2688,(R Z4023 u20 20)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1085 21),(R u101 Z1997 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z385,Z1322,(R u112 Z2256 112),Z3505⟩,⟨(R Z562 u91 91),(R u63 (R u27 Z1571 27) 63),Z2541,Z3912⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),(R u56 Z2765 56),Z4045⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1141 21),(R u57 Z2076 57),(R Z3207 u122 122)⟩,⟨(R u65 Z446 65),(R u21 Z1456 21),Z2325,Z3635⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z1653 u80 80) u92 92),(R Z2592 u122 122),Z3935⟩,⟨Z934,(R u37 Z1882 37),(R u56 Z2813 56),Z4084⟩⟩,⟨⟨(R u36 Z159 36),Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3319⟩,⟨Z488,Z1507,(R u112 Z2369 112),Z3746⟩,⟨(R u78 Z715 78),(R u36 Z1723 36),Z2645,Z3998⟩,⟨Z1025,(R u37 Z1908 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4157,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R u121 Z3028 121)⟩,⟨(R u79 Z334 79),(R u57 (R u27 Z1251 27) 57),Z2206,Z3469⟩,⟨Z521,(R u78 Z1543 78),(R u112 Z2475 112),Z3868⟩,⟨Z794,(R u36 Z1771 36),(R (R Z2699 u100 100) u120 120),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),Z2009,(R u121 Z3150 121)⟩,⟨Z402,(R Z1339 u122 122),Z2265,Z3521⟩,⟨Z570,Z1606,(R (R Z2562 u58 58) u178 178),Z3920⟩,⟨Z903,(R u36 Z1825 36),Z2770,Z4066⟩⟩,⟨⟨(R u65 Z126 65),(R Z1154 u151 151),(R u121 Z2096 121),(R u63 Z3231 63)⟩,⟨Z459,(R u85 Z1478 85),(R Z2350 u48 48),Z3647⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1657 u80 80) u92 92),Z2607,(R Z3982 u20 20)⟩,⟨Z955,(R u101 Z1890 101),(R u63 Z2824 63),Z4090⟩⟩,⟨⟨Z175,(R u56 Z1198 56),(R Z2164 u122 122),Z3325⟩,⟨Z495,Z1518,(R u78 Z2374 78),Z3753⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1727 36),Z2649,Z4004⟩,⟨(R Z1036 u92 92),(R u37 Z1914 37),(R u57 Z2926 57),Z4125⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1073 85),(R u37 Z1974 37),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u79 Z344 79),(R Z1282 u91 91),Z2219,Z3488⟩,⟨(R Z534 u15 15),Z1548,(R u112 (R Z2484 u80 80) 112),Z3901⟩,⟨Z830,Z1782,(R u37 (R u21 Z2719 21) 37),Z4035⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1111 85),(R u56 (R u36 Z2030 36) 56),Z3178⟩,⟨Z406,(R u27 Z1358 27),(R u37 Z2278 37),Z3545⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1620,(R (R Z2567 u58 58) u178 178),Z3925⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2797,Z4072⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),(R u121 Z2109 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z473,(R u85 Z1487 85),(R u112 Z2356 112),Z3663⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u59 59) u179 179),Z3988⟩,⟨Z969,(R u101 Z1895 101),(R u56 Z2862 56),Z4094⟩⟩,⟨⟨Z184,Z1214,(R Z2169 u122 122),Z3351⟩,⟨Z499,Z1527,(R (R Z2404 u15 15) u48 48),Z3757⟩,⟨(R u79 Z762 79),Z1732,(R u36 Z2655 36),Z4011⟩,⟨(R Z1040 u92 92),(R u101 Z1935 101),(R u121 Z2935 121),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4145,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R u101 Z1940 101),(R u121 Z2940 121)⟩,⟨(R u78 Z288 78),Z1225,Z2188,Z3425⟩,⟨(R u78 Z504 78),(R u78 Z1536 78),(R u112 (R u79 Z2417 79) 112),Z3774⟩,⟨(R u79 Z769 79),Z1758,Z2675,(R Z4019 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1080 21),(R u101 Z1988 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z371,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3498⟩,⟨Z547,(R u63 (R u27 Z1560 27) 63),(R u57 Z2490 57),Z3908⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u101 (R u85 Z2746 85) 101),Z4042⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),(R u57 Z2067 57),Z3199⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1367 27) u59 59) u155 155),(R Z2299 u173 173),Z3603⟩,⟨(R (R Z614 u80 80) u92 92),Z1634,(R Z2588 u122 122),Z3932⟩,⟨Z929,(R u37 Z1876 37),Z2806,Z4081⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1170 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u120 120) u127 127)⟩,⟨(R Z481 u14 14),Z1500,(R u112 Z2366 112),Z3701⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1703 65) 101),Z2642,Z3995⟩,⟨Z1016,Z1905,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R u121 Z2944 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u27 Z515 27),(R u78 Z1540 78),(R u112 Z2467 112),Z3823⟩,⟨(R (R u79 Z773 79) u80 80),(R Z1762 u100 100),(R (R Z2694 u100 100) u120 120),(R Z4024 u20 20)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1103 85),(R u101 Z1998 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z392,(R (R Z1336 u92 92) u122 122),Z2259,Z3506⟩,⟨Z565,(R u79 Z1582 79),Z2548,Z3913⟩,⟨Z883,(R Z1815 u100 100),(R u56 Z2766 56),Z4047⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1142 21),(R u57 Z2080 57),(R Z3209 u122 122)⟩,⟨(R u65 Z447 65),(R u21 Z1461 21),Z2329,Z3639⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1654 u92 92),(R Z2593 u122 122),Z3937⟩,⟨Z936,(R u37 Z1885 37),(R u63 (R u56 Z2814 56) 63),Z4087⟩⟩,⟨⟨(R Z162 u20 20),(R u56 Z1191 56),Z2145,Z3321⟩,⟨Z489,Z1511,(R u112 (R u78 Z2370 78) 112),Z3747⟩,⟨(R u78 Z717 78),(R u36 Z1724 36),Z2646,Z4001⟩,⟨Z1028,(R u37 Z1910 37),(R u57 Z2923 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u121 Z3039 121)⟩,⟨(R u79 Z335 79),(R u121 Z1268 121),Z2214,Z3471⟩,⟨(R u27 Z522 27),Z1544,(R u112 Z2478 112),Z3895⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u36 Z1773 36),Z2700,(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),Z2011,(R Z3155 u127 127)⟩,⟨(R Z403 u80 80),(R (R Z1340 u92 92) u122 122),(R u112 Z2268 112),Z3522⟩,⟨Z576,Z1608,(R (R Z2563 u58 58) u178 178),Z3921⟩,⟨(R Z904 u20 20),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2771,Z4068⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),(R u121 Z2100 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z462,(R u85 Z1481 85),(R (R Z2351 u14 14) u48 48),Z3649⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1658 u80 80) u92 92),Z2610,Z3983⟩,⟨(R u27 Z956 27),(R u101 Z1891 101),Z2851,Z4091⟩⟩,⟨⟨Z178,(R u56 Z1202 56),(R Z2166 u122 122),Z3326⟩,⟨(R u78 Z496 78),(R Z1521 u14 14),Z2382,Z3754⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1728 36),(R u36 Z2650 36),Z4006⟩,⟨(R Z1037 u92 92),(R u101 Z1932 101),(R u57 Z2927 57),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u79 Z346 79),Z1288,Z2220,Z3489⟩,⟨(R u79 Z539 79),Z1553,(R u112 (R Z2485 u80 80) 112),Z3903⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R u37 (R u21 Z2720 21) 37),Z4036⟩⟩,⟨⟨Z87,(R u85 Z1112 85),(R u112 Z2046 112),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3546⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2579,Z3926⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2798,Z4073⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2117,(R u112 Z3302 112)⟩,⟨Z474,(R u85 Z1488 85),(R u112 Z2358 112),Z3665⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u59 59) u179 179),Z3989⟩,⟨Z972,(R u101 Z1896 101),(R u56 Z2863 56),Z4097⟩⟩,⟨⟨(R Z191 u100 100),Z1216,Z2170,Z3385⟩,⟨Z500,(R u78 Z1529 78),(R u112 Z2409 112),Z3765⟩,⟨(R u79 Z764 79),Z1737,(R u56 Z2658 56),Z4012⟩,⟨(R Z1041 u92 92),(R u101 Z1936 101),(R u121 Z2936 121),Z4131⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
