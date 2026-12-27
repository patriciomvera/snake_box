import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2651712 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2031779) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 14027432133) (lf 17181909224)) (node (node (lf 92918464454789) (lf 125358687682646) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622097) (lf 990910679573217428) (lf 3277077)) (node (lf 117110136283269) (lf 1548349) (lf 6510338139) (lf 3293515)) (node (lf 10551960982613844475918) (lf 680003) (lf 136904835899561) (lf 3506557))) (node (node (node (lf 1409392645) (lf 105565196386356) (lf 1409392645) (lf 1409392645)) (lf 483363) (lf 7449862223) (lf 68726792364093)) (node (node (lf 113261375774854) (lf 138553766936676) (lf 113261375774854) (lf 113261375774854)) (lf 106114751766673) (lf 999917878962176150) (lf 3309863)) (node (lf 963853893275631750) (lf 16980091067) (lf 1585320401457348688) (lf 3359067)) (node (lf 1335331) (lf 125907840311429) (lf 7315693645) (lf 116557896908816))) (node (node (node (lf 1543577607) (lf 12885688384) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 6510223439) (lf 1153060608667254972)) (node (lf 10403094675) (lf 29140480991253) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 119307817394325) (lf 532543) (lf 1603340847750594596) (lf 3457381)) (node (lf 55528894275589) (lf 127008023044231) (lf 7449927727) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 14698586323) (lf 3260675)) (node (lf 10182981059645083369476) (lf 12819161239) (lf 105181121531399715726983244) (lf 3178821)) (node (lf 14832378005) (lf 141300197744829) (lf 13208364209366475784230) (lf 3457393)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1007715) (lf 1335363)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 1333091880732508168) (lf 14832738501) (lf 2056315)) (node (node (lf 756683911430455428) (lf 16644751446) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703017) (lf 1761367) (lf 3473689)) (node (lf 1677910023) (lf 35738221977645) (lf 6510338127) (lf 3375445)) (node (lf 6509830169) (lf 1728707) (lf 136355080077480) (lf 3408255))) (node (node (node (lf 9463472261) (lf 117659824472116) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 14966989007) (lf 141304224768237)) (node (node (lf 97316510998665) (lf 138553901154406) (lf 97316510998665) (lf 97316510998665)) (lf 864788446912544912) (lf 136903762043093) (lf 3457321)) (node (lf 18143619768329) (lf 12953559213) (lf 1585320401457250336) (lf 3318163)) (node (lf 811043) (lf 1026932878448541828) (lf 68726792429645) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 794705) (lf 210014908956734)) (node (lf 14161240211) (lf 1387137825643986964) (lf 14967070931) (lf 3506485)) (node (lf 7969714099905612644488) (lf 12953575599) (lf 130307766132901) (lf 3408231)) (node (lf 125905692598437) (lf 4765294601) (lf 7449927727) (lf 10201423896))) (node (node (node (lf 22541666164741) (lf 2031811) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 8043744303020015894674) (lf 3416479)) (node (lf 12147925139) (lf 12752044182) (lf 12839492372788973043788) (lf 3227975)) (node (lf 846764701211852940) (lf 141300197728433) (lf 128108608643239) (lf 3359091)) (node (lf 56627600613383) (lf 1794255) (lf 811059) (lf 14362632278)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (lf 128104984289417) (lf 15906480269) (lf 1007707)) (node (node (lf 95117487743109) (lf 876640) (lf 95117487743109) (lf 95117487743109)) (lf 3288670225) (lf 1540278906820018198) (lf 3277083)) (node (lf 5838659591) (lf 11658630518499585720364) (lf 778331) (lf 3490133)) (node (lf 35736342700049) (lf 6778626117) (lf 876643) (lf 3539327))) (node (node (node (lf 10000375941) (lf 12080472116) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 16040714439) (lf 139105067180221)) (node (node (lf 7674638247921714299016) (lf 16913358972) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482931) (lf 136354006221012) (lf 3195179)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 1859747) (lf 6912860231) (lf 139104127590573) (lf 10200834072))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 14027440332) (lf 17249042680)) (node (lf 46730922074131) (lf 103366241173668) (lf 1810525) (lf 3350935)) (node (lf 972865490711117960) (lf 35738356260897) (lf 1062977070778040484) (lf 3539303)) (node (lf 99517413499013) (lf 1477224662940811272) (lf 7449976881) (lf 11274616867))) (node (node (node (lf 1677860873) (lf 14227865684) (lf 1677860873) (lf 1677860873)) (lf 12819226791) (lf 1531274456545771588) (lf 3547567)) (node (lf 12147957909) (lf 4094124059) (lf 139103053717709) (lf 3424585)) (node (lf 990895282450497676) (lf 1153027620231151792) (lf 1071984270166999238) (lf 3449251)) (node (lf 11342766215) (lf 1053962173398220994) (lf 2056403) (lf 15302156388)))) (node (node (node (node (lf 873787397950718084) (lf 11275165736) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 5436465167) (lf 1135045110511911098)) (node (node (lf 13758734477) (lf 126459138850916) (lf 13758734477) (lf 13758734477)) (lf 97318524493969) (lf 119311441748119) (lf 3227941)) (node (lf 118207768879239) (lf 12953559227) (lf 778319) (lf 3424599)) (node (lf 10805780625) (lf 55531042086981) (lf 1925347) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 16040714383) (lf 1153060609606910172)) (node (lf 1543675923) (lf 1466515) (lf 6376104027) (lf 3178801)) (node (lf 88520954929289) (lf 4362592315) (lf 59930162520133) (lf 3342691)) (node (lf 29139809902597) (lf 56630687948871) (lf 1135037413930401964) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 1597536) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 5704933395) (lf 3187075)) (node (lf 46732801155093) (lf 103366241058964) (lf 53332555767885) (lf 3473729)) (node (lf 14698111123) (lf 11806208975238779502624) (lf 1892455) (lf 3285391)) (node (lf 6641602578041397330052) (lf 745549) (lf 1657385143260282928) (lf 12885426211))) (node (node (node (lf 84122371432583) (lf 15772319828) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 119311307530437) (lf 3211535)) (node (lf 117110136316053) (lf 12819325083) (lf 1135028616763703500) (lf 3162443)) (node (lf 6375858209) (lf 1153027620096835744) (lf 1071983720075411622) (lf 3391869)) (node (lf 15503581351) (lf 6241755205) (lf 1728691) (lf 1925155))))) (node (node (node (node (node (lf 286739) (lf 16912449571) (lf 286739) (lf 286739)) (lf 10920688686960707141640) (lf 14832771277) (lf 17181909208)) (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 4362477615) (lf 972894631594852500) (lf 3375385)) (node (lf 1237015) (lf 35738222026805) (lf 53332690001999) (lf 3342667)) (node (lf 1318945) (lf 811075) (lf 136355080093924) (lf 3539325))) (node (node (node (lf 2483200005) (lf 12080144436) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 7449731087) (lf 1711436586065690716)) (node (node (lf 26939175854089) (lf 15435915366) (lf 26939175854089) (lf 26939175854089)) (lf 106114751733905) (lf 972895731106496662) (lf 3375401)) (node (lf 1253401) (lf 106115557138605) (lf 12986944728738600452128) (lf 3178845)) (node (lf 303139) (lf 125908377182341) (lf 7315693613) (lf 117657408552976))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 11879686309) (lf 6510223437) (lf 7449862207)) (node (lf 14161191059) (lf 33538661720085) (lf 14967087323) (lf 3391797)) (node (lf 119307280490633) (lf 516155) (lf 1603336999258325028) (lf 3506533)) (node (lf 88255274378863047984037892) (lf 963883583311200390) (lf 909391) (lf 10201333784))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 7449468967) (lf 14295916691) (lf 3293443)) (node (lf 10268876947) (lf 12752142502) (lf 12839366271999406669900) (lf 3227973)) (node (lf 12684894349) (lf 141300197744817) (lf 1612345298024710182) (lf 3482023)) (node (lf 1368103) (lf 1794253) (lf 1007699) (lf 14227767331)))) (node (node (node (node (lf 1335429) (lf 11274838056) (lf 1335429) (lf 1335429)) (lf 1333091880732491784) (lf 15906480325) (lf 1024123)) (node (node (lf 756688309476966532) (lf 138552827412566) (lf 756688309476966532) (lf 756688309476966532)) (lf 4362477613) (lf 52232641372183) (lf 3490073)) (node (lf 5838675991) (lf 68723839311925) (lf 794719) (lf 3391829)) (node (lf 4362346513) (lf 1859779) (lf 1925227) (lf 3441023))) (node (node (node (lf 10000343173) (lf 12080382004) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 16040730831) (lf 141304224768221)) (node (node (lf 97317584773257) (lf 2031723) (lf 97317584773257) (lf 97317584773257)) (lf 1466419) (lf 119311441764505) (lf 3506473)) (node (lf 18143619751945) (lf 139101174472877) (lf 1585320401323032608) (lf 3375457)) (node (lf 1351843) (lf 1026937276495052932) (lf 68726792429613) (lf 15771762704))) (node (node (node (lf 4764917767) (lf 16644571200) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 6510223377) (lf 210014103650366)) (node (lf 7748434236364146507923) (lf 11363464594523139899412) (lf 14967070875) (lf 3522869)) (node (lf 972865490711134356) (lf 105565935583406) (lf 128108474179749) (lf 3424615)) (node (lf 99517145063557) (lf 5436399625) (lf 131407143362735) (lf 15771828248))) (node (node (node (lf 1677795333) (lf 16912449603) (lf 1677795333) (lf 1677795333)) (lf 12819243183) (lf 1744981) (lf 3449251)) (node (lf 14295408787) (lf 104465551376534) (lf 12839492374438441812044) (lf 3293511)) (node (lf 990879889287708812) (lf 141300197728417) (lf 128108608413863) (lf 3391859)) (node (lf 10846892702916925472774) (lf 1925327) (lf 679987) (lf 786467)))) (node (node (node (node (lf 1597575) (lf 11275075624) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 1695823) (lf 1007675)) (node (node (lf 11611021453) (lf 1925216) (lf 11611021453) (lf 11611021453)) (lf 4362477585) (lf 1540282755446259734) (lf 3326235)) (node (lf 10268893331) (lf 11658900736126696767532) (lf 6376054863) (lf 3539285)) (node (lf 53328528744465) (lf 6778691653) (lf 1007723) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 15772057652) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 13893165199) (lf 141304224653533)) (node (node (lf 7674638256168252850316) (lf 16913465468) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 119311374647448) (lf 3244331)) (node (lf 1261025489527685128) (lf 16980091061) (lf 15504023779) (lf 3490145)) (node (lf 1351717) (lf 6912925767) (lf 130307497500845) (lf 10939990040))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 1728595) (lf 17249042624)) (node (lf 46732801122323) (lf 103366241173652) (lf 53332555817045) (lf 3375425)) (node (lf 1269787) (lf 11806208975238779502624) (lf 1044961022799544484) (lf 3178861)) (node (lf 125906229502117) (lf 180324605132808) (lf 7315529777) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 125358553464916) (lf 2751602697) (lf 2751602697)) (lf 11745419407) (lf 1531274456545771540) (lf 3383707)) (node (lf 14295441557) (lf 12819341499) (lf 14832804045) (lf 3457353)) (node (lf 990895282853150860) (lf 1153027620231151776) (lf 1071984270166999206) (lf 3187075)) (node (lf 15503532199) (lf 5436448837) (lf 2056371) (lf 15435874339)))) (node (node (node (node (lf 1089541) (lf 15771959336) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 6375989319) (lf 2072701)) (node (node (lf 918828891648401540) (lf 15301697636) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751783057) (lf 119311441649815) (lf 3309861)) (node (lf 14429659287) (lf 139101174472891) (lf 14967062734) (lf 3473751)) (node (lf 12953329817) (lf 55531042021381) (lf 2056427) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 1712209) (lf 1153060609606910140)) (node (lf 1812127763) (lf 1482805) (lf 6241869907) (lf 3211569)) (node (lf 119307817394327) (lf 4362592315) (lf 55531981545509) (lf 3375461)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 1957999) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 6107619411) (lf 3195139)) (node (lf 46732801122309) (lf 12819259559) (lf 68725987057749) (lf 3506497)) (node (lf 119859250946194) (lf 1441187619047604256) (lf 61029808136231) (lf 3375473)) (node (lf 8412526040113757855906) (lf 745551) (lf 1657385143260282928) (lf 12886237248))) (node (node (node (lf 92918464454791) (lf 16644735060) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 117112149942421) (lf 3326223)) (node (lf 12147925125) (lf 16845889723) (lf 1826911) (lf 3195211)) (node (lf 6375858199) (lf 1597507) (lf 136904835916005) (lf 3416479)) (node (lf 15503515783) (lf 7315497029) (lf 137454121795762) (lf 1335403))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912769148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508196) (lf 15906513101) (lf 16712007896)) (node (node (lf 92919001391241) (lf 14362173526) (lf 92919001391241) (lf 92919001391241)) (lf 3288719377) (lf 990909030104334484) (lf 3408153)) (node (lf 1677910035) (lf 68723839311931) (lf 6510338135) (lf 3359055)) (node (lf 2214797329) (lf 1614019) (lf 128108541542568) (lf 3359103))) (node (node (node (lf 4630683653) (lf 13087703092) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 100949364644900102929432590) (lf 1711436586065690684)) (node (node (lf 44531361898505) (lf 15772467302) (lf 44531361898505) (lf 44531361898505)) (lf 864788446912544936) (lf 999917878962077846) (lf 3408169)) (node (lf 18143619768341) (lf 12953559221) (lf 1585320401457348640) (lf 3277149)) (node (lf 319523) (lf 1026937276964839618) (lf 8389501005) (lf 9664462864))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 12685025453) (lf 663629) (lf 210014909087838)) (node (lf 10403111059) (lf 1387141674136125476) (lf 16846135515) (lf 3424565)) (node (lf 119307817394313) (lf 516143) (lf 13134568224772871192612) (lf 3539301)) (node (lf 99517413531813) (lf 1035941177349128326) (lf 909359) (lf 125354526933016))) (node (node (node (lf 1677795335) (lf 1925315) (lf 1677795335) (lf 1677795335)) (lf 7449600047) (lf 14698602707) (lf 3326211)) (node (lf 99516071190675) (lf 12752142486) (lf 12839492374438441861204) (lf 3293509)) (node (lf 14832377997) (lf 141300197744801) (lf 1612349146650951718) (lf 3506545)) (node (lf 25841275035655) (lf 1925325) (lf 1007667) (lf 14228414548)))) (node (node (node (node (lf 1597573) (lf 13087604776) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 13758931085) (lf 8389615707)) (node (node (lf 1207006484530044932) (lf 15301640288) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416572945) (lf 1540282755446358086) (lf 3522841)) (node (lf 47830433718279) (lf 68723839311917) (lf 6376087639) (lf 3424597)) (node (lf 6509830161) (lf 1613893) (lf 893035) (lf 3473791))) (node (node (node (lf 11074084997) (lf 125356405981236) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 14027448463) (lf 141304224768189)) (node (node (lf 6493974569610265067656) (lf 2031851) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 136903762043033) (lf 3522857)) (node (lf 10330320810210796666888) (lf 16980123837) (lf 1859683) (lf 3408225)) (node (lf 1368227) (lf 1630279) (lf 110016824868412175078228012) (lf 16644177936))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 663569) (lf 1720442135247568958)) (node (lf 1220629) (lf 1387141674136010772) (lf 14698569883) (lf 3178813)) (node (lf 972861642219094152) (lf 1581121) (lf 130307497435301) (lf 3457383)) (node (lf 125906229469349) (lf 5436383241) (lf 131407344681134) (lf 16644243480))) (node (node (node (lf 2751537157) (lf 16913031292) (lf 2751537157) (lf 2751537157)) (lf 11879702671) (lf 51132995624981) (lf 3482023)) (node (lf 117110136283283) (lf 1531963) (lf 139103053766869) (lf 3375433)) (node (lf 990895282853200020) (lf 141300197630113) (lf 127008828350631) (lf 3506547)) (node (lf 10847144907794593103878) (lf 1794243) (lf 1666398938913718322) (lf 1335392)))) (node (node (node (node (lf 1335443) (lf 125355600674856) (lf 1335443) (lf 1335443)) (lf 1044931881915957412) (lf 5436465223) (lf 16980599003)) (node (node (lf 13758505101) (lf 2031712) (lf 13758505101) (lf 13758505101)) (lf 91880723694654925561987088) (lf 12617996332616565440534) (lf 3359007)) (node (lf 118207768879251) (lf 11658900734477227950124) (lf 6376054863) (lf 3359063)) (node (lf 53330676293657) (lf 5704818693) (lf 1941739) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 16644472884) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 16040845519) (lf 141304224653501)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 136354006220952) (lf 3309867)) (node (lf 1261025489527668744) (lf 16980091053) (lf 8634112179769926238370) (lf 3514795)) (node (lf 29140078370853) (lf 5839052807) (lf 139104127393965) (lf 92369177608216))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 5839167571) (lf 17249009856)) (node (lf 29138736029701) (lf 99517749035156) (lf 68725987057755) (lf 3408193)) (node (lf 1270064576834265106) (lf 1441187619047702576) (lf 1062975421309026468) (lf 3309933)) (node (lf 125905692565637) (lf 180325276237832) (lf 202317522370640) (lf 12080021539))) (node (node (node (lf 2751668233) (lf 126458065109076) (lf 2751668233) (lf 2751668233)) (lf 16040452263) (lf 1531270608053633044) (lf 3326217)) (node (lf 99516071190661) (lf 12685107355) (lf 16980353237) (lf 3490121)) (node (lf 4228128791) (lf 9445602264933595480224) (lf 1044962122311188646) (lf 3219847)) (node (lf 127004935774343) (lf 6241787981) (lf 1859795) (lf 15436374118)))) (node (node (node (node (lf 1409359877) (lf 16644374568) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 7449731143) (lf 68727732019293)) (node (node (lf 3154255887) (lf 15772450916) (lf 3154255887) (lf 3154255887)) (lf 106114751766697) (lf 118211661586583) (lf 3211559)) (node (lf 14429642899) (lf 12685107381) (lf 53332690051153) (lf 3490135)) (node (lf 12953329809) (lf 97926681115943859833552900) (lf 1941613) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 6510223439) (lf 1153060609606779068)) (node (lf 5570224147) (lf 33538661834789) (lf 8255152219) (lf 3244337)) (node (lf 119307280507017) (lf 4362592303) (lf 59930162274341) (lf 3391845)) (node (lf 55528088969221) (lf 127008023109831) (lf 909415) (lf 13087473688))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 3288719375) (lf 5839151123) (lf 3227907)) (node (lf 10182836929063844724740) (lf 12819259543) (lf 68725987057741) (lf 3522881)) (node (lf 10805747853) (lf 1441187618913386528) (lf 1612349146651181126) (lf 3408241)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 202317522141232) (lf 548899))) (node (node (node (lf 92919001325703) (lf 138552693194836) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622121) (lf 121510599237781) (lf 3522833)) (node (lf 14295408773) (lf 12550824091) (lf 53332690034775) (lf 3244363)) (node (lf 10551960982613844508694) (lf 565315) (lf 128108608659625) (lf 3441021)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 141303956185305) (lf 1925283))))) (node (node (node (node (node (lf 1106053) (lf 98967321215016) (lf 1106053) (lf 1106053)) (lf 1333088032240467976) (lf 14027432077) (lf 140754200363224)) (node (node (lf 684626317392527492) (lf 15772336214) (lf 684626317392527492) (lf 684626317392527492)) (lf 35737416605737) (lf 990910679573102740) (lf 3424537)) (node (lf 47830433718291) (lf 68723570860085) (lf 6510338135) (lf 3457359)) (node (lf 4362346521) (lf 1630403) (lf 136355080093864) (lf 3383707))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 14027448519) (lf 1711436586065559612)) (node (node (lf 82209907429036952849055752) (lf 16644882534) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 797232803100295312) (lf 999917328870719638) (lf 3424553)) (node (lf 13745439023113) (lf 139101174472885) (lf 12986944728738600452128) (lf 3293533)) (node (lf 417827) (lf 954875284410613892) (lf 8389500973) (lf 125353990062096))) (node (node (node (lf 1543626759) (lf 12885778496) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 6510223437) (lf 210014909087806)) (node (lf 14161207443) (lf 1387141674136125460) (lf 14832853147) (lf 3473717)) (node (lf 720660063086346376) (lf 12953575611) (lf 1603340847750348836) (lf 3359079)) (node (lf 95119098552453) (lf 5436399685) (lf 7449927759) (lf 126454038577176))) (node (node (node (lf 2751537159) (lf 2031683) (lf 2751537159) (lf 2751537159)) (lf 7449468943) (lf 14430134419) (lf 3350935)) (node (lf 117108257235091) (lf 11946737814) (lf 12839492374438441861196) (lf 3211591)) (node (lf 14832607393) (lf 106115557105825) (lf 13208364209366475784230) (lf 3539313)) (node (lf 56628003282983) (lf 1695939) (lf 811091) (lf 14362001443)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 15906611405) (lf 8389615675)) (node (node (lf 9731940485) (lf 15435874400) (lf 9731940485) (lf 9731940485)) (lf 4362477609) (lf 1540282755446358038) (lf 3244315)) (node (lf 5838659603) (lf 68723570810925) (lf 6376087639) (lf 3473749)) (node (lf 6510092321) (lf 5704884293) (lf 909419) (lf 3506559))) (node (node (node (lf 13221568645) (lf 126455917625396) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 14966972615) (lf 139105067180253)) (node (node (lf 7674566190327676371080) (lf 16912449643) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 136903762026649) (lf 3162411)) (node (lf 1261025489527685140) (lf 12685058221) (lf 6913040483) (lf 3440993)) (node (lf 1466531) (lf 5839118407) (lf 139104127590605) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 6510223377) (lf 141304224751809)) (node (lf 29138736029715) (lf 103915996881045) (lf 16846119067) (lf 3326269)) (node (lf 972865490711134344) (lf 35738356260913) (lf 1062977070778040516) (lf 3506535)) (node (lf 125905424130181) (lf 180325276237892) (lf 7449976913) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 51132995510293) (lf 3514795)) (node (lf 10268876933) (lf 4228358203) (lf 16980353243) (lf 3408201)) (node (lf 990895282853200012) (lf 869299194305052832) (lf 131407143297191) (lf 3252619)) (node (lf 11745435815) (lf 1925339) (lf 2056419) (lf 15301640227)))) (node (node (node (node (lf 1597587) (lf 126455112319016) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 7449747535) (lf 16980598971)) (node (node (lf 11610988677) (lf 16912449632) (lf 11610988677) (lf 11610988677)) (lf 106114751783081) (lf 119311441748167) (lf 3522847)) (node (lf 10268893319) (lf 106115557187765) (lf 778327) (lf 3408215)) (node (lf 53330676293649) (lf 6778560517) (lf 1958123) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 138550545711156) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 14966972559) (lf 141304224522429)) (node (lf 7674638256168252833928) (lf 1532083) (lf 1794139) (lf 3326251)) (node (lf 119307280507029) (lf 1564735) (lf 1876069) (lf 3539297)) (node (lf 55528357437477) (lf 6912794631) (lf 1067481769849749676) (lf 98966247473176))) (node (node (node (lf 13355835527) (lf 786499) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 6107603027) (lf 3162371)) (node (lf 46730922074117) (lf 846776247694688404) (lf 68725718605909) (lf 3440961)) (node (lf 12550627475) (lf 1441187619047702560) (lf 1062977070777794724) (lf 3342701)) (node (lf 125906229436549) (lf 180325276221448) (lf 202317522370608) (lf 12080930868))) (node (node (node (lf 79790579942186610048679940) (lf 14227955796) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 1531274456545656852) (lf 3244301)) (node (lf 117108257235077) (lf 16845873339) (lf 16980353229) (lf 3539273)) (node (lf 6375612439) (lf 1153027620231053472) (lf 1071984270166769830) (lf 3375485)) (node (lf 11745419399) (lf 7315529805) (lf 1859763) (lf 876579)))) (node (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 385069) (lf 5302181903) (lf 68727731888189)) (node (node (lf 9961593105863934074886) (lf 16644866148) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 97318390276241) (lf 999917878962176198) (lf 3227943)) (node (lf 14429642887) (lf 139100906021045) (lf 53332690051105) (lf 3539287)) (node (lf 106113677861009) (lf 125908377247941) (lf 8389501029) (lf 13087408144))) (node (node (node (lf 1105927) (lf 117660629778496) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 663631) (lf 1139548160517701820)) (node (lf 10134659219) (lf 33538661834773) (lf 6241869851) (lf 3309873)) (node (lf 88520954912905) (lf 4362592303) (lf 1603340847750594628) (lf 3424613)) (node (lf 55528894341157) (lf 127007486173319) (lf 7449927759) (lf 116558433779736))) (node (node (node (lf 7305658333200028598407) (lf 15435874371) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 14430150867) (lf 3252619)) (node (lf 10182981044251920580612) (lf 12013854871) (lf 68725718556749) (lf 3547567)) (node (lf 12684894357) (lf 106115691421873) (lf 1612349146651181094) (lf 3441009)) (node (lf 8412526037914533249156) (lf 1695949) (lf 202317387923504) (lf 1597475))) (node (node (node (lf 84122371432581) (lf 14362083414) (lf 84122371432581) (lf 84122371432581)) (lf 3288719401) (lf 990910679573217476) (lf 3178773)) (node (lf 14295670933) (lf 16845856923) (lf 6510338139) (lf 3260747)) (node (lf 10551960982613844508686) (lf 581699) (lf 136904835915945) (lf 3473789)) (node (lf 1384489) (lf 7315496973) (lf 140754200363224) (lf 2031651))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fa45ac3b30919 0x22e618088b789ea 0x1a1c45dc7710e5d 0x22fe15882e4917b) (w 0x230607d81cb05b1 0x123a461c60b0c91 0x9340b448c588aa 0x178c23848c78496)) (q (w 0x1df438788c98c46 0x1cfc3a0866b0cda 0x232e2cf83930a8e 0x1cf2466c5e30c91) (w 0x23463ae88cf8ef6 0x1a0c33987150925 0x235628388d38266 0xb1a46bc5070925))) (q (q (w 0xc9416948d981b2 0x23763c3871491b7 0x1dec3bc48df8dda 0x188c471c72d11c3) (w 0x1374473c52511cb 0x17dc2b948e98b52 0x23b62de864691d7 0x5ac0b982f502b5)) (q (w 0x23be46e868285eb 0x17ac24748f1891e 0x23d62f8848091e7 0x115423948f78c72) (w 0x39407a801891f3 0x23f63c3878491f7 0x189c32488ff8eee 0x1d72480c60b0a2e)))) (q (q (q (w 0x1754311890391c2 0x235e08588d6920b 0x241e33987850c95 0x225c484c64f1081) (w 0x2436297855c9217 0x1b4a487c0f90901 0x1c221a9c353120e 0x1b52488c7150f0e)) (q (w 0x1e1c39549138ef6 0x14a448bc785122b 0x246e48884749233 0x1da633987690bd9) (w 0x1b4c33987850c91 0x247e3b886c4923b 0x24863a687630e35 0x1c2a491c5e70a85))) (q (q (w 0x249e39689258ef6 0x202442585811085 0x245648a87149253 0x24ae33987150919) (w 0x1caa496c9150919 0x19cc3604907920e 0x24c639a8732925f 0x24d629489338db6)) (q (w 0xb2249bc9130d85 0x191249cc6690d86 0x1dc4386493b8c16 0x19bc36482c8927b) (w 0x178c322493f8e22 0x14aa4a1c48d1283 0x1c2c33489458e5a 0x252648c8648928f))))) (q (q (q (q (w 0xd724a5c60b0c8d 0x24d41ae494d8daa 0x25463c386d2929f 0x1e1433986d306b5) (w 0x51a4aac64712a7 0xa74119495781e2 0x256e0cd814692b3 0x18fa4aec33706b5)) (q (w 0x1d6a4afc4d10b3a 0x258e3a389618f0e 0x1c024b2c5f30c75 0x88c1ee86b50e52) (w 0x25a60f882e692cf 0x3b44b5c2b505a5 0x25be076801892db 0x250e20f84231285))) (q (q (w 0x1ada4b8c3270c79 0x53a35bc2230cce 0x12024b9c83d0336 0x7c4174497588be) (w 0x25e615c82e492ef 0x18f24bdc5e90a85 0x185c119497d8666 0x2606282852892ff)) (q (w 0x260e33787330a51 0x209a4c2c93506b5 0x192a4c3c0f101e6 0x13d424049898b7a) (w 0x263615882d29317 0x1ccc33786db06b5 0x26461218232931f 0x624c9c77b0d85)))) (q (q (q (w 0x1b22434c80110d2 0x11d24cac7110e6a 0x1d8c387493f927e 0x150c23a89978e82) (w 0x266e0f985769333 0xba24cec33305a5 0xac44ce499f83de 0x1f124d0c0ff133b)) (q (w 0x25443c249a38b3e 0x26964a9864a92a3 0x251c23b49a78b7a 0x26a639a8710928f) (w 0x21024d5c4db0f9d 0x6b410c49ad8336 0x167432049af8356 0x26ce3c387469363))) (q (q (w 0x184432449b58e76 0x26e62fc82e6936f 0x624ddc5e50c91 0xaac17349bd81c6) (w 0x270627783f0937f 0x88a4e1c5eb08e9 0x25843c249c58d6a 0x192c4e3c5dd12c3)) (q (w 0x272e07f82d29393 0xb224e6c5bb0c95 0x1b0c4e7c6490bca 0x274633986690f0a) (w 0x123a4e9c95311d9 0x1c543c289d5919a 0xb9a4ebc72b0ce6 0x624ecc1ad035e)))))) (q (q (q (q (q (w 0xde24edc1170226 0x1df24eec19b065a 0x1dc43be491f923e 0x25be080896e93bf) (w 0x5424dec0ef1379 0x18924f0c18300c2 0x167c43949e391fe 0x2796313862509b6)) (q (w 0x279e138826906dd 0x1de24f4c5510f89 0x1dec35249139226 0x5324f6c6c313d7) (w 0x3bc0a849ef819a 0x1a9c3b886d693e3 0x27d6282848c93e7 0xb1a4fbc6730e2a))) (q (q (w 0x2d43c949f98bd6 0x7cc3da49fb8306 0x27fe3b8871893fb 0x280e2468a018f16) (w 0xd6a502c56b0c09 0x28260c78a078682 0x6cc0dd859d13d1 0x1a9c3b082050bbe)) (q (w 0x1b5c36c866b0cda 0x282e3b886f093d3 0x283e1ea8a0d8e5e 0x27a45044a118a52) (w 0x18403989fa93d3 0x1bb439583d50a52 0xd0c1a2822293f7 0x285603987929427)))) (q (q (q (w 0x1bb44fd83d50542 0x28663b7865c942f 0x284c50dc0050d66 0x124c32480bd0222) (w 0x19cc38a8785091a 0x8cc00d8235142e 0xb9415c82b70032 0x1ec43e583ad070e)) (q (w 0x287628287bb0f92 0xe342ef854f1345 0x285c1e7827b0b72 0x1f2c376875b13f6) (w 0x28724d1c7cf0892 0x124c3248103066e 0x268c33987150f0a 0x141402e81ad075a))) (q (q (w 0x268e3e7860b0892 0x167c1c6854f0f89 0x1bc431183cf0b3a 0x27ee334866b0ef2) (w 0x153c2a9824f0b71 0x7e44d189fc942f 0x18041ef87b90c9e 0xe1c1e18433084e)) (q (w 0x1f042b5805d0ada 0x8ca4d1ca050952 0x18dc2424a1d8662 0x287e16a82d90bf2) (w 0x1b0c24685eb0591 0x1a9433986690e2a 0x28860dd82050d46 0x154c2d8803703b1))))) (q (q (q (q (w 0x1edc51087c50a9e 0xeb41c380cd12de 0x1dc43534a238f6a 0x814513c75f144b) (w 0x154c2ce81b30bbe 0x13442424a298a9e 0x1cbc246852108a6 0x1a9c339866b0e2a)) (q (w 0x1eda515c5050d46 0x1f140d981bb143e 0x287250fca29040a 0x28b61698a1d863e) (w 0xeb45118a2b143d 0x15ac02e81e3035a 0xd3432985050ada 0x14a250fc7b5051e))) (q (q (w 0x1bc4335872f031e 0x7cc50f838d079e 0xeb430084491346 0x12a43e085050ad6) (w 0x286437e49a3940a 0x80a502c3dd000a 0x2866397866b0d4e 0x17ec17282fb0c31)) (q (w 0x23942904a1f8572 0x288e471862691cb 0xe8c50b4a2b8a56 0x28c62f08540945f) (w 0x1c22519c2b105a9 0x1dec3774a3593ee 0x28e61e78a378e16 0x122451dc4b30c09)))) (q (q (q (w 0x268c51fc56b147b 0xac44f487b69483 0x15ac4fe828f03c6 0x193c3dc84490ada) (w 0xfc423286150bf6 0x1f041c387cb077a 0x153a4f4c56d1482 0xe341c987c50b5e)) (q (w 0x290e2d7855093fb 0x1843c98095015d 0xd6c1048183032e 0x19bc36b86ab0682) (w 0xf3c37886f50cd6 0x27f40f987b5051e 0x15ac0f183ad13d2 0x1ee44d187bf0ada))) (q (q (w 0x14a204ac4490c9e 0x29160c189e98a16 0xc8419a81f90465 0x11d40668a4502e6) (w 0x19a4335870b0e5e 0x27f41e786ef0de2 0x2542288403080e 0x15b42b581ad075a)) (q (w 0xef44d187bf0f96 0x2562248a410f82 0xc8619083350465 0x28219ac4f71381) (w 0x17404a827384e6 0x25652087c1077a 0x1922203c1bb0a85 0x142c4a449c1922e))))))) (q (q (q (q (q (q (w 0x1ee44a4c341031e 0x19924fec5e30892 0xad406546658cce 0x25432789fc8ccf) (w 0x27f62f3853e812b 0x19a4385873d08e2 0x3ec07480188e7b 0xadc2fd4a4185a6)) (q (w 0x1e3c4988520948b 0x1cb44fd872e948f 0xeb4305850b0a42 0x15ac22487cf09b6) (w 0x2544d187bf0ada 0x188c2e78644812b 0x1cac3bb878b0a42 0x1c5438c86730cd6))) (q (q (w 0x1c7639a871c9347 0x644b5c0e912d5 0x3a44ce48c19182 0xcdc304864893f7) (w 0x292e0dd82049493 0x2672526c2b70465 0x182c3114a4f81f6 0x294e2f3847494a3)) (q (w 0x185c1f885b50465 0xc84320863d0c2a 0x6ec2a34a55866a 0x2966224852894af) (w 0x25452dc56b0c01 0x24b64968524812b 0xd5a52ec3931085 0x29861638a5f926e)))) (q (q (q (w 0x1492531c4490a55 0x24542924a659446 0x29a625485fe94cf 0x235e339871511ad) (w 0x23560c4810b11a9 0x1aac535c7350de9 0x112410483d514db 0x19c43464a6f851e)) (q (w 0xf52538c1350d1b 0x7cc4074a7380ea 0x29de081813294eb 0x14a253cc4490bbd) (w 0x1d41034a7b889e 0x29fe1c9847094fb 0x11dc540c93d0ef9 0x154c2ce838d0c46))) (q (q (w 0x178c2394a838aa2 0x1df43888a858c4e 0x1b14364866b0cde 0x197c32e80048d8b) (w 0x19ac38684728cbf 0x189c163877d0bd6 0x153c44047118d8a 0x1c2a543c59d0b3e)) (q (w 0x9a41b849eb93d6 0x78c1034a8984e2 0x2a3603a8a6e9517 0xf4a547c8151086) (w 0x2a4e4038a9180ea 0x1c4254ac3931059 0xb9254bc0d90616 0x29360d681f9149a))))) (q (q (q (q (w 0x7cc54cc3931029 0xf8c1f28a1e9537 0x154401d8019074e 0x1bc41e74a9d8a9e) (w 0x11da54fc72f0cd6 0xac41684aa1819a 0x22ee45d86a69547 0xadc552c2fb0bf5)) (q (w 0x7e40d68233149a 0x2aa61588832954f 0x20b2356c6710d59 0xd343294aab8a7e) (w 0x11dc06c8aaa955b 0x1df4335870d0e7e 0x167c4164aab8c46 0x167c5488814955f))) (q (q (w 0x1c2c33486ef1563 0x2aac55780d908ee 0x3643778a929557 0x93c3bc8a830cd2) (w 0x16542ce8aa70c46 0x2aac302849b153a 0xeb41c384530bce 0x15b42b5805d035a)) (q (w 0x7cc235860b0c36 0x126c24b8a9c9527 0x205254ec3870c0a 0x2a745584aab8b3e) (w 0x1bbc3be86230b3a 0x1c2c38686690cd6 0x6b41d68a9308e2 0x186c2b6856b00ba)))) (q (q (q (w 0x2a4e0f9846b0c16 0x17441b783370c8d 0x14ac104818304f6 0x19bc3c2872f0d56) (w 0x1bc437a86730cd6 0x1d422483d50dda 0x186c32984db0c16 0x19ce22483d48ba3)) (q (w 0x19a43778aaf80ea 0xc042e886230ef2 0x2a5454d80d90e22 0x2ac626d860b03c6) (w 0x93c24d8497154d 0x153c2a986050b2a 0xeb4549838d1562 0x2a4e26d856d0ad6))) (q (q (w 0x88a338c6710d95 0x2a4c04a46cb9436 0x74c5514a1b94b6 0x1740d68a9c9527) (w 0x119c08e8aa69563 0x154c0e981d70032 0x3345194ab3835a 0x2acc1c6854d08ee)) (q (w 0x188c3be866b0e1a 0x1741c385950b3a 0x182c26d856d0ad6 0x15b42b58ab11436) (w 0x14aa558c61b08d6 0xe342a94ab3941a 0x179436282c6956b 0x2a5c18580d9156f)))))) (q (q (q (q (q (w 0x2ae622483ce952f 0x11ca359c6b30445 0x188a55dc6231502 0x178429f4abd8bc6) (w 0x188c5578aaa957f 0x19a433586ef0efa 0x1c3626d870b0e1a 0x279431183010ba1)) (q (w 0x19cc37786690ef2 0x182c26d846b00ea 0x279637e83dc8ba3 0x11dc54c81e30ba1) (w 0x174630584db0e1a 0x8ca386c3251181 0x1c342e848c1862e 0xeb41c38a1b0ca6))) (q (q (w 0x186c04a805d035a 0x26322e8cab114b6 0x1c3630d8653064a 0x8ca54cc1b31465) (w 0x286a555c32f063a 0x17440668a5b0e1a 0x1c364248aaa8ba3 0x1de423885e30c4d)) (q (w 0x1d8250dc6690e16 0x2ac639887618ec6 0x2b0e2958ac18bbe 0xb5a562c393079d) (w 0x1a12563c97d0be6 0x1bba564c6c30ef6 0xa3c5254acb919e 0x1bc45628a8e959b)))) (q (q (q (w 0x654294872f0cd6 0x1bdc3568206959f 0x2b4640480750ce6 0x1b0c38589c30591) (w 0xdc16946c38cd2 0x2b4e1a582e48e17 0x89c1c380190572 0x36436186ee95ab)) (q (w 0x2a3c54d8807158a 0x2a3422481d503a2 0x2b540f181b315a2 0x2a3440d81f9154e) (w 0x78c0d683ad15a2 0x126c24b864f0366 0x15b404a8a5b0c0a 0xb4a0e8c05d0ad6))) (q (q (w 0x7cc0e84a9b8496 0x2b5606c82c883a3 0x18b6168862d0bf5 0x2b141e88ab51085) (w 0x1d8c37943d18892 0xf4456bc689156b 0x2b5c09a43d1826a 0x2b6e05080b095b3)) (q (w 0x14a256eca3708e9 0x23c0b94adf941a 0x16c42858ace95c3 0x206c19a83ad0c7e) (w 0x1b5c1ad4335870e 0x954378827b0cd6 0xcdc5478099158a 0x1854172855107e2))))) (q (q (q (q (w 0x2a9c19a85f30c52 0x1124302849b092e 0xe1c1de8a55032a 0x15ac2b681f90642) (w 0x78c54681ad1036 0x6242944099875a 0x295622880b6866b 0x290c1d3802f006a)) (q (w 0x9ec3ce8a8f0aa6 0x8240c181930376 0xe1c06c83d115a2 0x1bd433786ab08d6) (w 0xeb440480750ce6 0x181424b862c87a3 0xf4441082b10c02 0x15b42b581e30132))) (q (q (w 0x7cc0e88095077a 0x7460c489e88133 0xf46378866b0e5e 0x18b603a8ad90ce5) (w 0x264521c64f0c01 0x16c42a840998ad6 0x154c1c68474951f 0x2b664928684959f)) (q (w 0x12571c4d908e1 0x4d232bc6590cae 0x196603a80d90312 0x196441b83231545) (w 0x181424d8497154e 0x1a2435582070366 0x1bcc37a866d0cde 0x2a3403a8673109a)))) (q (q (q (w 0x26445881f3103e 0x15ac0f183ad0ba2 0x290204cc0950ada 0x125e0fc82b11556) (w 0x1a242e8c7630d51 0x19b61d689f48cb3 0x28ea520c45513e9 0x26604c846b0ad6)) (q (w 0x124a572c9f70e55 0x19c456a4ae78206 0x40c19b88be95d3 0x68c0d38ad495d7) (w 0x2a1e1c68a8695db 0x1740d68387092d 0x125e0d6849695df 0x2bc62a7838d08e1))) (q (q (w 0x6cc0dd85531085 0x2bd63b8868695e7 0x1b5c5034af78dae 0x4d4343866b15f3) (w 0x1a1e282892c8cd7 0xe1c1e1492d89a2 0x2bf63958a5895f7 0x2b2609a8ac90591)) (q (w 0x2bfe06a806b0269 0x208442181bb15a1 0x13d43204b019012 0x14a446b872a9607) (w 0x2a3440748d78892 0x20f40f183ad03e6 0x25404c8a5b0c9e 0x124c57588cc960b)))))))) (q (q (q (q (q (q (q (w 0x141438a878513ea 0x20fc546881095d7 0x6541d688d6960f 0x8cc3148a4491af) (w 0x2a3c2a884791613 0x2c0456881b315e6 0x235c32788091042 0x12a41e183eb160e)) (q (w 0x78c0d683ad070e 0x193c2b6856b00ba 0x25452d8b050a16 0x14a223cc1f903e6) (w 0x181246bc449153e 0xfc223cc56b08f2 0x120c240840909da 0xe1c1e184a908be))) (q (q (w 0x6b41588a2c953f 0x6b402e896f03f2 0x28b65828479070e 0xeb45168a8d1091) (w 0x296c327809503c6 0x1cac3c38aea945b 0xef458385050a52 0x206c0ca8a9f0892)) (q (w 0x25bc0f183ad1012 0x7cc1c381ad00ba 0x193c5828479145a 0x154a23cc09514b6) (w 0x2bdc099496f8746 0x296e03a8132945b 0x12a41e183eb092d 0x15ac02e83870c0a)))) (q (q (q (w 0x2a7e2828524892f 0x26424b887915dd 0xe40ce8172892f 0xe9c18084d10122) (w 0x102c31286230b72 0x1e8454e85530b3a 0x6cc0dd829110e6 0x1de435582070412)) (q (w 0x1bd430586690cde 0x2a34339883d0dde 0x21f443c83ad070e 0x6ec103466980ea) (w 0x78c0d686688cdf 0x2542b6856b00ba 0x21bc23c8497104e 0x26453a8099147e))) (q (q (w 0x11e604980b28133 0x14a224bc07511a5 0x1bd62498669922a 0x2b5c09947798a0a) (w 0x29d603a8aaf147f 0x112453a87791021 0x142c56f4779875a 0x11240858811155e)) (q (w 0x12a40c483ad0ef2 0x26404a856b0c0a 0xe8c243409583e6 0x1de625486048133) (w 0x19ba53ac0750269 0x14144084a8d80ea 0x118c15c85fa953b 0x29c6538873695a3))))) (q (q (q (q (w 0x181256fc525019a 0x2542b58aeb895e 0xf3c1c68a2895df 0x201c562828f105a) (w 0x1c543c381f30dda 0x115441089f50892 0x209c41b88290c9e 0x2bbc2b683ad03c6)) (q (w 0x2542b58605095a 0x17ec08984689453 0x8cc17982f7117e 0x7e451982d30496) (w 0xfa451488fb0562 0x181425683c307d6 0x15ac02e8387035a 0x180457780950ada))) (q (q (w 0x237c3394a298ad6 0x11243344aef9482 0x5b2579ca410cd3 0x185c17b82ff09f2) (w 0x20f4577883e9603 0x2a745794aef8c9e 0x2b12579c80f1022 0x12b43024b058dda)) (q (w 0x2c2e04a856b160f 0x1bcc3b1871b1481 0x2c361c986f3879e 0x2284379838d142d) (w 0x15ac2b683ad161a 0x1fc05746f39116 0xf7c22486f2961b 0x2c2c02e83870786)))) (q (q (q (w 0x2a3c2348b088de7 0xe9c01d80090aa2 0x11a42fd43a5874a 0x8cc0ec82b70012) (w 0x153c2a986290b62 0x1e8c0398a6e8c53 0x24b40b84b09907e 0x11540a0818302b6)) (q (w 0x92c12180b11612 0x5040a28009007a 0x2bcc5538097044e 0x10cc21381830276) (w 0xf7c1d2864f0c0a 0x7e40f183ad0de6 0xfa40048469035a 0x2540f98b0b0786))) (q (q (w 0x1741c3856b0ada 0x2c0404b8232828b 0xc40a382df0bf6 0x56a018c1ad0052) (w 0x5cc31585fb056e 0x6b419089bd02d2 0x514018805d070e 0x1bcc1ef800908d2)) (q (w 0x2c2c02e83c307d2 0xe1c2b681f9012a 0x5160ab834a8063 0x5a426881830d0d) (w 0xc844de814502e2 0xe1c1d681ad08aa 0x2b320abc64f00ba 0x20fc4408ac514da)))))) (q (q (q (q (q (w 0x92e1d688110892 0x184577818f0d0d 0x18fc0cc84d1028e 0x17c411385b70136) (w 0x26f40a280cb0696 0x92c22a81570642 0x276c00c82b905ca 0x193c1d286290062)) (q (w 0x7e415d81ad0de6 0xe1c1e183e907be 0x7cc2b68b0b00ba 0x15ac0f183ad1452) (w 0x40c0a34031812a 0x1c6c29484930306 0x3343b887630e5e 0x292c51086a70d52))) (q (q (w 0xa3c282887300c2 0x20f43148a6f0892 0x21bc407864f074a 0xf7c1f4803110fa) (w 0x6b40f18b0b0786 0xaec02e8387075a 0x25451481f303f2 0x15ac300856b0ada)) (q (w 0xfac58383c28063 0x1741c38aeb0062 0x1a8a018c0950ad6 0x268c249409b8f0e) (w 0x188a0a2c50b0c16 0x268c52041578b3e 0x1282125c4db0c16 0xbf42fd43a588be)))) (q (q (q (w 0x141412542fd85fe 0xe1c1f583c28c53 0x1bc403086728c57 0x26f40cd8771028e) (w 0x51429081030e5e 0x2932353c4490a16 0xcdc5098103046a 0x1e3c38a88c30926)) (q (w 0x1ccc39587350f0e 0x169c18786248d53 0xd0c35a82230de7 0x1c044618729068a) (w 0x1dc41ee87770f16 0x1c6426e84d50f0e 0x182c24981450e2a 0x92c3f1884f10ee))) (q (q (w 0x5d452c41458a16 0x110c290492d8a16 0x1dbc37e83dd09ba 0x6400d80050cba) (w 0x27d4229845b143e 0x19243c587710e32 0x142c305861b125a 0x40c3f1884f10ee)) (q (w 0x1a9a32ec111021e 0x116c1ee883d09ba 0x230c4fa87010682 0x1ad43c787150e52) (w 0x1cac35487350f0e 0x1f8c0a2865d0e66 0x6b41258877109e 0x142c018856d075a))))) (q (q (q (q (w 0x104c1f48aeb0c56 0xe1c04a856b0786 0x2a1c1e7414580ba 0x1dc43c086f10c46) (w 0x1484399872f0e6a 0x51443784db0892 0x15b42b583ad15d6 0x142c018860b012a)) (q (w 0x51604a856b160e 0x1232125c9150a41 0x23c586441393fe 0x18ae3c081568adb) (w 0xeb44148629104d 0x2bac58581450062 0x2302018c56b012a 0x7e455541458646))) (q (q (w 0xe1c1e183eb035a 0x26340188b0b00ba 0xc404a81ad11f6 0x8ca018c38700ba) (w 0x175a04ac3190652 0x9fc18cc64512c2 0x102c2a843c38b8a 0x29b41e9465d8aa6)) (q (w 0x1aa61c684868d4f 0x120a35aca270411 0x1e1c39d46fd88be 0x145c1a086488e33) (w 0x23062f485408e67 0x2a0431348fb8592 0x82432c8134925b 0x1d410449a380ea)))) (q (q (q (w 0x540088120937b 0xecc28b849293b7 0x287e2f3855c9427 0x15241684a218922) (w 0x90c1684a298c76 0x29be124863b0be6 0x1912496c92d08e5 0x1c643c24a878b7a)) (q (w 0x271e4e38644954f 0xd2a577c7710f15 0x15d2579c225044e 0x482580c57b0a66) (w 0x5ca584c009000e 0x28dc1eb4b0b8126 0x277e4ef873e961f 0x2c4e2a38b118c4a))) (q (q (w 0xac4385c70b1545 0xe4c4918474962b 0x2c6608e8868962f 0x11ca58dc5e10c45) (w 0x4b258ec8c51222 0xe342aa4b1f8d1a 0x2c8e52e84749643 0x89c15981dd05a1)) (q (w 0xf5456b812c964b 0x16c02e82e695af 0x2ca60d982d8964f 0x2a8c05f803710d1) (w 0x1732595c2b105a6 0x17244b34b2d8862 0x237c1e94b2f8b8e 0x2cce29985729663))))))) (q (q (q (q (q (q (w 0x175c59ac7710ebd 0x9c40fe4b378e96 0x2ce62fc89b905ca 0x157a59dc75b0bb9) (w 0x14bc2de859f166e 0x54401682d4966f 0x23442eb4b3d81ea 0x2d062de855c967f)) (q (w 0xddc1bc83490129 0x2d162de85d69687 0x1cfa5a3c5e10ab9 0x265c29f473f8ee2) (w 0x1e1649787849693 0x1d2a497c59d0c75 0x182c4e34aef95de 0x1d363b1874c938f))) (q (q (w 0x1d1a5a5c11b13b1 0x167c312409b8136 0x2d361d685788e8f 0x2c4a5a7c1e30b76) (w 0x222a589c3930b3e 0xa845a14b518a2e 0x15ac1734b538466 0x2d5e08d8b558946)) (q (w 0x52a3a0c7630e81 0x18125acc14f0056 0x3c416c4b5b8af6 0x1bc659a86f096bb) (w 0x1cc22683d70bbe 0x2d7e2f982d2966b 0x11d426880cd0c7a 0x24bc2a34b6188e2)))) (q (q (q (w 0xb6416981b30be6 0x2d8e0fc82e2925f 0x150a5b2c3470465 0x3345944b67871a) (w 0x2da62de88749653 0x1c525b5c5bd0abd 0xe4c24885430e32 0x264238ac52f0766)) (q (w 0x14c2ba471984d6 0xb6415987189323 0x120a5b6c37905a6 0x16f44e34b6f81f2) (w 0x188c48185de96e3 0x2dd6017855296e7 0x2a062388a810c45 0xf5a5bbc38d07ad))) (q (q (w 0x19940024b79889a 0x2dee3058b728ccb 0xb9a5bec07307ad 0xa443d14b7f83f6) (w 0x2e0e179834a9703 0xb525c2c3411201 0x9d41714b8783ae 0x22fc13882e69713)) (q (w 0x16f41a94b8b8562 0x2e365c5823286a7 0x2e0a5c7c52f0abd 0xb525c1c8bf1716) (w 0x2b741e94a9b9536 0x145c1a083529723 0x78c19b82e886a7 0x2e56148879c9727))))) (q (q (q (q (w 0xba236ec6df0db9 0x11342ef426984d2 0xecc2978562972f 0x1674304863a9733) (w 0x1ccc500848e9737 0xa92500c60b0a2e 0x40c5004b9d8486 0xac45c182d2973f)) (q (w 0x2e8e14887929743 0x1e825d2c2910f5d 0x1540564ba78522 0x30c2fd4ba980a2) (w 0x2eb602c82e29757 0x15945d7caef0c95 0x1d2a5d8c3b30b7a 0x11343c9474b8ee2))) (q (q (w 0xcac18d82328ee3 0xd2413483769767 0x2c7622a8b1c84d3 0x104a5dac02f0905) (w 0x2c4a209c78b0a2e 0x1b7c34b4b138c16 0x278e4f188c28d2f 0x254a5dbc60b0e65)) (q (w 0x18ea4a9cbb70682 0xb4c5b685f30b2a 0x22825b6c32706e6 0x145c4614bb98726) (w 0xcc12681dc9777 0x9ce02a8272977b 0x18625dec1ab1779 0xe1c1e246198b36)))) (q (q (q (w 0x14d61c58534878b 0xe9a234c38908d1 0xe141d443a7870a 0xeae1c283aa8753) (w 0x17320fec1ad03f9 0x16542db45cd8b2e 0x16e62ca85b88b6f 0x7620eec1ab03b9)) (q (w 0x6ac0ef41d98356 0x7860d581e083bf 0x1c620edc1ab03b5 0x165c59647198356) (w 0x236e07888da965b 0x7aa2d6c58d0b59 0x6940f641eb834a 0xe761be839c83db))) (q (q (w 0x14c21ddc37f0775 0x68c0e145318b22 0x1c363ed870c8387 0x284a2b6c1990ad9) (w 0xcc45374a138216 0x2c961188b2494df 0x2cd24a1c5131285 0x163c5974b358522)) (q (w 0x2d4e0ce8b52965f 0x12331c6630009 0x1984002465b8cb6 0x19863578222800b) (w 0xf72111c6b10445 0x1bec1ee46af8df2 0x1be637f83dc8d63 0xf7237dc70107b9)))))) (q (q (q (q (q (w 0x1c1421243dd8e06 0x109638384248dff 0x14c2260c7210981 0x1dac2f645318e72) (w 0x17b63b685ec8e03 0x1bfa34ac7870d29 0x1e1c26046ff8f0e 0x1c063bd87008983)) (q (w 0x1a2a212c7630849 0x1b7c33e468b8e6a 0x19863b986608cfb 0x196a357c7730d5d) (w 0x1dd4111465b8eea 0x1ac63ba86b08447 0x1a7a34cc76f0d31 0x1dbc371469f8ede))) (q (q (w 0x1b8e3b786e88dbf 0x1be2002c7590009 0x1ca437246e98eb2 0x1bae39486ea8dcb) (w 0x198a37cc7290e4d 0x1ca437d46638e52 0x19ee368867a8df7 0x19d2349c6d10d25)) (q (w 0x1b4436746758da2 0x1b4643280188d9f 0x621f3c3e70031 0xe1400c43898712) (w 0x1c0e3ef8018870b 0x621bdc37b0031 0xe2c00c4387870e 0xf861f080188717)))) (q (q (q (w 0x621f6c3ed0031 0x217400c4705901a 0x1c8642880188e0f 0x62393c83b0031) (w 0x215400c472990da 0x1ce643080188e6b 0x623acc7bd0031 0x209400c476390b2)) (q (w 0x663cf80188ed7 0xfc200bc01707e1 0x4c1f8400d801a 0xfc63fe86d08027) (w 0x1c0a29ac1b10a69 0x1f841bd46d18342 0xe2e0d8838a86f7 0x1c12298c1a90a61))) (q (q (w 0x1fc438347038fa6 0x1c1e3f287208e0b 0x1ca2390c7db0e4d 0x1fa439a4727900a) (w 0x1cd63fa87388e53 0x1d8a39cc7b30eb1 0x1f5c3b547598fda 0x663cb80188ec7)) (q (w 0x23ea3b5ca4d05d1 0x44c390476d8376 0x25ec162476f822e 0xab436547738376) (w 0xb1c0dc8775855e 0x233c3b9477b859a 0x5c43447739326 0x1e1e456800d0026))))) (q (q (q (q (w 0x1e5e08b81130709 0x1e7e08b811310d1 0x19c439f88c10589 0x167c31287830efa) (w 0x7cc2ba47bd8376 0x16dc128863c8fa7 0x121c20585f10fbf 0xaa23fec8f70902)) (q (w 0x167c5cb42a984d6 0xfec4b3480d8526 0x15042a1858d0476 0x20ee1d9882e904b) (w 0x124c22e83b50cbd 0x143c37d4851891e 0x16f441745158a2a 0xac40e582d490ab))) (q (q (w 0x26e40f8838890b3 0x1f7e3ef863890bb 0x218608b81130ec5 0x177a432c1f30ae5) (w 0x113c436c20b144e 0x150247bc29100de 0xb142f086c70e82 0x23ee2cf81bb0f7a)) (q (w 0xdcc14d82a116c9 0xd241bb497b86f2 0x1ef42f288fa944f 0x23ee0ca8a628f7b) (w 0xd72526c1030945 0xdc1684b658602 0x8cc592cb250566 0xde41b98a6f04d6)))) (q (q (q (w 0x1d8453c4b6d96da 0xa3c2cf835d0db2 0xb645de817294f3 0x238458d8540972f) (w 0x115c5024b1b919e 0x11241eb4a0588b2 0x2b6656c8476977f 0x2acc1eb4bc1826a)) (q (w 0x2f0e356820a9567 0x179c16c81b30a85 0x2f1623b8471019a 0x2f125e3c24f0b6d) (w 0x2f1a5e2c925119e 0x13ec2534bc9881e 0x24944e182c69797 0x9244bf49c39326))) (q (q (w 0x1c42124c6410c7a 0x12a43014711956e 0x79c0f486ca92ff 0x2ade1938b6c8d97) (w 0xb4c01b824f03b9 0x190431e85f305a2 0xacc59282d296db 0xa8414d8232979b)) (q (w 0x2f46066898c979f 0x26da5e9c5cd0af1 0x111c1ee4bd589fe 0x17cc31f4bd78882) (w 0x2f6e2d085d497b3 0x177a5eec5f10945 0x14924afc52b12be 0x190c29445018a02))))))))) (q (q (q (q (q (q (q (q (w 0x1b3418a4bdf8bba 0xa3c1ae43158cc2 0x16342c785d697c3 0x6940d1820497c7) (w 0x2f9e26983dc97cb 0x20044568bcf0f59 0x1cdc3b38bde97d3 0x2cae08f8b2a97bf)) (q (w 0x1d5637d87550b59 0x2f545f5c9170a49 0x4ba5f6c4d309fe 0x14025f7c0d1020a) (w 0x2334239450189a6 0x1cb4395892511fa 0x2fce2688bf18a4a 0x2fd606681b305ad))) (q (q (w 0x289457a81350416 0x16002868097ef 0x1a06357872309d1 0x82a5fcc03b0751) (w 0x3fc2404bfb80ea 0x4042404bfd89ea 0x2d062978b4097ff 0x3400980170e41)) (q (w 0x82c29e85de9803 0x300e03a844907ae 0x301603a839307ad 0x14aa603c0930159) (w 0xd0c3244c09888e 0x3036309850b1817 0x303e03181090265 0x68c0d485410fdd)))) (q (q (q (w 0x304e0ad816e9823 0x21ac60ac59f0a7d 0x9ec0c18378982f 0xe0c60b885a9833) (w 0x136c2954c1786fa 0x307630587469837 0xb5a188c6cd0621 0xd41d44c1f8562)) (q (w 0xd6a610c485081a 0x183c3134c23867a 0x29462cf8a50984b 0x2c62613c64306b5) (w 0x97c3234b19823e 0xdf42384c2984b6 0x97c3254c2b8702 0x33409a4c2d84b6))) (q (q (w 0x4cc0248206985f 0x30c6356868d00c6 0x29fa619c18914c5 0x942a34c3588ae) (w 0x30e60128134986f 0x81a61dc5910a81 0x38261ec1a50346 0x12c2b14005800a)) (q (w 0x97c12c8b8e81c3 0x1a406b8134987f 0x106c210855c9883 0x30e60348c388843) (w 0x14fa070c04901c1 0x6f461b4c438a5e 0x31161938aa2986f 0x311e1fc83fd0a8d))))) (q (q (q (q (w 0x197c39280d109d1 0x1912624c9e50dd2 0x1922625c5930b1e 0xb62626c33b0c26) (w 0x5540be4c4f864a 0x314e22f848498a3 0xce41ab82f102fd 0x3156607865f0d66)) (q (w 0x18e262bc30106ad 0x105c3224c598b3a 0x30ea62dc5090a52 0xcec1ab4c3b8b1a) (w 0x317e55f862498bb 0x12630c43d07a9 0xec1c24c638172 0x1a7419c822298cb))) (q (q (w 0x14bc31081ed06ae 0x30e410385430a8e 0x317261ccc3b00d2 0x146c2534c5d860a) (w 0x30c45fa813498cf 0x11ca5fac68d00c6 0x1c1205ec0d1017a 0x30c600680170026)) (q (w 0x82a634c38d18a5 0x318a635c1bd00d2 0x82409981350092 0x4043934c6d97ca) (w 0x4d432c820a98df 0x31a60668c6898e3 0x82a62dc5e118b5 0x56a594c1351652)))) (q (q (q (w 0x1212639c1710012 0x192263ac45f01fe 0x6ac6324c77866e 0x31b66358c6c98cb) (w 0x2ca263cc4fb0949 0x3002594c68d0d5a 0xeb463c4c019092 0x16342c8853e98f3)) (q (w 0x31f6309864698f7 0x1ca263fcbcd0465 0x221c00b800d0026 0xc9407f898c9903) (w 0x321626d886f1907 0x30e2643c34906e1 0x9f414380050366 0xaec5948bf5183e))) (q (q (w 0x1bbc46786ad0dba 0x1a3409981350172 0x22c56d4c398dee 0xf8c3d6815b001e) (w 0x894113824307be 0x7741d4843b0896 0x2ef401d83d702e2 0x7fc0918c1f1872)) (q (w 0x212c44f88670ffe 0x1d463a838d0562 0x21ec44484d101fe 0x28341eb408b89b6) (w 0x28946364a0d8a52 0x2b6e1ae86d715ea 0x259c37b86dd18b9 0x137428e850907ae)))))) (q (q (q (q (q (w 0x247462e451d89aa 0x283421e89670676 0x2b6c143860b0a3a 0x22c1808aab04ae) (w 0x21ec63a838d00ea 0x134426d84dd09aa 0x22ac3ff88010576 0x222444f8867115a)) (q (w 0x27cc104408b9096 0xd3c461451d86b6 0x1cac36e88fd140e 0x142c2928a650e6e) (w 0x22e425808b0c16 0x2ca256dc6dd06ad 0x14aa594c6dd16ca 0x24741ab4a0f941e))) (q (q (w 0x1ab454582ea923b 0xf4c0ee86f715e6 0xb5c1c681b30076 0xeb419980ff18ea) (w 0xac445981ff094e 0xc525b2c45f09a2 0x1b5c0be835705e2 0x1a0c57a83410d2a)) (q (w 0x22ac3ff81030266 0x1a346178c529873 0x14a45068737071a 0xb5c1ef8bf8985f) (w 0xccc07f8c750a36 0xfd421e8681096e 0x22ac2358b65185e 0x134415888b310ce)))) (q (q (q (w 0x1d413e82871872 0x31225b2c2bb1096 0x1a345fa81351882 0x2fd43c8864897eb) (w 0x10f44b3833b0c26 0x134c1c98a0d0666 0xa1c5b2887b09b2 0x219c45587ff04fa)) (q (w 0xac403a889f1166 0x2fdc57c4b659096 0x2d9403a88b30666 0x27a57cc84b0562) (w 0x196c62a8679083e 0x2acc50783970096 0x4d405c86970dba 0x149439b868d0266))) (q (q (w 0x31344b3441f80ea 0x5c40a984c08cf3 0xb5c1a08bbd119a 0x184447e833309ea) (w 0x2d9622b84708983 0x19e42608c3510f5 0x33420f843d0886 0x4d4146827d050e)) (q (w 0x1a34594892511fa 0x149439b872d0e56 0x7fc158850b15f2 0x222443388ab0ffe) (w 0x227c04588b31096 0x287463f408b80ea 0x2bd436b8356883f 0x2bde57b81348983))))) (q (q (q (q (w 0x269257cc6170c7d 0xef42bc4b298682 0x136c641887a977b 0xb9c0d98a8a97eb) (w 0x4cc066810305b2 0xc0434686ad026a 0x2fd42928a650e6e 0x22c305850b0562)) (q (w 0x2cac1734a8b80ea 0x1a242e8820703c6 0x311406681b3026a 0x22cc19382b1133a) (w 0x22c44480751516 0x2a2e4ef853e8117 0x1cb2595c5d10415 0xeb42524bc5978a))) (q (q (w 0x2fde1ef851a97eb 0x22a61ac08f0165 0x2fcc320408b8312 0xb4c0ee824f019a) (w 0x2fce1588aa3162a 0xea261cc2f71799 0x312624084830812 0x2a8a5f5cbeb1185)) (q (w 0x3136527833303ba 0x2bd458a86d718ad 0x47c08e81330e0e 0x2c941a54af58206) (w 0x22fc5c58ba11706 0x2a8c58a81dc964b 0x2bde57b835a9707 0x303c5f78c410cbd)))) (q (q (q (w 0x31061c683d2981f 0x142c532c60b14c9 0x142427f86fa98ab 0x142427f89e498af) (w 0x120c2688ade98bb 0x2b7e22f84a908fe 0x31b622f84a90901 0x4ca526c3ad1499)) (q (w 0x40c10486598cb2 0xac417188bf03c6 0x14740f182e698eb 0xac463a833715ea) (w 0x11244c24af5851e 0x142c63ac341051e 0xeb42858a1098ff 0x322622f84a9093e))) (q (q (w 0x3345c5870d05a5 0x1a3409981350206 0x322441e8c050dee 0x31fc42184490562) (w 0x2832386c08b00ea 0x2b7e2248adf071a 0x2bd263fc1011465 0x2b7c41e4af595be)) (q (w 0x267256fc07515ea 0x11245064af5819a 0x1d456f8c7514ba 0x1c36045870d09f6) (w 0x289450587611805 0x149256fc6d70db2 0x136c5f84c0389b6 0x6bc0d582d098eb))))))) (q (q (q (q (q (q (w 0x322e0ce83789913 0x323609a88bd0a51 0x1d44c680cd0a16 0x1c3638683250892) (w 0x18ea5e8cbd10269 0xb4c16c85f31792 0x136c2cf873c9793 0x32461928c88991f)) (q (w 0x127a386c1890e19 0x3b41c34c938a36 0x177c5588526992b 0x32663068622992f) (w 0x11da489c91306b9 0x166429a4c9b924e 0x327628589a48a6b 0x276459c4c9f8682))) (q (q (w 0x249c239449d893a 0x182c4e94ca18a4a 0x2e3c10085d693a7 0x1d2c651c7610a82) (w 0x1e243c5878d119e 0x14bc305850b0c8a 0x1912652c59f0b7a 0xb4a653c525122e)) (q (w 0x281a654c0ff1556 0x654440828f15be 0x272a503c70d107e 0x320c25949cb8602) (w 0x1e044988a6295bf 0x167c30581890c46 0x1c345038c851102 0xdc419b8bf2990b)))) (q (q (q (w 0x11f4537850b10de 0x180c5b68b830306 0x193c1938ab7133a 0x221c0ff8c851116) (w 0x1c340458a070fd2 0x1c3621585cc8117 0x14a2465c4db1195 0x106e21e83cf0836)) (q (w 0xd6a140c2811845 0x16a429f4a07987e 0x30ac42745a98722 0x308e1d6849e97e7) (w 0x14a2642c40b0751 0x10542ae44218842 0xf3a210c421082e 0xb8a655c37f06fa))) (q (q (w 0xc2c3124cad83de 0x32c617d8618995f 0x180a659c0c708d1 0x64c53d4cb5895a) (w 0x32e607882d2996f 0x32ee2de860b1209 0xc662de860b0631 0x240265ec78f0c95)) (q (w 0x46c0a54cbf89a2 0x330e02983c49983 0x1c0a4c8c0511321 0x23742474cc5805e) (w 0x532664c72b198f 0x123a665c2e700a2 0x33242924ccd8bc6 0x334608d84a0999f))))) (q (q (q (q (w 0x17413a856f03f9 0x334e03f81508adf 0x128a66ac64f0c05 0x315266bc11b1372) (w 0x10bc1e24cd989b6 0x337625184a119b7 0xec42ae4cdf88ce 0x142c4c44ce18b7e)) (q (w 0x339647e8ce38682 0x2ac42954ce78e56 0xe4c4a34ce98bba 0x339e673852a99d7) (w 0x33b622984d1199d 0x33be01d854b03b9 0x33c60a5804f02a1 0xb54679ca9b03b9))) (q (q (w 0x33de2d8863e99eb 0x10742e2861312cd 0x23f4246864b0c92 0x1cac2904cf991ba) (w 0x2f2e2298bca99f7 0x33f62b880310ae5 0x22d42de871d1979 0x33fe0c78980997b)) (q (w 0x340645a891114fd 0x340e077807f028d 0x34162bd85330a9d 0x9dc5c44d078b3a) (w 0x342622f84a29713 0x22fa685c1fb1601 0x331a5d6c2b1175a 0x14a44a4872b0bc6)))) (q (q (q (w 0x343e02c81fc9a1b 0x33f24e0c9c10a49 0x1802688c57b0a66 0x170c3224d138af6) (w 0x41c08686649a2b 0x345e4f283dd10a2 0x170c1d789430dfd 0x157237fc8fd11ba)) (q (w 0x2f3c1bc49439242 0x14bc60a4d19833a 0x346e4b085d4982b 0x266268ec5bd150e) (w 0x241268fc52f0726 0x1c45bc4d218b3e 0x23744d98a209a47 0x185c1278b8c9443))) (q (q (w 0x2e36551863d0c82 0x349655183470e31 0x191a693c6ed07a9 0x2d2423a4d2995de) (w 0x34b607d8b869a57 0x11d2697c11f1a11 0xe4c23b49fd93fa 0x34ce29785409a63)) (q (w 0x135427e845b199d 0x34de29985fa9a6b 0x120269cc30b0f79 0x4ba69dc47f0072) (w 0x20c4f84ad995b2 0x30ae26d8c2a9a7b 0x216c69fc5bb1a21 0x1e3c42f8ac50c96)))))) (q (q (q (q (q (w 0x29ea6a0ccbd156a 0x3d41bd4d43831a 0xdf41bf8ab89a8b 0x352603083d29a8f) (w 0x352e00b800d06f5 0x51a6a6c60b0ed1 0x27dc3764d499a92 0xe0c1be840693ef)) (q (w 0x354619686409a9f 0x26126a9c54d0909 0x1b741ae49858a16 0x1d1633887449aab) (w 0x10bc2514d578592 0x12a42504d598942 0x35760c181729ab7 0x357e24084090905))) (q (q (w 0xd6a6b0c19b0295 0x15ec2ff4d63851a 0x359e0c3835a9acb 0x355a6b4c6710591) (w 0x12826abcd4f0376 0x12a46b5c49f00b6 0x2ebc2ae4d6d88be 0x35c61d385529adf)) (q (w 0x17526b9c0590945 0x11d26bac53f11a2 0x35de1be838101b2 0x216c6a38acb080d) (w 0xdf42bf857b1016 0x2b2c60b44078706 0x35e61be837f079e 0x35ee1c0837f13e9)))) (q (q (q (w 0x262a6bec07d0435 0x117c2558d7f81e6 0x133426384809b03 0x36162ce88b69b07) (w 0x12026c3c18706ad 0x4c6a54d8988c6 0x11342ee4d4b90c6 0x9442dc4d8b8526)) (q (w 0x363e073837a9b1b 0x15743a78a6b1955 0x364e14785dc9b23 0x35022edc7610bb5) (w 0x213c38d871d0892 0xe041bf84af091a 0xc2c1624d418a0a 0x22d446f8caa9b2b))) (q (q (w 0x3642655c3810892 0x36461c1837f0b7a 0x363a6cbc9190c95 0x3cc6364d8f81ee) (w 0x366e27a847e9b33 0x25d26cec3c5093d 0x2fda4bac0f90956 0x78c1044bf787c6)) (q (w 0x368623284a09b3f 0x215a6d1c0ef0299 0x145c2464da58a0e 0x36a60f982189b4f) (w 0x32aa6d5c60510cd 0x36b642b8cab8a0a 0x269a665c1171995 0xcdc1b28839051e))))) (q (q (q (q (w 0x1740a782e90306 0x13ec21783c500a6 0x217c40584a30942 0x16f46b749a78236) (w 0xb94252833709f6 0x269c59c85f9164e 0x217c6d688530236 0xdfc2c08b5b0c06)) (q (w 0x219c6d583830fc2 0x25764ae82ea9adf 0x1c6c55a8d4710ad 0xe041bf84911b57) (w 0x36be08d88530206 0x93c3b583371a81 0x34142a9885710a6 0x35bc43184ad0af6))) (q (q (w 0x350643385331b5e 0x36be4fa88df1a8d 0xdfc255885710a6 0x32ac4294db18702) (w 0x217c43384ad10ae 0x36ba655cd6f1a82 0x180a6a0c38106fe 0x134462c4d6f895e)) (q (w 0xb043804c598a7e 0x36ce261851a9b5f 0x1284251842f08fe 0x214c08d84ab08be) (w 0xc8431f4db59a82 0x14fc268886b0b3a 0x24944678bf31856 0xe0c1be88630fc2)))) (q (q (q (w 0x1741e24bf3909e 0x128c217856b1857 0xb942fc86050942 0x12b408d82e91b6f) (w 0x36ee20385849b73 0x83c66f8da306f5 0x18142038dbb03e2 0x32ac43384ad0236)) (q (w 0x28ca6d1cd4110a6 0x7c41068cdf1a8a 0x836256811b03e6 0x17c46a38bf30ddd) (w 0x208c106858516ae 0xb6c13886051b46 0x216c4338db9095a 0x8366a088531956))) (q (q (w 0x217c5abc4491b21 0xac43028823080e 0x12b408d820d05ce 0x36d46a0885310ce) (w 0x1746c7420d90ae 0x2fce0f982e6880f 0x532655c0f905a9 0x335a6a0c02f0072)) (q (w 0x1cca6a2c05100a6 0x2d5c42b4da391fa 0x36c44338b5b10be 0x363c2318d5e96af) (w 0x217c0fd83a906f6 0xe0c1bf81e30ac6 0xaac6a6437b841a 0x1cec4d9837b05ce)))))))) (q (q (q (q (q (q (q (w 0xe046d88d41182e 0x2d5c30d820d0706 0x35362fb82e696af 0x357c21784ed1a95) (w 0x117c25084a30902 0x10be5ab886b0956 0x158c1bd8b5b10bd 0xdfc4fa871b0e9a)) (q (w 0x78c25783830702 0x128c203842e86f7 0x35041bd885308be 0x219c2578857041a) (w 0xdec4dc8d7e86f7 0x2d5c4358867095e 0x15fc6d6885e86f7 0x2bac1bd811b10a6))) (q (q (w 0x3694249440790ce 0x202c6a7873b11ba 0x216c5198823080e 0x214c6328d8f0746) (w 0x46c08b81130f2e 0x1f841bf837b0206 0x35ec42b437b841a 0x146c25244079b56)) (q (w 0x269c2fc8b39164e 0x2d6c30286030b02 0xe9c1d583df07c6 0x214c08d84ad1a82) (w 0xdec10687e1080e 0xdee0c1814e841b 0x7b2106c20d10cd 0x9340ec43ab8d3e)))) (q (q (q (w 0x32e0ac80ca880f 0x1c1a217c1cd1465 0x21e4009800d002e 0x39407a870689db) (w 0x38c0778706934f 0x352e13785cc96af 0xf724acc29712b1 0x239a6a7c3fd0972)) (q (w 0x7626c7c4db0c16 0x98c0f54da58076 0x1f4a6d5c55d0ac6 0x4a42944dad8a66) (w 0x3fc16a412987aa 0x182c6534db18562 0xc8457c4db589b6 0x36c3324af98466))) (q (q (w 0x136c50d4db981a6 0x4c00b87389437 0x199a6ddc7cb001a 0x8ca333c46301da) (w 0x18f431c825105e6 0xdc01582129b7b 0x1dd63ba82c69b7f 0x15526e0c4b10295)) (q (w 0x15f46d645b38b66 0x17bc196863a9b5b 0x158c04d8be49b87 0x15ec3f983b3051e) (w 0x36526e2c1a9034a 0x23126cac1a3034e 0x1da467d4dc78e3a 0x112422a850509b6))))) (q (q (q (q (w 0x12b425787e70fc6 0x33ee30581a9034e 0x11542828dc70bd9 0x29ea2f6c1a9034e) (w 0x1f440c682911432 0x1b4403f80830f2a 0x1840d181a50226 0x46c3f38505009e)) (q (w 0x33ec0cd814b02a2 0x286632787eb1006 0x1f541858a5f1b29 0x1f640c783411742) (w 0x36b461e87d094bf 0x29fc23887ef0792 0x27346884dc7875a 0x16742a287ef0682))) (q (q (w 0x371c268846f0c7e 0x2e843ea82c50602 0x23f452088b50fe6 0x19c449288cf11ba) (w 0x1cdc396872b0d5a 0x3340d481a3034e 0x252430484550a0a 0xf5a2a2c7d90892)) (q (w 0x151467f49cd94da 0x12bc3f387e30892 0x297c40187d9095a 0x29ea2a2c0cd1432) (w 0x1e541a08293131e 0x14140a581830332 0x1e5404287d0931f 0x263a52fc293051e)))) (q (q (q (w 0x14724c7c7d9019a 0x69404287d10682 0x2f7a6e3c0610306 0x694101851d0d5a) (w 0x337c368451d8346 0x37262bf807d0106 0x113c6e4851d0fa1 0x60c3028dc70f2a)) (q (w 0x53452f80610296 0x263c3f3451d819a 0x28643ec85450a3a 0xffc046451d819a) (w 0xffe28e87ea811b 0x113c10188bb19fd 0x1fc04187950fa2 0x68c0d281130da2))) (q (q (w 0x1f9a101c04f00c2 0x297c3f582030236 0x1fca101ca190fb2 0x14760d2857f1762) (w 0x15161ad89f317c9 0xd0428e87d1051e 0x1f9c30287eb0a16 0x80c0a881830236)) (q (w 0x3432101ca190fb2 0x14760c785070892 0x80c25687e70fd6 0xffc0818a190fb2) (w 0x22c3f54203819a 0x1b445c381cb0fa2 0x28cc3f3811f023a 0x115438a43ff8562)))))) (q (q (q (q (q (w 0x2e6449084928e2b 0x40c5d0498f8766 0x4d409980cd14bf 0x1a242e88c3c9763) (w 0x6541a680751762 0x30f60f982e29763 0x192454383370fe6 0x1124294872b11fa)) (q (w 0x14141588bb10fa2 0x2fcc3f94dc7832a 0x237424788b50206 0x178c22485290e56) (w 0xac45d88dc70fa2 0x1cca5d8c1950a0a 0x237447e848f0bc6 0xb4c05f86d09b8f))) (q (q (w 0x7bc50e8dc9962a 0x68445f8bad05c6 0x31426e5c2b10ff2 0x1ba438f86910d2e) (w 0x23345ea8417091e 0x1f7411080030c96 0xfd46e583370fee 0x371c39585250a52)) (q (w 0x1a440aa4c518a0a 0xfd420c84bf0dd2 0x88400185290a4a 0x6040be87f70fba) (w 0x1e443c786971262 0x2162001c50b031e 0x263c3f942219b7e 0x16042bf85170fde)))) (q (q (q (w 0x13c08f821b0fce 0x3142348c103034a 0x61c001c7eb0006 0x47408987e70f62) (w 0x40c11086910da2 0x1f7607a8b868443 0xac408b81130da2 0x1ec40c385448fef)) (q (w 0x22a2a2c28f0fee 0x151462647f79762 0x9ac3ec82210fa2 0x8941a48b8b04e2) (w 0xc5e64221866e 0xcdc1a681870696 0x1f9c08b87b10206 0xb4c05f86d1023e))) (q (q (w 0x88450e8b150562 0x2db2001c1a10ff2 0x34941bc869102c2 0xb8400187d90c9e) (w 0xac416980bf0da2 0x1fe41108a1d162a 0xbec5d540038342 0x7cc11986d10a6a)) (q (w 0x1fe40d081c503e2 0x5845c645358562 0x1fe40d0864f06f2 0x1faa0b0c2b105a6) (w 0x1f6407887b10fee 0x1f4420f824302c2 0x2c5400182e70a6a 0x88450e82d105a6))))) (q (q (q (q (w 0xe15881a10ff2 0x342c64f85bd0fe5 0x1b443f58187164e 0x2c5407889fb0f62) (w 0xd1c3ec828f05a6 0x7343e881d30466 0x1fe41108a1d05a2 0xe00182b10342)) (q (w 0x2eb405f8a4f0da1 0xe4ce8003117e 0x1f9c0b0c4551401 0x3ec3f186d1023e) (w 0x40c001880301fe 0x13040974221817e 0x12cc24483fe883f 0x180c110812308d6))) (q (q (w 0x25fc5d887e68443 0x2ab43f582210fc6 0xecc46a42218006 0x112450743ff80ea) (w 0x88419287d88983 0x16615880591b92 0x17b42a2c0ff0fc5 0x47c3f387eb0c16)) (q (w 0x2c5416980bf0da2 0x1641718349028a 0x200c15887f90342 0x8843ec81030006) (w 0x8861a48cac80b3 0x2e2c3fc81a11555 0x73429a45ed80b2 0x10ec4a487ea8a6b)))) (q (q (q (w 0x1bc1468af68d23 0x2d40ae80b08fef 0x14402a8691173a 0x1e541a680e90da2) (w 0x14d43e881870fee 0x33458a82d105ce 0xcdc15885ed05a6 0x2e2c00188030c16)) (q (w 0x151205ac059117e 0x30443a189311806 0x1fac2cf81890a16 0x8cc0e987ef05a6) (w 0x22fc05a87d9068e 0x1fe402c8b8b0342 0x200c15885ed05a2 0xecc2b140598006))) (q (q (w 0x150205ac1a9034a 0x236c329415d8b3e 0x1ec43f58cfb0c06 0xac4001880300b2) (w 0x30444ef86228007 0x128a02cc7ef0b3e 0x2dac3f941a18236 0x68c0d28a7c8a6b)) (q (w 0x17b61c985428a8b 0x17b2348c11f12d1 0x1fbc368c1a90346 0x1fde07a88588f2b) (w 0xae0e5802b0431 0x1ffa3fccb670909 0x6640a340038006 0x263e0fc8b3291ab))))))) (q (q (q (q (q (q (w 0xdba4a0c941091d 0x35140a749df833a 0x28761478be4941f 0x1f4253ec5f905a9) (w 0x28743e84af78a8a 0x2d9e5d7855e9667 0x2a1a5c6c40b074d 0x11543804bab89f6)) (q (w 0x2a1a5d7c1a9034e 0x1fca5d8c60b0a0a 0x31363228a871a7e 0x2dae0d481a516d5) (w 0x314630585050c89 0x2eba656c4db11f1 0x167c6084baf8c16 0x10c457d4cfb8fde))) (q (q (w 0x1f40a34d258ae6 0x245c6264d45822e 0x175248bc0590a42 0x34443b08dbf8b76) (w 0x347462687f30f1a 0x141448b86211822 0x68c16287eb0892 0xc3ea88cf1326)) (q (w 0x160467d4917834e 0xc6ca87d49b8f 0x245e48b87fe9b2b 0x365254fc189153d) (w 0x182c48b4dc99326 0x13442298480922f 0x3cc30580590ed2 0x1fcc2bd8cfb0e76)))) (q (q (q (w 0x6a40d38aeb016a 0x1ffc25789170e92 0x141419a4dcb8fc6 0x11246e587b10e5a) (w 0x16219ac9170fd6 0x1e243058505189a 0x2ebc3f5833509b6 0x1b464da86d080b3)) (q (w 0xcd248bc2b705c5 0x16da02cc7ff00b2 0x1fba19ac41104a6 0x3022208c7f31b5a) (w 0x14142904baf89b2 0x1fcc2bd87949813 0x1da43a4873b16d6 0x6a40d386090e02))) (q (q (w 0x123428287ea96d7 0xecc05a874f0e3a 0x1ffc22a857b0fe6 0x30444cb8a7e9b97) (w 0x167422a8dcb0fde 0x2dac31e863b09a2 0x1ffc22a8601065a 0x2d26e5c0591006)) (q (w 0x16043f987ef0da2 0x373630086d18afe 0x373e36385d10a89 0x30426e8c6010ffd) (w 0xc0431d859d1b8a 0x1a944c988cf058a 0x37441478b6b17ca 0x372c3ec8dcd0fa2))))) (q (q (q (q (w 0x1f5422a81a3034e 0x16440187ff0006 0xb2410187b096d7 0x1f540d181a715da) (w 0x17445f24dcb8006 0x37361478dcb0d8e 0x1b4451ec46b1479 0x193c3ec8dcd0fa2)) (q (w 0x1ffc5b580591006 0xe4c45a84108da3 0x26a45208475075a 0x80c36086c911ba) (w 0x1b4428284551b96 0x1fac3ec8dcd0fa2 0x200c3ff8b6b0c9e 0x13d431e441180b2))) (q (q (w 0x16452188028da3 0x37362f8848496d7 0xc0406684f5116e 0xb246e8c38d0b3a) (w 0x69c2a18541058a 0xc3ea81a90346 0x1cb446787370ce2 0x36b42f1866c9ba7)) (q (w 0x1fcc6e987ef189a 0x141420887e3016a 0x23743f580591006 0x2bdc39588fd1366) (w 0x112429487370d5a 0x2dac3ec81950a0a 0x2bac3d8466d8fd6 0x19b620887e30cda)))) (q (q (q (w 0x2d416486710ea1 0x68c0d3857f0fe6 0x2bde33680030faa 0xa3c5f289390d49) (w 0x1f641018af70fa2 0x69c2578cd50c06 0x1f8c00187d50346 0x80e02c88030822)) (q (w 0x296249ccdc50cd9 0x24e43f78dd30a0a 0x16440184110fc6 0x1fac10187b1032a) (w 0x30446e885429273 0x19c446782c9058a 0x1fcc5cc87510e92 0x6942c0857f0fde))) (q (q (w 0x1f540d481a3034e 0x200c20887e30006 0x2c0a57bc66d00b2 0x1504162859d0602) (w 0x2d43f9857b0fde 0x1a8c4c988cf1366 0x1f6432785450d4a 0x69c57b87d11272)) (q (w 0xc3ea81a90346 0x10443f180591006 0x16610187b10cda 0x1ffa05ac3f509d1) (w 0x15143d8405980b2 0xc57687d48407 0x1d44e685448823 0x120c1c687eb0892)))))) (q (q (q (q (q (w 0x1f9c254845f019a 0x68c0d382c900b2 0x69e6e780030faa 0x151602c87790fcd) (w 0x150c401838d1b35 0x157c3a488cf1b8e 0x15fc3f787f30b7a 0x69c3e885450b02)) (q (w 0x117c0d481a3034a 0x68e02c87e70952 0x35fa0d3c57b0a69 0x1f9c2a2c4a908be) (w 0x19b60d187b100b2 0x1fce3368d951005 0x1b1c3a08dc71665 0x200c6e486a50fe6))) (q (q (w 0x69c67d466d8cda 0x1b0436389b30e82 0x28620d3c1a9034a 0x19b43ec8cb501e6) (w 0x68c3d880590fce 0x68e0d187b115d6 0x19b636385d11439 0x68c3f185810f29)) (q (w 0x65422489e88f2b 0x181425687eb0f62 0x1b2449880590fce 0x1d0433687d10f2a) (w 0x341429a466d8d8e 0x1ec406c8477071a 0x167c3f78605095a 0x182c26d86230b3a)))) (q (q (q (w 0x180432788030fd6 0x1f9c0d481a50f2a 0x1f540d187e300b2 0x1d0436089b30006) (w 0x1e0c36489a90d8e 0xe33687d90ce2 0x1643f384ad0405 0xc3e886c70ba2)) (q (w 0x32d410141a58c0a 0x1b1c2e880590fce 0x200a001c0030fa2 0x694001864f034e) (w 0x1f8a001c66d0fb2 0x69600181a31b96 0xc0d184110fc5 0x16465a87e68007))) (q (q (w 0xe00187b1034a 0x27ba02cc08302a1 0xec1d341a380c2 0x69e5778a86834b) (w 0x6a60a7836505d1 0x1eea001c0030ffd 0xe0c2984203841a 0xe0e22f8d5a841b)) (q (w 0x269a208cd770405 0x16346a7453181f2 0x19b60078cde8a6b 0x1d52140c18b0501) (w 0x63c64f47558b1a 0x1bfe28986fe8f2b 0x32f23d8c5051a19 0x10fc37f47bb8a0a))))) (q (q (q (q (w 0x36e45f384708dff 0x110c21e8067140a 0xc06d83cf07a6 0x134c26c83dc8887) (w 0x2b1c2f88d528fa3 0xccc27a863d0c82 0xec64247d581fe 0x2b1c32085f1090a)) (q (w 0x13d407f833312fa 0x1f8e03a8a148fb3 0x5ca3f3cdaf08e9 0x1fbe32087eb866a) (w 0x11c23f9c1c10591 0x11541c987ff961e 0x179c29d8a809007 0x13bc4be453b8bc2))) (q (q (w 0x36e43e849398c2a 0x269e0018a7f08ea 0x1d1616487450a85 0x23be09788ef1189) (w 0x357c01d854b0751 0x27a61d9855c939b 0x227461849ef8a5e 0x286602181ea942b)) (q (w 0x86250ec107091d 0x1cb2540c07d03e2 0x2bb62cf8a631636 0x14fa57bc3b30921) (w 0x2c0e2f383910b42 0x372599c1011929 0x37600186570cfe 0x52a5b5c0f519a5)))) (q (q (q (w 0x32aa5f2c11501ca 0x1d1a5f3c0f919e6 0x5c00c4a319462 0x30463d58013001a) (w 0x136c29089151189 0x11dc1ca8a049863 0xc31085a508e6 0x96413185dc989b)) (q (w 0x327e2f18d14992b 0x1d523b6c8cf0ed9 0x17542ee8cd38476 0x33ce48c8a8699bf) (w 0x129267dc6531add 0x259a686c04f00a6 0x150c2a083fb0b46 0x14343224d158006))) (w 0x143c2474d4f8c22 0x144c4b3450f8216 0xd526a9c0030a1a 0x6adc7830dba))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,207993875794582045163639586820),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,8560104494653659848837),(24,1121523314164293729),(44,7969754636150751002757),(69,8412530502476195242009),(70,1207024626471903236),(74,1053948428361777314),(76,8449599696438547349637),(77,2941225),(90,12839492372788973043793),(94,12544200348019135275027),(101,8080619758073133826195),(110,19949194593122984313012228),(112,1612345298024325127),(148,871608923153207845771098136599),(162,8633945525140149616802),(171,1711436586065633372),(174,1603350193599430692),(176,562997787881906198),(208,972895731106496665),(209,972861642218053641),(210,116561924366501),(211,197370525311070),(212,77681453772965764817666184),(225,10773348923201055662084),(232,193520556703769),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(245,1324083581899038726),(246,1324114368627269638),(254,1035923583082487942),(257,548888),(262,224307217989731),(272,106114818891945),(273,14499618255385133416482),(292,633901773306272447823716139170),(293,1544788004811014224),(308,1153027619224289430),(313,13825794191),(320,175926222905361),(340,864796143695265936),(378,8117549265121833009292),(382,124258908332187),(392,14314961665113761153068),(394,307041168527758110209454997538),(396,563009333962194992),(400,1139539361270186146),(410,15906668685),(425,3800421128089903693856),(445,972861642218995745),(449,1121518367436087446),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(462,11953940565911115702276),(466,999917878962200726),(467,116561924366468),(468,125358017388676),(469,1787985130246430726),(477,12027736550504854511622),(481,549498534475718697),(482,126457663250566),(488,180876172984345),(494,15053020595190753755202),(496,923326993851793540),(499,932334193106534532),(502,986377388634980484),(504,129202415255684),(511,463924093771915289),(515,810740302977540228),(520,186922681524277),(521,210562315862086),(525,12987985061900917964832),(527,19647332235236435579551764),(528,108211847827261846859669536),(530,128452427041132916653998094),(535,125906229469332),(545,462838519510479095907933468170666729873429),(564,981902380739747986),(572,7674638263316085088398),(587,28412966809687127119568918),(590,8486470663838111170694),(608,436899746087698440),(630,981901280825409620),(640,1585320401255964704),(647,1540281106178916377),(650,14942340133497879494722),(654,53332152950806),(664,815235655193903188),(666,15053034108739421585474),(669,37782916814595077337423909),(674,1139547609352544409),(694,936832844864536709),(695,131404995559591),(724,1603350193599430733),(726,13429788191944442740780),(729,8449626711987856973988),(731,130307430383788),(732,138554371571884),(742,16040706222),(744,3481897),(749,1914090322020401200),(758,1603336999258464292),(780,138555311210682),(788,563003285574426694),(789,1927609368179417180),(790,3578983624815705006100),(811,14351864145614343290884),(812,1337586683192983560),(813,14499438098204019703812),(814,1044961022799618212),(815,14647012050793696116740),(816,14352044302795457003554),(817,14942159955973048942596),(818,15089733908562725355524),(819,959366236768223379),(820,188572754493472),(821,2398292919958219423752),(822,1035946675980648595),(823,10920927384338228887560),(824,3547445),(825,180326417088520),(826,3350793),(828,519969070832907477834538448757599385255970),(829,3350799),(830,3547409),(832,307041169708493863709275947074),(835,3579082729299630407712),(837,3514649),(838,3547417),(840,118209446748295),(841,3350811),(842,3383583),(843,3547423),(844,3252517),(847,3252519),(851,163282174902280),(852,990910679572709445),(854,3547433),(855,14352044320389790793794),(856,14499618272979467206722),(857,14610298719827390726178),(858,1661854653530554376),(859,15089914065743839068194),(865,15384967400829044949012),(866,11400650838089163833364),(869,17614360195764927671581866039235985412),(871,3350845),(872,1153060609606721724),(878,3547457),(879,3252549),(881,3252551),(882,3318085),(884,14794766178158820032578),(885,3318087),(888,3023177),(889,1711436586065240109),(890,29319919505397767626555414),(892,3318109),(893,14942340130748496445506),(894,972895731307806868),(895,27716673615),(896,1878068121400131634),(897,756685010740740136),(898,1026900988382969956),(899,954843394345042004),(901,103366241173637),(902,16040730798),(904,4612100396326377136148),(906,3800484190580992409622),(908,1053947328648847525),(910,3514711),(912,864771401797632064),(915,1134987379439861884),(916,963850593599782998),(921,210014908899393),(922,1035908187637710950),(924,684627416702812184),(926,15385071001765033975876),(927,3449189),(928,3481957),(930,30528992813381748808515604),(931,1711436586065633340),(933,3449191),(934,3481959),(938,307042076661112988414421516332),(940,80273342496864),(944,3481969),(945,810728206269186100),(948,1860053722890649650),(949,1053969319149797526),(950,126041880375618785197236244),(951,864775251229179968),(952,83572548050968),(953,15385039458423552778281),(954,419245489656327939787882393938688118669316),(956,136904768676053),(957,419245489656327939787882393942537349005318),(962,3137845),(963,136354073264332),(970,60479649620016),(971,887298197302730884),(975,136349710737540),(984,3579060207452061696022),(989,463924093772251198),(990,563005482785480745),(1000,123314344747336099095494722),(1001,1044962122311188649),(1002,1153060608197435573),(1004,1153060608130326709),(1006,1031423832416788613),(1007,9445872513899271258316),(1009,83572547723273),(1011,8458606640825314068308624958464037),(1013,8744783632612264771732),(1015,77380587534779238151618708),(1017,11363649242107861958661),(1019,99517144965253),(1020,881479806750528373025441333284),(1022,77380587534779240031101076),(1023,3394583760616229994504),(1025,3726656681889508229128),(1030,1657393389127606289),(1042,484578873986762150476164635482004518109218),(1053,1035926876180766772),(1064,983027757818548724375484547076),(1066,126455917699124),(1068,99517144924293),(1070,7785287196512965771396),(1072,810732055700734004),(1074,1071984270166999209),(1076,136349240836228),(1078,3984857034282483613704),(1114,1540287703718486098),(1115,1139548160517644476),(1116,1139548160517644349),(1117,2892073),(1118,2892057),(1119,12752167062),(1120,1603340847750209572),(1121,210015110283326),(1122,1540282755446382614),(1123,779213455983067284),(1124,114860497212369227316109380),(1125,563005485268770852),(1126,210013029818430),(1127,3416421),(1128,3023205),(1129,28412966809682178847457288),(1130,689133216293068936),(1131,436900845599621152),(1132,11363577188362316300313),(1133,106115020243097),(1134,3383639),(1135,2810185),(1136,3416445),(1137,3121505),(1138,37783433354953239219109968),(1139,37783433354953239219109920),(1140,37783433323428041827393568),(1141,1071984270166614182),(1142,210014909030462),(1143,28412966877236173258014740),(1144,1265563178176757782),(1145,1540282755446104086),(1146,1130524467246309524),(1147,3984933591627522580497),(1148,1531274456680013844),(1149,1585320401322909721),(1150,3383679),(1151,3137917),(1152,563000536795168828),(1153,3121521),(1154,4612235518062315143248),(1155,194071185047614),(1156,1157564209166024768),(1157,1157562001754161216),(1158,1612349146651205702),(1159,8117540287063797440665),(1160,2810197),(1161,1715907196182986784),(1162,2892119),(1163,12752216230),(1164,1724931989905735712),(1165,1544781406935744532),(1166,4501428928088392564768),(1167,3121461),(1168,2941271),(1169,1603336998251692068),(1170,3416405),(1171,2892117),(1172,1049444273005002792),(1173,1860038328989663302),(1174,37783433282889047305846804),(1175,881490688558545369538071666756),(1176,3514721),(1177,2892097),(1178,1445708813008764960),(1179,2629941),(1180,140754468692149),(1181,210015110414430),(1182,3449173),(1183,25692699239112873404039188),(1184,14094852763866106617878),(1185,1544795152240623686),(1186,1873550777474744352),(1187,29319845709414273399390228),(1188,67076719509569),(1189,210015110414398),(1190,1873533183140954144),(1191,29319919473864323226796064),(1192,3137857),(1193,562997786539589664),(1194,4501500985682430394400),(1195,815239503753166984),(1196,8633945523490613698722),(1197,869278850789572744),(1198,96720633357740580454924320),(1199,7464798320405253933118329161383968),(1200,3137905),(1201,3023207),(1202,1153060608666992819),(1203,2150158270771006118241827568320546),(1204,97867877499015),(1205,12617949331),(1206,117110606307475),(1207,8560320698775009263749),(1208,9445872513898734166197),(1209,65289816367810443771281472),(1210,990910129817165977),(1211,104464947265671),(1212,12751913107),(1213,77379886400860856299815057),(1214,1153060609606779061),(1215,140754200223957),(1216,1585320400987488288),(1217,1932097572764778528),(1218,3579028674008131698720),(1219,84122639433780),(1220,210013633888318),(1221,1139529467276443796),(1222,12617949332),(1223,1071984270167023791),(1224,1044962122310688903),(1225,3416373),(1226,2793781),(1227,2924885),(1228,30528992889958886600376340),(1229,1071984270166769833),(1230,16980025492),(1231,104465350074518),(1232,16980287669),(1233,1771072099553707761684),(1234,4058707070319363227680),(1235,462801633332184016474644802299873380966406),(1236,3514709),(1237,9297843613625530097688),(1238,88520954478656),(1239,127554691555464),(1240,1153060607593250925),(1241,3383655),(1242,2941285),(1243,210013029883966),(1244,14161330326),(1245,210013029646387),(1246,1333091880732508185),(1247,11141300275),(1248,4501442454832206561312),(1249,15384967400829514850324),(1250,14905446625006743552034),(1251,563010432869728304),(1252,495447641426477104),(1253,117110136520765),(1254,70427898945374174525563028),(1255,115463779390918944658587668),(1256,126045754128802428943106068),(1257,4612149924927296110624),(1258,14094852755069543628822),(1259,1589822351347269654),(1260,1335446),(1261,117658684162199),(1262,1153060605781213337),(1263,869299194305052817),(1264,972861642083934217),(1265,4612235516961863745596),(1266,14610298737421724516418),(1267,869298093920936096),(1268,1612349146651181143),(1269,2793769),(1270,2531625),(1271,1612349146651205719),(1272,972865490711019653),(1273,2629929),(1274,1540284404713799750),(1275,1481737609557983302),(1276,1387154318989631508),(1277,16980025491),(1278,107606942218116409841975316),(1279,3449175),(1280,562997787680579606),(1281,1724930340168548422),(1282,2150145892881844370974053398265860),(1283,886461785994385625646570528800),(1284,175928370536496),(1285,3449161),(1286,3579091732649654616072),(1287,7969961801733610061959),(1288,3579091732649788833800),(1289,188023401275417),(1290,1026940575633997924),(1291,76170960756909156876255428),(1292,1324083581899038729),(1293,15385147560759206117436),(1294,12617996332616565071891),(1295,1612349146651058246),(1296,15237506057473788264470),(1297,1589839396126556220),(1298,3449129),(1299,1153027619291521184),(1300,633901773896626827518304231602),(1301,37783433305410893599178784),(1302,1445673074249875464),(1303,623992510520599813130888511621),(1304,114861087508179586625536036),(1305,12148048020),(1306,1535780805086429254),(1307,2793801),(1308,187472101818436),(1309,1121523864927109272),(1310,1121523860765335637),(1311,1481701871268839432),(1312,1540284404713824326),(1313,139104932921537),(1314,137454121795771),(1315,1724931989905834064),(1316,210023566794846),(1317,10920927384338698674214),(1318,972895731105456151),(1319,16980025477),(1320,208915598712924),(1321,1531278304836354068),(1322,62267206774456981073789064),(1323,13134568224770857803817),(1324,193520556818464),(1325,1261030437799796758),(1326,1026926273861558336),(1327,105565264183319),(1328,19647332235247982129446932),(1329,193520556802080),(1330,4612122919274463854624),(1331,1544788004811014176),(1332,1153058409375523029),(1333,3514697),(1334,2695465),(1335,1153060604975915181),(1336,1589788262325714952),(1337,1477224662940590105),(1338,1261030437799796756),(1339,1261090910939324424),(1340,37782658542144953048703008),(1341,1585320401456857105),(1342,116010624778388),(1343,1531279404817883218),(1344,1044928033289609351),(1345,4706086072895540145821421006397460),(1346,114860497212360430753120276),(1347,210014909030494),(1348,1153027620096827559),(1349,1715930838434857028),(1350,10920927384338228887577),(1351,9335097462319832473764),(1352,1477219165248233497),(1353,125906699329709),(1354,1026919676791791668),(1355,4612100396326712680473),(1356,12147916837),(1357,99517749108884),(1358,963862685744357416),(1359,1585320401323089945),(1360,1531305793096949828),(1361,12617949348),(1362,1017928977325973682),(1363,3137893),(1364,15772049460),(1365,1053946228801650850),(1366,17249042497),(1367,1477234008789426201),(1368,3023201),(1369,3579082725450399875080),(1370,3481929),(1371,5192923326925279062997258722361504),(1372,180326417088580),(1373,37783433354950489835978772),(1374,1711436585126035539),(1375,1603349094557589572),(1376,194071050715184),(1377,3984933619668022067232),(1378,1477236208819634246),(1379,77380587498732848476881044),(1380,16020111946448387969286152),(1381,2924873),(1382,10920927390936103985190),(1383,841869352861222924863956205588),(1384,137454121820307),(1385,864793394983321750),(1386,11363577184513824161817),(1387,24181099080591836279111688),(1388,27808430103891370167156756),(1389,1950094376940568608),(1390,1481731012152557588),(1391,977398779837063320),(1392,8117414157133011886213),(1393,12544222866021097775172),(1394,1589824000614875206),(1395,1540314091997552710),(1396,15975263202941212065817),(1397,136904768659609),(1398,4612140935322240581664),(1399,3137895),(1400,841870561897736548819600580690),(1401,12886466733),(1402,16980025365),(1403,1540287703248683030),(1404,76473266007791356970631330),(1405,117661570228358),(1406,226505905651744),(1407,1261037034869563397),(1408,1121523316177813670),(1409,195719848419405),(1410,1855538577518755910),(1411,136904768675993),(1412,117657945956485),(1413,8117414164280642797713),(1414,62870046267194771252543621),(1415,187472101801992),(1416,1607853794636169276),(1417,563005484463259684),(1418,12617949317),(1419,13135613059885548470292),(1420,136353871487108),(1421,15385147566807594008612),(1422,3468402264857574031380),(1423,15975024496765919461384),(1424,1062975421308764229),(1425,102767107247278954608328724),(1426,1026926280304820374),(1427,13356122247),(1428,495447640419729440),(1429,1914056232663285768),(1430,16040648878),(1431,274853821881965740856030101538),(1432,188570942341128),(1433,7859209291242790887558),(1434,59378191638545),(1435,563006585048530982),(1436,8486452625797618516102),(1437,226506777952304),(1438,7969808689242353901701),(1439,196270208417840),(1440,196819494412358),(1441,9445786914166779691168),(1442,202317388111920),(1443,1612356293946564678),(1444,1535786853340037188),(1445,14429741209),(1446,1071983720075149383),(1447,1040455766186188839),(1448,138552827412575),(1449,77379886400859757593510033),(1450,70428452361209934345814166),(1451,954847243642388564),(1452,972865490711134341),(1453,136904701681880),(1454,103366241058969),(1455,138001327235220),(1456,841876607301413200737071677508),(1457,127006345150639),(1458,1531274456948449348),(1459,4058747620860099018790),(1460,126458065182804),(1461,7969808679346279424133),(1462,77380587534779238151790760),(1463,7969952822025031950489),(1464,563006584579031088),(1465,4612235516961729675312),(1466,8560320698771720708229),(1467,180333128056840),(1468,180324470497288),(1469,563009333223882800),(1470,1477224662806372369),(1471,127005539614855),(1472,963849490866249769),(1473,1026924081281597608),(1474,563000536795193404),(1475,1031423832416747653),(1476,16040476847),(1477,12148138134),(1478,130306356584580),(1479,1612349146651205670),(1480,3136315826187538694152),(1481,10066845735),(1482,864770297587703849),(1483,68916889132202542184530068),(1484,1612345298226176038),(1485,1153060605445234797),(1486,864788446912512165),(1487,680112269048823873),(1488,105565264199828),(1489,684626311486185496),(1490,1134986279256465449),(1491,954842291477291049),(1492,6494006103054195196039),(1493,210021687181415),(1494,12752167047),(1495,1585320400853245984),(1496,1720443784045273175),(1497,9335106449725394895010),(1498,7969952822021810364549),(1499,210015110225985),(1500,1135032458745126981),(1501,210015110225982),(1502,8781690634858913194150),(1503,180326417072136),(1504,27808430103891370167140360),(1505,1950085029682249736),(1506,106694640371969803525201988),(1507,130307430383781),(1508,77380587534779787907604628),(1509,968382781602914387),(1510,1026924081684324520),(1511,8633945523490613641361),(1512,10331023457515244560392),(1513,8523413688832585220262),(1514,210013231210558),(1515,15053020599039849799746),(1516,1139540462862303411),(1517,1657385142790520909),(1518,1130522268155822230),(1519,15938423772833600897056),(1520,1441187618913329184),(1521,24696938544),(1522,7969961813278951940243),(1523,68916630846258663591714948),(1524,1116998822943662096),(1525,4612122919274463871008),(1526,436899197338763296),(1527,1261054627055607827),(1528,29319919527918514005606420),(1529,127005539770518),(1530,999917878961684551),(1531,1827021),(1532,125358017388709),(1533,1333091880732491801),(1534,1139529467276443829),(1535,8117540287063797440645),(1536,981897982156210240),(1537,12987070831177568526368),(1538,12101519022650443505689),(1539,6494033124651959435400),(1540,1585320401323090000),(1541,210014908956731),(1542,25636380731),(1543,983009019136208714960434626585),(1544,981897982155816976),(1545,66498963705999737238995084),(1546,1603350193733673028),(1547,195729983045699),(1548,1153027620095795233),(1549,12987070831176964505632),(1550,208915598712892),(1551,103366241058964),(1552,8412706206641659478157),(1553,999917878962176071),(1554,1711436584052031547),(1555,11806416158963915948064),(1556,210014908588079),(1557,126457663250599),(1558,210013029539887),(1559,4462662491399139192998252698083336),(1560,37782510954693660796125206),(1561,193520556802073),(1562,7674638256168252850309),(1563,13134568224769045602309),(1564,1130528863346401448),(1565,195720251220004),(1566,127006345150633),(1567,1612345298225864751),(1568,180333127974920),(1569,1603340847884836932),(1570,139101174407332),(1571,1603336998922854436),(1572,8412688192243149996164),(1573,25636462686),(1574,56494725391962349291945290659000385542),(1575,106115020128404),(1576,1720443784515035223),(1577,990910129817288852),(1578,563003285909766176),(1579,14942340134597927993410),(1580,881490688558824548731148017732),(1581,14094897793815267631136),(1582,14610298741271156064322),(1583,114861087508179586625601596),(1584,1477234009393643528),(1585,207993875794582046263352541188),(1586,108312969494662),(1587,8043748805519796125846),(1588,990910129816248341),(1589,10920927381589449711621),(1590,1121517267924459668),(1591,76170185763930494244798588),(1592,14508622630536774728974344),(1593,66498963705999736433639557),(1594,37782510954692559740600340),(1595,210019539697758),(1596,972895727079120967),(1597,195720251220036),(1598,210014103388219),(1599,117110136406149),(1600,981902380337037398),(1601,14295769269),(1602,130307430326404),(1603,1153027620096835759),(1604,12617949347),(1605,1153027620096835729),(1606,29319919473846178935898120),(1607,15385147562959034818628),(1608,12953493667),(1609,8043753311868471066822),(1610,202315508604967),(1611,32644576221334235246886944),(1612,1711436585126035547),(1613,1589821251701473300),(1614,4058720581118245339168),(1615,210013029818447),(1616,29319919527918515347783700),(1617,8620910554218544978298013603348521),(1618,563006585048932393),(1619,4501501003276764282912),(1620,8634035592734449189026),(1621,959366238378950809),(1622,12544348973408069525524),(1623,14020088513050138124341),(1624,138555311210687),(1625,981902380739747991),(1626,140754200223897),(1627,1585320401456799761),(1628,103366241173657),(1629,563009333962178640),(1630,463922444504809534),(1631,995364242964594748),(1632,972895727750684820),(1633,126457663250569),(1634,7268773850052505419816),(1635,1860038328989663254),(1636,1589822351347433494),(1637,972875386315767943),(1638,1540298698834763798),(1639,29319919527919614859411478),(1640,999917878962176153),(1641,307042076661112988414421516337),(1642,139104932790465),(1643,972895730300928153),(1644,563003285440004128),(1645,126458804101254),(1646,8486475169637499846790),(1647,7464233776522707283905759834374210),(1648,196819494387791),(1649,210013633912897),(1650,227056064143425),(1651,3800466178930926690336),(1652,4058720595962860273696),(1653,30528956027997586645581844),(1654,66800936496608214073475094),(1655,1049447026616762533),(1656,972865490711117959),(1657,4501469478079372591136),(1658,8412530547011919970436),(1659,9335178527112722612397),(1660,562164084331103850024301400177485904445474),(1661,1135044009590784153),(1662,9187550532977523703905),(1663,1585320400987488321),(1664,31133566520768538924982354),(1665,720660063086321797),(1666,1121526065091354820),(1667,1121523316177797229),(1668,972895731307823254),(1669,1121523316177813639),(1670,999917878961578119),(1671,1035923583082487959),(1672,1121527164602982497),(1673,140754200355045),(1674,59152795997940253360276976861945643044),(1675,465523892125557326400555437714272176775172),(1676,77379886400860857910444177),(1677,210563859578960),(1678,549498535080083536),(1679,3800484189481279455252),(1680,4612235518061845381200),(1681,180324470562833),(1682,70126220951341722831732870),(1683,226504764604424),(1684,197370525368382),(1685,32644723813297375276466196),(1686,125906229543045),(1687,972895731307823239),(1688,1531279404817883156),(1689,1603340847884836900),(1690,4612122917624860639254),(1691,1126026915805282482),(1692,563005483121025065),(1693,990910679573217413),(1694,972870438983245957),(1695,1121523316177100897),(1696,972885831676248197),(1697,193520556818449),(1698,761196308224704647),(1699,22012502083),(1700,99137820855636395674878020),(1701,16040706225),(1702,15235072150),(1703,210014103625815),(1704,1153060608667254977),(1705,262472003526792244406432153644),(1706,1950094376806252576),(1707,3726544073204777164820),(1708,972895731106570390),(1709,1715907196317302832),(1710,990895282047778849),(1711,972894631594926228),(1712,972883632652992660),(1713,11806208975237504303121),(1714,1153058409308528856),(1715,1441187619047604249),(1716,1950087779065298964),(1717,999917878962176135),(1718,1121518367436087431),(1719,140754200207513),(1720,70126147164364328817426564),(1721,7969961829224420794503),(1722,4058770140507771895876),(1724,138553766576195),(1725,188022998622275),(1726,8560081976655523029127),(1727,1139529467276443801),(1728,139102651064473),(1729,986407079945396372),(1730,1139548158973935725),(1731,1441187619047702553),(1732,990910679572709523),(1733,202317522018321),(1734,138554371571901),(1735,4612172460519766794272),(1736,6912868419),(1737,1657385141381111849),(1739,4058720597062372016160),(1740,1121517267924459673),(1742,69521425955105635693084806),(1743,1333157302144147464),(1744,999919528296767638),(1745,227057339129921),(1746,887308094182588581),(1747,188022327492678),(1748,1044962118485704840),(1749,108209708004949294739423238),(1750,127008962560169),(1752,14295670948),(1753,14967087310),(1754,4612181467719021535264),(1755,9187451444437120770198),(1756,123615801299355078483943430),(1757,981897982155882520),(1758,633901773896631326170330546338),(1759,202326179414096),(1760,74961296977421648721526932),(1761,1153060608667312321),(1766,1130524467044843668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651712,get4 s2651712 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651712 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12126bbc2ad11b1 0x61c0994d958bea 0xfd42924d9b8216 0xc5974daf8a52) (w 0x1dee001877a965f 0x2092365c0030d95 0xc32b48258006 0x196e001865a8caf)) (q (w 0x1992502c0031409 0xc32f46658006 0x198e00186628cbf 0x1ada4e2c0031389) (w 0xc35946b78006 0x198600186608d67 0x2142111c0030445 0xc33c48518006))) (q (q (w 0x259e00189668cf3 0x303a18ac0030629 0xc0024c0f8006 0x318e0018c62800b) (w 0x345a67cc00319f1 0xc3ba4d178006 0xe0018db88eeb 0x1c0a6c3c3411b0d)) (q (w 0x16043024db981d6 0x1f3425588889b8b 0x12a425787c09b8f 0x7c410d4dc79b8e) (w 0x160444c4dc980fa 0x2bcc0f04dcb8afe 0x21bc25687be9b9f 0x38c07788689ba3)))) (q (q (q (w 0x3756081848e9ba7 0x29826ebc79f05cd 0xd0428589bb031e 0x376e37487249bb3) (w 0x5540be804702fd 0x1c8c05a80d30006 0x105c1ee86af0d26 0x163c29285291b5e)) (q (w 0x1b6c49886d30d2a 0x63c1ab8867008f 0x184c5ea88c30c96 0x37641a0850b0c92) (w 0x105e33189c4816b 0x38433186a103d5 0xedc2b14ddd8172 0x37466e38dd08ac7))) (q (q (w 0x214c42784d118d9 0x24c46bd84110a4a 0x1b6c02388dd124a 0x2d41ab86d30daa) (w 0x19243098dd9019a 0x192c0c788c317aa 0x1812023c50b0682 0x23ac17340b58afe)) (q (w 0x7cc2be85729af7 0x6ec4084dd98a66 0x112c3d74ddf9102 0x378e00183dc9bc3) (w 0x11c56dcadb0f21 0xb9a023c18f0682 0x18fc57c85f303de 0xb9c0f782329bcb))))) (q (q (q (q (w 0x5c26f3c5f30c2e 0xdc0198de982b6 0x16f45b34deb8012 0x2140a74ded8a5e) (w 0x1a7c0f54def8332 0x27226f9c6b31be3 0x11242ee4df58892 0x37e62828bf09bef)) (q (w 0x37ee27e84d31941 0x53a6fec5050c95 0x34f43cf886900fa 0x3400987589bff) (w 0x372700c893002e 0x2e40258701057e 0x123446280250a72 0x11cc23886270c46))) (q (q (w 0x1e2c49288e113fe 0x80c3058c510f12 0xf7229cc50508aa 0xebc1e74e038cca) (w 0xb22703c43d1c0b 0xb410a4e098376 0x9440b94e0b8436 0x46c1d24e0d84a6)) (q (w 0x1abc39184e2874b 0x2f3c04880ac89c7 0xc10646af80fe 0x23ba391c3b3076a) (w 0x372707c1870216 0x13f44f240b98172 0xe3c70140dd8a06 0xbc01c81509c23)))) (q (q (q (w 0x6ec4654e13874e 0x36ec0458e009c2b 0x344c2bf8b829c2f 0xd7c1b182290c02) (w 0x145c085848e9c33 0x18ec70a88b09c37 0x33f450a857f1036 0xf942cb859b1a22)) (q (w 0x16642ca83ef07d6 0x6ec4364e1d9126 0x206c224859f00ea 0x38044588a150afe) (w 0x18ec68986011b76 0x9ec70e88791ade 0xfbc1f583e50b36 0x20cc1af83630b2a))) (q (q (w 0x166c31d486d9c32 0x6942a84e198b2a 0x16642ca83e50a9e 0x38760f18578834b) (w 0x2bea70fc30712cd 0x165c4324e2180a6 0x6ec10548658b32 0x22b2712c6ad1c47)) (q (w 0x1d46dd486d90da 0x12bc38a88789c4f 0x53c05f81509c53 0x44c08b83f09c57) (w 0x38be22a87ba9c5b 0x12b443c8e01110e 0xfbc1f583e5095e 0x16f46fb4e31866e)))))) (q (q (q (q (q (w 0x38d630588ec9c67 0x37dc4494e3791fa 0x16f4323878d0ec2 0x386445883370c16) (w 0xd7c43688a51c73 0x4ca1afc27b06c6 0x364098486d830a 0x38f628585209c77)) (q (w 0xfc271fc1e305c5 0x3906715814f0232 0x384e70980f71c59 0x17f43e58151029e) (w 0x15442aa88ad137a 0x81410481b300c2 0x206c2cc859507ca 0x1f2c70981509c87))) (q (q (w 0xf942c380750bfa 0x389a709c0611036 0x384c2a8803b1c5a 0x16541f783eb07ca) (w 0x206c17485590b32 0xdc7164e1383c6 0x1d42fe87cb02a2 0x384c2a785550b0e)) (q (w 0x15642cc859500c2 0x384e0f1881b05d2 0x16f4716c50b138d 0x193c4588e010892) (w 0xfac1f2827b0b0e 0x4c2722c55907de 0x39142a84e478d1a 0x390c709820b0366)))) (q (q (q (w 0xd7c2cc859504f6 0x384e1b6881b113a 0x1ab43b38e331c01 0xfac1f2827b1c26) (w 0x1de40d24e1387de 0x35b422f8d9c9c87 0x2fd65fa85649b3b 0x3916458832d1c31)) (q (w 0x38b613d84491c59 0x38b2724c5a712cd 0x26c4de4e2d8b7a 0x38b44494e4b8aca) (w 0xb8a709ce131c8a 0x3dc7204e2d83fa 0xac471f4e4582a2 0x393608d814e9c7f))) (q (q (w 0x22c270cc64f1c31 0x393e1808e190b3e 0x343e1718d0f05c9 0x150472782c50556) (w 0x8bc3528993119e 0x22b4297855906be 0x393e709881b0376 0x78c174811b1c4d)) (q (w 0x6ec727820b040a 0x206c709835f04f6 0xf941f583ef1902 0x193c59b88b09c4f) (w 0x393c65a8e169c9f 0xfbc64085371c7e 0x20ca70bc3e507d6 0xd7c13d8e171c4e))))) (q (q (q (q (w 0x385e4568e131036 0x8bc5d682b11c59 0xc62713c55906be 0xf94700859f0a0a) (w 0x335445883ef07d6 0x6241d984969c5b 0x386224bc8930a2e 0x38fe4588e19865a)) (q (w 0xf9408b84971b75 0x125e08183ef07d6 0x40c24b8e290241 0x38fa24bc1bb0912) (w 0x125c17481e3166e 0x22b468782b91c5a 0x15641af822f04f6 0x206c71388331c2e))) (q (q (w 0x386445644979c26 0x12e44b34e139162 0x188c2a0823d05de 0x16a43a38ce104c2) (w 0x162c2978b370b3e 0xf3a59bc60b10c6 0xe344438e178766 0x16542c0854f1c86)) (q (w 0x2cdc50a4e278b32 0x23f450586471c4e 0x1d7c46788e11366 0x271c2ee875d0eb6) (w 0xfbc1f583e5089a 0x9ec456860b0b7a 0xfbc1f582a31822 0x125e24b8e1307ca)))) (q (q (q (w 0xb8a59bc0270599 0x82c0f181bb1552 0x11244494aa98412 0x9ec35687670bbe) (w 0x9ec5548e3f0b3e 0xfbc2bd8a1506be 0x206c03a83eb07ca 0xd7e24b88a50afe)) (q (w 0x165c1af8cfd1125 0xd7e24b88a50b32 0x2b9a554c07516ed 0x26f2573c2eb075a) (w 0xd7c4564b7783c6 0xf941f583ef1b76 0x304601c83a686bf 0x3802709c59f0bad))) (q (q (w 0x166c31c4e2799fa 0xbc1d446398b2a 0x3cc24381511c53 0x134426d8879095e) (w 0x28542cf860b11ca 0x38b61f583e507de 0x380422485051c7e 0x15ec2bf82a7033e)) (q (w 0x165c11488ad1c4e 0xfbc1f583e5045e 0xd7c24b88a50b32 0x11242858e2c9c7f) (w 0x33540cf88b11c02 0x15ec2bf84ad054e 0x8bc2cb82291c4e 0xfbc640835f0b32))))))) (q (q (q (q (q (q (w 0x125c45283e507d6 0x153a1afce3f115a 0x51a24bc5511b4a 0xd041aa4da581de) (w 0x38fe36e8a089c4f 0xa925f3c2b117cd 0x8a6117835f0452 0x2194114857f1159)) (q (w 0x3ec1c342298452 0x21961a08d66845f 0x21226b3c9b90941 0xac41714e4f8682) (w 0x8f412085409ca3 0x24de49b83549ca7 0x2a5a31cc6391161 0x136c31c4e5589b6))) (q (q (w 0x6541ad463989a2 0x61c08588d29caf 0x9ec3ca88929cb3 0x22942de835f1092) (w 0x1746b942298452 0x35ce2f0873286bf 0x2e3a72dc2c306b9 0x2bc272eca4b0136)) (q (w 0x14e43c4889d124a 0x16f42ca845518a2 0x16642cb8cfd114a 0x193c458889309b6) (w 0x2bac43c45398c02 0x1f2c58388870a72 0xecc09484928a73 0x282c3c789310892)))) (q (q (q (w 0x16f4628878b13fe 0x14e4282864f1162 0x16642cb8cfd114a 0x2272094c6011126) (w 0x182c72184491a42 0x165c67e88a50b7a 0x1de443c84db0b32 0x180432788b11126)) (q (w 0x2b12094c129110e 0xecc45a889d11be 0x21e422a81a50892 0x16642cb8cfd114a) (w 0x224c58388870a0a 0x26cc4f441a595d6 0x14a4679872b0bc2 0x14e628285bd0892))) (q (q (w 0x16642cb8cfd114a 0x21240d287cb032a 0x298a2cbc8930252 0xccc31f84d1178a) (w 0x16661c985950b36 0xcec19f828b12cd 0x1cb41ab835d0836 0xc044e186d50dde)) (q (w 0x134426c863f09a6 0x166441980d9128e 0x390c224889d0726 0x165c443877910f2) (w 0x218c2ca858b0b36 0x21240d287cb032a 0x11a0d2c8930252 0x194c30045958616))))) (q (q (q (q (w 0x4a60d281290b2f 0xe4c53f853b1691 0x21e431c84551196 0x167c65a8d6f110e) (w 0x345c1cb83d6834b 0x1df446e86ff1416 0x14ee431858b0eee 0x14dc045848915bd)) (q (w 0x1f2c094857f1036 0xc0464587aa8b33 0x20cc0dd87bd11ee 0x180c0d287cb0b32) (w 0x167c2bf881b0452 0x69670c88b10252 0x14dc282819b1c59 0x1e472045998892))) (q (q (w 0x67c5f28b6b07e2 0x136c4ba887887e3 0x1eac1488b7b09a2 0x38a424143f187e2) (w 0x117c0cd80f31c8a 0xfc44198e1510f2 0x14dc1f28599110e 0x112470c88b10b3e)) (q (w 0xb4c2fc848087e3 0x1bb4557459981fe 0xc1c4b386ff075e 0xc042cc8833061e) (w 0x137443c853b0e8e 0x239426884db09aa 0x218c2c585050786 0x1d430584490b3e)))) (q (q (q (w 0x127c1d68aae8a77 0x239458d84fb0dde 0x11fa2c5c4490b3e 0x162c2688d3b0752) (w 0x6ec70a887908be 0x14ec443808b1066 0x17f430583f10f96 0xf942bf881b034a)) (q (w 0x14dc70c88b10252 0x167c2248d1c834b 0xfc6305850507cb 0x14ee2cf84491975) (w 0x221c25488790c72 0x3864458860307e2 0x157a2c5c1a5114a 0x233c3a58d330402))) (q (q (w 0x13ec6ce88788403 0x112429d8d1d09b6 0x167c30588a507d6 0x26cc39f8ca28b33) (w 0x14bc3bb877d0efe 0xfc42cc88868b37 0x694452858b0bfa 0x224c70c88b10252)) (q (w 0xfc61808b12834b 0x1cea2c5c3b31681 0x1f2a2cccd331c6e 0xddc5058e31155e) (w 0x14e462881830f16 0x206c11483b30b7a 0x180c2bd88a50b02 0x22c409481a5113a)))))) (q (q (q (q (q (w 0xc941bc48639c32 0x36d24bac2290306 0x25d62de89750a16 0x38e40ce82910f55) (w 0x1c44180837906e2 0x18e44ba883301b2 0x32d425487cb10f2 0x22c41148863110e)) (q (w 0x22942c0881b1c32 0x227430181290af6 0x27a2114c893034a 0x27fc3a588b50bce) (w 0x18e62828c510f16 0x146c2528c2b1acd 0x17f41f783eb0236 0x224c2de8639110e))) (q (q (w 0x22742bd88a50452 0x4a470c88b1034a 0x142c0c48cf28453 0xfbe1af81fc87d7) (w 0x112411483eb0f95 0x15ec45288930c16 0x386445881a5113a 0x17459c41a58252)) (q (w 0x8a66b384a1094a 0x23b23d5c4491811 0x1e343a385d7069e 0x26cc3a688e10eb6) (w 0x182c2de859f0e92 0x1d1e06c89c2869f 0x192a3e5c96313d1 0x218e47e88338682)))) (q (q (q (w 0x21e628585290e56 0x221e0c784490b7a 0x229444981a51092 0x4a6094881b0afe) (w 0x331a40dc0f30295 0x6cc105489d8206 0x22c66f581dc914b 0x11244c281a51c9d)) (q (w 0x6944248129051e 0x4a60d28849031e 0x224a0d2ca03150d 0x1d2c4f441298252) (w 0x2a1c0d2878b0bce 0x145c0d2c3b30b7a 0x224e0dd82c49093 0xf124b1ca7114c5))) (q (q (w 0x6ec0ae497580ae 0xe4c23a415d8a5e 0x1b8e37183ba930b 0x280e28485c70c89) (w 0x2d92538c02518c5 0x1d4a56fc39309ae 0xa1c1054af18cc2 0xcec63e41b7836e)) (q (w 0x2d9603a83d69673 0x19925e2c4490a41 0x197a5f2c107021a 0xc1c312406980d2) (w 0x328e4b38c8b8c1e 0x331e26a844112cd 0x14a2690c60b150d 0x8ec2ea4deb97ae))))) (q (q (q (q (w 0x4a44564e198bba 0x1ba439284e68253 0x1a72374c3f909cf 0xcec4e242238446) (w 0x2d1c4764725867e 0x38a60178486915b 0x157a716c03502e5 0x16f45438e318bc2)) (q (w 0x198436683129c73 0x36960418da48d9b 0x390613082650abd 0x177a721c39508ed) (w 0x66c40d4e458482 0x248e1c989229037 0x1c12727c0db0cbd 0x1c9272fc0fb01d2))) (q (q (w 0x16ac3124e618cc6 0x399630887689cc7 0x81c105825903d9 0x39a6037820a9ccf) (w 0x1912735c04d040d 0x1892736c63f0c12 0x16f466f460f8c1e 0x39c647e8c4a9cdf)) (q (w 0x39ce18481bf0599 0x2e5a731c30d1cc5 0x26725cbc0f1064a 0xebc7014e7581e2) (w 0x39d44264e77872a 0x39ee1d586b29cf3 0xdba5cbc19b172d 0x2e4c4c44e7d8336)))) (q (q (q (w 0x39e43dc4e7f9c72 0x3a065d185de9cf3 0xdca741c1fb0ae9 0xb92524c63d1492) (w 0x8ca63bc60918ee 0xb9c1a38349035a 0x82a742c12905ca 0x1752743c01d0046)) (q (w 0xb32744c415083a 0x302a745c1b50612 0x18441ee4c0b8c26 0x3a363258649083a) (w 0xe3c73b87231cc9 0x1c8e06984550726 0x1922732c1750a51 0x1762747c61305de))) (q (q (w 0x176613f820904c6 0x3a46144827f0d65 0x2792749c3fd0b59 0x1aca74ac4df09ae) (w 0x39da19cc339067a 0xa73bc38f076a 0x39dc1ee84910222 0x3a5e0698455071e)) (q (w 0x44424880451cd5 0x101e01984069cd7 0xb8a15ec2bd0ed1 0xf4a74cc1af035a) (w 0x1c9a74dc3b500ce 0x16c40ec4e9d822e 0x8ce09482329d3f 0x1daa517c129145d)))))))) (q (q (q (q (q (q (q (w 0x4a4190476b8252 0x2aae0948aaa8643 0x51250bc129142d 0x4a404a41458252) (w 0x2d0e0948b42812b 0x1c625a9c12916a5 0x4a45d947198252 0x36094800c9767)) (q (w 0x25ea55bc129156d 0x4a4124497b8252 0x2f3e0948bce8493 0x5a009c1290025) (w 0x4a465440178252 0x34660948d189953 0x25626dec1291b79 0x4a457c49598252))) (q (q (w 0x37960948de495f3 0x379a357c1290d5d 0x343b141298252 0x80c08880b89bcf) (w 0x3a8614785de8173 0x2ada188c6610621 0x244457b4ab79912 0x5c0098de69223)) (q (w 0x379e1fd85d48027 0x2562751c1c90439 0x3a961bc8373068e 0xc6c5d98959144d) (w 0x3846d5431b9d4a 0x289e047803c81c3 0x36ae18183091389 0x3a9e3e180d91055)))) (q (q (q (w 0x150a248c3b50921 0x3643e24ea98a5e 0x151a756c82d1d57 0x276c1734eaf8b3e) (w 0x45c4bb49db835a 0x38c077875892ef 0x3ace6d688449d63 0x2a8a248c1110921)) (q (w 0x28e423a4eb5839a 0x14a4227879c9473 0x1ce275bc1830332 0x84a75cc0e901f6) (w 0xae45f94ebb809e 0x304e0718c129d7b 0x380a75fc3470465 0x17042ee4ec18736))) (q (q (w 0x3b161588bf29d87 0x36bc5f2841507b9 0x49406b85290a02 0x213220ac37f0a0a) (w 0x2d7c4b84be5933a 0xd2475f4971864e 0x1f4258814e96bf 0x38461ca8e109d7f)) (q (w 0x3762763c5c50c8d 0xd52764cdad165a 0x17142eb4ecb9852 0x36c32f8e949d9b) (w 0x3b3e23a847101a6 0x2cc61d98b310919 0xb32106c20d0e01 0x3acc5914ed186a2))))) (q (q (q (q (w 0x3b4e0c6879c9d67 0xf3a76ac69f13c9 0xa5c04a4ed787ea 0x66c752cea51686) (w 0x6ac51987d69db3 0x2bdc4908b989db7 0x349669285749dbb 0x2cb42b94edf8afe)) (q (w 0x3b8e2bf8ee18aea 0x20ec486892115ed 0x2ac42ee4ee5905e 0x1fde3fb879e9dcf) (w 0x22842f08bb90a85 0xb8c19b88c30c92 0x3b6c4ce8aab03de 0x6cc15882d3085e))) (q (q (w 0x233c3c780cd1466 0x40c46287170e3a 0x145c1a680cd1742 0x2e7e22a8b9e9dd3) (w 0x7600e8025177d 0x1ec439780b91416 0x48c224818f19fe 0x18142bf882e8173)) (q (w 0x20ac24484b30a72 0x231420a848c8a73 0x105622a871d1262 0x2e43db81950a71) (w 0x3ba441a846b1056 0x1c743c786488173 0x40c17188c5066e 0x21345d081ef0c16)))) (q (q (q (w 0xb4c4ce83251556 0x3a145d04ee98562 0x3ba2775c2b11536 0x334774cedb0a2e) (w 0x17f41398e0a9ddb 0x2b45a180b7085a 0x350c3cd82a3011e 0x20c69e88dd0e56)) (q (w 0x66c0818861118a 0x20bc19b87ba84e7 0x1d8c15c8bf305ca 0x20ac13981470106) (w 0x145c22a819b1a8a 0x994120831084e7 0x24ec313862305de 0xc4630584db1186))) (q (q (w 0x20dc777c4b319a9 0x10543c0878f0622 0x145c13987b71056 0x2084066848908d6) (w 0x33476d8eed106a 0xd046fc40b98172 0x22546e084db0306 0x22cc244846b0fee)) (q (w 0x42c5004273933a 0x22cc13987cd0fef 0x9ce05c8455133a 0x1c743a6878f1cfd) (w 0x42c4628eed8e36 0x4b41e684749de3 0x1c5c3d8868d124a 0x115408188c50e3e)))))) (q (q (q (q (q (w 0x34ca1e6c1950a0a 0x1c5c44f81b3119e 0x231475a8aa30b3a 0x134408583331bca) (w 0x31d46fc8af31166 0x3b1417488a7066e 0x22542828195079a 0x3ec3e6886903e2)) (q (w 0x2e413980f101d2 0x2092139c801069a 0x4b21e6c4230bc2 0x280474e48259432) (w 0x72c5c581030226 0x32e476d8a331556 0x286615880f11cea 0x302c32584bf0799))) (q (q (w 0xd640be81810e66 0x1b7434b88cf0f1e 0x61c38f87170e3a 0x21ac5a88b1d118a) (w 0xcdc0b087cf1142 0x2aac12b81ef05c6 0x28cc16981b30602 0x122476d842f133a)) (q (w 0x58622a8a190562 0xb8c1358ebb0241 0xf361588aab03de 0xe4c2ce85550e09) (w 0x238423a8625071a 0x115457b8717124a 0x443058ee30fea 0x201411581b1035a)))) (q (q (q (w 0xc0419982cf079a 0x3ec07481030912 0x17142e18d14885f 0x302c32585e10c22) (w 0x1c74467878f0e66 0x1f1428b88c50e2e 0x29404f46258406 0xf74273867b0f62)) (q (w 0x99c211837d07f2 0x60423a864b097e 0x24943c7812d02fa 0x1c5c38e868d0d2e) (w 0x61c58e88c50e3e 0x189404fc4550a2e 0x48401f8bad066e 0x2a8c75a81b3173e))) (q (q (w 0x40c0b080e9085e 0x9cc50c80b90912 0xe2c55240a588aa 0x3a407d834b10ba) (w 0xb9c0d681f11dd6 0xac405288bf1716 0xb3c1e640a5869a 0x2bbc2b2416181d2)) (q (w 0x11d2139c5bd1c6a 0x7145af42cf9c22 0x1c5c4928b22879b 0x40c22a8517118a) (w 0x2d7c5d681208847 0x3ad40e284890846 0x3c424481611546 0x32443ed416181d2))))) (q (q (q (q (w 0x2a8c1e687208847 0x2e2c1738aab03e2 0x3ec2118161117e 0xac405c8ee901d2) (w 0xd043dd40a5814a 0x45c76f882b105e 0x73c56741618912 0x288441687090b02)) (q (w 0x20d422a883b1dca 0x245453d43cd905e 0xd0404f4423918a 0xf3204fc103007e) (w 0xa2c1ac43cd90aa 0x259c416818f1ca6 0x178425e8dd909ce 0x16ec42a85c30b8a))) (q (q (w 0x192c3248c0b07f2 0x2494467878f08ea 0x1c7c38b871d0dba 0x115428b8b1d118a) (w 0x2e419b8b9f1046 0xf321acc103014a 0x1edc04f87631dbe 0x17dc15c8b9f02c2)) (q (w 0x1154244835905c6 0x40c05288350172 0x1d343c78e38813f 0x1414462871b0e3a) (w 0x7cc41781031056 0x27e052809f03c6 0x23ac3e982771659 0xb9c2fb82e90afe)))) (q (q (q (w 0xcdc717882a82c3 0xf362098bb686b3 0x20d40b08359105d 0x27e04f82e9014a) (w 0x1d3c38e8a411055 0x20bc0f1883b0aca 0x29404f81f310aa 0x23f43c08310813f)) (q (w 0x136c23987091352 0x60c0cd85388623 0xc4441b864f1d4a 0x115423585171056) (w 0x20d404f88210fae 0x180204fc0b9014a 0x34fc41740a58afe 0x1eb205cca870c8a))) (q (q (w 0x63c667431180e2 0x1f443443598a0e 0x11544888a7e8827 0x12f60c987ac885f) (w 0x349a25fc189199d 0x2d1a29cc6ff075e 0xccc5ae45658b7a 0x19ee2d882328c4b)) (q (w 0x8723ddcabf02ad 0x24ac39d483b8bfa 0x24bc4cb8b6090bb 0x24564938a7e9223) (w 0x29fc495c9270f55 0x286657287aa925f 0x862510c75b1b15 0x16f431c4a4183c6))))))) (q (q (q (q (q (q (w 0x248649089ee8c73 0x1c7a4f7cc291d99 0xccc4884aa59c8e 0x2b9611b85d6957f) (w 0x154c2a880391719 0xacc0e28232963b 0x1bd25a3c2d305b2 0xee628184410772)) (q (w 0x29025a8c5a51c91 0x115438a8edd0366 0x2d265a484709483 0x2d244d485e10c55) (w 0x12fa315c59f08e2 0x178468a44bf8a0e 0x1bfc3768e0696bb 0x2e3662c847096c3))) (q (q (w 0xb5a5cfc32d1041 0xe9c50b4c59863a 0x324655a83d498eb 0x2afa65cc5810c01) (w 0xe4c5a44abf81e2 0x54e0a9817c9693 0x1c5438b89250fcd 0x14bc1c9845515ee)) (q (w 0x11d416085428e2b 0x1f9e49288cf0e02 0x7043ba833f1d95 0x1c4c33882cd1ce6) (w 0x11d44e186d50f12 0x37961418ecc9a4f 0x5826fcc0cd1a55 0xaf43844e2f83e6)))) (q (q (q (w 0x1fda15ec4751332 0xed470147f788aa 0x391e0f98ede9c07 0x394e02d8e498a66) (w 0x34ca752c6ef1589 0x248445a4ebb8366 0x3b1659383869243 0xc241818b2f1241)) (q (w 0x115426c84d3008e 0x248628288a110d6 0x2484680c4551a01 0x381c46f88c49243) (w 0xc32f87d101ba 0x37626c80d301b6 0x11541c9891b1169 0x11241d98a389237))) (q (q (w 0xb8a51cc4550726 0x16ec2bf81f311d6 0x2eec49d888f066e 0x231438e878f150e) (w 0x3b2e081860b0a2e 0x38bc3058849111d 0x259a424c8951d96 0x135c4b34ecb8b86)) (q (w 0x7bc7054ecd89be 0x22ca76dc369012a 0x212655688491216 0x21a2315c3930c55) (w 0x5d44804aad8572 0x92c45a490198aa 0x1124618424b8892 0xafc3914c318a0a))))) (q (q (q (q (w 0x11c44fa84911202 0x1cac49288dd11f2 0x115422485210e5a 0x173c55d472389b6) (w 0x136c22a860b18a2 0x249447e872d0a42 0x27a47cc4730e12 0x30c428288490e46)) (q (w 0x23e2391c8490406 0x341a47cc4db08aa 0x1eba480c5d5071a 0x1eac6a184d115c2) (w 0x34f407785fd1db6 0x141440281131d3a 0x1144d34abb8336 0x30c65b08bbf079e))) (q (q (w 0x249422a8bb91142 0x112438d8ab50e2e 0x23743958aba98ab 0x19443298103118a) (w 0x212439185050f9e 0x22d42f089429577 0x14144a1c1a50766 0x38bc4548d078b7a)) (q (w 0x16b43098af09db7 0x1754322823b185a 0x1eac2dd84d91bee 0x1cac3c785371a22) (w 0x237438e8c550ec2 0x22a422485050e36 0x3b6a578c4551a0e 0x212422a87231576)))) (q (q (q (w 0x141447c47238ca2 0x64c227852a91f3 0x24943968a9e9577 0x36422a84db08e6) (w 0x40c57888c4953f 0x1c8c54f850510d6 0x2bc6424809f0ca2 0x2bc47178ef11151)) (q (w 0x19443918a9f0a0a 0x245a391c09f1092 0x3b3a424c95906c6 0x27fc24683af1cee) (w 0x1e243c584d7124a 0x145c5c2810f0222 0x219c22a8a01176e 0x2bc604f88b30616))) (q (q (w 0x1c54217861d0a7d 0x1c5c467852f0726 0x212a217c45515ee 0x200476c461d95e2) (w 0x1482616c7cd15e3 0x1872493c473124e 0x225230ec723185a 0x27c30e80d911f2)) (q (w 0x45c382461d9166 0xb9a616c14f1c56 0x16544464c558226 0x223c1a7858a9c57) (w 0x1c8c052809f0b2a 0x32e404f8e2b0c3a 0x3b521a7c7230c3a 0x140c27e80e10b52)))))) (q (q (q (q (q (w 0xecc68089b30e82 0x1c24387842f0a5e 0x136c0528a7f108a 0x80c1a788411086) (w 0x32e404f81ff08aa 0x2102070c7230c3a 0xd3e65c88431472 0x1fdc1a780a51089)) (q (w 0x1c8c04f80e101b2 0x141449040e18c3a 0x32e4450884d112e 0x1c8c30e80a51152) (w 0x3b62070c0e1013e 0x38439187c30fda 0x16a626d862a869f 0x223a1a7c455069e))) (q (q (w 0x10ba490c61d0afe 0x12cc303442f8216 0x2484091846b0912 0xd3c30e8723085e) (w 0x27c1a78a9f013e 0x10be65c888c869f 0x2486391861d069e 0x3b6251cc6391b95)) (q (w 0x12cc65c8a9f8fe2 0x12242358a390c0e 0xd3c30e80e10e46 0x201476c434f9242) (w 0xd3c07087230f9e 0x29450988a881c3 0x2ee2303c70911ba 0x115430384751972)))) (q (q (q (w 0x3641a7861d0e46 0x23ba070c09f01c2 0x2bbc4c4434f8312 0x1e3c6b985428c0f) (w 0x1c5c38e81b3119e 0x40c09e88c51b52 0x2fca30ec5170726 0x2cc2391cda5155a)) (q (w 0xe4c22a891b0346 0x14dc2c141a38a0a 0x1c8e089872291df 0x19540cd8dff001e) (w 0x11ac24484b111de 0x1840818a4091df 0xe4c22a8b310346 0x1c8c6ff41a38a0a))) (q (q (w 0x19540cd88491afa 0x20040d188a703e6 0x23bc23584890962 0x2efa0d1c7cd112a) (w 0x23be066872395ba 0x246e1d98eed0919 0x3764764827705d1 0x248648d88a703e6)) (q (w 0x37fa509c34d0ca9 0x212c0cd89210226 0x225422a85051426 0x11ac24487cd0962) (w 0x19e20d1c1a3113e 0x604325841904ce 0x1c7c38e86970f1e 0x1ec41ac88c507ea))))) (q (q (q (q (w 0x63c5f6850508aa 0x9c23a42678682 0x65c149835a804f 0x19e637885d48833) (w 0xb1c16483090385 0xe661cc8ec09243 0x8ca509c7610bbd 0x106214cc29f0532)) (q (w 0xa7e2278197126a 0x10662dd852d0ae5 0xd4435b8dfb1bd5 0x225251cc4550612) (w 0xaf46934a418a0a 0xabc1cc85e90bca 0x11d43748472857b 0x1cac0c48a588733))) (q (q (w 0x225408588c511ba 0xb2a0d1c1a30a2e 0x99a374c9990bd2 0x219c133c0470612) (w 0x1141e74aad813e 0x1f4206ec0dd07ae 0x350c3d64add8006 0x237439589dd0546)) (q (w 0x384556884b118a 0x225428b87cd0346 0x1b4c34a817e955b 0x1a3c04e828102aa) (w 0x2fb4331865f138a 0xd0408883090606 0x60c0cc87ad008e 0x370406d80d310ce)))) (q (q (q (w 0x40c244846b019a 0x3afc434409d813e 0x12246d28dc101c6 0x8941a5428188d6) (w 0x17cc30b812905ca 0xc045f884d10c7a 0xa040c180470682 0x2004070809f013a)) (q (w 0x2761a681030346 0x2ab404e8af11095 0x1f340d18517112a 0x4a61a08988813b) (w 0x364140c5171c1d 0x1a5604f809d0d1f 0x1eb2556cd550ecd 0xc6c0c1819d0846))) (q (q (w 0x225408585051002 0x68c04e86951096 0x3924446409d81c2 0x38bc05a861d022e) (w 0xd0465e888f0afe 0x1f0a0d1c4550912 0xaec0d18ea70502 0x38430d890b013e)) (q (w 0x14140d1c517013a 0x18760cb8a7a8847 0x27c10182670345 0x29ee1da83ce84cf) (w 0x11243d5846f01b9 0x1c6c46e8ab50e56 0x80c21181a3118a 0xa0c3ca40dd813e))))))))) (q (q (q (q (q (q (q (q (w 0xc0c33189c50b8a 0x1e5602381110612 0x36c06982030346 0x2112577c0dd013e) (w 0x2bbc48dce2f1236 0x193c22a80dd0206 0x37621180e1013a 0x21147598e531c5d)) (q (w 0x24941338b231a0e 0x115424488c50e2e 0x68c070809d0c9e 0x3792133c0dd0846) (w 0x199435b839b0eaa 0x11d42948bd70882 0x33e4384872b0eb6 0x2fc4184830309b2))) (q (q (w 0xd04088810f1bf6 0x27c22a818f008e 0x108c0d180e10c36 0xa4c773861c8737) (w 0x80c1cd4aef889e 0x40c48d826701ba 0x274327845504ce 0x344206ec42301c2)) (q (w 0x1d6c2ea4267965a 0x1a3c06e439b8dfe 0x10441674423813e 0x1cb439589250dfe) (w 0x11546fd84490a52 0x12cc05a8844859f 0x1154244846b1a0e 0x38432784230246)))) (q (q (q (w 0x3760d180dd013a 0x11c40d1c44509cd 0x108e38486ed079e 0x223a347c5bd1285) (w 0x1154347891b814a 0x250e28b80dd013a 0x249455a8a7b134d 0xe4c22a87170e36)) (q (w 0x29ec3ca88c494f7 0x32e444c839316c2 0x36410180db01a6 0x3740528517013e) (w 0x250c6838449013a 0x1cb467f4af188aa 0x22641c98475124a 0x37404e80a51972))) (q (q (w 0x250c683844915e2 0x233c5c6494388aa 0x1c5438b8609124a 0x14bc1c9845515ee) (w 0x1f9c3048b8c8e2b 0x37723f3c925119e 0x1d245cc890d0b82 0xe4c29787150fce)) (q (w 0x2bc606d83b308aa 0x1d2456285cf1219 0x14bc69587e70dde 0x1bbc6a445cf8726) (w 0xe4c38a87e70206 0x1c561d984550a5e 0x2bde2ea8ab10a51 0x2bc60ff8af1085d))))) (q (q (q (q (w 0x115457885cf085d 0x10be48d83b30406 0x210a2e7c4b30c05 0xe4c3f3491b953e) (w 0x32e448d47e78a5e 0x115445a87170fce 0x1fd476c47e78a0a 0x173c05287e7108a)) (q (w 0x374217848908d6 0x48c2e7409f813e 0x37404f846b0912 0x3760d98ace813f) (w 0x10be1b9826b0491 0x173e0dd8393127d 0x223c3f3cd131119 0x2a7e2ce8a569237))) (q (q (w 0x2b3e268846f0c82 0xc4e1208e8f0625 0x2bc6244846b0965 0x3352217c42f1685) (w 0x40c73f4af195e2 0x23744d988fd091e 0x26c619689b0971b 0x148265ec1bb1a3d)) (q (w 0x347e2688915922a 0x24943e8872d0f55 0x27d41da89a70006 0x11542248b6114f6) (w 0x2fb473b49a78726 0x2864039818d0ffe 0x25ec22484d10f4e 0x80c22a87f10fde)))) (q (q (q (w 0xcb41b98337019a 0x15541c687fe8fe3 0x16c426880731b86 0x2d7c12484490f52) (w 0x1fc42bd87f512f6 0xdcc13583470e32 0x269c19689dd0336 0x80c57880d30c02)) (q (w 0x269c40a47f188aa 0x80c3f888170af6 0x200a3f8c09f0c02 0x13443d28073089a) (w 0x15ec19687ef12f6 0x66c44787ed1236 0x180406687f11026 0x2de23f8c09f15e2))) (q (q (w 0x17cc63b480380e6 0x115449584729237 0x1e342ce8a129257 0x24ac2688a490c82) (w 0x27740cd827b0892 0x25ea509c505065a 0xc0440187a5033e 0x17a43388ab50596)) (q (w 0x11d44cc87130e1e 0x22343f683930376 0x284c409888f0af6 0x2bc422a86010fe2) (w 0x115468347f1813e 0x2cc250cc7f11427 0x1cc28b8dc31642 0x2d7c3d287190b62)))))) (q (q (q (q (q (w 0x1c661b9897b068e 0x1c5419689dd111a 0x28640cd87ed1026 0x27c5788455019a) (w 0x1c644ee47158fe2 0x22343f6819b065a 0x1c5450c8813197a 0x27c22a8af10fe2)) (q (w 0x15ec4d388428e2b 0x295c36783128e33 0x1d0437f87d10dd2 0x1c3c495867111fa) (w 0x2c8c0dd87130e12 0x15ec38c884314ba 0x18042828a13108a 0x115438a88091082))) (q (q (w 0xc4e101809f0c36 0x295a367c0730ce5 0x115449746e9932e 0x13440cd87ee8e2b) (w 0x1c66415882d0e2a 0x1c6638c8bc912e1 0x25923f8c3931221 0x244616c82d30a92)) (q (w 0x24be4178d071055 0x115438c857b1222 0x1c5441647198c02 0xcb438c49119056) (w 0x1c66244846b1dde 0x9224b2c4891ddd 0x2adc3eb891109a2 0x24461bc837304d6)))) (q (q (q (w 0x8cc30b82b31451 0x15ec4978c8914de 0xdcc1bc826b1222 0x504196860108aa) (w 0x11ac38c896519aa 0x2afa159c313013e 0x21142bd884314ba 0x210430084551a0e)) (q (w 0xc4c15987b91042 0x1994087848e8567 0x19c03687d114f6 0x269c38a872316c2) (w 0x80c22a884314ba 0x2c02189c4490a0a 0xde62e68afb04ea 0x1c662f9861715a5))) (q (q (w 0x19cc5df8d4f1ced 0x1c6c38e8ab50f1e 0x3a5c47e8d4e9223 0x1f443d587ff0e56) (w 0x34c48884910006 0x1246224853908aa 0x154c129802903b1 0x13441c681730c7e)) (q (w 0x1c64248892b0e46 0x26441bc85cb0642 0x15ec22a814700c2 0x122468885bb0a66) (w 0x15b46a1879c8923 0x237421c842b0e56 0x1dbc08b88c506f2 0xde668884890206))))) (q (q (q (q (w 0x1c841128b2d1a15 0x2c7407780e303b2 0x12422b6c5330af6 0x15b43ed820306f2) (w 0x211440483131a22 0x115448485050d1e 0xacc32787b91042 0x37da1bcc46b013e)) (q (w 0x1cc414884918ec2 0xde40cc8eb70f3a 0x21141898d110b76 0x1ee422a88210d1e) (w 0x141404f864f1012 0x193c73c82b31212 0xd3a159c61b0566 0xd3e06c83138216))) (q (q (w 0xde6159812315e1 0x26622b6c5050625 0x173e2e787198bd2 0x2c023b7caa51189) (w 0x3a42488c3ad03c6 0x24be733820b0d3e 0x173e0dd83930b9d 0x259608585170edd)) (q (w 0x25921bec37d1c21 0x1d43b7496580ea 0x27c4b288088edf 0x25961bc82b301b2) (w 0x25c622a84d1097d 0x190430b824f1161 0x24e4199897d158e 0x22c6066853712e2)))) (q (q (q (w 0x210c6898d071089 0x27c15984551162 0x22c61bc89651042 0x22c645883791081) (w 0xacc45885170edd 0x42c1bc809f1012 0x3345f2409f8566 0x2084159856d0c36)) (q (w 0x27c484837912ca 0x1c743c78c4a813f 0xace04f8505118a 0x1ab438082c10415) (w 0x193440c87910f12 0x9ec19b80610422 0x66c4ee8373028e 0x163c2c980cd065a))) (q (q (w 0x341c45142118b22 0x34aa1bcc57b0583 0x193644d856d8726 0x1154300821106f2) (w 0x141432785910b1a 0x84408587c88423 0xacc081809f108e 0x1fc41c98df88423)) (q (w 0x163422a83791136 0x20c419386010b22 0x27c423864f0422 0x52a04fc09f1122) (w 0x846066872b113a 0x924268892b0a42 0xcb44ee837304d6 0x200422a819b0892))))))) (q (q (q (q (q (q (w 0x122423584b10a0a 0x27c44a809f0f9a 0xde62e289668567 0x19242e285c316b9) (w 0x2e5a380cc0b0c96 0x37540a7476f89a2 0x1c8c5b0806114f6 0x112422a89a70726)) (q (w 0x1eac108892a8fe3 0xe34477421188aa 0x2fa42aa817300e6 0x89c2d88243048e) (w 0xa6c57c489d865a 0x177c6a1859d0f5a 0x1c6c46e87610e56 0x22c613d84491002))) (q (q (w 0x22c424781030ed5 0x27440e8363113a 0x80c3f8889f0a66 0x66c10884d1114e) (w 0x122423584b108aa 0x1f341598a41112a 0x304c0b942b3813e 0x18546a187ad0126)) (q (w 0x16c467c863f0e56 0xcdc5af8347046a 0x136426982b306de 0x1fc444f821109a2) (w 0x80c22a819b065a 0x225452088010f9a 0x27c244846b0962 0x14dc3b787148423)))) (q (q (q (w 0x33c40eb88688567 0xc9c078862512d6 0x20d4159889f0336 0x1f3444a84b10422) (w 0x27c244846b013a 0x153c74f85528423 0x26bc4ac821a8567 0x1896396852086c7)) (q (w 0x84604f88ab0421 0x1dbe4d988fd1c71 0x27c22a8d071129 0x9bc4c742118422) (w 0x276455809c84df 0x18fa1a7c34f1069 0xd3c10847f18b6e 0xc4a1a7c8951482))) (q (q (w 0x27c1a7431395ea 0x225452082110626 0x27e04f884b013e 0x11c04f42118502) (w 0xd3e18080468627 0x154244ec9511375 0x18fa458c4970486 0x1cca277c61509de)) (q (w 0x270a477c71d0f1e 0x2ad438b89250886 0x237473544438e36 0x34ca49cc0030d5a) (w 0x2a9c61d4965967e 0x33e436949719896 0x11c50483410612 0x1364269897d8a0a))))) (q (q (q (q (w 0x1bc0c88c70932f 0x1a9438b8e6a935f 0x1ab44ff8e6a9427 0x265a50cc7910f16) (w 0x6ec4b8828f08aa 0x25c606c82030a0a 0x104233dc6170cf5 0x104622a837f146a)) (q (w 0x2f5c3988e930bb5 0x28e46fd8ca10ea6 0xcfc1a886610d6e 0x1044282861b08aa) (w 0x176e04f83030612 0x1adc2e187d11941 0x115418485db06a2 0xcfc19d84110a0a))) (q (q (w 0xfdc3aa45db813e 0x32323a9cd930bae 0x18b2514c19500ea 0xe4c618462d832a) (w 0x1cb4492844908aa 0x190251ac72f1416 0x19ee190863d0cf6 0x265a51cc4491451)) (q (w 0x27c44d892b051e 0x344c20884550b9e 0x1bfc7458966932f 0x228c4be4a6f8ce2) (w 0xa3c68384d909a6 0x115404f84111256 0x3a2c3a94997932e 0x1c4c38786710ec2)))) (q (q (q (w 0x14341cc8753851e 0x223c2de868f0a26 0x215c44887e7154b 0x27c2e7861b132e) (w 0xe9c15947e788aa 0x1ab45bb8b00932f 0x11d45c88713075a 0x190c1aa4aa780ea)) (q (w 0xa3c38987530dba 0x2f8c3e588a28ea7 0x3ab23e5c58f0b22 0x12cc3e48d65134e) (w 0x80c244846b1d4e 0x25c438a4ab781b2 0x1eac71f87368e2b 0xed44fb8e9a92e3))) (q (q (w 0x134c5b083dd0006 0x226c4b8846f09b2 0x36410184550e2a 0xce474649f7851e) (w 0xc32f85a30b42 0x1d04509848d14ae 0x1c3c49288dd11fa 0xe4c0dd84550e12)) (q (w 0x34c06c820301b6 0x10fc37f8b04957f 0xc045674ac7875e 0x2352567c8cf0ee6) (w 0x231403087a50206 0x1bbc38b820b1006 0x2afc53f8acf0d4a 0x224414780cd08aa)))))) (q (q (q (q (q (w 0x27dc44683930376 0x2adc6898517013e 0x110c4fa48d58fce 0x95c0018dab076a) (w 0x19ec5b083dd0df6 0x134423784d909a6 0x27dc68389710fea 0x1f2c06c820308aa)) (q (w 0x1a3a221c09f051e 0x2354221888f0a2e 0x1ed2221c7e708aa 0x1f2e04f84430502) (w 0xaf433887f300ed 0x231402087130cea 0x1c8c23a861d0fa2 0xe4c51a8ac714f6))) (q (q (w 0x134c224850508aa 0x344c40a40779256 0x20644098077057b 0x110c3e581231016) (w 0x341c4094077813e 0x115403b8675902e 0x269c15e40778886 0x19d440588191026)) (q (w 0x1de22a844300ee 0x134c74d8e071bc5 0x19ca15ec46f09b2 0x384473b844380ce) (w 0x11c4290850309fa 0x24945058931057a 0x11543ae875f0eca 0x29ba281c0d30892)))) (q (q (q (w 0x1d9c3ad833b067e 0x14141478df71392 0x39c43ad46738892 0x14141478df70ce6) (w 0x19cc2c7897c8ce7 0x104449584d909a6 0x104622a809f051e 0xcc01b8d5d18e1)) (q (w 0xacc31a86330366 0x2a9c1c68d050aa6 0x14cc2bd828f00ea 0xe62319c5cf111a) (w 0x249447e86ff1a9e 0x18d622a875d0eb6 0x11d40308bc30e25 0x24c1c681b3016e))) (q (q (w 0x154424b88b10332 0x10ec2ce87a51a0a 0x18d46c985d71b16 0x27c147861b08aa) (w 0x14cc2bd889110ae 0x11542e78411111a 0x249406e82048877 0x37638f87170d5a)) (q (w 0x369a102c1d5151d 0x15cc1d681e301ba 0x1f0c21d85bb0ae2 0xa3c2bd85330c66) (w 0x27c2e78411111a 0x215c4488aa508aa 0x186c22a85cf0822 0x6d449c40dd813e))))) (q (q (q (q (w 0x1d541ee86f70dda 0x136426982bd0b86 0x140c4b88d930bbe 0x80c147861b08aa) (w 0x27c38a844901b2 0x312c4b08be2857b 0x27c1478505057a 0x168459f8c46857b)) (q (w 0x12341e58d928823 0x1ab44ff87610416 0x353c3c8878b0f1a 0x1046147841109ce) (w 0x111462388d11d41 0x2864399443b8b42 0x6ec4488dab0cc6 0x284c73083548a07))) (q (q (w 0x168c28187730daa 0x140e0dd8891051e 0x140c52b8da30e75 0x171421d84e70c22) (w 0x115455f8a7f0822 0x34c06d809f0c36 0x6ec44880d90406 0x145c15e8ac70726)) (q (w 0x1bfc2e18b3a8823 0x8d424b443b887e 0x175c222859d0eaa 0x1d6a281c28f1b26) (w 0x80c30d850310c6 0x27c147843b01b2 0x8240338e108a07 0x1c7c46e86ad0846)))) (q (q (q (w 0x15cc1d681e3091a 0x115428185bb0ae2 0x36410180d30c36 0x27c147843b057a) (w 0x367c58044238a66 0x12346c983ad0796 0x1e3435689ff0ec2 0xa3c6a787910f16)) (q (w 0xeb4477848c8797 0x18441e585bb0ae2 0x223c2bd85330846 0x223444884550d1e) (w 0x104428b809f057a 0xaca03bc07701ba 0xa0c6d540dd871a 0x43c08882ce8567))) (q (q (w 0x141440c818f0f62 0x1dc4098449013e 0x63c3ca87b0859f 0x112416780db01a6) (w 0x1dc40c880b1026 0x24cc67f4077813e 0x29b45df42cf9412 0xb3e14782ce8797)) (q (w 0x201c4158449013e 0xeac19c407780ee 0x82c1848043067a 0xce61ae835b159a) (w 0x6ec14786dd0d5a 0xeae0778ae0867b 0x2982208c9370599 0xde46fa4423913a)))))))) (q (q (q (q (q (q (q (w 0x24ac2ed84d909a6 0xc0c184843b0a0a 0x132c0ad4379813e 0x32426684688997) (w 0x173c1bc88948193 0x207404f828f08aa 0x1dc4558867106a 0xa0614087cc86f3)) (q (w 0x23f44c989bb058d 0xd041aa86d30daa 0x207404f8379051e 0xe62266c077106a) (w 0x186c266850d0ea6 0x11542e788671156 0xde4189828f0876 0x1dc41a881d013e))) (q (q (w 0xde60798b568627 0x1f721ccc4ab0749 0xe0450243a58562 0x140e22d850e899b) (w 0x276a287c4a91b39 0x142c6a141af835e 0x176e6448b468b9f 0x1aba319c18f0f61)) (q (w 0xdfc73b46358016 0x19d62c68b508ce7 0x26b229cc43f0a71 0x30ec68a46af9d6e) (w 0x1c8e3ea87d88e2b 0x12fa31ac19f0c69 0x66c35744bf8216 0x1d4e2c68c4c8d5f)))) (q (q (q (w 0x2eb23aac3371cad 0x26745c18eb915e6 0x1e5673a834d0666 0x12ca3d8c5051471) (w 0x8443ca47cb9cea 0x1f2c5ad4795813e 0x1e563ca848908d6 0x39d43e18d070f8d)) (q (w 0x84610884550f2a 0x37d2167c449059d 0x1da3cac5051a7e 0x164432642118422) (w 0x3922326c9430b1a 0x4d23e5ce2f022e 0x28f20c8c19100e2 0x160432647d18246))) (q (q (w 0x193604f87d108aa 0x226c44887cb0581 0x16342c887c90ada 0x27c22a84891286) (w 0x4a2108c2110c9a 0x1a5418942c18a2e 0xc4e10888ab013e 0x84604f82110501)) (q (w 0x8461088e750625 0x2572140ca751039 0x11146a9431383c6 0xcfc321823d1b26) (w 0x1b6c1ad835d0676 0x1a243458c710ec2 0x2074140828f00ea 0x273a2b6c8671156))))) (q (q (q (q (w 0xcf436a87911326 0x6ec1a0828f06b6 0x19366e9814a8c87 0x6ec35289d10d45) (w 0x108e21183568d2b 0x1de1088af500ed 0x9f41438e8f0629 0xd040ca8e5706ae)) (q (w 0x36420a86db0f1e 0x22ac108861b0f9a 0xc5604f8505103a 0x207410882bd1069) (w 0x1dc44a83151cea 0x8461e5820a80ef 0x23b215ec5c51349 0xadc14c43159c62))) (q (q (w 0x1056171821b0797 0x14142248d1b1895 0x250c2c6858f1122 0x1ada03bc09f00ee) (w 0x176a04fc28b0506 0x172c57d47cb8666 0xbac19b864a8fa3 0x15d42bb85f70b76)) (q (w 0x27d424783ad0206 0x1f5628288dd11fa 0x18f23ecceb91339 0x9dc76447dd8bde) (w 0x218e0dd8d688fcf 0x2b22211c3410845 0x20ac03a889d8376 0x4ba458c813111a)))) (q (q (q (w 0x141432148d591e2 0x1c9415e89c48c87 0x117408388d4857b 0xc0c18482bc91ab) (w 0xb340e08774857b 0xacc15e48ef9ce6 0x1db64c9876c857b 0x198c15e872506ad)) (q (w 0x4d4739810d00d6 0x1b743468671025e 0x2a7446a85290e6e 0x206440581950912) (w 0x23c63d888150892 0x1a9434a89931da1 0x1ec4403492b8416 0x61c33547b191e2))) (q (q (w 0x1ec4409828f00ea 0x10e02181ec8f63 0x2b320f6c7c90c85 0x37d434a85c51cf6) (w 0xa3c181830906a2 0x10c2d182228d2b 0x17443b08acd1d42 0x1044363833b067e)) (q (w 0x6ec0338695059a 0x14144958449051e 0x15640f6828f0376 0x18543ef41ed8f92) (w 0x1f140f687c28d2b 0x7b63d887b70f6a 0x65431689111345 0xeb462047b1851e)))))) (q (q (q (q (q (w 0x2ad458085530fbf 0x31c434481e30366 0x15ec29981351346 0x7b4147818700ea) (w 0x15b4081885091e3 0xcdc13082e90d66 0x1b6c1ae835b0606 0x78c0da81b911ba)) (q (w 0x268c63886830d16 0x1d443388ab0502 0xa064788187051e 0xcfc3318dab058d) (w 0x192c086806b0bca 0x23f409781350c8a 0x1cdc395868d0ce2 0x122454e852911aa))) (q (q (w 0x11240ca88191016 0x15ec4098cfd0b76 0x7b42998281103a 0x201c3d8882a8503) (w 0xa060f68281106a 0x17743b2893119fd 0x344414784490b76 0xa043e687b50f86)) (q (w 0x290c41e41ed83da 0x15b677385288503 0x1ec607584631315 0x260246aca431041) (w 0x112409a868d0e6e 0x3232478c18900ea 0x244622485050312 0x24ae30d890b0c01)))) (q (q (q (w 0x23742e88e6b125d 0x17ac15686830d12 0x6ec03a88b1026a 0x10ba458c88d1122) (w 0x1fb427a8933865a 0x2104458818310e2 0x20ac03b861b1216 0x22c60f6855911e2)) (q (w 0x14a4478c8bd025d 0x11240c485070216 0x24aa49cc813126f 0x24e403a857b1222) (w 0x22c60f689391162 0x23cc31d81031235 0xb34164859d0602 0x19c43b688dd11fa))) (q (q (w 0x14a439b872d0e56 0xcb44bd49118376 0x1ecc0c1818d0f26 0x250e27a8d509273) (w 0x1f1428289391221 0x18043e184490af6 0x1edc3da87b90c9e 0x32320f6c1ed1162)) (q (w 0x2074458c0750892 0x1f340c485050f9a 0xdc243491183da 0x7b4488889492bb) (w 0x24463328bd683db 0xd6a4b0c1f90465 0xace39283570566 0x26fa4b8c1b91ccd))))) (q (q (q (q (w 0x6ec56682c903c6 0x5ca4bec6710d5a 0x33324c0c08f01fa 0x28ea4d3c7330a2e) (w 0x1dc244887b0afe 0x391c02d87d2935b 0x93c0f049bb8afe 0x8ca4dfc2151c16)) (q (w 0xb8c17989cf84d6 0x26ec12285f70362 0x7cc2bf8e2f042a 0x22dc13d89be93a3) (w 0x4bc34586db06b6 0x2bcc0c381e113a2 0x14cc17183371612 0x26ec08185ef0bee))) (q (q (w 0x2254420857f02c2 0x7cc24489ad126e 0x16ec4a0416183da 0x1cac2bb88dd11fa) (w 0x141437a8529075a 0x11240818189135b 0x7cc425857f1c5e 0x276e22285d4937f)) (q (w 0x1c42268c910d11 0x193c05241918322 0x7cc22489ac814b 0x345a4fbc0a5112a) (w 0x6cc2a385a10a06 0xf243d682a30426 0x4b4030807100d6 0xebc34688cf11ba)))) (q (q (q (w 0x1bd439b872d0e56 0x15f444f84490a52 0x141c085818913ee 0x219c45581f3112a) (w 0x5860f68161014a 0x2b9a4fbc28b0e49 0xcdc2dd857711d6 0x1f542f188cd0c8a)) (q (w 0x1f5647e88dd0a0a 0x28161c583870fa5 0x23ba3f3c7e71bb1 0xb1a477c33f06a2) (w 0x27dc1ae4a13855e 0x16844ed435786ae 0x27924edcd4f07ba 0x123c428845b1606))) (q (q (w 0xd5c10f8daa93ef 0xd5e33182b38566 0x286647e88dd134d 0xb1a51ac2b705d5) (w 0x17dc1714a39855a 0xeb42dd83370af2 0x123c2498941119a 0x123251dc8dd11fa)) (q (w 0x192c46685bb169a 0x1476081851c947b 0x29471787c30f72 0x7b40b087cd1487) (w 0xb3411b835c82c3 0x1c06e41ed8612 0xeb42188afb07a6 0x14cc2bd8b010ae6))))))) (q (q (w 0x14b467e40dd911a 0x13d43fe42378a82 0x4ac03183568ffb 0x1f52095c0cf01aa) (w 0x1d46cd4a6d83e6 0x434092835694df 0x380a53ac0cf01aa 0x29ee1eb83d50722)) (q (w 0xe061bf83810919 0x27da246c05b05d1 0x1b4c36a88dd119e 0x1941da88d2951f) (w 0x1f463e8857491a7 0x552c1bb1ccd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,25389877416323669033009156),(6,119860593524869),(9,981897982156111924),(11,119860593524883),(12,657604719426961424),(14,180326416687109),(19,12544168821173281521669),(21,8560104494653659848837),(24,1121523314164293729),(33,1324114368627269641),(35,53330676514869),(44,7969754636150751002757),(52,119988322751631005075972102),(59,16979255381),(69,8412530502476195242009),(70,1207024626471903236),(74,106115557081250),(76,8449599696438547349637),(77,2941225),(78,136350783955029),(79,1842030526073356337),(82,1139547610426122409),(90,136904701575337),(92,945861454095721041457677320244),(94,12544200348019135275027),(100,117661972979867),(101,8080619758073133826195),(110,446492507286529946320016783043830085320712),(112,1135000021944164437),(148,210013633888321),(149,6490633536406537375365684567121929),(162,869298644079460514),(169,10552235719785313468438),(171,1711436586065633372),(174,13134644787066249322537),(176,9335092931777203462164),(200,315287709721722897),(208,972895731106496665),(209,307041169819187842249151594562),(210,67077122277463),(211,197370525311070),(212,77681453772965764817666184),(215,14362632344),(219,10920927390935567114248),(225,10773348923201055662084),(232,193520556703769),(236,810742502202318980),(237,1026919682631073957),(238,1026915284316102788),(239,1026919682362613892),(240,1026919682631049348),(245,1324083581899038726),(246,96725429056282854917668884),(254,1035923583082487942),(256,8539926918379562255679575762018345),(257,548888),(258,9335097462319832473733),(262,126045569787484474801012786),(264,3578974621465345032200),(272,106114818891945),(273,1328620168083259436),(276,69521425955105632874152086),(279,7342619381939397869702),(281,102266259734690),(283,7221154384979205387013652677926948),(292,77380587498732848208527522),(293,3800466180031243804754),(307,9187519006128716759137),(308,1153027619224289430),(311,1044962122512343215),(313,563006582968270886),(320,9335174025161824960576),(332,837766848812695697),(335,436900845264027665),(340,864796143695265936),(345,14906410421716555046944),(350,122105418914195276265070624),(352,210013633830977),(359,53332152950825),(378,8117549265121833009292),(382,124258908332187),(392,136349105725449),(393,96720633285636256031891488),(394,14094924821460748320806),(396,563009333962194992),(397,9445872482559229968544),(400,139100905914530),(410,15906668685),(412,435610613244833263403283481604521925574688),(414,1072088114318949796072569249824),(423,103910358917173),(425,3800421128089903693856),(427,6490633536406537375360736294912004),(428,3579082729299630366742),(431,972895731106242695),(433,8560158547195238596744),(444,84122639843412),(445,972861642218995745),(446,32039855016569794759639046),(448,188022797295683),(449,1121518367436087446),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(460,122060220833945),(461,495455338477781071),(462,11953940565911115702276),(466,125906229338245),(467,116561924366468),(468,125358017388676),(469,8117414157133347430533),(476,3800466176182080241686),(477,12027736550504854511622),(481,549498534475718697),(482,126457663250566),(485,806241651421102225),(486,562997787680620609),(488,180876172984345),(494,15053020595190753755202),(496,923326993851793540),(498,4612235514213554724958),(499,932334193106534532),(501,549495785898246169),(502,986377388634980484),(503,69521204589670400355795111),(504,851249055828451364),(511,463924093771915289),(515,98967322140813),(520,19647332235247981995261972),(521,9150346253019401756804),(522,70124708061596109126115464),(523,262463237744553761983627837444),(524,1044962118283944035),(525,12987985061900917964832),(527,19647332235236435579551764),(528,108211847827261846859669536),(529,3468280652822080651284),(530,128452427041132916653998094),(535,77380587498735597725696160),(541,5839118384),(545,1477234008789426183),(564,981902380739747986),(572,7674638263316085088398),(582,109414159007879),(584,233653603672112),(587,71335183677961894102401192),(590,8486470663838111170694),(606,1116971878934913049),(607,436899747228958745),(608,436899746087698440),(613,122608030015634),(614,32039670540121858879045636),(625,262472305979671137239970709570),(627,307041169819187842248950251586),(630,981901280825409620),(631,139104060399804),(640,1585320401255964704),(641,188022595969049),(647,9187514498681872752846),(650,14942340133497879494722),(654,83019638169665),(664,815235655193903188),(666,15053034108739421585474),(668,5839118344),(669,563006585048932444),(674,1139547609352544409),(689,1612345298024448007),(690,196820836606022),(694,4058720597062371901472),(695,131404995559591),(709,196819494412375),(714,68725986828341),(715,138555177107648),(716,4612172463818771251236),(717,14056914439506230026281),(724,563005485268770898),(726,13429788191944442740780),(729,8449626711987856973988),(731,130307430383788),(732,138554371571884),(742,16040706222),(743,23623114769),(744,3481897),(748,111232096363470263503101960),(749,846776247426293908),(758,1603336999258464292),(771,197369250168894),(775,1711436585125773371),(780,138555311210682),(782,1585320401457127441),(786,1873550777609060432),(788,563003285574426694),(789,563005484933226578),(790,3578983638010448519188),(793,436896997979987990),(794,58337533764408135539343493),(796,68726389743703),(801,17614340000022915383157388396506382356),(806,9150557926050648735878),(811,1751936540138848260),(812,1337586683192983560),(813,1769950938648330244),(814,1044961022799618212),(815,1787965337157812228),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,959366236768223379),(820,188572754493472),(821,2398292919958219423752),(822,1035946675980648595),(823,10920927384338228887560),(824,3547445),(825,32039855025580842439712786),(826,37782953658532082238308398),(828,180877045629008),(829,9445872502353861918882),(830,3547409),(832,307041169708493863709275947074),(835,3579082729299630407712),(837,3514649),(838,3547417),(839,56631157776466),(840,118209446748295),(841,3350811),(842,9445872501804106473676),(843,3547423),(844,3252517),(847,3252519),(851,163282174902280),(852,990910679572709445),(854,3547433),(855,1585355589788876864),(856,14499618272979467206722),(857,1783483730447679532),(858,1661854653530554376),(859,1842030525603495980),(865,15384967400829044949012),(866,11400650838089163833364),(869,2150190453584585897409895756611588),(870,37480611406061045989883948),(871,1477234008789426193),(872,1153060609606721724),(878,3547457),(879,3252549),(881,14647174208971610841094),(882,3318085),(884,12581165902559571255337),(885,3318087),(888,3023177),(889,1711436586065240109),(890,29319919505397767626555414),(892,3318109),(893,14942340130748496445506),(894,972895731307806868),(895,27716673615),(896,7748761913943170178181988052615204),(897,756685010740740136),(898,1026900988382969956),(899,954843394345042004),(901,103366241173637),(902,16040730798),(904,4612100396326377136148),(906,7220787912409933663549492291813412),(908,30528513261094473547677716),(910,3514711),(912,864771401797632064),(913,140754468642997),(914,1819512527936544812),(915,1134987379439861884),(916,963850593599782998),(921,210014908899393),(922,1035908187637710950),(924,684627416702812184),(926,15385071001765033975876),(927,3449189),(928,3481957),(930,30528992813381748808515604),(931,15384967400829514850329),(933,3449191),(934,3481959),(937,6896328783197754171519024765239302),(938,11806776448033617215513),(940,80273342496864),(944,3481969),(945,810728206269186100),(948,1860053722890649650),(949,127006345101462),(950,15385071001762416369684),(951,227056064118822),(952,83572548050968),(953,15385039458423552778281),(954,51177427936563469212387987540404125700),(956,136904768676053),(957,51177427936563469212387987541813526534),(962,3137845),(963,136354073264332),(970,75264155698150366759075888),(971,887298197302730884),(975,136349710737540),(981,193520556802135),(984,139102718173331),(989,114861087508179586625798212),(990,563005482785480745),(997,1139510223205376148),(1000,591805464999363113123002499206),(1001,1044962122311188649),(1002,15238055567002373464151),(1004,1139510221728694296),(1006,1153060608063275196),(1007,180333263233032),(1009,83572547723273),(1011,127008962502825),(1013,8744783632612264771732),(1015,77380587534779238151618708),(1016,76473782489603825087250604),(1017,11363649242107861958661),(1019,562997787881906201),(1020,881479806750528373025441333284),(1022,9445872501803837989012),(1023,3394583760616229994504),(1025,180324470693905),(1030,1657393389127606289),(1037,972894630453649558),(1042,5963721683799713758346546992300052),(1049,210014103650369),(1053,77682671366166519336960136),(1060,9482495745932913852578),(1064,119998505593084561080893444),(1066,126455917699124),(1068,99517144924293),(1070,1607836749856915526),(1072,810732055700734004),(1073,15975335260535250034708),(1074,175926222913561),(1076,136349240836228),(1078,1261021641035620360),(1084,495449290693943328),(1091,6913007681),(1097,11363649245956354228265),(1102,250079908047615781915729231880),(1106,1333156202632519688),(1110,14094924821460748386366),(1112,3579091711206761898004),(1114,1540287703718486098),(1115,1139548160517644476),(1116,1139548160517644349),(1117,2892073),(1118,2892057),(1119,12752167062),(1120,1603340847750209572),(1121,210015110283326),(1122,1540282755446382614),(1123,779213455983067284),(1124,114860497212369227316109380),(1125,563005485268770852),(1126,210013029818430),(1127,3416421),(1128,3023205),(1129,3468379716618840883207),(1130,9335174025159677313076),(1131,436900845599621152),(1132,11363577188362316300313),(1133,106115020243097),(1134,3383639),(1135,2810185),(1136,3416445),(1137,3121505),(1138,37783433354953239219109968),(1139,37783433354953239219109920),(1140,37783433323428041827393568),(1141,1071984270166614182),(1142,210014909030462),(1143,51177428023221085793892452638474272774),(1144,1589788262325731348),(1145,1540282755446104086),(1146,1130524467246309524),(1147,3984933591627522580497),(1148,563003285574426644),(1149,1585320401322909721),(1150,3383679),(1151,3137917),(1152,111230362923552006816268357),(1153,3121521),(1154,4612235518062315143248),(1155,194071185047614),(1156,1157564209166024768),(1157,1157562001754161216),(1158,1612349146651205702),(1159,8117540287063797440665),(1160,262472608100405034158728986628),(1161,1715907196182986784),(1162,30528956037008634526974032),(1163,12752216230),(1164,1724931989905735712),(1165,210023566458974),(1166,4501428928088392564768),(1167,3121461),(1168,6247705145133200958469876819853316),(1169,1603336998386032676),(1170,3416405),(1171,29319919527918515348176916),(1172,1049444273005002792),(1173,1139547610492436544),(1174,37783433282889047305846804),(1175,732892543554561932770951626758),(1176,3514721),(1177,9445872497404247556256),(1178,1445708813008764960),(1179,53332152623124),(1180,77380587377115861690359832),(1181,210015110414430),(1182,3449173),(1183,25692699239112873404039188),(1184,14094852763866106617878),(1185,1153060608667197633),(1186,1873550777474744352),(1187,29319845709414273399390228),(1188,67076719509569),(1189,210015110414398),(1190,1873533183140954144),(1191,29319919473864323226796064),(1192,3137857),(1193,562997786539589664),(1194,4501500985682430394400),(1195,815239503753166984),(1196,869296994543542434),(1197,869278850789572744),(1198,8117540287062857785477),(1199,7464798320405253933118329161383968),(1200,1040433780048060578),(1201,3579082699059235029000),(1202,4058770141607484588068),(1203,262470492037476332793191841836),(1204,97867877499015),(1205,12617949331),(1206,117110606307475),(1207,8560320698775009263749),(1208,732949363068061302342146899973),(1209,65289816367810443771281472),(1210,126457663250575),(1211,104464947290247),(1212,12751913107),(1213,9445602263832338890897),(1214,130871754451405021076856852),(1215,140754200223957),(1216,8117526762517664243845),(1217,1932097572764778528),(1218,1531279404348096532),(1219,84122639433780),(1220,210013633888318),(1221,1139529467276443796),(1222,12617949332),(1223,1071984270167023791),(1224,1044962122310688903),(1225,3416373),(1226,2793781),(1227,5132024103121443089840328007811204),(1228,30528992889958886600376340),(1229,1071984270166769833),(1230,16980025492),(1231,104465350074518),(1232,16980287669),(1233,1771072099553707761684),(1234,4058707070319363227680),(1235,1720563079982882838),(1236,3514709),(1237,9297843613625530097688),(1238,574473999819255121857583775766),(1239,19646815640836177815306257),(1240,1153060607593291885),(1241,3383655),(1242,2941285),(1243,210013029883966),(1244,14161330326),(1245,9187519004480455909527),(1246,1333091880732508185),(1247,69822550393630808485658649),(1248,4501442454832206561312),(1249,15384967400829514850324),(1250,1819512527466643500),(1251,563010432869728304),(1252,495447641426477104),(1253,117110136520765),(1254,70427898945374174525563028),(1255,860289795288826018),(1256,9187518997881708421284),(1257,4612149924927296110624),(1258,14094852755069543628822),(1259,1589822351347269654),(1260,1335446),(1261,8276169015705129729179693307510850),(1262,1153060605781213337),(1263,869299194305052817),(1264,972861642083934217),(1265,4612235516961863745596),(1266,14610298737421724516418),(1267,869298093920936096),(1268,1612349146651181143),(1269,2793769),(1270,2531625),(1271,1720577375983206447),(1272,972865490711019653),(1273,2629929),(1274,1540284404713799750),(1275,59157582658987022389330033718050603012),(1276,1387154318989631508),(1277,16980025491),(1278,107606942218116409841975316),(1279,3449175),(1280,562997787680579606),(1281,1720442134777831503),(1282,70126220694607953212260484),(1283,886461785994385625646570528800),(1284,175928370536496),(1285,3449161),(1286,3579091732649654616072),(1287,7969961801733610061959),(1288,3579091732649788833800),(1289,1387141674135879699),(1290,1026940575633997924),(1291,9298203974172413624516),(1292,227054990139414),(1293,15385147560759206117436),(1294,12617996332616565071891),(1295,1612349146651058246),(1296,226506777829393),(1297,1589839396126556220),(1298,3449129),(1299,7231862348606625349765),(1300,29319919473864321951539220),(1301,37783433305410893599178784),(1302,1445673074249875464),(1303,76170886956420413016080517),(1304,114861087508179586625536036),(1305,12148048020),(1306,104466155356310),(1307,2793801),(1308,1387141674538803220),(1309,15238051027663786270742),(1310,945889561695021247652740915262),(1311,1481701871268839432),(1312,16643776599),(1313,76473745609598435513262104),(1314,137454121795771),(1315,1724931989905834064),(1316,945863570601529265620656586846),(1317,10920927384338698674214),(1318,972895731105456151),(1319,16980025477),(1320,208915598712924),(1321,1531278304836354068),(1322,62267206774456981073789064),(1323,13134568224770857803817),(1324,193520556818464),(1325,1261030437799796758),(1326,1026926273861558336),(1327,105565264183319),(1328,19647332235247982129446932),(1329,193520556802080),(1330,4612122919274463854624),(1331,1544788004811014176),(1332,1153058409375523029),(1333,3514697),(1334,15238055567002574790743),(1335,1261055728781959193),(1336,25389988159855548839403526),(1337,1477224662940590105),(1338,6490633542753434875880427751661589),(1339,1261090910939324424),(1340,37782658542144953048703008),(1341,446468079719961639672241948649216935002116),(1342,116010624778388),(1343,1531279404817883218),(1344,1044928033289609351),(1345,4706086072895540145821421006397460),(1346,114860497212360430753120276),(1347,210014909030494),(1348,1153027620096827559),(1349,1715930838434857028),(1350,10920927384338228887577),(1351,6510915956589360031716643298263044),(1352,1477219165248233497),(1353,125906699329709),(1354,1026919676791791668),(1355,4612100396326712680473),(1356,12147916837),(1357,99517749108884),(1358,963862685744357416),(1359,13135149189122788597801),(1360,1531305793096949828),(1361,12617949348),(1362,732949363068277481723545059334),(1364,1477288985041903641),(1365,103915996954786),(1366,1661864000654540832),(1367,1477234008789426201),(1368,3023201),(1369,3579082725450399875080),(1370,3481929),(1372,180326417088580),(1373,1585320401322582033),(1374,1711436585126035539),(1376,194071050715184),(1377,3984933619668022067232),(1378,1477236208819634246),(1381,2924873),(1384,137454121820307),(1386,11363577184513824161817),(1387,24181099080591836279111688),(1388,27808430103891370167156756),(1389,1724914395572043808),(1390,2150175606465360032561456377667590),(1391,1531292599561445461),(1393,12544222866021097775172),(1394,1657385143259996197),(1396,15975263202941212065817),(1397,136904768659609),(1398,4612140935322240581664),(1399,495449291633467409),(1401,12886466733),(1403,4058770138308480204832),(1405,117661570228358),(1406,226505905651744),(1407,1261037034869563397),(1408,1121523316177813670),(1411,136904768675993),(1412,117657945956485),(1413,8117414164280642797713),(1414,62870046267194771252543621),(1415,187472101801992),(1416,1607853794636169276),(1417,563005484463259684),(1418,12617949317),(1419,13135613059885548470292),(1420,136353871487108),(1421,15385147566807594008612),(1422,8560320698774942154901),(1423,15975024496765919461384),(1426,1026926280304820374),(1427,13356122247),(1428,495447640419729440),(1429,1914056232663285768),(1430,16040648878),(1431,33551491928950896100589612),(1433,7859209291242790887558),(1434,59378191638545),(1435,11363505130768278126597),(1436,210014103412795),(1438,7969808689242353901701),(1440,196819494412358),(1441,1153027619291414688),(1442,202317388111920),(1444,3984951637365872042066),(1445,14429741209),(1447,1040455766186188839),(1449,9445602262733632585873),(1450,70428452361209934345814166),(1452,972865490711134341),(1453,136904701681880),(1455,106115691282594),(1457,127006345150639),(1458,1477224662806372377),(1459,4058747620860099018790),(1460,126458065182804),(1461,7969808679346279424133),(1462,77380587534779238151790760),(1463,7969952822025031950489),(1464,563006584579031088),(1465,4612235516961729675312),(1466,8560320698771720708229),(1469,563009333223882800),(1470,1477224662806372369),(1471,127005539614855),(1472,963849490866249769),(1473,1026924081281597608),(1474,563000536795193404),(1475,1031423832416747653),(1476,16040476847),(1477,12148138134),(1478,1860043277261791314),(1479,1612349146651205670),(1481,10066845735),(1482,864770297587703849),(1483,8412706195644597207193),(1484,1612345298226176038),(1485,1153060605445234797),(1486,864788446912512165),(1487,1139514621653680180),(1488,105565264199828),(1489,684626311486185496),(1490,1134986279256465449),(1491,954842291477291049),(1492,6494006103054195196039),(1493,210021687181415),(1494,12752167047),(1495,1585320400853245984),(1496,1720443784045273175),(1497,1139516821281816738),(1498,7969952822021810364549),(1499,210015110225985),(1500,1135032458745126981),(1501,210015110225982),(1502,8781690634858913194150),(1503,180326417072136),(1504,27808430103891370167140360),(1506,193520556818524),(1507,130307430383781),(1509,968382781602914387),(1510,1026924081684324520),(1511,869296994543485073),(1512,10331023457515244560392),(1513,8523413688832585220262),(1514,210013231210558),(1516,1139540462862303411),(1517,1657385142790520909),(1518,1130522268155822230),(1519,15938423772833600897056),(1520,1441187618913329184),(1523,8412674663849263308932),(1524,1116998822943662096),(1525,4612122919274463871008),(1526,436899197338763296),(1527,1261054627055607827),(1528,29319919527918514005606420),(1529,127005539770518),(1530,886432171481282684980134993958),(1531,1827021),(1532,125358017388709),(1533,1333091880732491801),(1534,1139529467276443829),(1535,8117540287063797440645),(1536,981897982156210240),(1537,12987070831177568526368),(1538,12101519022650443505689),(1539,6494033124651959435400),(1540,1585320401323090000),(1541,25636356155),(1542,25636380731),(1543,119996218156275477900427289),(1544,116561924366485),(1546,1603350193733673028),(1547,195729983045699),(1548,1153027620095795233),(1549,12987070831176964505632),(1550,208915598712892),(1551,103366241058964),(1552,8412706206641659478157),(1553,999917878962176071),(1554,1711436584052031547),(1555,11806416158963915948064),(1556,210014908588079),(1557,126457663250599),(1558,68916741432133767631241316),(1559,4462662491399139192998252698083336),(1561,193520556802073),(1562,7674638256168252850309),(1563,13134568224769045602309),(1564,1130528863346401448),(1565,195720251220004),(1566,127006345150633),(1567,1612345298225864751),(1569,1603340847884836932),(1570,139101174407332),(1572,8412688192243149996164),(1573,25636462686),(1575,106115020128404),(1576,1720443784515035223),(1577,990910129817288852),(1578,97867676197011),(1579,14942340134597927993410),(1580,842272648067317908),(1581,14094897793815267631136),(1582,14610298741271156064322),(1583,114861087508179586625601596),(1584,1477234009393643528),(1585,25389877416324768745963524),(1586,108312969494662),(1587,8043748805519796125846),(1588,990910129816248341),(1589,10920927381589449711621),(1590,1121517267924459668),(1591,76170185763930494244798588),(1592,14508622630536774728974344),(1593,66498963705999736433639557),(1594,76170886956420412948971652),(1596,972895727079120967),(1597,195720251220036),(1598,210014103388219),(1599,117110136406149),(1600,981902380337037398),(1601,14295769269),(1602,130307430326404),(1603,1153027620096835759),(1605,1711436585125765173),(1606,29319919473846178935898120),(1607,15385147562959034818628),(1609,8043753311868471066822),(1610,202315508604967),(1611,32644576221334235246886944),(1612,1711436585126035547),(1613,1589821251701473300),(1614,4058720581118245339168),(1615,210013029818447),(1616,29319919527918515347783700),(1617,517249969098023311461261407400700556984364),(1618,563006585048932393),(1619,4501501003276764282912),(1620,959366238379032738),(1621,959366238378950809),(1622,12544348973408069525524),(1623,14020088513050138124341),(1624,138555311210687),(1625,981902380739747991),(1626,140754200223897),(1627,1585320401456799761),(1628,140754200338601),(1629,563009333962178640),(1631,995364242964594748),(1632,972895727750684820),(1633,126457663250569),(1634,7268773850052505419816),(1635,20771337609745775726571586984662646828),(1636,1589822351347433494),(1637,972875386315767943),(1638,1540298698834763798),(1639,29319919527919614859411478),(1640,999917878962176153),(1641,307042076661112988414421516337),(1642,139104932790465),(1643,972895730300928153),(1644,563003285440004128),(1645,126458804101254),(1646,8486475169637499846790),(1647,7464233776522707283905759834374210),(1648,196819494387791),(1649,210013633912897),(1650,227056064143425),(1651,3800466178930926690336),(1652,4058720595962860273696),(1653,30528956027997586645581844),(1654,66800936496608214073475094),(1655,1049447026616762533),(1656,972865490711117959),(1657,4501469478079372591136),(1658,8412530547011919970436),(1659,9335178527112722612397),(1661,1135044009590784153),(1662,9187550532977523703905),(1663,1585320400987488321),(1664,3800484194429753286741),(1665,720660063086321797),(1666,1121526065091354820),(1668,972895731307823254),(1669,1121523316177813639),(1670,999917878961578119),(1671,1035932379846656168),(1672,1121527164602982497),(1673,140754200355045),(1675,56826646987983072070380302455355416580),(1676,9445602263833949520017),(1677,210563859578960),(1678,549498535080083536),(1679,66796878212911997838311504),(1680,210015110357086),(1681,180324470562833),(1682,8560329705974331129990),(1684,197370525368382),(1686,125906229543045),(1687,972895731307823239),(1688,1531279404817883156),(1689,1603340847884836900),(1690,4612122917624860639254),(1691,1126026915805282482),(1692,563005483121025065),(1693,990910679573217413),(1694,972870438983245957),(1695,1121523316177100897),(1696,972885831676248197),(1697,193520556818449),(1698,761196308224704647),(1699,22012502083),(1701,16040706225),(1702,15235072150),(1703,210014103625815),(1707,3726544073204777164820),(1708,972895731106570390),(1709,1715907196317302832),(1711,972894631594926228),(1712,972883632652992660),(1713,11806208975237504303121),(1715,999917878961815702),(1717,999917878962176135),(1718,1121518367436087431),(1719,140754200207513),(1720,70126147164364328817426564),(1722,4058770140507771895876),(1723,11363577188362718978073),(1724,138553766576195),(1725,1071984270166507670),(1727,1139529467276443801),(1728,139102651064473),(1729,986407079945396372),(1730,1139548158973935725),(1731,175926223011865),(1732,990910679572709523),(1734,138554371571901),(1735,4612172460519766794272),(1736,6912868419),(1737,1657385141381111849),(1738,1022438075987951764),(1739,4058720597062372016160),(1740,1121517267924459673),(1744,999919528296767638),(1748,1044962118485704840),(1749,14905446628856040955950),(1750,127008962560169),(1751,1585320401457225760),(1752,14295670948),(1753,14967087310),(1754,4612181467719021535264),(1755,9187451444437120770198),(1756,7859069662060277170216),(1757,981897982155882520),(1758,77380587633858430155210914),(1759,202326179414096),(1761,1153060608667312321),(1762,136904567357609),(1763,119311306506264),(1764,1044931881915850887),(1766,1130524467044843668),(1767,8412580093755452072068),(1768,1121515609998917656),(1769,136349710721158),(1770,1540314091997552722),(1771,1116990575264080004),(1773,12876304794493026664514),(1775,8412679160296561352741),(1776,1134986279256858705),(1778,202317387800623),(1779,1657385141381210181),(1780,66498963705999736433688716),(1782,463926293265104934),(1783,972870438513459345),(1784,1787954343518199814),(1785,32038674249289998237229062),(1786,495449291633442864),(1787,202317522280496),(1790,1720435537305329726),(1792,119860593524832),(1794,1477228511902687300),(1795,1477234009930588228),(1796,11363649242107862130708),(1797,1044931881915957381),(1798,1067474069577007252),(1801,1657393389731881008),(1802,4612140935321770958889),(1803,1477237308465479748),(1804,202317522141229),(1805,188022327492633),(1806,1071983720075411495),(1807,20771337592410081520240228794185924652),(1808,117661570228361),(1809,10920927384338698674184),(1810,15975335260535115816968),(1811,175926223011888),(1812,8117540287059636330629),(1814,8117454704923626340485),(1815,136904701190294),(1816,1612356293946564646),(1817,202317052518448),(1818,210015110357054),(1819,227057540587582),(1821,10330559516384411435016),(1822,193520556802128),(1824,1612345298024652847),(1825,1531274456545263621),(1826,1657368647431487533),(1829,33249260383959851418828825),(1830,972895727750684808),(1831,119989023840511190087385094),(1832,12752167078),(1834,4612122914324849532953),(1835,11806353092076257017881),(1836,3468379737512246190088),(1837,96716463884617087231197205),(1838,33249260523574189116170278),(1839,1026920230843105380),(1841,14020088513049668362285),(1842,12986944728737795006487),(1843,89471357796387604540751878),(1844,10920688686960572833809),(1846,115461750888668854173417566),(1847,7464233774407087099580158778638402),(1849,11363649248705133256724),(1850,16980025497),(1853,32040297616812779986280454),(1854,869299194305052825),(1855,1720571880304074846),(1856,111226783863322017114955800),(1857,1044962122311188615),(1858,106114818867350),(1859,1333091880732368901),(1860,202317387915335),(1861,11363487112520941248532),(1863,210013029638203),(1864,1783483730447704105),(1866,119688268305299409180672066),(1868,1556643),(1869,1477228511097069575),(1870,9297848146915528573052),(1872,1657384041869484073),(1873,8560320671284534255752),(1874,1873552976028237894),(1875,810731502253547541),(1876,1603338098971279396),(1877,8412399899736201928725),(1878,8412526029114077519893),(1879,1603350193599184932),(1880,84122639843424),(1882,125906699329705),(1885,1603372184301789285),(1886,127004935635091),(1889,1657381293090275375),(1890,896314193254432900),(1891,210014908694575),(1893,274854728576330451827911147564),(1894,2535563671855448907461402672087084),(1897,864770299802419233),(1899,1477231810236170308),(1904,1044962122310992038),(1909,12147933332),(1911,9335174015266221203608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2651712 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa2553c4b51315 0x116c4f28485088a 0x2aa6247885108a6 0x6240858a3b15f9) (w 0x2a9a55bc89503e6 0x21ec244848f08a6 0x1aa2553c8dd00ee 0x1bb403a8bbf096a)) (q (w 0x2adc40e810b154e 0x21ec520889509ea 0x58406680770912 0x234e08688d28d53) (w 0x23742bf89a71255 0xed41ab492b91fa 0x29b449549a7951e 0x22da495c10b0afe))) (q (q (w 0x150c2ce81b313a2 0x3654446838d0a7e 0x26ec2f7852d0a66 0x2c246e749d19c5e) (w 0x14cc03082e31b52 0x6544dd81330bee 0x12244df81f31c5e 0x40c35480a50afe)) (q (w 0x1a0c39d89d11c5e 0x58406684891256 0x1d52495c4f50d52 0x1e8410d841504f6) (w 0x1cac099861d00c2 0x14140ca86d30d06 0x38bc43887d50206 0x24ac41e87e503e6)))) (q (q (q (w 0x1aa4052857f00ee 0x187672d820a882b 0x1a2434585d10db6 0x6ec06e47558266) (w 0x204c4de820b03c6 0x1b5c5058a2501bb 0x584244812714ea 0xa3c44888570d52)) (q (w 0x4ac06e41279026 0x286436986a30dda 0x2104409828f024e 0x58424488571122) (w 0x269a06ec4150d52 0x14144048815032a 0xa3c3aa412786fe 0x1a2c36d812b1257))) (q (q (w 0x23f4625819514b6 0x2374282849306fe 0x2aa456589f68257 0x49c095884309ea) (w 0x312c06780d5019a 0x23f44a0841d06fe 0x344446e85050926 0x237428289410b76)) (q (w 0x2962093c10b11fa 0xe72095c72b032a 0x196c370869d154a 0x1eac1da83f90cae) (w 0x1a8c03a8aaf177e 0x20e4404872b0dda 0x3542ac80770256 0x5840938505019e))))) (q (q (q (q (w 0x37606e84150d52 0x12143d2838d1669 0x10bc2ce85f1033a 0xcb427a89430c7a) (w 0x49e32787ed1026 0x2ecc1b884f50491 0x12240d78a3b03f2 0x123c46683370c9e)) (q (w 0x49c47e850511ba 0x24ca095c0cd0216 0x13443278489035e 0x14a40c1872b0f56) (w 0x4ac39585050892 0x1aa406e80cd024e 0x1d5206ec41502c2 0xa3c03a810b030e))) (q (q (w 0x20f2093c077101e 0x122406e81271dde 0x10540b086a900ee 0x117400e800481bb) (w 0x208c37a848f076a 0x1cbc505872b11ba 0x1628284490a52 0x318c403802516c9)) (q (w 0x14081810d1c5e 0x1124294872f1416 0x24ca002c5051046 0x60c0ca88210c9e) (w 0x20ac3eb84f5000a 0x1aa40b08077104e 0x1d4495400581ba 0x1b74356861c803b)))) (q (q (q (w 0x2abc2458528804b 0x7401286f70e6e 0x1d42248195051e 0x195c33f80de803b) (w 0x44442840dd8406 0x143e640df8cbe 0x4ae3958cfe824f 0x29242ce819d1d01)) (q (w 0x1d8427a832d1286 0x14a4395873111fa 0xb3c3dc864f1272 0x11242828a430f6a) (w 0x49c03b87bf0f86 0xa3c4a74005800a 0xd417a41278892 0xa3c149879882c3))) (q (q (w 0x10560898ebc86ff 0xefc2bc843900bd 0xaa657982a8877f 0x1daa209c0830825) (w 0x5843cb441d96be 0x1ec4243814b1b06 0xc0407984f502da 0x27b4166461d8fda)) (q (w 0x52c03080cd0416 0x2a3c1aa4657829e 0x1d641a085170036 0x195c08181170226) (w 0xa3c0dd843b0c3a 0x15fc2bd8813111a 0x2244091820315d6 0x10ee2578cd51082)))))) (q (q (q (q (q (w 0x1e9437b838d1005 0x13d40cc833d090e 0x22340c1889101e6 0x204c2ac8aeb0af6) (w 0x12bc66a8841016a 0x1444a882b0876 0x10ee2fc82e2867b 0x187622985e70ff1)) (q (w 0x321232bc4af19a9 0x1b04704467f8012 0x1aa619686d08d3b 0x18ea368ca3f07a9) (w 0xb4c16c85f3178e 0xc9c5b684f108fa 0xe3452b44f18c06 0x1d5607c82d28dc3))) (q (q (w 0x6f60de83970a85 0xd6a3fcc5171cb1 0x6243da480384fa 0x200e19f88029257) (w 0x2e32499c333173d 0x37524d3ca870bc6 0x178c34749bf88a6 0x7ec17141a5834a)) (q (w 0x22dc2f88c208d1f 0x3cc0cd87eb02e6 0x124e8c32d09ea 0x43c06f49ed9342) (w 0xe5c5df40df90a2 0x1fac45b4a1980da 0x28fe4e886548fd7 0x161a3f5c4f50fd5)))) (q (q (q (w 0x6cc2aa85570a66 0x177c105838d0b3a 0x155e148807316fa 0x27da2c3c3450c95) (w 0x163c2ea49f7875e 0x23f44d34a438b1a 0x1014200854e934f 0xcdc4eb440188a2)) (q (w 0xd8c1a389168a9f 0x145c2f188b4922f 0x1cce47e88dd0e66 0x1ce245ac5170349) (w 0x117450e49d78202 0x29261488e68943b 0x27224fbc9f70925 0x153416b4a6d8b76))) (q (q (w 0x75c1d185548a9b 0x229c52081a494eb 0x14140d288449483 0x2904484864f151f) (w 0x2a9e28281a4954b 0x2aa65528d6f1481 0x372399c7330e75 0xb345cc82af03d2)) (q (w 0x22e4338874d1126 0x27d42f8871f0e36 0x13d4079861d090a 0x6f4699838d0b3a) (w 0x6ec1d987330a86 0x207445388350a5e 0x48c03b8895113e 0x150e2c28aa915d6))))) (q (q (q (q (w 0x207430ec5850c01 0xffc3e64733954a 0x1ccc55285430c3a 0x1ccc30e88948e67) (w 0x18744534733954a 0x201a30ecaa50e66 0x20bc3db882b07fe 0x1d3600e862c8e67)) (q (w 0xa3c2c5809b0415 0x1fe603a87f88137 0x1f1c0ca801d0c85 0x2a9c4518899102e) (w 0x26a00ec5430c3a 0x204c3e181bb00ea 0x187400e888f111a 0x26842a187330a86))) (q (q (w 0x1a3453b8eea803b 0x14a46468737019a 0x1c8c4e880048137 0x7440e82cf1096) (w 0x28fc0024543912a 0x150e2a1801d1342 0x233c70481bd01b9 0x43c2f285e10ce2)) (q (w 0x252439b872d0222 0x88a0deccff0c66 0xd7419d80430612 0x6ec1ad820b1496) (w 0x10e36e88030d5a 0x2efc750853d0415 0x2ad42e88449051e 0x3cc3fe42238ec2)))) (q (q (q (w 0x14f63918005095e 0x1c0230ec01d0a86 0x357c5fc4643936e 0xb6416985f916de) (w 0x32aa380c0f9095e 0x243c24385f919de 0x3e438083310c6e 0x2bac19e8701895e)) (q (w 0x27b42a1861d003a 0x27b400e433d803a 0xf3c5a78df68e67 0x1a94377875d1496) (w 0x1dcc4a647fd8892 0x1c063808aea9173 0x25360a88cf11989 0x1e6414fc341053d))) (q (q (w 0xd3c3f549b78332 0x3cc6bf85f1136e 0x12241678807153a 0xcf43998701095e) (w 0x1aba167c5430c3a 0x35040b081031992 0x114c2308ccb0e42 0x35fc3d884870bf2)) (q (w 0x12bc28284f501e6 0x27b416785430c9e 0x742a1853d003a 0x13c432b800482c3) (w 0xb3c0b089091082 0x26f200ec01d0a86 0x1a2c2e886db0626 0x323a0b0c28f0d12))))))) (q (q (q (q (q (q (w 0x112452142cf8726 0x1d142f589988627 0xba219ec1bb0726 0x12644dc434f9856) (w 0x12660808b8688c3 0x134426d8d9910ed 0xcdc27d864a89e3 0x129229ec2e91ace)) (q (w 0x23b427d88a30ad6 0xd042c785930c96 0xc4c3ad88fd0a7a 0x33544488605108e) (w 0x150e256811b0b1e 0x1876256811b1b6d 0x117c63d839310ed 0x228c5ad8b551136))) (q (q (w 0x1e24467859116ce 0x46c302858f0c96 0xb6c19b81e3095a 0x34a42b046af8c3a) (w 0xeb4302856b1146 0x164c35784fb094a 0x12b408d85910b1e 0x158630e833703c6)) (q (w 0x238431184f11121 0x22bc2b0853d0f12 0x164c2c684ad0a86 0x13c6455811b0b1e) (w 0xc2c3c186dd1b0d 0x27e42394543995e 0x163e3b08cde8ac3 0x11242948ab10625)))) (q (q (q (w 0x34ea2c8c1890a16 0x164444845939b66 0x13c644284f10f92 0x18122c8c59f1b1d) (w 0xae408982e7041e 0x83e041807d0e0e 0x187610d85fd06ed 0x1abe54a89fd1059)) (q (w 0x20a2380c32b0c81 0xdc2390c82700ee 0x964105473392b2 0x1d160dd80750cde) (w 0x1cca4ccc8cf1885 0x86a399c2b705ba 0x310a4e8ce0b010e 0x2a2417149ed8726))) (q (q (w 0xdc42f9824913eb 0x6b44b049f98c7a 0x21b24b0c5330af2 0x1dc276406f80de) (w 0x1dc44444ed9902 0x128c264851a90db 0x170c32544c9894a 0x25641a54a3f8a12)) (q (w 0xba4173826b056e 0x14cc2bd857084d7 0x1e24100878a94ef 0x14bc69085bd0632) (w 0x13541ee42018b3e 0x10400f84cc954b 0x4bc09a847708e6 0xe1c1c4849e803f))))) (q (q (q (q (w 0x1e163c28646825f 0x16b22abc44d0aad 0x2f6a2d6c6b70eae 0x3c47754757888e) (w 0x194a554c86f0236 0x1c1c59e836b1cea 0xb4c6658eeb0226 0xaec4c386030562)) (q (w 0x2ade68888729563 0x2afe4388aa710e9 0x2d8c0a24ac79552 0x40c319883d16be) (w 0x1f9454d82d31dd6 0x11245638aa90562 0x2dfc2984aa990e2 0x2ac45638aa9026e))) (q (q (w 0x7ec1bc45318562 0x15ec2a94aa985ce 0xaac43187909563 0xeb442e4863901e) (w 0x178430985790e2a 0x2f5446685bb0b8a 0x218c51f8dfd0c92 0x48c4278dd10a0a)) (q (w 0x203c0dd85f7019a 0x1841bd47158afe 0x1d9c180822312be 0x25f420886c70e6e) (w 0x335441e828f1c12 0x17cc15580cd0e2a 0x7ec17483371552 0x15fc40781bb06f2)))) (q (q (q (w 0x21c42248531104e 0x2e9c536857886f7 0x1b3a208c07900a6 0xeb43c587a11416) (w 0x17f42bc8bbb16a6 0xefc0a785cd1ba2 0x1f94224850b0822 0x15fc40783370246)) (q (w 0x7ec17483490336 0x21f469c883d10e2 0x209c2bf880f06f6 0x2aa415b85f70a62) (w 0x1a74407437b86f2 0x374471788710faa 0x209c091837b0c0a 0x2aa415580cd0a62))) (q (q (w 0xb221bdc37903f6 0x6cc43887d50d82 0x15ec5ad8b1d1ba2 0xde40fd837b10e6) (w 0x33429888270246 0xdee55485f70556 0xdee1bd811706f1 0x6340a3807f0f41)) (q (w 0xd14359469d8306 0x23f406f8c0b0c86 0x1cb439588cf11ba 0x21dc427869d0a52) (w 0x1a7600d84490a0a 0x8d417481fb0e0e 0x256a363c7e5083a 0xb6c34e87070822)))))) (q (q (q (q (q (w 0x17dc15c86c7066e 0x15ec43981bb06f6 0x15fc4078531104e 0x11240918dd10a0a) (w 0x1f9420e823510e2 0x1b1e04481468823 0x7ec34e8b530336 0x89c11a841105ce)) (q (w 0xdec3f2841d044a 0x209c2bd88730376 0x37442bf880f0a62 0x1e82208c8710246) (w 0x1cac5a9869d8b9e 0xb841a383491476 0x374443885050fca 0x1c5620881030246))) (q (q (w 0xadc3958bcf0d39 0x14143f282e31476 0x1a740fc80948d3b 0x4ec38a837706e6) (w 0x374443884110206 0x5ca208c1230fca 0x1044301469d812a 0x2b042e74411907a)) (q (w 0x54403f87a1174e 0x45c08987070336 0x358422488730b3e 0x17f4327887d10e2) (w 0x203c1bd883d0822 0x2822208c57b0afe 0x18410585d10db2 0x6f46e84715829a)))) (q (q (q (w 0x6ec1bd81230e2a 0x10444388449051e 0x15fc407857b10e6 0x21ba0dec531104e) (w 0x6f4081811b0c66 0x6f620888710892 0x104608d851d10dd 0x26b41b781f9054d)) (q (w 0xcc0c68b5f1b52 0xeac0b987a1012e 0x116c4f246338fca 0x237437f848f10a2) (w 0x1eac472872b0b4a 0x23aa38ac4490c16 0x7e417185f70fa2 0x13443198361012a))) (q (q (w 0x4ec09e84490e2a 0x21dc42786050c02 0x21bc081837b0fca 0x1c1c00d811b0a16) (w 0x21f441e81170226 0x10460de84110502 0x2240fd8d4d1321 0x51c0b980970126)) (q (w 0x194c20e819b012a 0x38bc0de837b0c02 0xdee30d87e50822 0x7e43b582771af5) (w 0x34fc49d4633844a 0x1cac2cf88fd10e6 0x134422487ab11ca 0x6f4208863306f6))))) (q (q (q (q (w 0x2ada1bdc60b0a0a 0x15b439b85bb0086 0xa3c224818f0a52 0x203c1bd887d0502) (w 0x209c43b85051c5e 0x6f420885590a62 0x10c583886e8087 0x1e82021c871037a)) (q (w 0xd046fa82930332 0x53c0218b690a16 0x21c41078973041e 0x145c114886e837b) (w 0x21c2107c7e509f6 0x1e41bc42299bee 0x20f40cf814f0296 0x1d84114828f174e))) (q (q (w 0x21d44078d210f1a 0x10c0de820f16d2 0xa061478b288453 0x3354438883d031e) (w 0x2da4107822910fa 0x6f602181bd101e 0x6f46e88aa710e1 0x6f602188750246)) (q (w 0x2afa107c1c70425 0x6f408d886f0086 0x6f659785d48087 0x2f42114c09506e5) (w 0x88c41383010d12 0x65403a8d3914f2 0x1443e80430f7e 0xa4e43a80430576)))) (q (q (q (w 0xa4c41384490135 0x203c03a8505032a 0x12242598875016a 0x2c7a04dc0430f7e) (w 0x230c08187910312 0x2eb40fd833705ce 0xb4c38580cd0e0e 0x1efc158832512d6)) (q (w 0xc3c70f42938086 0x135414988270f7a 0x14e447283c309ba 0x21f430584490b3e) (w 0x1d404d883d1dde 0x2a9c43a80b5101e 0x21dc42785050966 0x10c3df848910e6))) (q (q (w 0xa4e69c887c8137 0x36a204dc09b10e1 0x20c50243798afe 0x10540f982191502) (w 0x2a545b2880686f7 0x179c4c24411904e 0x6c42ba4531867a 0x6b42bc47d1835a)) (q (w 0x99c58047d58362 0x3a62133c22b035a 0x8ae118822b0696 0x8c61d984490de9) (w 0x6c40d680111a49 0x21461fc8ed68fcb 0x128a42ec0670999 0x117c08d839919b6)))))))) (q (q (q (q (q (q (q (w 0x34c72748638956 0x25ae22c847292b7 0xf124b9c4fb1845 0x6ac32e43c5884e) (w 0xd34115465d8362 0x25f671b86d28457 0x1c0a4c8caa70e69 0x1f542bf83ad155e)) (q (w 0x26242dd87f50ae6 0x1cbc47e8a0b0c96 0x1ce40c485290e56 0x11240d881ad1696) (w 0x200474c850b066e 0x1f5600a80110016 0x190c3c589ff13ed 0x13445cb87630376))) (q (q (w 0x1cac39d8a190f56 0x28ec38187050dda 0x6943fa89bb04ce 0x40c3ea87e9035e) (w 0xcdc285880113b2 0x4400580151d32 0x1fec3f081b1035a 0x15e2008c22b0fb6)) (q (w 0xb3c31241ad9b7e 0x14820d7c44909b6 0x36429841b19936 0xe3c2d288c88457) (w 0x189626a8c9884cf 0x264c46788c10fe5 0xa3c63841c18382 0x443f647d5832a)))) (q (q (q (w 0x1df439f89ec8023 0x1f861ef85cc8fb7 0xf9c1f6818f1c01 0x188a3f6c01107c2) (w 0x301438147f38b4a 0x33f453b857f0e0a 0x4a432587350b76 0x1cac39788fd1416)) (q (w 0x12a438384490a52 0xe2c285851b025e 0x441f3838707da 0x28123fac3410fda) (w 0xf1c29f47fb8afe 0xfb43fa8e009183 0x1fd600883e107ce 0x1cd44c48b930edd))) (q (q (w 0x232647e80110ff6 0x16ec39a857f0ae1 0xe1c1c5864b1312 0x137c13349ad8022) (w 0x1fd63fa886884cf 0x1fd46dd84ad10d1 0x441f683e707c2 0xe241c381a094db)) (q (w 0xf843fa8dbb0343 0x29b400883ed07ce 0x29b667089668feb 0x441f683e70a35) (w 0xe241c3811b094e 0x35c3314a778022 0x15ec43440d181a2 0x15c413a85cc81af))))) (q (q (q (q (w 0x18c03442758aea 0x81c15782ad1d22 0x1a60dd8e091496 0xf9c13a80d70b11) (w 0x7cc1c58011070e 0x2aa6254848294f3 0x2ade158814505a5 0x2aa438380d90ec6)) (q (w 0x2afe1c48385019a 0x1d433789eb0455 0x1864327837093d7 0x17ec5e682d10486) (w 0x2b0615881451706 0x12a42cf8cd50e4d 0x27ac35287070eda 0x2afc56087630cde))) (q (q (w 0x7cc3818a7900ea 0x30041c481e303f2 0xcdc1f083ed0fea 0x35c3828a770e72) (w 0x441c383e704ea 0x17f464949eb8716 0x2afe06c8c8c94f3 0x1c1c0c184490a16)) (q (w 0x29e44bf83771c02 0x1fd4600838900ea 0x9d419b83e107da 0xe1c4f585791a96) (w 0x1c0c00883e70716 0x35c2c48a770e72 0x441c383e704ea 0x1fec43440d78716)))) (q (q (q (w 0x1d8a06bc01101ae 0xcdc4f580d71ca2 0xdde22483ea81af 0xe2c15885fb0c12) (w 0x1cd453b87390712 0xf841f38e0101ae 0x14ea4f5c01107da 0x193c50b453b89b6)) (q (w 0x1c9a53cccb90b02 0x60c2cf836f065a 0x37dc29485d504f6 0x2b063ad872b0892) (w 0x1c1c563c0751c75 0x129c09781030952 0x1a0c28d8389070e 0x1d8c00883ed07ce))) (q (q (w 0x112403a8abe9593 0x12a43838abf8312 0x23f4690872719aa 0x1cd453b87391592) (w 0x38044f5876301ae 0xf9c3fa8c010f0e 0x27ae00883ed07c2 0xb8c327832d0e65)) (q (w 0x232469081e30e4e 0x1c1456088fd0ede 0xe2c4f5870314f2 0x1cd42de8337070a) (w 0x30043c38e0101ae 0xfb41f083e70fea 0xf9c700850b0022 0x35e00883e107da)))))) (q (q (q (q (q (w 0x1c0c6888c050e09 0x192c4d687350b76 0x1cbc47e8a0b1312 0x1c1c22485290e56) (w 0x142c0c4812f0952 0xfb408d87390a36 0x319c06b801107ce 0xfb41f38389070e)) (q (w 0xfb41f38e010022 0x35e434801107c2 0x9d2097c4db0a41 0x443fd464b8afe) (w 0xf9c06b8c811322 0x380400883ed07c2 0x441f683e107ce 0x18641168d0e8e67))) (q (q (w 0x25840ee47f59962 0x32a454d822d1712 0xe1c15880ff1b62 0x38044c880110e66) (w 0xf841f380d71902 0x1fd20eec01107da 0x35c0ee84ed0e66 0x17ec1f383e107da)) (q (w 0xe2c00883890562 0x167c6828a148feb 0x15ec61c47fb8b3a 0x17ec3fa82750c32) (w 0xe241c3838b0562 0x35c0ee84ed0e66 0x441f383e107da 0x35c45a8c8083bb)))) (q (q (q (w 0x441f683e107ce 0x11241678ea489db 0x151c1618c5e8feb 0x249446788e1130a) (w 0x385470048c98726 0x264432587029323 0x7743b183870716 0x1dc39384ed0e6a)) (q (w 0xf9c1f080d71902 0x285a325c01107da 0x1cd43258a150af6 0x1dc1c2838b09da) (w 0xf841f380d71902 0x2baa276c01107da 0x25ea325c0050afe 0x22c400c83010306))) (q (q (w 0x33439c88f70f7a 0x11fc24284af0bfa 0x34e44728c0109a2 0x6ec393860b0ff6) (w 0x9d42bd8705003a 0xe2c55385050e6a 0x1d8c1c48387070a 0x1c0c276870703ba)) (q (w 0x112406b8c810e66 0xfb41f083e71c02 0x27bc4b340198022 0x15c40f9858883bb) (w 0x64434438b8af2 0xfb60c389528033 0xef42fd84cf002d 0x29c409a40178a66))))) (q (q (q (q (w 0x363460f44ed8266 0x1c0e29981d714ea 0xbf6333846305f9 0x1d4344828f1655) (w 0x1fe440e470594de 0x1cce2e1893a8e0f 0x188c2f185e11691 0x39407a87288e73)) (q (w 0x44c08b87288ec7 0x1f404187288ff3 0x14bc7208a068ff7 0x17942f5892c9323) (w 0x11c2362c6c50596 0x248e49288cf1246 0x37da496c6590415 0x273424149ad851e))) (q (q (w 0x27ae2bd866c939b 0x2b24aec03b12b9 0x674503c0b7085a 0xa6e14d8094942b) (w 0x2aa2118c5070461 0xdc5544a6f88be 0x1d0a538c45f0076 0xadc11949839306)) (q (w 0x30641054a779d0a 0x29e634686ad026a 0x2aa62b88435093d 0x2b0621884350949) (w 0x2b2603280490265 0x196603a86590cdd 0x2b3605f80c502d1 0xe72263c4c702b5)))) (q (q (q (w 0x10fc0d143f387e6 0x2ac62998ab08347 0x1202567c4af0295 0x762569c46301da) (w 0x62c6b148c7918e 0x200c62b89c495c3 0x2bc608a84a295cf 0x296a532c50514c9)) (q (w 0x1c8257ac529117a 0x3b3257cc829003a 0x141438a4afd8b86 0x20c408188610036) (w 0x20a400e88371046 0x20ac26884af016a 0x1c5608d8aeb0af6 0x6641d5830118bd))) (q (q (w 0x123c38b88cf11c2 0x2cd43cd859f0a0a 0x20a41c688370b3e 0x31b42438af908a6) (w 0x15ec41687150902 0x2d4403886115d6 0x1c5625781031056 0x20bc41486391055)) (q (w 0x260c4f646398e2a 0x15ec57547158892 0x1c84553882f000a 0x20ba430c8370912) (w 0x218400e864b154e 0x192e41b84890e42 0x654390c50b1b2d 0x36043db48618892))))))) (q (q (q (q (q (q (w 0x156442a88611307 0x20a42548cd51042 0x20841a088370c96 0x20a441b84a919aa) (w 0x2e6c38a4af98c96 0x24cc285818907d6 0x32e43db882d0892 0x221c410864f196a)) (q (w 0x20a441b8af9104e 0x2cb46bd47158c96 0x1c8257cc49b0c66 0x17dc2dd8c3d066e) (w 0x7cc57c87d30aee 0x14a45d78c5c8aef 0x63c2bf85768e43 0x20bc41b80a51042))) (q (q (w 0x112432588290e2a 0x29638a882f016a 0x127c08183ad0da1 0x15de22f84a90706) (w 0x13ec57a8a4d1421 0x117c03a84490aee 0x20a405288070952 0x21544d647158c96)) (q (w 0x29fc42e8bbe949b 0x20b450c8831152a 0x209c38a898290bb 0x20b42d0885d0e2b) (w 0x170c4928a0b1a22 0x2b0c396872f0b76 0x20a441b852b19d2 0x112405288070c96)))) (q (q (q (w 0x294403828f031e 0x260e2bd8b0690bb 0x26f42378ac909d9 0x1d40ca8b65026a) (w 0xa3c22488230f6e 0x1d9c356868d100e 0x1b8a237c75f1416 0x63c22487210836)) (q (w 0x2a545628bbf00ce 0x36044c18827105a 0x1d94505893108de 0x20c44118d930ebe) (w 0x15643258829106e 0x106e05288070892 0x2b145df80670775 0x309c29444ed8892))) (q (q (w 0x1bdc55a86dd0e62 0x1ac437384ec8dc7 0x208c26984d9152a 0x1b8c38a882d1062) (w 0x16ec2e18d11031e 0x20a441b885d0836 0xa3c22485590c96 0x1fba20dc0a5100e)) (q (w 0x1e6c26880cd033a 0x20b459a873d0d5e 0x26f2276c8cf124a 0x13440f18a631832) (w 0x16746e186410af2 0x1ab4688893309da 0x2ad439886ef0dee 0x32d43db8075177e))))) (q (q (q (q (w 0x20dc20d88210c9e 0x294403864b1052 0x34ec64289428d5f 0x12a422f84f508fe) (w 0xef435746b18c9e 0x190427784f70026 0x2efc37784ed0b3a 0x32d43db80751266)) (q (w 0x209c05288070c9e 0x20a420d88210d62 0x2a5468888370c96 0x20dc68886b1104e) (w 0x106c410864b1052 0x185c68c879a8027 0x16746fb863b0522 0x1bbc53584ed0eca))) (q (q (w 0x1ac44138411152a 0x32d43db89330fae 0x20dc20d88210c9e 0x294403864b1052) (w 0x344c00985bb0892 0x20dc20d88210c9e 0x13440c18ce88027 0xdc44fc837304f6)) (q (w 0x4c42a85b116be 0x20dc196864f0892 0x18241f544118fae 0x1124208863b0837) (w 0x1edc1968013105e 0x20a441b864f196a 0x33943ad44118c96 0x20bc0528807149a)))) (q (q (q (w 0x104620888210026 0x16f4526846f19d1 0x201c4178449051e 0x1812237c7b7032a) (w 0x29400984ed8b0a 0x11bc46a44ef8822 0x2942c284ef095a 0x4c41b864b1052)) (q (w 0x3a82009c82b0822 0x145c69040a58de2 0x2304486441191fa 0x1ddc3be89b30e7e) (w 0x23f405c446f8a5e 0x6bc290882d0e56 0x1124009860b09b6 0x55c05c882c89df))) (q (q (w 0x1cb439588e111fa 0x13de009860b0f56 0xe5c325c06b07ad 0x282c05c8d17105a) (w 0x1cbc46e88fd0dfe 0x182c41888230e56 0x13dc26a84dd0892 0x288c29040b98026)) (q (w 0x209a357c4db09ef 0x13ec39b85771836 0x1d452d8af50d1a 0x1edc0c484490026) (w 0x15de41a81030236 0x334358c38d14dd 0x13bc4588a0d104e 0x1b8e224818900ea)))))) (q (q (q (q (q (w 0x206c277c4ef104d 0x142c2bb86e30f6e 0x13bc41a4577906a 0x261c31c46e38a0a) (w 0x18e623580131036 0x1edc0c480b90a51 0x1b8c22486390e2b 0x20d42bb88290a0a)) (q (w 0x11242858d1c8aef 0x20b42cf80b5105e 0x201c41a80130c16 0x201c41a8dc50aee) (w 0x1f6c39c40b58aee 0x18e622a84be8aef 0x2a2a371c2890bbd 0x142c27747218bce))) (q (q (w 0x20d405a84a90e7b 0x13bc25787148f37 0x11243cd88290a0a 0x25ea05ac835016a) (w 0x20aa14dcb430536 0xd1c51a40b5816a 0x1c56478852a89df 0x1e6e03580650cbd)) (q (w 0x1f5e1db83b106f9 0x1f6e254845f093d 0x100c1f4842709f2 0x26cc47e88ac8fdf) (w 0x142c41948078b7a 0x17e416f84a69047 0x127c1d6855c905b 0x2792417c4530bce)))) (q (q (q (w 0xe3c57148318a02 0xf5c02283ba9067 0xf042514045879e 0xae408e82e6879f) (w 0x18e626d8638906f 0x38a242ac0f71769 0x13ec508485d81ee 0x22b625184a1075a)) (q (w 0x20342cf89990eb9 0x54e34b81529183 0x4c30d80b50ca5 0x2fdc1d448d592fe) (w 0xe1a499c47f11e3 0x1f6c6b68383017e 0x235646a88348fb7 0x314a4bdc09502d9))) (q (q (w 0x1f6c63649838746 0x261e22f84a91a76 0x17324cccdc70901 0x10341d349f984ee) (w 0x167c4fe440d806a 0x27f646789250726 0x175c131843f12cd 0x288e14789bd16ca)) (q (w 0x273a51ac5f305c5 0x28ca122c2f3048a 0x72c0f9857f0056 0x356466184a28057) (w 0x8242dd8e1c939f 0x197a526c28f1b26 0x139252dc1050212 0xbaa1ecc4eb07b2))))) (q (q (q (q (w 0x7e44c784e584ee 0xac417982d289d7 0x2a2c06388be9517 0x47457d40c78186) (w 0x263405f88be9517 0x31c2fd82f705f6 0xb5a063c2b10a66 0x74c2a8825101d2)) (q (w 0xac429981f90466 0xb9a54ac0c7002a 0x2b0e54a82b1017e 0x74c2a8825105ad) (w 0x8cc54584ea9593 0x15cc2188ac31592 0x540638a950aea 0x561588533001e))) (q (q (w 0x31e0eb8b1d170d 0x14cc0e98b1d1591 0x2c9c2ba4a8b8562 0x2a56158853303f6) (w 0x2a541c383e704e9 0x14cc06380150a66 0xe12063c0110562 0x75c54ac55312de)) (q (w 0x15cc2b881fb070e 0x31c3f280150a66 0x2a540eb80189587 0x16c2758b2c952b) (w 0x14cc54a81fb0aea 0x31c3f280150562 0x5454a40c79586 0x3a0a275c0110a66)))) (q (q (q (w 0xc7c2dc47e58782 0x31941d082d70aa2 0xe1629983850072 0xe142a981d701ad) (w 0x1f440fc8a8b0466 0x13ac00a82b10aea 0xe1629980c70fca 0x11942fd86310b71)) (q (w 0x2c741d082d7001a 0xe1c0eb85530aa2 0x13ac00a82b11516 0xe141de85330fca) (w 0x19746b84015818e 0x13ac00a800b0356 0x2e29980c70fca 0xa3c43289f317f5))) (q (q (w 0x5642587cd103a 0xac441b8d2d1d89 0x31e005856b0022 0xb9a0d5ca2d17c1) (w 0xe161588b270242 0xac41d28c551d89 0x154e4ce861889d7 0x2fc11742fb85f6)) (q (w 0xfa465985fb05f6 0xb8c59382e715f6 0x442b582b10a66 0x212a063c0c70016) (w 0x22243e6881d0e0a 0x512117c57d0af6 0xe144b682e30692 0x1c1c3e642fb8562))))))))) (q (q (q (q (q (q (q (q (w 0x13ac1d6857d0af6 0xe1600580110ad6 0x22220b0c1610269 0x212c005857b070a) (w 0x15ac275857b05f6 0xbee063800b0022 0x29d4262840f0019 0x13cc24243859306)) (q (w 0x4743338017073e 0x2ccc2fd8385070e 0xbec1e083bd08be 0x441588533018e) (w 0xbf42678552802f 0x117c2fd811d0cce 0x3632063c5330562 0x29d416b862f081e))) (q (q (w 0x27e217dc98303ae 0x129c2bc82eb086a 0xbea17ec11f03f6 0x3b406342fb8202) (w 0x17ec17e82fb01ae 0x5c158853308be 0x74c19882d6818f 0x25840fc84e481af)) (q (w 0x5c00882b10466 0xbf65c4896085f7 0x263454d8317028a 0xcc600b80110562) (w 0xbdc1c2c2fd0465 0xac44b68a9b05ef 0x2b4407680170022 0xfa42e644c58a66)))) (q (q (q (w 0xbdc16944e58c32 0xac429985fb1536 0x8ca17bc0170022 0xac41c244eb9712) (w 0x31621c2c0170022 0x2c158822f0366 0x1732063c385018e 0x74c2d9422f845a)) (q (w 0x5c0fd8bd283a7 0x74c1c2822d07be 0x31a116c533073e 0xbdc1168389074a) (w 0x74c26280110662 0x13aa063c533073e 0xf840fd8579045e 0x4415880c70202))) (q (q (w 0x74c1ef84c5002e 0x2a4a063c533073e 0x22520e9cb5f028a 0x191c3c886dd1cae) (w 0xa3c4d088b30c16 0x9dc0e9884b103a 0x16ec008857d066e 0x5c29981fb0af2)) (q (w 0xac4171800b0af6 0x2c2bd87cd03f6 0x8be08b8b7e845b 0xe12116c2b1045a) (w 0x1c0c16b85b1063e 0x6408081d714ea 0xac429980c7045a 0x2e240e940c7898a))))) (q (q (q (q (w 0x15e400882b10d1e 0x8b600b853303f6 0x4445f8b8b03a5 0x51419182fc85ef) (w 0x2fc00c870b062e 0xac4198822d05ee 0x4d2116c0170022 0x3ec00c42f7830e)) (q (w 0xe94117801881f7 0xcbc17d42fd8562 0xbf218bc2d7063a 0x3a407d42fd81ca) (w 0x1e7c17e8ba081f7 0x8b4005857b074a 0xbf40d9801485fb 0x8b4005857b0afa))) (q (q (w 0xc5e1588317002b 0xc7643281871459 0x1d4116884b051e 0x15f440e82fd0f9a) (w 0xc5c081800b0af6 0x29342248894862f 0x4c434485d10ec2 0x207403a85330206)) (q (w 0x1d4c1aa432f819a 0xfc2dd83370bae 0x10fc07d857905d6 0x1b6c4de8a4d03c6) (w 0x1a2c49285d10ec2 0x219c15886850d12 0xbdc0668075051e 0x1d418b80cd065e)))) (q (q (q (w 0x212c45982fd0f9a 0x15ec299887b103a 0x31c00b800b0afa 0x1d40b04017845a) (w 0xac40668187018f 0x8b4425857d103a 0x2c2bd82fd0f9a 0xc7c00a82d682c3)) (q (w 0xac40b080d705f6 0x40c18e4015802e 0x1f3403a8015002f 0x207442582fd051e) (w 0x8b4005857d0af6 0x1efc03b87c08017 0x203c03b8810802b 0x5861478b9481af))) (q (q (w 0x1e92116c7e30412 0x364c409418b8316 0x207c4d6889685af 0xbde436887a85d7) (w 0x1c0217dc0ed13ad 0xad400c42fd8b6a 0xc5e16c81d705a6 0xc7646182651275)) (q (w 0x1fe218fc64f1969 0xd244cf432f8236 0xbee07c82fa8663 0xeaa1c2c2270c69) (w 0x119c57843ab8332 0x74e1a481d287c3 0x2aa2262c58d0b59 0x45c50744eb877a)))))) (q (q (q (q (q (w 0x154e21487ee89e7 0x26ba2b5c3931245 0xe0406f428d851a 0x9ae4ec826a81bf) (w 0x190a1c0c38113ed 0x7fc2ab45ad9876 0x2bc13680a08aaf 0x2d7c61e426d816e)) (q (w 0x2edc4a88d868b67 0x4944ff848e8b6b 0x16f45438ca70f16 0x2d7c17141258a0a) (w 0xa440ce87a48c5f 0x18c635687c3137a 0x18d658384ad13d5 0x1752321c0eb1b11))) (q (q (w 0xd0448e465d898a 0x1a3e1fc87f28ccf 0xfce1ea83f307a5 0x2612380cd051141) (w 0x3644c2470388aa 0x2960528c048e0b 0x2ba2383c1211741 0x8ac19e87130bd2)) (q (w 0x2c5a115c0d90376 0x268a19ec925119e 0x2bec13a47d183c6 0x1c6638c893e8fdf) (w 0xd8c2188af91c41 0xadc47586050fa6 0x1c9a218c1f30bee 0x25ea3f9c0f501ca)))) (q (q (q (w 0xf7c1f485cb09f2 0x29fc56e85308ff3 0x2476224891490db 0x62444b86691189) (w 0x19a644b85050216 0x7ec1df85cd19f9 0x17f455388a90c66 0x340c3938079029e)) (q (w 0x20142fb82b90536 0x1c02491c8971166 0x13e4207891d0812 0x5a40b9815909a2) (w 0x2ea439381fd01c6 0xa8468180930652 0xb9474282e70692 0x22cc22a846b1246))) (q (q (w 0x1b1a0acc8970a0a 0x5ca204c00901c6 0x2ac419488a11a3e 0xa455388a9083a) (w 0x3bc0a3802f005a 0x14144598455100a 0x1024393440f912e 0x2ee40c68a0c8813)) (q (w 0x7ec17483370f2a 0x207c55380731152 0x225c22785051166 0x113c20784088d8f) (w 0x2e9436388970f5e 0x56640f81590f5e 0xda41f483e314a9 0x1eac268817305ea))))) (q (q (q (q (w 0x1ebc03f808f0536 0x237439585cf01de 0x40c0898e9d118a 0x225c282880502b2) (w 0x213433487cf0336 0x1c7c0c7815282b3 0x4ec01988c502d6 0x28cc08181131d3a)) (q (w 0x225c26880f11742 0xeaa0a9c159069a 0x389437b416b89a2 0x17b21b4ce9b00ce) (w 0x24943a087fd0a5a 0x10261c981bb0e1e 0x292c6d5826305d5 0x29ac35687730eca))) (q (q (w 0x21b470386f70dde 0x34c1b486630812 0xe4c2c2871901b6 0x225c22a886b115e) (w 0x22840dd8159051e 0xd040a942eb903e 0x2c45084b3123a 0x141422a846b0912)) (q (w 0x194c0098603112e 0x54e4598159069a 0x54c1b4caa71151 0x15ec1b44153912e) (w 0x22cc44b815305d6 0xd342cb88b282a7 0x22bc070815302b2 0x54e0898e9c81c3)))) (q (q (q (w 0x2cf20acceeb10b2 0x1c9a175c8550bf2 0x1c9a207c07f00f2 0x54a2cbc119022a) (w 0x3e40a5815105d6 0x3e45d0819b05d7 0x32ac0b3895c8cd3 0x19a40a982b10e16)) (q (w 0x12bc459415385d6 0x11641be415382a6 0x3c40ac416788ae 0x11dc0b3847282b3) (w 0xbae15882e682cf 0x222c08c895700a2 0x19a60a9887d01c2 0x3baa363c02d0e4d))) (q (q (w 0x222c33487f30236 0x19a60a9887d01c2 0x343423386c714f9 0x2e9445244a18942) (w 0xeb435684a314fa 0x37842948a110e6e 0x225c0c18159103e 0x4fc25084fb00c2)) (q (w 0x222c25686690272 0x12860a9887d01c2 0x1fc15a863519e9 0x4e409f84a1081e) (w 0x54c43e80e11116 0x4e6459866902b2 0x222c25680f10299 0x46c0a9887d01c2))))))) (q (q (q (q (q (q (w 0x38444588b30272 0x21fa09cc15310fa 0x4fe41485370116 0x167c133860f1445) (w 0x233c3ae8a6b0726 0x26a456f87410efe 0x115c0d141538e86 0x4fe115813e82b3)) (q (w 0x83a207c1f3122d 0x83e1a38b5f12b2 0x183a250c8d5104d 0x183e182833b1ab6) (w 0x26a41828ecd08e1 0x14b429f874302a6 0x16ec1318579099a 0x384c0f183ad009a))) (q (q (w 0x31ac4de81b71522 0x167c35286ef0eba 0x157a0a9c075051e 0x12820dbc5c103ce) (w 0xebc630426389b6 0x2c043ef8ab08943 0x8245fd81e30366 0x82603a8a0b144a)) (q (w 0x14fe0c7850b1381 0x98e41582630025 0xb3e53182cf0e59 0x182c29fc3410a7d) (w 0x2d4410882b0af3 0x180a131c01304c6 0x22ec52445c18ca6 0xf7c1f484f88c6b)))) (q (q (q (w 0x170630d85c08cd3 0x398a009c0b50026 0xa1e18682871226 0x11c2363c73d1055) (w 0x1b1a380c4db08aa 0x2962009c013095e 0x2d441081950172 0x1edc414882b0a0a)) (q (w 0x4e41a801304c6 0x1b8a05ac4db14c5 0x8ec26240b98b4e 0x10cc4ba425b84b6) (w 0x13160a2801284c7 0x15b2363c0ed18dd 0x141c57a46e38b7a 0x84046470b8312))) (q (q (w 0x1f9c17140218482 0xf3c00c408d83e6 0x15962b28a868e33 0x32aa393c119079d) (w 0xc94009473d8562 0x33d40728018864b 0x222c070887c8ee7 0x1ede26d84728f2b)) (q (w 0x1f7e07e80eb0031 0x2fc23f3c60b13c5 0x2f436547f38a16 0x249439680b4817b) (w 0x12c20b40b5995a 0x2704187830704ca 0x36d466780d301b6 0x2d4343860b14ca))))) (q (q (q (q (w 0x2d626d84550a0a 0x134431086e1090d 0x8a6134822884cb 0x47c134c11d0031) (w 0x14402782e88d0f 0x5a426381728dc3 0x320c00947fd8652 0x121433f8de8900b)) (q (w 0x5c42f884cf05fe 0x32e15c80ca85ff 0x1204569895d0711 0x133e09c87ce8713) (w 0x220233fcdaf0d01 0x11240d7892708aa 0xe4c374482189b6 0x223440987030b3e))) (q (q (w 0x182c2a146e990fe 0x15441cf85b88a87 0x7642bd85331562 0x173421c84788e07) (w 0x2392413c2250e1a 0x20ae2ce88298a16 0x2efa41aca3708ed 0x33f42dd84491202)) (q (w 0x28a2435c57b0a66 0x200c5738967087a 0xc0c6bb4803832a 0x2ebc280880310db) (w 0x264c36d87371d16 0x4d4342868b0d1a 0x200e03a819501b2 0x181457584ad0f29)))) (q (q (q (w 0x7ec2468d0a914b 0x231602187be891b 0x1f3a46ac6531a25 0x26ec71748a5914a) (w 0x14cc2728ad09203 0x2c3818227044a 0x16e62dc84968e07 0x11420b8c25102e1)) (q (w 0x2be448042518856 0x14cc0f98dc51b5a 0x15bc57c442b8af6 0x63c22488788adf) (w 0x15ec2998cfd0b76 0xae42338d3690f3 0x15ec29987e518ca 0x282c3b0886a9227))) (q (q (w 0x1d4628878b0f1a 0x33f42dd842b1012 0x14426857b0a66 0x194a435c00b0246) (w 0x2bac0218d1300ee 0x21ae2bd886b0f72 0x15ec29987e119f9 0x1ffc2f18a828fc3)) (q (w 0x31d426d838d03aa 0x112441e884d142e 0x1ffc10289968fff 0x8b40c18c34840b) (w 0x78c34686ad026a 0x17542ba84390ece 0x16744cb8b2d0b9a 0x81424b85b9054a)))))) (q (q (q (q (q (w 0x33f42dd87e104a2 0x112441e80d90a66 0x202403a800b0026 0x20fc58387b90856) (w 0x2aba102c57b10d6 0xeb4116c5d50de2 0x172c24b82750b3a 0x11244048205044a)) (q (w 0x33f42dd800b0856 0x20fc58387b90a66 0x8b2102c57b10d6 0x9d42ce83ad0892) (w 0x14cc11285cb092e 0x812116c8090b76 0x8b42e6420590f2 0x12a422f8dc509d6))) (q (q (w 0x20fc58387b9040a 0x14cc67e800b10d6 0xf9a102c8790af6 0xf7c6858a2f0e06) (w 0x15ec29985cd165a 0x8b6689864f0022 0x2c04128c48d15f5 0x8b40fc85cb04ee)) (q (w 0x2bea116cb5b0952 0x9dc580848d15f2 0x33f45ad81f90b96 0x1fe2152c57b0a66) (w 0x30e06182e506ca 0xf9e09184b316b5 0x1544004815b02e1 0x244c63a840d1822)))) (q (q (q (w 0x13e411384e507ce 0xf7c1f485b9142e 0x2c11682a50b9a 0x193c2bd853319fa) (w 0x2320b8c2051a26 0x20aa046c57b0862 0x154426d860b0892 0x2d6c24489131ba2)) (q (w 0x89c2728a17114a 0x2342e683df0b72 0x14cc67e8b890016 0xa96689864f0af6) (w 0x11a465980c90185 0x89c27285fb054a 0x17341ef83e90b72 0x8b4008800b1712))) (q (q (w 0x193c2998cfd011a 0x1fba061c57b1a26 0x93c0ec83df000e 0x14cc6828ab1142e) (w 0x142c6c740c98af6 0x15d416f81470306 0x1544112859d165a 0xec01c802f0b72)) (q (w 0x14cc67e800b0742 0x234689864f0af6 0xf7c31985cc805f 0x3240178c750f2e) (w 0x2d6c008800b0966 0x14cc67e808d045a 0x15ec689864f114a 0x10d4416402f8186))))) (q (q (q (q (w 0xbc2b7857504ea 0x8b40b880c3118a 0x33f41028b5b011a 0x1a72017c57b0a66) (w 0xfa42e58c1109f2 0x9d201cc40d07be 0x14cc01c89f904a2 0x344c32780110af6)) (q (w 0x2bec33481728073 0x15c404a81fb1d62 0x66c01c898f0ae6 0x2bac25680c9081a) (w 0x2c2bd85330f86 0x344c3278b5b0022 0x2b42046c3e70073 0x641f482270c32))) (q (q (w 0xe8c0fd8afb0b72 0x3242b98571073e 0x15ec299808d045a 0x236689864f0016) (w 0x6cc2688b1d02e5 0x18c4492820708ee 0x1bdc37780950d5a 0x2be41e981e303f2)) (q (w 0x21c40088533075a 0x1de4206838d16b6 0x89c63940c38af6 0x16e463a8c1109f2) (w 0x7e41ef83e9012a 0x1034061857504ea 0x48c32780110a66 0x21c406c881300ea)))) (q (q (q (w 0xe42bd808d0ef2 0xe6689800b0026 0xf7c20e849b04e9 0x34145588a17049e) (w 0x344c327808d0072 0x15ec299801116b6 0x32bc104877c8073 0x1f0c44b860b051e)) (q (w 0xe458388131082 0x2c682859d0026 0x6443d2408d8af6 0x21c420080d90162) (w 0x263c13c88410f86 0x1194522823304de 0x14cc2d7800d0c2a 0x4c01c8b070022))) (q (q (w 0x7640168a71080e 0x2ac40058d05049e 0x2341de83ad0af6 0x1e9406c828c801b) (w 0x204c42087c310e2 0x9d438684390162 0x15d42b881f9173a 0x764538802d001a)) (q (w 0x2ac40d98407049e 0x2c00985331a0a 0x362bd8b070072 0xa3c06c81870fa1) (w 0x21043e188710aea 0xe8c5ad849b1026 0x2c00985330d0e 0x342bd8b070072)))))))) (q (q (q (q (q (q (w 0x1d435389bc811b 0x204c42087c3051e 0x15cc2b881e3075a 0xe42bd8b070a66) (w 0xb5a058c00d071a 0x11dc18584570346 0x1bbc49289c308ea 0x562061c0d910ae)) (q (w 0x270c23a84770616 0x78c4de86a5124a 0x2d941e983ad0aea 0x1d4104875f0186) (w 0x1f0c438828f01b2 0x12a442b88131082 0x2f72061c57b0a66 0x125c4898225165a))) (q (q (w 0x2c2bd85330aa2 0x13ec0c38b288193 0x1f0c1478e011b42 0x32420588131082) (w 0x2c42dd80c31582 0x13c4006838d011a 0x4c2bd8489160e 0x3601780390016)) (q (w 0x23643f80050ca5 0x2352058c00510fd 0x21fa01cc02f0072 0x2c4575804300ee) (w 0x2c2bd800d0072 0xc2c2da400d805e 0x36215800c805f 0x240201cc9070a49)))) (q (q (q (w 0xba42fb87d30936 0x15fc30281f305c6 0x3a9c1c98ad88163 0x134444687c310e2) (w 0x30c2858df48187 0xcc01b81690306 0xbe42db863f06f2 0xd2c57986530102)) (q (w 0x9ec42482450552 0x12a4343802b1c16 0x18140f98011160e 0xf7c2dd83370c02) (w 0x2fcc08185ef13f2 0x9dc59687d30bee 0xae2bf800d0162 0x20fc3e081951939))) (q (q (w 0xde329808d000a 0xb4423e82430fe1 0x12cc32980370f96 0x44424824504f6) (w 0xcdc302860103e6 0x17bc4fc83df0b76 0x9dc59687d30bee 0xac2bf800d0162)) (q (w 0x9341b280b28057 0xbcc2ed403795e6 0x2fc01b823303c2 0x86c0278087140a) (w 0x440158e0b042a 0x10e4386860103e6 0x1f4c2fb8bf313f2 0x340588277165a))))) (q (q (q (q (w 0xcc586402b8afe 0x103c10d8a050552 0x105409d813d022e 0x17dc5f9802b06f6) (w 0x2cb438684390fa6 0x7cc008827713f2 0xae058857f0c0a 0x86c01980af0551)) (q (w 0x4ec09e8ec5081e 0x7cc008837b082a 0x2ac0548acc8067 0x2fc4c681e106f2) (w 0x2c2409082a915e6 0x7cc2bf86011092 0xcc0588011048a 0x126c57d84270866))) (q (q (w 0x15fc30280b100b6 0x7844fd8652809f 0x27441c380370b66 0xcc0278e0b042a) (w 0x2c430081f30022 0x126c57d8433084e 0x23ac02d857f0c0a 0x7cc015899b1af6)) (q (w 0x124a015c57f001a 0x1bbc5df403394ce 0x1ac1cb80d50382 0x136c22a862a806f) (w 0x18ac1d68bca809f 0x21e26d87f5035e 0x3b1a046cc570565 0x26146d587250bc6)))) (q (q (q (w 0x264c49287471ce6 0x315c36986d511fa 0x11244a384d9011a 0x198a054c1950726) (w 0x2494159898508b2 0x1cb4032806b0dba 0x2a42948a0d0e6e 0x2a61c981950892)) (q (w 0xeb427d8453093d 0x136c3fa81af0c56 0x1db406682648157 0x2be0dd88cf1636) (w 0x19bc497804d155d 0x6ec03a86a50dde 0x2ce1e189668163 0x239a05fc0730421))) (q (q (w 0x682061c60d09fa 0x32622f8c4901ce 0x3246a080f714dd 0x117c257800d079e) (w 0xb4c0d983f08193 0x2dfc00c41219466 0xac407a80e5065e 0x4f618686b68277)) (q (w 0x27f475780cd1531 0x4820acc393119e 0x2c4c41e41218562 0x8ac43741719086) (w 0x64606b8881002a 0x686421822b1079 0x16d20e0c34916c5 0x1a1c38c41d98602)))))) (q (q (q (q (w 0x32608d80c8840b 0x322104c65312fd 0x34ec10240c98022 0x86e22f84f50f62) (w 0xae45aa422d8952 0x6aa121c687040a 0x1d3449885290916 0x220436d844900ea)) (q (w 0x65469c830b17c2 0x122c39885288357 0x1d43a68223125a 0x228444581bb0892) (w 0x6ae0d58195051e 0x177c18085f11b09 0x1d9c27a8be1090a 0x9406686d9071a))) (q (q (w 0x1d43ea82230422 0x377c0c888810892 0xa3c0ca81ab000a 0x128453d41918026) (w 0x1b5435283388357 0x31b2126c28f0376 0x996462825189ea 0x99213ac0cd01a6)) (q (w 0x22e2132c0cd01b6 0x269213bc28f0726 0x168439285c518ba 0xe4c2a342798406) (w 0x9dc1848dab04f2 0x80c331865f01ba 0x99413a828f0376 0x14c206ecd390f9e)))) (q (w 0x371c10d42658812 0x1cdc0e8421b8912 0x2f7c36c8e5684eb 0x112403a80250446) (w 0x12c28f032a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1139537711398584407),(5,15504023733),(6,16711999717),(8,163),(9,1474612),(10,1139528367697231896),(11,680079281082277896),(12,9798992004),(14,1139536064345866327),(15,56497869158019043824780075127055523860),(16,1207024627612819469),(18,30528955906382801903230997),(19,12544168821173281521669),(21,16711999657),(23,562997786539630617),(24,1121523314164293729),(25,29319919527919614054105110),(27,3984951636813498490885),(28,4058720597063177322528),(33,136903425990740),(34,99143944944950097314693188),(35,53330676514869),(39,563005485268787285),(44,7969754636150751002757),(52,51181281693435758141896878924899754004),(55,1261030437330010129),(59,16979255381),(67,7932775560365468295253),(69,8412530502476195242009),(70,6490633545776819385620021253677088),(74,106115557081250),(76,8449599696438547349637),(77,1121521665768611924),(78,136350783955029),(79,1842030526073356337),(82,32644723754747830200508441),(84,2150185511194600081174539461140500),(85,7969961782488666480725),(87,8458299659199629918006480336232489),(88,8437744869238758476337321683001369),(89,166075741785529244452582701966620921004073),(90,309517049934625066598818816032),(92,1657393387718156329),(94,31058091872988832152401219494363735365369504915460),(95,3578974621465345032209),(97,37782916796576830470152224),(99,53802733288829629055049748),(100,1121523315238412441),(101,986403777182597267),(104,14942245541958624911366),(107,1139528367697362984),(110,266413573456346317018936212675065687944547176234000390),(111,1788117074863382532),(112,138546787311701),(125,12147925126),(144,815232904803950677),(146,302088503004570593076265033749),(147,3579091724402780610592),(148,210013633888321),(149,1855536378629718081),(151,12987070831177568526416),(156,138550613057660),(157,1040431029993775190),(158,123617277219031559224901678),(159,7895661374394757095449),(162,869298644079460514),(169,38001618476832703940415878245442049887181904093209),(171,1711436586065633372),(172,1878100558805246037),(174,13134644787066249322537),(176,105562780344361),(179,102762605791365006471888902),(181,846760852317053021),(184,68916594002280968035467300),(197,79171280183329),(200,38386083297571823085770114049021124633),(208,68916594002247432192466969),(209,37480611550193828399554626),(210,6912983127),(211,197370525311070),(212,77681453772965764817666184),(213,446468079719978971739744572108268592234500),(214,111229698818230316463652944),(215,563005485268844629),(216,29319919527918515213860884),(219,1612345298024521769),(222,7464194160325460987491691713216556),(224,127006546477231),(225,10773348923201055662084),(232,193520556703769),(233,1031430430359199906),(236,851249054888763417),(237,1026919682631073957),(238,520012603617721477036034394184955246100524),(239,1026919682362613892),(240,1026919682631049348),(245,1324083581899038726),(246,96725429056282854917668884),(254,1035923583082487942),(256,563006585048907817),(257,548888),(258,8523368657784918917252),(260,1135044009725173952),(262,126045569787484474801012786),(263,58337718213841622091759749),(264,3578974621465345032200),(269,1139537713747894296),(272,106114818891945),(273,15680187379546159652872),(276,9445602264931850518678),(277,454910295165706265),(278,1139547610426302677),(279,127005539639431),(280,463924093771841558),(281,102266259734690),(283,7221154384979205387013652677926948),(289,8597223188624259563652),(290,105016045478050),(292,77380587498732848208527522),(293,3800466180031243804754),(294,1029998152983246866725999026208),(296,1139547609352544404),(301,37480722248663321505382449),(305,15436669071),(306,571958827105842141798315925524),(307,1711554783766814797),(308,118207634522244),(309,97318121816214),(310,62871743399174749788635270),(311,1044962122512343215),(313,563006582968270886),(314,237501021814809),(320,495447640419672096),(323,37783433323410446352719904),(329,76170148510118637071671337),(332,837766848812695697),(333,1153027618351874193),(335,53332622712849),(345,14906410421716555046944),(350,122105418914195276265070624),(352,210013633830977),(359,4612140935322240983072),(373,12148064406),(378,8117549265121833009292),(379,139104865665236),(381,959366236432547864),(382,9445872497405053116589),(383,621517536988779271418144784524),(392,136349105725449),(393,24696938593),(394,14094924821460748320806),(395,1031427680908771462),(396,563009333962194992),(397,9445872482559229968544),(398,210015110283311),(399,1139547609352380569),(400,139100905914530),(402,12953559092),(407,84122774044758),(408,106114617516182),(410,15906668685),(414,1878056575655247892),(423,1035941177349095574),(425,3800421128089903693856),(427,6490633536406537375360736294912004),(428,3579082729299630366742),(431,972895731106242695),(433,8560158547195238596744),(436,1135033558256853079),(443,67077122301977),(446,32039855016569794759639046),(447,92368640942129),(448,881516675039932465394288345092),(449,1121518367436087446),(450,7121222419309793493125),(452,544758907138954728584453980294),(453,9150657044280147460294),(460,122060220833945),(461,495455338477781071),(462,11953940565911115702276),(466,125906229338245),(467,116561924366468),(468,125358017388676),(469,990895282383364229),(476,3800466176182080241686),(477,12027736550504854511622),(479,69823804943402543954854023),(481,549498534475718697),(482,126457864577158),(485,806241651421102225),(486,562997787680620609),(488,180876172984345),(492,1567320846489067604),(494,15053020595190753755202),(496,972895730300821651),(498,4612235514213554724958),(501,549495785898246169),(502,562997786539589657),(503,69521204589670400355795111),(505,99143871148965503038455812),(511,463924093771915289),(516,844344925985391291102027710505),(520,227057540587607),(521,1116985626589282441),(523,262463237744553761983627837444),(524,1044962118283944035),(525,1130460137829040153),(526,1040437628338716822),(527,19647332235236435579551764),(528,108211847827261846859669536),(529,3468280652822080651284),(530,128452427041132916653998094),(535,77380587498735597725696160),(541,14161526950),(545,1477234008789426183),(560,119311441748134),(567,14056914439506230026321),(572,7674638263316085088398),(584,233653603672112),(588,1031441424804364421),(590,8486470663838111170694),(606,1116971878934913049),(607,436899747228958745),(608,436899746087698440),(610,869298643609600052),(611,121508518387858),(612,972895730838061206),(613,122608030015634),(614,32039670540121858879045636),(615,138550612819992),(625,262472305979671137239970709570),(627,307041169819187842248950251586),(630,1121522766355038376),(631,106115422797974),(632,876630),(633,972895727750684807),(635,37783433305411993916276796),(640,1585320401255964704),(641,188022595969049),(647,9187514498681872752846),(650,14942340133497879494722),(654,83019638169665),(664,12544240880417660805140),(666,15053034108739421585474),(668,5839118344),(669,563006585048932437),(670,14094285368042250748014),(671,67076719607873),(673,563009331411722265),(674,1139547609352544409),(678,71637304308265030409142420),(679,1589875678131183638),(681,9298280530967294255311),(683,111233277801860082050605073),(688,102770058275970783923052564),(689,1612345298024448007),(690,1720571877149884486),(693,1878056576125411364),(694,4058720597062371901472),(699,4612172463818771497045),(700,68725987049537),(707,210014103650351),(709,196819494412375),(711,8620331123930852498070753157677122),(712,4612140935322375200800),(713,8228220751506054955141),(714,68725986828341),(715,9298127371192272715900),(716,4612172463818771251236),(717,14056914439506230026281),(724,563005485268770898),(726,115465550309892811225808932),(731,130307430383788),(736,136903694745725),(743,23623114769),(744,3481897),(748,111232096363470263503101960),(758,1603336999258464292),(771,197369250168894),(775,563009331411771440),(782,5050857315623997142482493390454920),(786,1711436585126076507),(788,563003285574426694),(790,3578983638010448519188),(791,869292596161462434),(794,1589793210866278417),(796,563003285574426649),(801,120960776315027),(805,1477224662806241285),(806,9150557926050648735878),(811,1139547609218162841),(812,30527332484809677464608790),(813,1769950938648330244),(814,7464233776522707238867563194990636),(815,1787965337157812228),(816,1751958533056086060),(817,1823994134176776196),(818,1842008532686258180),(819,549490835948273696),(821,2398292919958219423752),(822,1035946675980648595),(823,10920927384338228887560),(824,3547445),(825,32039855025580842439712786),(826,37782953658532082238308398),(828,180877045629008),(829,9445872502353861918882),(830,3547409),(831,479138177808791629520348145696749822427168),(832,307041169708493863709275947074),(835,14429642884),(837,3514649),(838,3547417),(839,1711436586065436741),(840,118209446748295),(841,3350811),(842,9445872501804106473676),(843,3547423),(844,3252517),(847,3252519),(852,1153060609606721729),(854,3547433),(855,37783433305411993446514748),(856,1121514519010639941),(857,1783483730447679532),(858,1661854653530554376),(859,1842030525603495980),(865,15384967400829044949012),(866,37782326446705681499455508),(867,9298118379386046562428),(869,2150190453584585897409895756611588),(870,37480611406061045989883948),(871,1477234008789426193),(872,2951794321361308139528),(878,3547457),(879,3252549),(880,12751806599),(881,3800466180030438178848),(882,3318085),(884,564565341644151799516940902420),(885,3318087),(889,1711436586065240109),(890,29319919505397767626555414),(892,3318109),(893,14942340130748496445506),(894,972895731307806868),(895,27716673615),(896,12544348973408069525572),(898,12544240880419607060505),(899,64684615714342070685679750),(901,3579060207450451025942),(904,4612100396326377136148),(906,29319845686869884097708052),(910,3514711),(912,1715930838434734148),(913,140754468642997),(914,1819512527936544812),(915,8523368657784918974599),(916,963850593599782998),(921,210015110283343),(922,1035908187637710950),(924,14020088505353087189077),(926,117110136406169),(927,3449189),(928,3481957),(930,10920927384338631565337),(933,3449191),(937,6896328783197754171519024765239302),(938,959370086871089305),(939,1657385142790660173),(940,80273342496864),(944,3481969),(945,7896021699202881994838),(948,1860053722890649650),(949,127006345101462),(950,15385071001762416369684),(951,227056064118822),(952,83572548050968),(953,68915450241121648733372548),(954,51177427936563469212387987540404125700),(956,136904768676053),(957,51177427936563469212387987541813526534),(962,169882734673982),(963,136354073264332),(970,138552828133500),(973,1787965337627672585),(975,136349710737540),(981,193520556802135),(984,139102718173331),(987,12544348973407935283220),(989,114861087508179586625798212),(990,563005482785480745),(1003,32040334654437557770166290),(1004,1139510221728694296),(1005,75263823593770421912248452),(1006,1153060608063275196),(1007,14295408774),(1009,83572547723273),(1010,1044962122311327879),(1011,563009333357953084),(1013,76473782489599975722582164),(1014,657599221734055969),(1017,3579082728198776291348),(1019,562997787881906201),(1021,7895967656007152246870),(1022,58337533764411984031400076),(1025,262472607915870038879816196121),(1026,14295769140),(1027,227056063922238),(1030,1657393389127606289),(1037,972894630453649558),(1040,68916667487500696690532372),(1041,210014103674945),(1042,5963721683799713758346546992300052),(1043,1076457079575937169),(1044,4612235516962065317968),(1047,108207052182773762571952211),(1048,8032705744873831666583467656232992),(1049,1531277205324841037),(1050,1481734860644581396),(1051,14429765779),(1053,77682671366166519336960136),(1064,180326148710470),(1066,7969952822022145908869),(1068,99517144924293),(1070,8117540287059971874949),(1072,495449289687285785),(1073,1035946126090641542),(1074,175926222913561),(1076,136349240836228),(1078,11363577191111498047513),(1091,6913007681),(1097,11363649245956354228265),(1102,250079908047615781915729231880),(1110,534855084482396669308362293256),(1112,3579091711206761898004),(1114,843863),(1115,1139548160517644476),(1116,250084442072927238925756735520),(1117,2892073),(1118,2892057),(1119,12752167062),(1120,4612149944718908203025),(1121,210015110283326),(1122,136903425425432),(1123,54407860731848989053452420),(1124,126035128867287809649164341),(1125,563005485268770852),(1126,210013029818430),(1127,3416421),(1128,3023205),(1129,423386195876323335),(1131,436900845599621152),(1132,11363577188362316300313),(1133,106115020243097),(1134,3383639),(1135,2810185),(1136,3416445),(1137,3121505),(1138,37783433354953239219109968),(1139,37783433354953239219109920),(1140,37783433323428041827393568),(1142,210014909030462),(1143,51177428023221085793892452638474272774),(1144,125359292457092),(1145,1540282755446104086),(1146,1130524467246309524),(1147,3984933591627522580497),(1148,563003285574426644),(1149,1585320401322909721),(1150,3383679),(1151,3137917),(1153,3121521),(1154,4612235518062315143248),(1156,1157564209166024768),(1157,1157562001754161216),(1158,1612349146651205702),(1159,8117540287063797440665),(1160,262472608100405034158728986628),(1162,30528956037008634526974032),(1164,1724931989905735712),(1165,210023566458974),(1167,3121461),(1168,6247705145133200958469876819853316),(1170,3416405),(1171,29319919527918515348176916),(1172,1049444273005002792),(1173,756688306791841825),(1174,14508622630536774728990728),(1175,732892543554561932770951626758),(1176,3514721),(1177,68916999956801416991490180),(1178,1445708813008764960),(1179,53332152623124),(1180,77380587377115861690359832),(1182,3449173),(1184,14094852763866106617878),(1185,1153060608667197633),(1186,1873550777474744352),(1187,29319845709414273399390228),(1188,67076719509569),(1189,210015110414398),(1190,534849642766726968072637399080),(1191,29319919473864323226796064),(1192,3137857),(1193,562997786539589664),(1194,4501500985682430394400),(1196,869296994543542434),(1197,14647097636781151133702),(1198,990910679572848773),(1199,7464798320405253933118329161383968),(1201,3579082699059235029000),(1202,4058770141607484588068),(1203,262470492037476332793191841836),(1204,97867877499015),(1205,1531274456545263635),(1207,8560320698775009263749),(1208,732949363068061302342146899973),(1209,972895731105652807),(1211,104464947290247),(1212,12751913107),(1214,176480005709886),(1215,140754200223957),(1216,8117526762517664243845),(1218,1531279404348096532),(1219,9187478468785342161058),(1220,210013633888318),(1221,1139529467276443796),(1222,12617949332),(1224,108210667235642776568061984),(1225,3416373),(1226,2793781),(1228,8117526774611486359576),(1232,16980287669),(1233,1771072099553707761684),(1234,4058707070319363227680),(1235,227056064118871),(1236,3514709),(1237,9297843613625530097688),(1240,1153060607593291885),(1241,3383655),(1242,2941285),(1243,50780824964510235423678504),(1244,14161330326),(1246,1333091880732508185),(1247,1540347081171648599),(1248,4501442454832206561312),(1249,15384967400829514850324),(1250,1819512527466643500),(1251,563010432869728304),(1252,495447641426477104),(1253,117110136520765),(1254,8597155632980245651604),(1255,8486475169637499846793),(1257,4612149924927296110624),(1258,14094852755069543628822),(1261,8276169015705129729179693307510850),(1262,1153060605781213337),(1263,869299194305052817),(1264,972861642083934217),(1266,14610298737421724516418),(1267,869298093920936096),(1268,1612349146651181143),(1270,1603340847884836949),(1271,1720577375983206447),(1272,972865490711019653),(1274,9445602264933595496623),(1277,16980025491),(1278,1878069770868924436),(1279,3449175),(1280,562997787680579606),(1281,1720442134777831503),(1283,7637744768020833730696),(1284,175928370536496),(1285,3449161),(1286,3579091732649654616072),(1288,3579091732649788833800),(1289,1387141674135879699),(1290,7637821338010592051336),(1292,1477236209624621061),(1293,15385147560759206117436),(1294,1540282755445891091),(1295,1612349146651058246),(1296,226506777829393),(1298,3449129),(1299,7231862348606625349765),(1301,37783433305410893599178784),(1304,114861087508179586625536036),(1305,12148048020),(1306,16845881510),(1308,1387141674538803220),(1309,15238051027663786270742),(1310,945889561695021247652740915262),(1311,210013231112254),(1312,16644882519),(1313,24696938576),(1315,1724931989905834064),(1316,1333088032106160145),(1318,7464659664470876563958191358287880),(1319,16980025477),(1320,208915598712924),(1321,1531278304836354068),(1323,13134568224770857803817),(1325,1787965337627713540),(1326,1026926273861558336),(1327,105565264183319),(1328,19647332235247982129446932),(1329,193520556802080),(1332,1153058409375523029),(1333,3514697),(1334,59485103001838242485635442527357485100),(1335,1121514519011033236),(1336,1121514519010779269),(1337,1477224662940590105),(1339,869290397138174102),(1340,8782917242018894365114858238803976),(1342,116010624778388),(1344,1044928033289609351),(1346,114860497212360430753120276),(1347,210014909030494),(1348,1153027620096827559),(1350,10920927384338228887577),(1351,1035933473921753152),(1355,4612100396326712680473),(1357,99517749108884),(1358,963862685744357416),(1359,13135149189122788597801),(1360,1531305793096949828),(1361,12617949348),(1362,1010196854899879905402200621122),(1363,6913007703),(1365,103915996954786),(1366,1661864000654540832),(1367,1477234008789426201),(1369,3579082725450399875080),(1370,3481929),(1371,869294245563089044),(1372,180326417088580),(1373,1585320401322582033),(1374,1711436585126035539),(1375,3579091735397427126297),(1378,1477236208819634246),(1379,10330559516385485201430),(1381,2924873),(1383,9187437903399185727636),(1386,11363577184513824161817),(1387,24181099080591836279111688),(1389,1724914395572043808),(1391,1531292599561445461),(1392,1441187619047546897),(1394,1657385143259996197),(1397,136904768659609),(1398,4612140935322240581664),(1399,495449291633467409),(1401,12886466733),(1402,29319919473851127208026134),(1403,4058770138308480204832),(1405,117661570228358),(1406,2535576055185145854442073225543724),(1407,1261037034869563397),(1411,136904768675993),(1413,8117414164280642797713),(1415,187472101801992),(1416,1607853794636169276),(1418,12617949317),(1420,136353871487108),(1421,15385147566807594008612),(1422,8560320698774942154901),(1426,1026926280304820374),(1428,495447640419729440),(1431,33551491928950896100589612),(1435,11363505130768278126597),(1436,210014103412795),(1440,196819494412358),(1441,1153027619291414688),(1442,202317388111920),(1449,9445602262733632585873),(1450,70428452361209934345814166),(1452,972865490711134341),(1455,106115691282594),(1459,4058747620860099018790),(1460,126458065182804),(1461,7969808679346279424133),(1464,563006584579031088),(1465,4612235516961729675312),(1466,8560320698771720708229),(1469,563009333223882800),(1471,127005539614855),(1472,963849490866249769),(1474,563000536795193404),(1479,1612349146651205670),(1488,105565264199828),(1489,684626311486185496),(1490,1134986279256465449),(1493,210021687181415),(1494,12752167047),(1495,1585320400853245984),(1496,1720443784045273175),(1497,1139516821281816738),(1499,210015110225985),(1500,1135032458745126981),(1501,210015110225982),(1502,8781690634858913194150),(1503,180326417072136),(1504,27808430103891370167140360),(1506,193520556818524),(1511,869296994543485073),(1516,1139540462862303411),(1518,1130522268155822230),(1523,8412674663849263308932),(1524,1116998822943662096),(1525,4612122919274463871008),(1526,436899197338763296),(1527,1261054627055607827),(1528,29319919527918514005606420),(1529,127005539770518),(1530,886432171481282684980134993958),(1531,1827021),(1533,1333091880732491801),(1534,1139529467276443829),(1535,8117540287063797440645),(1537,12987070831177568526368),(1538,12101519022650443505689),(1539,6494033124651959435400),(1540,1585320401323090000),(1541,25636356155),(1542,25636380731),(1543,119996218156275477900427289),(1546,1603350193733673028),(1547,195729983045699),(1550,208915598712892),(1554,1711436584052031547),(1556,210014908588079),(1558,68916741432133767631241316),(1559,4462662491399139192998252698083336),(1561,193520556802073),(1562,7674638256168252850309),(1563,13134568224769045602309),(1565,195720251220004),(1567,1612345298225864751),(1570,139101174407332),(1572,8412688192243149996164),(1575,106115020128404),(1577,990910129817288852),(1579,14942340134597927993410),(1581,14094897793815267631136),(1588,990910129816248341),(1590,1121517267924459668),(1592,14508622630536774728974344),(1596,972895727079120967),(1598,210014103388219),(1599,117110136406149),(1601,14295769269),(1603,1153027620096835759),(1605,1711436585125765173),(1606,29319919473846178935898120),(1610,202315508604967),(1611,32644576221334235246886944),(1615,210013029818447),(1616,29319919527918515347783700),(1617,517249969098023311461261407400700556984364),(1618,563006585048932393),(1619,4501501003276764282912),(1626,140754200223897),(1627,1585320401456799761),(1628,140754200338601),(1629,563009333962178640),(1631,995364242964594748),(1632,972895727750684820),(1635,20771337609745775726571586984662646828),(1637,972875386315767943),(1638,1540298698834763798),(1639,29319919527919614859411478),(1640,999917878962176153),(1641,307042076661112988414421516337),(1642,139104932790465),(1643,972895730300928153),(1644,563003285440004128),(1646,8486475169637499846790),(1647,7464233776522707283905759834374210),(1648,196819494387791),(1649,210013633912897),(1651,3800466178930926690336),(1652,4058720595962860273696),(1653,30528956027997586645581844),(1654,66800936496608214073475094),(1656,972865490711117959),(1657,4501469478079372591136),(1658,8412530547011919970436),(1659,9335178527112722612397),(1661,1135044009590784153),(1662,9187550532977523703905),(1664,3800484194429753286741),(1665,720660063086321797),(1668,972895731307823254),(1675,56826646987983072070380302455355416580),(1676,9445602263833949520017),(1677,210563859578960),(1678,549498535080083536),(1680,210015110357086),(1681,180324470562833),(1686,125906229543045),(1687,972895731307823239),(1688,1531279404817883156),(1690,4612122917624860639254),(1692,563005483121025065),(1693,990910679573217413),(1694,972870438983245957),(1696,972885831676248197),(1697,193520556818449),(1698,761196308224704647),(1699,22012502083),(1703,210014103625815),(1707,3726544073204777164820),(1708,972895731106570390),(1712,972883632652992660),(1715,999917878961815702),(1717,999917878962176135),(1719,140754200207513),(1722,4058770140507771895876),(1724,138553766576195),(1727,1139529467276443801),(1728,139102651064473),(1731,175926223011865),(1735,4612172460519766794272),(1736,6912868419),(1737,1657385141381111849),(1739,4058720597062372016160),(1740,1121517267924459673),(1751,1585320401457225760),(1752,14295670948),(1753,14967087310),(1754,4612181467719021535264),(1756,7859069662060277170216),(1758,77380587633858430155210914),(1762,136904567357609),(1763,119311306506264),(1764,1044931881915850887),(1766,1130524467044843668),(1768,1121515609998917656),(1769,136349710721158),(1771,1116990575264080004),(1773,12876304794493026664514),(1778,202317387800623),(1779,1657385141381210181),(1782,463926293265104934),(1783,972870438513459345),(1784,1787954343518199814),(1785,32038674249289998237229062),(1786,495449291633442864),(1787,202317522280496),(1794,1477228511902687300),(1798,1067474069577007252),(1802,4612140935321770958889),(1803,1477237308465479748),(1804,202317522141229),(1805,188022327492633),(1809,10920927384338698674184),(1811,175926223011888),(1814,8117454704923626340485),(1816,1612356293946564646),(1817,202317052518448),(1818,210015110357054),(1822,193520556802128),(1824,1612345298024652847),(1825,1531274456545263621),(1826,1657368647431487533),(1829,33249260383959851418828825),(1830,972895727750684808),(1834,4612122914324849532953),(1838,33249260523574189116170278),(1839,1026920230843105380),(1842,12986944728737795006487),(1843,89471357796387604540751878),(1846,115461750888668854173417566),(1847,7464233774407087099580158778638402),(1850,16980025497),(1853,32040297616812779986280454),(1854,869299194305052825),(1855,1720571880304074846),(1858,106114818867350),(1859,1333091880732368901),(1860,202317387915335),(1861,11363487112520941248532),(1863,210013029638203),(1864,1783483730447704105),(1866,119688268305299409180672066),(1869,1477228511097069575),(1873,8560320671284534255752),(1875,810731502253547541),(1876,1603338098971279396),(1877,8412399899736201928725),(1878,8412526029114077519893),(1879,1603350193599184932),(1880,84122639843424),(1882,125906699329705),(1885,1603372184301789285),(1889,1657381293090275375),(1890,896314193254432900),(1893,274854728576330451827911147564),(1894,2535563671855448907461402672087084),(1897,864770299802419233),(1904,1044962122310992038),(1909,12147933332),(1911,9335174015266221203608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2651712 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40c57a89730da1 0x21ca13bc075115a 0x8ac45042798526 0x6860d082791caa) (w 0xb3a13cc44904ed 0xa3640a818909b6 0x182c69d84d11051 0x117c3bc82430892)) (q (w 0x167c146880f0952 0xa52146c815103e 0x208c6fb83450476 0xeec2e18a3f1d12) (w 0x1e6c32d86bd0dce 0x282c3b08bef158a 0x1ac032868d11fa 0x1cac397873100e2))) (q (q (w 0x142c0e88a0d0e6e 0x15640c483930892 0x8b4407880b0912 0x53a11dc815051a) (w 0x142c5068061136e 0x207c18f8809031e 0x23141c984490156 0x1ed4256811b0192)) (q (w 0xac00688150476 0xf8401888368477 0x640fd89b8851b 0x24544214205840a) (w 0x1cc43568761149a 0x112403085270e6e 0x13440b280ef007a 0xbcc0ed85b70c7e)))) (q (q (q (w 0x2bcc592865317ee 0x32d417283650696 0x15a42fc845309f6 0x2c1c2518bdd094a) (w 0x60c6a081f90062 0xc6146820516b2 0xf422480611421 0x16dc31f816302be)) (q (w 0x146c57984c303b6 0x32d41b2865317ee 0x17cc1d683bd09f6 0xb9c66b82e91ace) (w 0x35040c1803105d6 0x2314146820516b2 0x8ec006802b0192 0x142c49a8a088063))) (q (q (w 0x1ee4147803d831e 0x1f1405587cf19aa 0x164c12140ab8892 0x117c3bc83831ab2) (w 0x57c05588c482bf 0xc611d800d0062 0x142c5068b530fc5 0x107449c8225044e)) (q (w 0x372055c3930c9e 0x994033c067119e 0x142c0098a0d049a 0x13c40158559164a) (w 0x1f142448dd10726 0x8ec1478449001a 0xc425687b9031e 0x374411d80110156))))) (q (q (q (q (w 0x112400687c50912 0x1f3a055c031095a 0x37443e280ab010e 0x12240068031095a) (w 0x16a41c987208063 0x21e2cf84db0e72 0xbec51940ab8f8a 0x3abc07e86b081bb)) (q (w 0x6ec528877d0e7e 0x34ec26880dd0026 0x23146e8845f14e2 0x2ae3e284890156) (w 0x93413280670421 0x15643dc828f031e 0x23141c9848909e2 0x1a1c05587cf0436))) (q (q (w 0x46c3e281bb023e 0x19e11d800d0062 0x15ac52b84d11361 0x142c294872d119e) (w 0x6ec033864f1272 0x86c46283930892 0x47c34380ab0f9e 0xc408d87c50476)) (q (w 0x1f640094067801a 0x1a1c05587cf00ce 0x34018811b023e 0x119c12140318476) (w 0x18d42e74067840a 0x209c67e40ab8f42 0x17dc5a9819d0bfa 0x89c0088bcf044a)))) (q (q (q (w 0x19bc45d81d081bb 0x2ac06e82e703c6 0x4420e80130376 0x3ea055c0750892) (w 0xac454d80dd96fe 0x12a4008841d0156 0x2442055c4a910e6 0x24c45f781d10a02)) (q (w 0x355c36480630d16 0x36400d8ad5113a 0x7ec00980190376 0xba445f82ab0572) (w 0x20c2031c18905ca 0x24c451f8c0f175e 0x1b0436488fd0d16 0x6ec06c8ad51aae))) (q (q (w 0x62415582b10026 0x4c07d8a9a82c7 0xcdc0b18b7f0456 0x18e008841d00c6) (w 0x13c411d80310156 0x397a0b1c00d0912 0x5961588a9b16fe 0x6240b28ead1161)) (q (w 0x48c05581630a16 0x107411d800d0062 0x3ab43db40ab8022 0x1cb42298165124a) (w 0x1d40c48c03115a 0x48c450850b0892 0x4420e806319aa 0xd9404b816e80c7)))))) (q (q (q (q (q (w 0xb94102815b0652 0x119c23284d10c06 0x182c45688e50bf2 0x1d40c4850b0b3e) (w 0x18c439887d0892 0x89c0558cd502be 0x12242788011083a 0x18e11d800d0062)) (q (w 0x7e43b3832112bd 0x17c44dc86ad0e62 0x9dc71182230342 0xa3c22480750026) (w 0x6240af883d0116 0x4d2055c4890022 0x88c0098689004a 0x1d441e808b032a))) (q (q (w 0x56e0458012804b 0x21cc0ca845f04f1 0x31a055c0ab1086 0x112475682770bf2) (w 0x1224421808b032a 0x114c4c240c78246 0x18144928b55019a 0x4c37782b11742)) (q (w 0x31c224822b180a 0x8ec00680310156 0x8ac0ad40ab80c6 0x8ec00680310912) (w 0x22c4018012818f 0x34063885b1086 0xc411d848909e2 0x9443940c780c6)))) (q (q (q (w 0x18c05584a9018e 0xc411d8489001a 0x18e5388c7e804b 0xac458a81c10289) (w 0x6242858af48157 0x39ea063c1030892 0x19644968259009a 0x6ec22480750da2)) (q (w 0x8ec063803082bf 0x42c3854025804a 0x2204063c4490063 0x6aa0b1c00d004a) (w 0x23845358c3b0c4a 0x399c35286ab119e 0x41c08686630d42 0x17f411b410780ea))) (q (q (w 0xa6c46780af104e 0x2c420e82a1033a 0x13c441f886f0f46 0x442ac8103020e) (w 0x186c6bc822b004a 0x23dc01b8449001a 0x1ef418381bb0b3e 0x13c40c4815e820f)) (q (w 0x1ef4183830f0ab2 0x237c1c0410d820e 0x147c31280cf0356 0x233c4708b1b0eda) (w 0x11240dd80b102be 0xc3c2cf803700ea 0x30ea058c7bd060e 0x4340588a4311a2))))) (q (q (q (q (w 0x156430d8d79020e 0x2c622481bb001a 0x2abc156804d125d 0x174455a82c900d2) (w 0x4c434286891326 0xbfa034c0750376 0x13d43548943066a 0x1a40668107865a)) (q (w 0x214c437888b0c9e 0x156406384f1107e 0x6440b180b10456 0xac15d80250246) (w 0x193c0834069801a 0x33441f886f1116 0x29e413a41078062 0x222c20e864f0656))) (q (q (w 0x40c0838031107e 0x11240dd801100d2 0x58c058822b00ea 0xaec01281230322) (w 0x1072018c00d0056 0x26040498019018a 0x1a60ce817302da 0x2c603b801d1189)) (q (w 0x1a9412689e11c45 0xe3454f40c5851e 0x31424388b7119e 0x35fc07984f50be2) (w 0x20fc6e880470602 0x231400e84f10f82 0x34e467d87ce818b 0x41c67d87b8820f)))) (q (q (q (w 0xac0128559018a 0x31601888c5001a 0x33c4089807f0031 0x664567810782a2) (w 0x194a086c0f3095e 0x1f144408d6f003a 0x9401888c5018a 0x52a062c00d0056)) (q (w 0x63c0934107820e 0x1dc450830b0a0e 0x5aa093c8431102 0x93445c856b0602) (w 0x6640a3832f031e 0x1cc29887a3019a 0xa3c108840900c2 0x1dc00a84f1107e))) (q (q (w 0x6ec70a83930f2a 0x1564062846b024e 0x31600680250062 0xa6c13d80bf0f45) (w 0x54327819b13ba 0x38541c9879500ee 0x177a05fc1bb08d6 0x2bc3ae810d1702)) (q (w 0x195c445859f0f7a 0x49e46287c11ba2 0x137426a827f1d95 0x148418985df0baa) (w 0x12bc057872d0eba 0xc1c187859f0892 0x170c1cd415f8f7a 0x271426e84d50df6))))))) (q (q (q (q (q (q (w 0x112430583c311ca 0xc3c183815f0f92 0x2314101859f0f7a 0x4405f81270a0e) (w 0x39941c0415f8892 0x23f44988c370b5a 0x1d94467876d11ba 0x6ec224875d0eb6)) (q (w 0x4345d241638a0e 0x22bc22481630bbe 0xd1406f86b282c7 0x282c60585ad1432) (w 0x1cbc46788dd11fa 0x596283872d0e56 0x5946a1810d0f5d 0x22bc3e781630b46))) (q (q (w 0x6ec101850702be 0x4405f8127118a 0x2314093801d0892 0x3142248011017e) (w 0x3401580250062 0x23744df8482817f 0xe34257881b01e6 0x14a450688c50e56)) (q (w 0x6342828203016a 0x1f1444d844900e6 0xc106872c824f 0x1abc1da82bf0f56) (w 0x1154314882109b6 0x182c44085050892 0x30b403c801882bf 0x12bc08380f701ce)))) (q (q (q (w 0x1e9c0cf815f118a 0x1f141018559024e 0x220405888a11102 0x3401880c5017e) (w 0x35a018c0250056 0x121a05fc811003a 0x66c0798643129a 0x2a7430588e509a2)) (q (w 0x2ab440640c5895e 0x4343cc837f032e 0x167c06288090616 0x238c60e40c58892) (w 0x49e2248a9d0a52 0x135446e86ff1a2d 0x182c39588e511d2 0x202c40c8a9d0a52))) (q (q (w 0x24ac40884490b3e 0x167c06287b5006e 0x205401280bf103e 0xde015800d0062) (w 0x207c01b804f101d 0xc440a8811017e 0xc6012802b001a 0x6cc4658cfb1189)) (q (w 0x2ac07a881f1466 0x48c11787730162 0xde40a82b10022 0x7440f89cb024d) (w 0x207a027c811102a 0x13c06b880f0b22 0xac40ca8815153a 0x33449b404f8f6a))))) (q (q (q (q (w 0x13c40480ab19ea 0x4440880370f6a 0x2ac67d40378562 0xac4008822f0ee6) (w 0xac407f8cf4809f 0x1c0808706817f 0x13c64180bf0012 0x63c41f404f803a)) (q (w 0x18dc1c440bf9906 0x1cf43aa8d6f19f6 0x1f046e3813b045e 0x742062c2b10116) (w 0x2dfc081812d117a 0x33407680750032 0x2ac5f38cf50f82 0x13c22480bf018a))) (q (q (w 0x13e01b82b10022 0x33d409d813f0f81 0x220443782b10156 0x142c0c7894e817f) (w 0x4ec16983010892 0x20fc045828f0f82 0x5c2045c2b1017e 0xc0451981b3170a)) (q (w 0x38458a80f509b6 0x8bc02180b10ee6 0x13c04582b10246 0x26a058c011006e) (w 0x12cc301865300ee 0xdc027808b0162 0x141441040b18022 0x33404d807701c2)))) (q (q (q (w 0x22c05880ab19ea 0xdc1588011009e 0x3401280310026 0x238451840258056) (w 0x21fa018c59f119e 0xde409828f07da 0x1dcc02180f50241 0xdc3e1822f19f6)) (q (w 0x186c158888d069a 0x3abc1cb8380806f 0x1e243c588cf13fe 0xcdc0818bbb0a2e) (w 0x223407d8bad16fe 0x2a8c0d98ab71122 0x4415881c1028a 0xde43f80371082))) (q (q (w 0x225c03b801d10e1 0x90a01bc87f006e 0x12a422f877900c6 0x1a1c06e8cf4809f) (w 0xdc1588a4f00c7 0x18e15880628117 0x56421f844502a5 0x26e2cf8393014a)) (q (w 0x1f0c08d813b1741 0x18c05588410136 0x13c438808b112e 0x223400880370912) (w 0xde409889110ae 0x46c2798eb11ac1 0x3812027c19b095a 0xc26f83dd087e)))))) (q (q (q (q (q (w 0x115474d847115be 0x26a4027887f0dd2 0xe4c757874314d6 0x21040dd889110ae) (w 0x4c44688131a72 0x8ac4464003806e 0xdc00980030f86 0x289471140039026)) (q (w 0x1e941ad80730dae 0x2d640c181990682 0x2c1c4208067051e 0x1f0c18f84ad0236) (w 0x225c03b887f0456 0x4c409888d0006 0x134442e4003806e 0xa44226808916e6))) (q (q (w 0x3cc67887a502a2 0x12bc409819b021a 0x34e42cf88410c16 0x32443f801d112e) (w 0x223401b80131026 0x34015800310e2 0x131c0b4404f804a 0x20dc1218d3b01fa)) (q (w 0x24c5dd887f08be 0xdbc19b8b5f068e 0x9ec3d281e3033a 0x1e245fd8a49040e) (w 0x4430280af0d4a 0x21042cf80750376 0x18e3de83011a72 0x3a6c24983910a29)))) (q (q (q (w 0x81c4e2804d0092 0x1bbc38b8745125e 0x12603a81bb0d4a 0xfc03780690f49) (w 0x271438f86630d1a 0x42c28b83c30702 0x34e4420889110ae 0x1ef4183830f0602)) (q (w 0x12a443f80110b3e 0x33c066881300c6 0x1db4268861f01aa 0x21fc02488cf1636) (w 0xc3c18380630952 0x224442b85590f7a 0x1f0c00188710376 0xdc0098813009e))) (q (q (w 0x94446859f0056 0x8b443f4049801a 0x13c0248897000a 0x3401b800310e2) (w 0x1f0a001c02b004a 0x61c211400d830e 0xae4a888c2804b 0xde2578a7d0901)) (q (w 0x167c46788e10f75 0x117c254847e8093 0x4c07f8c4e809f 0x135430684f680c7) (w 0x1ec407e801880cf 0x1bcc651406984a2 0x22e26d857880df 0x1244fe846d1191))))) (q (q (q (q (w 0x132c0b740498b3e 0x296081881a8137 0x3cc0a888550b2d 0x2ae22f819b1036) (w 0x4a057c0f3101d 0x112401e40b181e2 0xe4c40740bf851e 0x17e423d854c818b)) (q (w 0x4044ae8a7c8193 0x170c6cb40d797fe 0x486555801281bb 0x19d2018c0310e59) (w 0xc0c53041278b86 0x4fe1da83f28277 0x51669088ff1839 0x175c2ef83f5165d))) (q (q (w 0xd044be8d8682a7 0x49447c41598616 0x49630584db08aa 0xa2c2d181bf12c9) (w 0xc45a881682bf 0x5961f1869482c7 0x20441f584ad0f69 0xc40b8aa70892)) (q (w 0x5c65238d2082d7 0x646409860b02d5 0x2a8a0cbc16b1025 0x180431d85850a92) (w 0x686001864f064e 0x157c11e8c950d99 0x26cc3b082c9058e 0x1c4c384870f0ce2)))) (q (q (q (w 0x68400980d908e6 0x18242f085e30c26 0xd3440c81970bca 0x11240c8881f0b7a) (w 0x12b43da84a9101e 0x205c4098aa71022 0x18240b541978006 0x65c268832d0c7a)) (q (w 0x204c0c8881f0c9e 0x646224881282d7 0x6440cbc50b02e1 0x64626d8003102e) (w 0x142c65341a19026 0x5c20d5c5bd0c16 0x13440b8c50b0892 0x76e4098003102e))) (q (q (w 0x205c6368aa71021 0xddc3da42058006 0x182c0ed820501e6 0xc40b81a1101e) (w 0x5ac66a41a19026 0x59a0b5c1a1103e 0x329a0d0c5e719c2 0x35409841db8bc6)) (q (w 0x2b942a0420580d6 0x14c1e242078b46 0x98c0498479015a 0x84607e8db8841b) (w 0xc2c07fc0ff0025 0x64440f421b9012 0x129402e849c8323 0x17608d8cd11ace)))))))) (q (q (q (q (q (q (q (w 0x297a111c191101d 0x297c1ac422d82d6 0x1c4211bc16b1012 0x136c07880130616) (w 0x3340b58809103e 0x142c01540af815e 0x86c4048d870682 0x207c0c8880f02d6)) (q (w 0x4a015c0af0f6a 0x15e440f40af917e 0x31b4268816b1012 0x4a078c02b0446) (w 0x8b40194191856a 0x4c00188170766 0x18142a58cf48067 0x35c48784870bf2))) (q (q (w 0xde00984af006e 0x4c22a84db046d 0xdc268803281af 0x141c0b58809031e) (w 0xb4a019c0d7101e 0xcc3da82b103b2 0x16540b588090026 0x3c4408816b1012)) (q (w 0x20ca015c81f0056 0x2c540094033924a 0x1a3c22283d6806f 0x1c4c3c18a8481af) (w 0x7160e2801283b3 0x4a10dc2d10025 0xb4c009422385aa 0x8de1918012845b)))) (q (q (q (w 0x4a07cc0f90025 0x3a4009423b85b2 0x396072801281d3 0x4a076c0ed0025) (w 0x40400940f581ea 0x72e0e580128203 0x4a11ec2b10025 0x75c00941cd839a)) (q (w 0x77e15d81de83af 0x4a0f0c2bb03c1 0x2a8c00942438666 0x9965278012849b) (w 0x4a13aca330025 0x2ff400942799742 0xa4e6228012851b 0x4a152c98d0025))) (q (q (w 0x34b400942a9975a 0xac66d880128557 0x4a15acb6b0025 0xe9400942bf8e46) (w 0xb3e73a80128593 0x3a9a168ceeb0025 0x236c00942d38576 0xb5e75a801285ab)) (q (w 0x4a16cc9a10025 0xaec00242f393f6 0xaee15d88c6800b 0x4a0e9c1d30025) (w 0xc5c00940fb81f6 0xbee24c801285f3 0x4a005c00b0025 0x4e400942eb85d6))))) (q (q (q (q (w 0xbfe42c80128273 0x4a189c73d0025 0x1d8c0094317899e 0xc8e36380128643) (w 0x51a009c0c90025 0xc43a40c9865e 0x6d4166432790f6 0xcd603a89628667)) (q (w 0xce619380771105 0x1e1a09ec3050279 0xd66261834b8806 0x52a04cc0f70131) (w 0x1dc07040f79ba2 0x19c33b802081c3 0x19cc64b80a70cbe 0x1b3c0c68291076a))) (q (q (w 0x41c0a887ad00c2 0x34c38087cd0336 0x249450580d901b6 0x1cbc066800b0cfa) (w 0x249c45387370e5a 0x1124125889f0a42 0x219c4558455035e 0x122425880e109b6)) (q (w 0x141c04e881d08d6 0x46c3264021912a 0x2841a58478813b 0x10dc23c40a7844a) (w 0x29c1de84a70852 0x224065809302e6 0x21a4233811b0286 0x32e6e98146814f)))) (q (q (q (w 0x7f404e8329014e 0xae47428225106e 0x32a04ec11b10d2 0x3a1404e82a10112) (w 0x27608d88690572 0x112c0c685bd1b2d 0x374c0a380850f5a 0xcdc04e8bf3114e)) (q (w 0xae444a850b05ca 0x2760cd811b10d2 0x227c39681bb0ad5 0x134412985550a46) (w 0xaec0b68169074e 0x112c0c684cb17ee 0x1e402987ad094e 0x2074007846b0286))) (q (q (w 0x227a029c8950a16 0x233431f89850b62 0x136c49288fd1166 0x2fc4396872b09a2) (w 0x1e6285818d1a86 0x129c265835902dd 0x2b405b8a1500ae 0x1e43d68be90126)) (q (w 0xca40298147019a 0xcdc5af85f30bee 0x13bc23082e905ce 0x13cc44a800f0236) (w 0x301a029c801013a 0x29e11387ad17d2 0x29c6a1876f0e55 0x1440fb88a714ee)))))) (q (q (q (q (q (w 0x14c0f1805503f6 0x66c44a88010a16 0x160a028c11b013a 0x29c02b88270716) (w 0x84c03c81c90f5a 0x9ac1b180cd066e 0x17dc15b8a77012a 0x104c6a289770be6)) (q (w 0x144348833103e2 0x274007819b112a 0x1ff2028c11b1002 0x33644594053844e) (w 0xba44f38301065a 0x6340298b5f14ee 0x340c0a387ad0052 0x1c00488011ba6))) (q (q (w 0x66c028811b112a 0x7dc0fc8cdc8053 0x1582028c5f905be 0x2222029c993124a) (w 0x38ca010c0210052 0x66c41f4029851e 0x15419780f680ab 0x15e444846b0246)) (q (w 0x5442ce802d0aa9 0x15443f8449120a 0x220c445860b0b7a 0x17d444480030cae) (w 0x2641d184d10906 0xb42016c83f00ae 0x34f462440558162 0x14ec6e8405781e6)))) (q (q (q (w 0x220c65c86031102 0x167c2bb40798006 0x66469e832e813b 0x142c57740a79bde) (w 0x16f405387a3015b 0x222443f80031106 0x338473740a7907e 0x286c0c789448197)) (q (w 0x3240e78a27071a 0x34e26d8199010a 0x1b1439481b31501 0x34c06680ef01c6) (w 0x136c29d88810b02 0x374400188830616 0x20fc44480a70246 0x84a069c87f0892))) (q (q (w 0x1ca40f882e70796 0x1fa419780c901c6 0x339a06dc199010a 0x112441f80f7831e) (w 0x2224001888310fe 0xf8c228826c820f 0x3bc04782f507d2 0x260cc8009000e)) (q (w 0x17f40f082251b79 0xadc14c8dc90b02 0x7c44bb82e70be6 0x32406d80e30e52) (w 0x41c2688009065e 0x2140cc80d31116 0x2644480a70fd2 0x23e185860b1455))))) (q (q (q (q (w 0xc44185bd0159 0x243d1883f1112 0xcbc4b4400990fe 0x29e11e80f50642) (w 0x29c17f832f04f1 0x9ec73e40098012 0x16f43b7875b1bee 0x21fc0f182e10a16)) (q (w 0x222400188830012 0x222c29d886e814f 0x193c01d88810906 0xdc410985810bfa) (w 0x10ec15b895906c6 0x20c053820f05c6 0xc44187e9065e 0xee004888910fe))) (q (q (w 0x1fec0a381831b2d 0xb9c17482b9066e 0x5340e3883a814f 0xb6c3fd872906e2) (w 0x2b60f8829d0572 0x14b42c081c90aa1 0xcdc6f68b671102 0x17542ce80ad05ca)) (q (w 0x29c0f1876f0eb6 0xcc453b850b0b7a 0x21fc22487e90076 0x222400188830012) (w 0xb9415c87fa8077 0x1e41b58361028e 0x1fa41988bb31116 0x2224004887f0246)))) (q (q (q (w 0x187402c40a78076 0xb7416f89590336 0x25202cc083056e 0x29c19780590442) (w 0x222400487e90076 0x1663a08ea88077 0x335432781410635 0x220414e8ea2814f)) (q (w 0x17f4043833114ee 0x1e46e88143026e 0x1fa401d80a71116 0x24444812310fe) (w 0x14ec079886e80f3 0x222c03c8dc51102 0x220c3f4803b014e 0x24444887f0006))) (q (q (w 0x113c14889c88013 0xa0441f403b8b7a 0x16f400488110a16 0x21fc44480031106) (w 0x112c148856c80f3 0x16f403c819f0f46 0x222400188830a16 0x60c004881110fe)) (q (w 0x63c1a68078810f 0x3cc016407990fe 0x1e4091886f1ba2 0x5c4441402d9112) (w 0x21fc26d88890006 0xb46528880814f 0x24408887f014e 0x2644480031106))))))) (q (q (q (q (q (q (w 0x9ec28583371be9 0x193c19689dd06e6 0x21fc2de80091116 0x220c03c883f010e) (w 0xb52004c8890006 0x1334382402d847a 0x29e1858b84810f 0x6e42f481b70ee9)) (q (w 0x2b616682c7036a 0x1e4a064c27f1d85 0x201442540d3831a 0x237447e894081b7) (w 0x4de34380ae820f 0x13742d28abd097d 0x5062838daf11c6 0x23f428285bd1281))) (q (q (w 0x353c340414391ba 0x1cac38e8daf0f1e 0x16f4083848f199e 0x26020b4c3b90a0a) (w 0x5b627a832d033a 0x6be10882511039 0x63c0e3c4491b2d 0xc40b85bd0682)) (q (w 0x12a40d78d6b09f6 0x20740b5880908be 0xeb469741af9026 0x6bc078881283c3) (w 0xd0456d40f1903a 0x58c40e41af976e 0x3c607881639022 0x186c40e802b1025)))) (q (q (q (w 0x7e60b5881c83ef 0x37cc40984491929 0x184c718855d009a 0x7ee2de88190bc2) (w 0x36456a80271241 0x179c2f486b30d32 0x17e402883ee804f 0x20442ac82e905ca)) (q (w 0x146078880f01c2 0x1ed4224819519e5 0x204440e84ad1026 0x1e2c3a581fb00a2) (w 0x2024094878d0ec2 0x3c440780e103f2 0x20945b3405183ee 0x1acc01380d90d3e))) (q (q (w 0x5f418082f1006e 0x21940c38d870506 0x1a1c08d87b50682 0x20442de88190206) (w 0x1b74078880f01c2 0x1e4433886970d1a 0x9e0948789124a 0x1574026c04d1be5)) (q (w 0x6540e3417d96ce 0x1124419865c83f7 0x20640be85e71026 0x2494078880f0b7a) (w 0x1d843c5874b0f12 0x5f629b81290f1a 0x83e40984491291 0x182410742118c26))))) (q (q (q (q (w 0x16741aa83010c7e 0x8440be8de50506 0x1b740138051066e 0x4a43c687610f22) (w 0x7dc40f81f91012 0x90471340278a6e 0x16f4013828b0bae 0x1e343b087910dba)) (q (w 0x9e0fc88090252 0x179418088d90485 0x4ba028c6451cda 0xc40e412f8892) (w 0x204a013c027102e 0x10fc2ea417d8a16 0x9e0be802683ef 0x5f661482591c61))) (q (q (w 0x20220fcce4114d9 0xc0b5881719c6 0x38f439588fd103a 0x9c40984d10892) (w 0x178c5d5882e804f 0x81c4b3420f8b7a 0x2ce427f85090eae 0x23f409487611322)) (q (w 0x1cac39886dd1366 0x14bc40588190e6e 0x81e2de8027102a 0x81a0d1c4490345) (w 0x3aa2103c72d119e 0x1e24467821b0366 0x1c942f986090c8e 0x14a42688c570c7e)))) (q (q (q (w 0x16842d1820711f6 0x90c2de8d750b3a 0x2064224802b032a 0x5ac40480c51016) (w 0x1ed440a88170a5e 0x9c0018585160e 0xae40980f1103a 0x1ed2054c0d90151)) (q (w 0x202c40c80a9160e 0x9c40a80f1101e 0xac409816b1012 0x9c40e80030b0a) (w 0x83c239402782c6 0x2a60d38b408057 0x1c3a00ec0850039 0x166698839300b2))) (q (q (w 0x16f44d988fd0629 0x31632787cc810b 0x1f1c49c85bd038d 0x1f0c28587cd0006) (w 0x1f0a062c337018a 0x3c600187c7154e 0x1f1c3e1850b07c9 0x1f143e6860b0006)) (q (w 0x1f320b1c0c50f9e 0x3c46e8416b8006 0x3c623587cd1b8a 0x322c1e18447198d) (w 0x69e3058d1d0c46 0x1f046e386871a11 0x1f0c3e38aa7041a 0x167412a81d5033a)))))) (q (q (q (q (q (w 0x1e4c5e78093034e 0x80c07880270076 0x238411a87c90f66 0x1f0c28588c30f12) (w 0x5ac04a87c70f9e 0xd2419b816303a6 0x3143d98b5f068e 0x24c409787be8077)) (q (w 0xc3e389890f1e 0xec19b850b0f9a 0xee3e180c50f9e 0x9a062c2830099) (w 0x1b2c2b140f185ae 0xab415781b9015a 0x2b616382cd0bd2 0x1de3d080770f45))) (q (q (w 0x4be27a80091ddd 0x6743d1844f07d5 0x4bc31e842f0c12 0x220c3f4832d10fe) (w 0x193c00487c10006 0x58e0ed8ca0825f 0x4d42ad84910d11 0xa3c03a862d1346)) (q (w 0x346c323416b832a 0x71e19b8d96834f 0x20fc285834103f5 0xc44185bd025e) (w 0x4be43f80090f82 0x9a0eac1191035 0x74c09b41db843a 0x8362fa83be840f)))) (q (q (q (w 0x88a0e6c1cd004d 0x51a0c8c0e50322 0x12b46e242118236 0x45408c8868843b) (w 0x9066e280268443 0x192203ec07d004d 0x237447e848f02ea 0x2d42248c090e56)) (q (w 0x182c2828aa71146 0x115400181230406 0x223a05ac02d09b6 0x2d40bac003116a) (w 0x19b45ac8018816b 0x12b4001811b09e6 0x28212cc0090497 0xa841c280b7085a))) (q (q (w 0x1fe03f819f044a 0x12b400181ff09d9 0xc08a866c8143 0x66c125426b895a) (w 0x2d605a800904db 0x66c05a80e104b1 0x218c1af81a8816b 0x21f20d4c45f0236)) (q (w 0x12b418f80b50156 0x2400183688157 0x10c32b88970156 0x2d402140ab816a) (w 0x117c0cd8056816b 0x12bc5538009043a 0x167c4464057816a 0x12bc02b8dc50156))))) (q (q (q (q (w 0x11244464057816a 0xe3460a8dc50baa 0x2d425780ab090e 0x1d6c31184d101e6) (w 0x2d405587770e76 0x9661cc8008843b 0x23f469084fb0a2e 0x182c05a8057043a)) (q (w 0x17202bc5bd0156 0x17605a84af0006 0x13ec02e85170011 0x15e02b80ab1a42) (w 0x27a42f380a50929 0x145c05a84af0766 0x1e2c3a589ff0b7a 0x273c0d4405780ae))) (q (q (w 0x2465a845f0236 0x2d4257800300ae 0x634676809880af 0x5443d4873510aa) (w 0x4340818113022e 0x12bc0cd881b01e6 0x2400180b5111e 0x2d4575826d0b0a)) (q (w 0x6202ec0570006 0x206c69e8113022e 0x17405a84af0336 0x13ec282825880bb) (w 0xc447805d0133 0x9a02bc057016a 0xbbc63e405d8432 0x1bcc0fc8e34814b)))) (q (q (q (w 0x23844d988fd1916 0x137426a875d0eb6 0x167c2978cbb0baa 0x2ae2de84490c16) (w 0x3205ac0031105 0x1154438400d831e 0xb3c44b84af1402 0x1e4081818f112a)) (q (w 0x63c0c540798236 0x43403c82b4821b 0x60c08b81130fda 0x143a02ac00d00aa) (w 0xb413c40798006 0x44e0ce829a821b 0x1a208bc23d0c5d 0x1c03f40698952))) (q (q (w 0x5f612f817c80ff 0x30a093c5c5024d 0x6240a040c389aa 0x62e14e80268283) (w 0x9a0d4c1c5004d 0xa8c01341c5852e 0x8662c0802683f3 0x9a10ec57d004d)) (q (w 0x20401340838106 0x1ee03d80268103 0x9a0e5c1cb004d 0x7d401341ef83de) (w 0x7ce0f9802683eb 0x9a0e4c1c9004d 0x7c401341cf839e 0x85610a802683e3))))))))) (q (q (q (q (q (q (q (q (w 0x9a109c213004d 0x7fc0fe4027842e 0x77e0ff81de83fb 0x162210bc1ff054d) (w 0x7fc2c2425983fe 0x2260ff808884bf 0x15d20b4c0e102d1 0x7cc17441ff83e6)) (q (w 0x20c41b801884db 0x3444b586628503 0x1f1c02b884481a3 0x1d3c2b242918006) (w 0x16c3b542978f1e 0x16e0ff8b5f15f6 0x7da0ffca411111 0x237428141f78b7e))) (q (q (w 0x84c13d83528533 0x13214dc1f10dc2 0x38d42af855d04c2 0xc3c47e89b30b7a) (w 0x28f2130c58d060e 0xba417383370bee 0x23740f98a3b0206 0x1b44b8429d91fa)) (q (w 0x1b634f80df0002 0x2d6427980e30031 0x37e08d819b1982 0xa8627d83ad0ac9) (w 0xa8e0f8811f05d1 0x117c6848d59069d 0xabe10c8b06854f 0x6215bc0fd0fb5)))) (q (q (q (w 0xaee2fc84631996 0xb3610c89ed1119 0x87429981cf12dd 0x27bc1a1804c85ab) (w 0x1e242ae855f1c6a 0x182c2de87490eba 0xb6e1d186fc85af 0x26cc47e820f0ed1)) (q (w 0x356407e8686841f 0x117c537804f1b66 0x13ec0f18bf485bb 0x26cc47e8e7f0a7a) (w 0x2b843d242df8b7a 0x31e440342e18682 0x1322177c8fd1312 0x83639383c1041a))) (q (q (w 0x3e418982bb1399 0x34bc00c42bb8c0a 0x29c413a42f19d8a 0x181c5a042f58202) (w 0x34241c183ad09f6 0x264c47782ee85ff 0x7a410586a50d46 0xa3c2de8e5d0376)) (q (w 0xa060f982808627 0x20dc172827103f9 0xaea0fec2b9023a 0xe4c46042718592) (w 0xc560e682748577 0x1fa18dc1751129 0xc1c51c407f8122 0xc7e36f839c8123))))) (q (q (q (q (w 0x14bc44682190aa1 0xc86001888f0a5a 0xcbe17182450429 0x2c442d581bf0a81) (w 0x45a198c30f0b56 0x45e11b84c503de 0x6211bc1b30425 0xbaa041c07d0106)) (q (w 0x21fa1a5c1f1023e 0x27c1ee434f8636 0x8e611c8e44813f 0x6f21a9ca530abd) (w 0x6f626a84dd0c42 0x54a1aac19b13e1 0x76a0a9c4d70c42 0x6243e741db80c2))) (q (q (w 0xd6e0fc89de86b3 0x281c12a840508a1 0x12205bc093016e 0xedc22140498726) (w 0xd86597865c86bf 0xbe619280fb05f1 0x2ba1b1ce871c85 0xb43e2436b8236)) (q (w 0xdee1838c2486f3 0x621bcc3791085 0x314a040c07b0102 0x2ae400c838d01d6) (w 0x1a1c25383ad0782 0x25e400c40eb88be 0x6f4056437f8d0e 0x6f604884490172)))) (q (q (q (w 0x6040bf80bb02a9 0xec1ad80d28177 0x161c4b3403b8f72 0x9fc6fb40d3965e) (w 0x1ccc4b341558b8a 0x4ea0bfc50b181a 0x170c0fd413b855a 0x364442f41818a12)) (q (w 0x37628480dc83f7 0x1cbc04f8a0b1a8d 0x63c29480dd0606 0x142c1a08047007a) (w 0x13c426c84d30892 0x23f4028403d8912 0x1cdc395859d0ce2 0x1424220852915ee))) (q (q (w 0x19c40f640518b7a 0x1a5c05d40dd8dba 0x34c4d2879104ba 0x365a05dc21f0b92) (w 0x34e284843d0b8e 0x1d443c88c5b0841 0x112c61741ed8e6e 0x198a10fc7ad0622)) (q (w 0x16f4430425d820a 0x1b741594311914e 0x1a0427481ed0df2 0xc461a0831083db) (w 0x1cbc3758a0b0089 0x142c02381d1057a 0x1a041fc8449032a 0x219c45584890302)))))) (q (q (q (q (q (w 0x36043e683110ab2 0xf41a0861b10f6 0x17c21b851a8303 0x47c1e0807b01d6) (w 0xe3462987df01fa 0xacc375804503e6 0x1cbc45386dd1416 0x14a410f8cf30e6e)) (q (w 0xf6c25b84ff0c22 0x134424484490302 0x36043e681951156 0x33ca022c03d10f6) (w 0x11240f684ff0c22 0xff42858af680bf 0x1124427887700be 0xc5b483270c36))) (q (q (w 0xf601e8045031e 0xea402fc2190ef1 0x117c69d807b97ee 0x4402789870952) (w 0xf62688045007a 0xf4022c5951165 0x7b61a682088303 0x21cc104c2190c01)) (q (w 0xc9c1a680ab0ca6 0x7b426d884f10ee 0x22a20f6c03d0302 0x60400181ed110e) (w 0x3cc3e3403d807a 0xa3c2248b708303 0xf605f803c83db 0xc4614784490dc5)))) (q (q (q (w 0x2ca21c2cd990085 0x13ec14785bd001a 0xc4478987070f 0xe261c288710022) (w 0x57c392868705fd 0x17c44688910b7a 0x223c22f84a91a76 0x1be41c488710006)) (q (w 0xf4268861b07b2 0xc2c01287c280bf 0x31b4066889709f6 0x1efa1c4c011130e) (w 0x225c1c4832702b2 0xf4268805f070a 0x1d4006866a80bf 0x566169828f0f86))) (q (q (w 0x1a345f7879b0269 0xc243c882830d66 0x9409489a50276 0x215c448800d0682) (w 0x4a62de87c305a6 0x201c04280c510c9 0x1d9c3ad86dd01ba 0x68c27383fd0baa)) (q (w 0xd0425c85190276 0x215c448800d0252 0x186c3e185bd05a6 0x316001888f02b2) (w 0xb7c0cc86d305c1 0x376256811b0496 0x1e92094c003111e 0x46c0cc82df1442))))) (q (q (q (q (w 0x9ac04185bd1c9a 0x223c06284ad0252 0x31601e805f0006 0x4ee001800f03f9) (w 0x264c4e18b370cc9 0x1b5408481050a6a 0x946c3841f0a32 0xc2c00685430682)) (q (w 0x1f0c1698857112e 0x271c21f8674804b 0x92082c5bd0632 0x9601e805f018a) (w 0x92c0cc82bb0f49 0xabc4468003111e 0x31444b80250252 0x62012c05f007a))) (q (q (w 0x225202fc11901de 0x9a012c025007a 0x6413781cf16ea 0x87429987e51dc2) (w 0x178c476402783e6 0x210426d884c807b 0xff412d40c5907a 0x2bdc2b68d970c26)) (q (w 0x14dc22483eb0312 0x23c442285bd09f6 0x261c00188410f72 0x134422f8d3b009e) (w 0x12a466a80110952 0x22c208cc61b004a 0x14466941298312 0x16f430d8af70ada)))) (q (q (q (w 0x142c09440518892 0x1cb449280868253 0x14a41d883b700d6 0x56622488d7141a) (w 0x36409441a38312 0x15b4309825a83fb 0x6241f58d9715ee 0x14dc12dc50b0b7a)) (q (w 0xc26c88450c36 0x68a137c8410892 0x9bc52e88430a16 0x211c3dc884509b2) (w 0x68e0018841107a 0x1124196841b0c79 0x18f45448a3484df 0xcb415dc67b0692))) (q (q (w 0xc2e008864f05c3 0xb8218cc34913e9 0x68c008864f09a2 0x1802170c0250232) (w 0x193c001834984be 0x13441378326870b 0x16f40d3426f8c9e 0xe4c0388a0c834f)) (q (w 0x22643d4850b0713 0x9241b88337034e 0x18242ce81830632 0x190421784490be6) (w 0xc19681130c7a 0x9bc26880110c9e 0x9408c81a305c2 0x1dc41c98d74834f))))))) (q (q (q (q (q (q (w 0xc2c3e2852f1a32 0x18f432086170b3a 0x1f1c3df85bd065a 0x193c00184d1034e) (w 0x4401281190346 0x4432782ba834f 0xaee185838484df 0x16746918acb0599)) (q (w 0xcb408986410f4a 0xe4c001888f0c9e 0x1f0c0088219111a 0xaec327860110e2) (w 0x134408c81a3034e 0x6f44944119804a 0x233c3a58761182a 0x1e243c5878d0ce2))) (q (q (w 0xe340668a870f22 0x13c6368a6909f6 0x314329860b130e 0x211c41c884d108a) (w 0xc01284d11082 0x33409440c58022 0x6f20d1c4d118da 0x1e34338874b0ec2)) (q (w 0x1f3c69087910f16 0x68c10187c70f92 0x261c27d81190006 0x442688c6d019a) (w 0x69e0f083d28347 0x34843c58a0b00ea 0x68c3e1888f112e 0x13ec25481190006)))) (q (q (q (w 0x1f7c027838d130e 0x68e00884d118da 0x23c20dec0ab0f89 0x12a469d81a30482) (w 0x134422f8987009e 0x136c43a404f8022 0x112412d41a39152 0xaee4d587be83c3)) (q (w 0x5620f0c53703c1 0xa5a0acc8a11772 0xd142d1876f009a 0x2bdc39589310c26) (w 0x562166ccf31b2e 0x21f426c81e106b2 0x13c415d80030346 0x182c1bb41598912))) (q (q (w 0xc0d1815903c3 0x1ba0acc50b0576 0x2b431081f70786 0x23843a587610de6) (w 0x1e243c5878d0ce2 0x215c4488d210f22 0x68e001888f0c16 0x259a0fbc30f0665)) (q (w 0x54c05642e18a32 0x1a8c35689b30ece 0xb8413f81e7137a 0x137c26b809103ee) (w 0x2b1c0bb8134815b 0x1d405686c90d16 0xc44788571122 0x2b626b84df0346))))) (q (q (q (q (w 0x109414a80a307a9 0x259c35c843f0762 0x1e342de81050cc2 0x28e690878b1416) (w 0x2040b780c102e5 0x2d7c0e480b70126 0x440ce81f906b6 0x113414289c68103)) (q (w 0x95c04a80810f4a 0xedc6f840c18022 0x33842ae855f1d2a 0xb2c2ce81b30642) (w 0x28c15683071916 0x215c44884d10182 0x19c426f84d70b7a 0x1bcc3c5874b0f22))) (q (q (w 0x223c690878911c2 0x132051c60b0006 0x2e3c1838153187e 0x28c44681450152) (w 0x23843a587610de6 0x34843c4878b0f1a 0x223c2de88571122 0xd4a051c60b0006)) (q (w 0xe54492874b03d6 0x70c3c4878b0002 0xc1c1a182cb0c8e 0x259c34c869f055a) (w 0x137c26b860b1d2a 0x41a187848003 0x137c26b860b12ce 0x9ec0ed812c8003)))) (q (q (q (w 0x252c2eb8a5b02f2 0x23f43b0801b039e 0x1dfc151837f0d1a 0x1bcc5af87830eee) (w 0x4430582350b4e 0x113414285dc8153 0x2043c687a50ec2 0x95c1a280950c8e)) (q (w 0x146474a80a90002 0x224426885370432 0xc44785bd10ae 0xb5a000c0110c16) (w 0xcc42cf88910092 0xc447852f0c16 0x2b40518001111a 0x1f0c438889705a6))) (q (q (w 0x464062804f02b2 0xf445df4001804a 0x4a40668c53071a 0x2254224807509a2) (w 0x321a024c0010f9a 0x7cc41b404f838a 0x38b46294027804e 0x132a040c7df0032)) (q (w 0x7cc075816f106e 0x2d7c1a388a70126 0x282c343835b1cfe 0x5b40ce89b311fa) (w 0x74410f872b0e5e 0x624285832d0892 0x225442584d10022 0x26c0754095804a)))))) (q (q (q (q (q (w 0xd945ec88a704a6 0xb9c73f8b5f068e 0x1c0f8811f0546 0x44285832d001e) (w 0x1f340248094800f 0x7cc5de400f8002 0xbf445385bb0f0e 0x167411983eb0baa)) (q (w 0x1f7402786090c2e 0x1d840b2863d0c82 0x12600881d10e62 0x78c0f9876f114d) (w 0x126c2ce81ac809f 0xb8c17485f717b2 0x142c0c48050812b 0x219c2688027114e))) (q (q (w 0x21ec26c84d30f9a 0x14dc0008895001e 0x261464f808680a3 0x1ac032892511fa) (w 0x14a4646872d0e56 0x21ec45580d90892 0x13642858189113e 0x8da043c89510f6)) (q (w 0x1840fc833d009e 0x28343d6872d0e56 0x11241c983890a52 0xb34294404f913e) (w 0x36402740618b7a 0x1f340288086809f 0x2252028c001001e 0x21ea043c0010a16)))) (q (q (q (w 0x21c44a87cd157e 0x3e000800f00a2 0x142c0898189043d 0x21ec012884b09a2) (w 0x1944459801109b6 0x444a87cd001e 0x10f448c8a028003 0x1461ca864a801f)) (q (w 0x242043c5c515f9 0x174c4b3806f123e 0x1be305827f0512 0x6e43108a130cc9) (w 0x82c2eb8ecd03ca 0x1d840fb8091137a 0x1a1434489930ba2 0x135c1ee807501b2))) (q (q (w 0x62c5af409b89be 0x832051c0111686 0x374c110807d03ea 0x75400c40a981de) (w 0x371c4cc8d3b01ce 0x1344244887b08be 0x9442580010246 0x2b40108000815b)) (q (w 0x20a056c0251096 0x40a8814b022a 0x18628580608183 0x60c060805f029d) (w 0x9ac041844900c2 0xa4425682af1086 0x9442088470246 0x17e00080ad00ae))))) (q (q (q (q (w 0x17743ad811b05bd 0x48c14884ad0b7a 0x6643ce8161089e 0x210402f824b00ae) (w 0x9400080ad00ae 0xedc64a8df28003 0xa5c3b78c0d1c32 0x112445588a70b7a)) (q (w 0x252012c8fd0a16 0x1f7c040898b06ca 0x9c41b8049000e 0x282c3b0802503e6) (w 0x1cc449889b311fa 0x1124619872b0e5e 0x2254000845f09ea 0x2a1c4534007865a))) (q (q (w 0x1cac01385e311fa 0x142c619804f1942 0x21ec0c480d90002 0x1e44a87cd000e) (w 0x229c0c480010355 0x116422b87d6804b 0x227c2cf88e68093 0x4013860b0a16)) (q (w 0x1c45980250312 0x1aca003c8950f9a 0xaca012c307061e 0x65443388ab04ba) (w 0x225447d87370dba 0x10403580011096 0x1a340ca8715026a 0x212c22488fb0e6e)))) (q (q (q (w 0x1302013c001112a 0xd5c03281330096 0x65401380d5019e 0x23ec39b86dd0d1a) (w 0x22ac43388951096 0xd043f940278002 0x1f3400380268083 0xcd46348ab2800f)) (q (w 0x13d40c4844900ea 0x1c44a87cd0002 0x35c18f8e90804f 0x23845058aed17f6) (w 0x1cbc18382c30d5a 0x28ac06a87370e5a 0x22ac19a8a631566 0x182c0c4844900ea))) (q (q (w 0x1c00080271166 0x9e3e6889508d6 0x1f3443d81fd000d 0x142003c027112a) (w 0x982013c395106a 0x238423986230bce 0x182c3428683124a 0x1572025c68d03b2)) (q (w 0x5e42f3812d0792 0x2a1c239847702f6 0x26cc47e893d0c8e 0x13e2de87770efa) (w 0x14604981c904a9 0x24943a581a108e5 0x17e69087890f16 0x2d0a040c0110241)))))))) (q (q (q (q (q (q (w 0x4412440958022 0x3060088b5e815b 0x1072062c011085d 0x4408940d78022) (w 0x3ae00881d281cf 0x261a077c0110489 0x4411441058022 0x16e008805a8227)) (q (w 0xada08cc011040d 0x4417841218022 0x45e0088116825b 0x342008c011065d) (w 0xa2c1418775132a 0x14c36a82b306ba 0x23f401e847281a3 0xf63428683124a))) (q (q (w 0x144428c837d0d85 0xacc15e81c30daa 0x19403586630d36 0xc2406c813517de) (w 0x86010887a8267 0x53c0a580e30105 0x884041835481c7 0x82071c0e3022a)) (q (w 0x45600380218956 0x454003819b01c5 0x8442540e39096 0x212c00380df000e) (w 0x172401989668043 0xc0c06985e30e5a 0x2fb429280390612 0x142c02383410a7e)))) (q (q (q (w 0xe643d8033831e 0xe40038d810089 0x229c45588670002 0xa7a01cc8950042) (w 0x1160cc87ad0a16 0xe4003807d0501 0x3340c78040808f 0x11410884ab10f6)) (q (w 0x38c0238001000e 0x2a40a44041912a 0x1c0208045008e 0x46c44a80e30072) (w 0x99c4b34007800e 0xe649288e106f6 0x1c44a80bf0041 0x862248060800f))) (q (q (w 0x1efc43a88730312 0x16f428581628083 0x1f1444c80458312 0x142427f858e808f) (w 0x58c1c9838f0e62 0x10643b80408153 0x251a023ceab008d 0x11241c980d90312)) (q (w 0x1f1c01d806081a7 0x1224278844901a6 0x142c0c481628077 0x10401d804680c3) (w 0xc196864f0412 0x114422403b8952 0xa52023c0d90006 0x2e3c2ee86bf192a))))) (q (q (q (q (w 0x16844d9876118ae 0x1ee4023883c81a7 0x1e9201dc4a90076 0x1c3c55a8d2301ce) (w 0x824446839308ee 0x2104438890901b2 0xee254803b0f86 0x11cc00f808d193d)) (q (w 0x7c06587c6803f 0x11cc27885e708ae 0x24944d988fd0ec2 0x1cac39886dd0d1a) (w 0x14ac1c787370e5a 0x7e22481fb128e 0x443a844901ed 0x11e00384a90006))) (q (q (w 0x3640ca8ceb003d 0xcc3e3401f8892 0x11240fd801f0f92 0x11c30d80030912) (w 0x342023c0070002 0xf409a813300ca 0x223c44888570682 0x12a443880d90006)) (q (w 0x2f0201ec7c3001a 0xf41ca806b001a 0x12a443887c301b2 0x57c4c8804c807b) (w 0x1362de890d171e 0x19c44d9886d030e 0x11dc38987090dba 0x223c06c803d0726)))) (q (q (q (w 0x11c3e1889110e2 0x1c25480030002 0xee00380010076 0x21f201ec60b07d5) (w 0x11e3df887503c2 0x290c70c803919bd 0x26cc47e876102fa 0x142427f8393071e)) (q (w 0x33a4396872b0e62 0x11245318163128e 0x49c03040398b7a 0x2384239862308ae) (w 0x28ac3968307124a 0x182c06c844914c6 0x18600188a90312 0x7e41ad80510181))) (q (q (w 0x364022806080a3 0x1f1c0cb87ce808b 0x11c22481fb008a 0x1c00080030952) (w 0x654224808e808b 0x7a035c7bf10fa 0xec022401f952e 0x23f41a28e34808b)) (q (w 0x1d4c28887090cea 0x19456b408d80be 0x232047c3b70212 0x189c047805f0a32) (w 0x12c305804f06f6 0x32ec06c889110ae 0x182c027862680bf 0x1e92025c0d90096)))))) (q (q (w 0x167402f818500a2 0x210404e888d1976 0x13e0258301152e 0x11dc23983c7143d) (w 0x1e243c589250e96 0x1e941ad83371c6a 0x12c180804f089a 0x3642de8a971082)) (w 0x1f0c438888f112e 0x12a40018001008a 0x1dc03b000e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429167669),(1,2040039),(2,1139537709519003701),(3,16644759605),(4,14362550358),(5,15504023604),(6,10201079841),(7,4501469478079372582944),(8,8560140528398481260584),(9,71637304380335269904613428),(10,1139528367697231896),(11,680079281082277896),(12,9798992004),(14,76472970765273749857050711),(15,4665330571931672667032058734223385),(16,3911173669919891193888),(18,14610384314609596538926),(19,3394583759513026985989),(20,1657381294231265321),(21,7748766936429731063238551048724500),(22,12953264180),(23,562997786539630617),(24,1589839394717007908),(25,262474421747438423178908016693),(27,12617556020),(28,255044967938497743205030952980),(29,977399326840365096),(30,563006584780357657),(32,69521647297985479497646120),(33,136903425990740),(35,9298194957622343114836),(36,3911173661122858901573),(38,59489443444922575741871792802322776096),(41,15384998935372755279892),(42,4362502177),(43,16711688345),(44,3800484193329771479060),(45,574474002033391397287658618920),(46,1044926384022028328),(48,5111783745090972549112850087845913),(49,117110941712436),(51,4612122919274396909628),(52,1139547609352544390),(53,623985858476518332050149220405),(54,983027765271100899545273770025),(55,170158797557030816058875533770407606034452),(59,1139528367697166352),(60,1121518367436087502),(61,75263860487258571680022568),(62,84121834545192),(63,869289846107152517),(64,12685000756),(65,84122438541352),(66,227056063856678),(67,309518561423967999809823391788),(68,648593671881523241),(69,68725986992193),(72,1387177408666705940),(74,140750441808032),(76,117108256809055),(77,3133424859856048128360620292839980378762846233),(79,262470492037476332793661702193),(80,1121521665970479145),(81,1153027620298031144),(82,210014103380027),(83,563000536795193397),(84,480499307357605021184050223065528543739924),(85,37782843036627081600974901),(86,9445872497403912134830),(87,12751913012),(88,10268876852),(89,166075741785529244452582701966620921004073),(90,136903559790678),(91,56826007555014423200538760),(92,1657393387718156329),(93,25760148437664641482353572224914589721327816794144),(94,31058091872988832152401219494363735365369504915460),(95,6510092329),(96,12953575596),(97,4612172460519565484064),(98,9445872497404247769248),(99,53332152754201),(100,1657381293090267177),(105,2605551472811273794176778539834257739778904799393343668240),(107,127006546428054),(109,136353736556596),(110,75263565060069735512154153),(112,8322211925),(114,84122639949876),(115,17181450385),(116,10000425012),(117,125907034955828),(118,117107988783156),(119,12819341489),(120,125906698272808),(122,84122639835188),(123,463924094107779137),(124,117108257234996),(125,10000318516),(127,14295408692),(128,117107988668468),(130,1121518367771648213),(131,1860047125552488470),(134,84122707066932),(137,1153027620230922390),(139,106115556081704),(140,1031442525120921652),(144,1121518367436087445),(146,4612149942521160179737),(148,53329065615380),(149,1855536378629718081),(150,7969961830872345886852),(151,139104932773974),(155,118210251751476),(156,138548733771828),(157,136903627268137),(158,15089999660526313381934),(159,812186592452338919386493542404),(160,563003285574361113),(161,1860043277463117846),(170,202316649455657),(171,1711436586065633372),(173,8412152194057900466201),(174,13134644787066249322537),(179,102762605791365006471888902),(180,2515281265274554548472990662918166),(181,3800466164084902141972),(184,68726389743708),(186,16710893655),(190,1720571877149515823),(191,7748189985644872740520299889803308),(192,1035945022283628568),(197,106114751766568),(200,90170222338100),(210,6912983127),(211,99139887170230461785473032),(212,95118829191208),(215,562997786539687968),(216,29319919527918515213860884),(219,1612345298024521769),(222,4624765761187366648888423124213784),(224,127006546477231),(226,106114751782952),(227,7047151685448682307616),(229,90718635196456),(230,125905154768936),(232,193520556703769),(235,125905155432500),(238,520012603617721477036034394184955246100524),(239,1026911433608568873),(246,4612149942521629777961),(247,11745419304),(248,11208286248),(249,15503515688),(251,11363757328498583478292),(253,15435694147),(254,436895896656224281),(255,16644882646),(256,563006585048907817),(257,548888),(258,1261037034399776773),(263,124829560836991301821677618),(265,792724804889280552),(266,1044931881714614312),(267,797232803100098601),(268,136904835899432),(269,103366039732276),(270,128108608659496),(273,97867541938228),(277,454910295165706265),(278,103366039601204),(279,127005539639431),(280,463924093771841558),(284,202315508719661),(285,103365100077108),(286,1466420),(288,136904567357480),(289,16980090932),(294,12617809972),(296,1139547609352544404),(300,136355080077353),(301,37480500887745983003852825),(303,128108541542441),(305,15436669071),(306,16979632180),(308,118207634522244),(309,136903627317395),(310,127006344921128),(311,9335174023513095282876),(312,9187509991783575789620),(313,563006582968270886),(314,11007066164),(315,534855084482157969179645575193),(316,105563183808564),(323,37783433323410446352719904),(326,1139529467276443700),(328,136896043286552),(329,139101174267956),(332,227055258755097),(333,3854063909831749818401969207050272),(334,1860113646005968936),(336,1720571885203808359),(338,12617678900),(339,8486475169637701501078),(340,12751790132),(341,125906027847732),(343,1121522215726293032),(344,14295531572),(345,14906410421716555046944),(346,7969714099905276977204),(349,9298113859840010592280),(351,140754468642868),(352,210013633830977),(356,125904350126132),(359,16979796020),(360,10067542068),(361,684599925623136277),(362,1040457422299242536),(364,16980287540),(365,8449581681490282053765),(366,9187482970185946276036),(367,1860105407789449319),(373,11141300276),(375,15237983500611168821310),(377,16979746868),(378,1121514519010517044),(379,139104865665236),(380,125907034488884),(381,1031441424602669108),(383,616559429491437867761220231230),(392,3800466180029431488544),(393,19732669638263065950582961558456909933209207341064),(394,125904013918248),(395,138546787024920),(397,786519),(398,210015110283311),(401,9298118361792853803060),(402,12953559092),(403,14227914836),(412,1139537163924963430),(420,1153058409241411625),(421,118206560108584),(423,1753184),(431,1477237309136248839),(432,500916249230891888801879323561353275621420),(433,102769615554113014088409093),(436,1135033558256853079),(437,118210251923508),(444,1026875694917255192),(448,881516675039932465394288345092),(449,1121518367436087446),(450,1139547610224795689),(451,1004386286700077097),(469,990895282383364229),(476,3800466176182080241686),(481,549498534475718697),(486,562997787680620609),(502,562997786539589657),(511,463924093771915289),(520,227057540587607),(523,262463237744553761983627837444),(524,1044962118283944035),(567,14056914439506230026321),(606,1116971878934913049),(608,436899746087698440),(614,32039670540121858879045636),(625,262472305979671137239970709570),(632,876630),(654,83019638169665),(668,5839118344),(669,563006585048932437),(671,67076719607873),(674,1139547609352544409),(679,1589875678131183638),(681,9298280530967294255311),(683,111233277801860082050605073),(709,196819494412375),(714,68725986828341),(716,4612172463818771251236),(717,14056914439506230026281),(736,136903694745725),(743,23623114769),(748,111232096363470263503101960),(758,1603336999258464292),(775,563009331411771440),(796,563003285574426649),(813,1769950938648330244),(815,1787965337157812228),(817,1823994134176776196),(819,549490835948273696),(824,3547445),(826,37782953658532082238308398),(828,180877045629008),(831,479138177808791629520348145696749822427168),(835,14429642884),(838,3547417),(841,3350811),(854,3547433),(855,37783433305411993446514748),(857,1783483730447679532),(858,1661854653530554376),(859,1842030525603495980),(870,37480611406061045989883948),(878,3547457),(880,12751806599),(882,3318085),(889,1711436586065240109),(890,29319919505397767626555414),(895,27716673615),(904,4612100396326377136148),(906,29319845686869884097708052),(910,3514711),(927,3449189),(940,80273342496864),(944,3481969),(957,51177427936563469212387987541813526534),(970,138552828133500),(975,136349710737540),(981,193520556802135),(984,139102718173331),(990,563005482785480745),(1011,563009333357953084),(1013,76473782489599975722582164),(1019,562997787881906201),(1026,14295769140),(1064,180326148710470),(1074,175926222913561),(1078,11363577191111498047513),(1097,11363649245956354228265),(1114,843863),(1115,1139548160517644476),(1122,136903425425432),(1127,3416421),(1129,423386195876323335),(1134,3383639),(1136,3416445),(1138,37783433354953239219109968),(1140,37783433323428041827393568),(1145,1540282755446104086),(1146,1130524467246309524),(1148,563003285574426644),(1149,1585320401322909721),(1150,3383679),(1153,3121521),(1156,1157564209166024768),(1157,1157562001754161216),(1165,210023566458974),(1170,3416405),(1174,14508622630536774728990728),(1176,3514721),(1177,68916999956801416991490180),(1180,77380587377115861690359832),(1187,29319845709414273399390228),(1193,562997786539589664),(1194,4501500985682430394400),(1197,14647097636781151133702),(1203,262470492037476332793191841836),(1215,140754200223957),(1221,1139529467276443796),(1225,3416373),(1234,4058707070319363227680),(1235,227056064118871),(1241,3383655),(1242,2941285),(1246,1333091880732508185),(1248,4501442454832206561312),(1250,1819512527466643500),(1251,563010432869728304),(1257,4612149924927296110624),(1258,14094852755069543628822),(1261,8276169015705129729179693307510850),(1266,14610298737421724516418),(1279,3449175),(1285,3449161),(1286,3579091732649654616072),(1292,1477236209624621061),(1294,1540282755445891091),(1295,1612349146651058246),(1298,3449129),(1311,210013231112254),(1312,16644882519),(1320,208915598712924),(1325,1787965337627713540),(1326,1026926273861558336),(1329,193520556802080),(1333,3514697),(1337,1477224662940590105),(1350,10920927384338228887577),(1351,1035933473921753152),(1360,1531305793096949828),(1362,1010196854899879905402200621122),(1363,6913007703),(1369,3579082725450399875080),(1370,3481929),(1373,1585320401322582033),(1379,10330559516385485201430),(1403,4058770138308480204832),(1407,1261037034869563397),(1413,8117414164280642797713),(1415,187472101801992),(1420,136353871487108),(1422,8560320698774942154901),(1442,202317388111920),(1460,126458065182804),(1469,563009333223882800),(1489,684626311486185496),(1496,1720443784045273175),(1499,210015110225985),(1504,27808430103891370167140360),(1506,193520556818524),(1516,1139540462862303411),(1524,1116998822943662096),(1525,4612122919274463871008),(1533,1333091880732491801),(1541,25636356155),(1542,25636380731),(1547,195729983045699),(1550,208915598712892),(1562,7674638256168252850309),(1572,8412688192243149996164),(1592,14508622630536774728974344),(1598,210014103388219),(1605,1711436585125765173),(1626,140754200223897),(1627,1585320401456799761),(1629,563009333962178640),(1631,995364242964594748),(1638,1540298698834763798),(1642,139104932790465),(1652,4058720595962860273696),(1656,972865490711117959),(1659,9335178527112722612397),(1664,3800484194429753286741),(1668,972895731307823254),(1680,210015110357086),(1688,1531279404817883156),(1690,4612122917624860639254),(1697,193520556818449),(1719,140754200207513),(1722,4058770140507771895876),(1724,138553766576195),(1735,4612172460519766794272),(1736,6912868419),(1737,1657385141381111849),(1754,4612181467719021535264),(1766,1130524467044843668),(1768,1121515609998917656),(1771,1116990575264080004),(1773,12876304794493026664514),(1779,1657385141381210181),(1798,1067474069577007252),(1803,1477237308465479748),(1804,202317522141229),(1805,188022327492633),(1822,193520556802128),(1829,33249260383959851418828825),(1830,972895727750684808),(1858,106114818867350),(1861,11363487112520941248532),(1863,210013029638203),(1864,1783483730447704105),(1885,1603372184301789285),(1894,2535563671855448907461402672087084),(1897,864770299802419233),(1904,1044962122310992038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2651712 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x23f432f8c0d1d21 0x33a4260872b076e 0x33c224807514c6 0x21d4094818901aa) (w 0xc5b48877109e 0x9fc0f386b4808b 0x1143df404b8192 0x12a4027c1fd008b)) (q (w 0x14ac054894680a3 0x193c49c405f8892 0x16f430d805f0f72 0x1332046c0030f8e) (w 0xd4451f835f071e 0x282c1b1847708e6 0x1ab4492805311fa 0x1d9c3ae875b0ebe))) (q (q (w 0x1f24046828f0052 0x1f1c2de861b00be 0x11240fd80450006 0x31f474840298006) (w 0xd7c1ba895b066e 0x2e8c47e8a0b033a 0x33a4395872f04f6 0x16f43e484490a56)) (q (w 0x1ee4327832d1272 0xc3e3844903f6 0x12a402280510052 0xa43e480328053) (w 0x11240fd84a9008a 0xa600180510f8e 0xce3e781710f8d 0xa600180510052)))) (q (q (q (w 0x29411c845706c1 0x14c47e876108e6 0x1a143418689124a 0x3645e08135071e) (w 0x2c3c23b40458b7a 0x39c0c287a480a3 0x12c02288411212 0x223c11580750c36)) (q (w 0x215c25488710006 0x3a2c43680bc808b 0x19c44928ac7137a 0x1d9c3ae868d0d5a) (w 0x9c022828f1b26 0x21c406c889110ae 0xc44785bd0952 0x26cc50f8472808b))) (q (q (w 0xf1c3428683124a 0x39a029cbc1026a 0x11343d288411212 0x61c01487c3008a) (w 0x1d406c804500a6 0x16f425488710f86 0x1160018029111e 0x2ad4239804914e5)) (q (w 0x1443428689124a 0x7a4725404980ea 0x10fc23b8167078e 0x9452d8ac680a3) (w 0x1d4013804b0092 0x1c444488857111e 0x115c037402581b2 0x16f406c847300a2))))) (q (q (q (q (w 0x3482013c43f088a 0x1a3447e8ac702ee 0x14c01387130e12 0x16f40228897004a) (w 0x21c444780d900ea 0xa43e188571122 0x401d80030952 0x40c5634029800e)) (q (w 0x98c61a8c488077 0x1e40c187a90aa6 0x2aec082849f0242 0x24c413d84fb14c6) (w 0x167c3c08b7b11ca 0x112422f860b14a2 0xc43a88a91132 0x34241508382808b))) (q (q (w 0x1cac08189b311fa 0x6242248a630e2a 0x38640be82948093 0x196c2de86bb19d2) (w 0x26cc47e8761182e 0x1cc40328071119e 0x14ac559872d0e56 0x35406784490312)) (q (w 0x1240668483071a 0x11c22f8241008a 0x11e001834d19aa 0x3354001885f00c1) (w 0x40038029008e 0x62406c80388093 0x11c02484491af2 0xa41208cd50002)))) (q (q (q (w 0x6f43e74047800e 0x11c10187c90f8e 0x1c0018cd50482 0x1ec23f40478052) (w 0x262c27a812101fa 0x8642ff404988be 0x12432980450097 0x1224422801f10ea)) (q (w 0x90400340458006 0x48407e89328093 0x14e22f825109ea 0x1cac38a810305bd) (w 0x14c41e88fb032a 0x112400380010092 0x90412880408093 0x1140018049019a))) (q (q (w 0x11c00080070052 0x1c24069870e8083 0x34c40d88d75037e 0x29740c9852f00b2) (w 0x364400f80391086 0x7e06c84490b7a 0x122427880410482 0xa402380450006)) (q (w 0x210a01cc001000e 0x1aa020c84d0156 0x13c46c8804112fe 0x13c400f84890892) (w 0x12c32980030912 0x402280390ca6 0x7e0238029000e 0x11c01cc0f70f71)))))) (q (q (q (q (q (w 0xc00f87c70892 0x94200fc001000e 0x62413b4041819a 0x116027845f0892) (w 0xc3e38cd50071 0x11401980450892 0x1c0018001003e 0xcdc153401f8052)) (q (w 0x1a2019c00305fe 0x22344478033023e 0x223a019c0030482 0xb4c69840398006) (w 0x21b4026404590e2 0x1b7433889b3001a 0x223402287130e12 0xe4278884110e2))) (q (q (w 0xcc66a84890482 0xa400f80010f86 0x11bc65d400d800e 0xce2de859f14a2) (w 0x904001888f111a 0xa40038001112e 0xe0a006c00d003e 0x21041478017070e)) (q (w 0xe6001888f19aa 0xe0c09082db0d0d 0x1d6450581a6808b 0x34841c683a30f16) (w 0x4ec02284fb05ba 0xe4001888f112e 0x1c00f802900ea 0x5c1894039801a)))) (q (q (q (w 0x242c020828f18e2 0x22340dd8033112e 0xc42b8891111e 0xe412f85ff00ea) (w 0x3400f80290002 0x7c3e180070006 0xd440f4877a8073 0x4d44de8e8b067e)) (q (w 0x1a34356867105de 0xa3c03a87130e12 0x364c107875a8083 0x1442f585e30bce) (w 0xa3c00b804108e6 0x215c44885bd00ea 0x1a3401d82de802f 0x9401387130e12))) (q (q (w 0x5c4208cd5112e 0x2244447887105a6 0xa4000800310ae 0xe4003800d003e) (w 0x3400f87c2801b 0x5e0038545001b 0x26cc47e802b1131 0x1cb43958393124a)) (q (w 0x60c066852b128e 0x46c0218e4d029a 0x20c15784ad0006 0x400fc44904d6) (w 0x5e00b8007001a 0x5c329897f003d 0x1c00680570002 0x5343848aa0802f))))) (q (q (q (q (w 0x21c41c9811b05be 0x223401988970a8a 0xc0008017111e 0x9ac04182af095a) (w 0x38f200bc007001a 0x211408d82df0e56 0x112402b8003095a 0x374420401f817e)) (q (w 0xc02b801f111e 0x4003800d002e 0x1eb43958cb68003 0x1432880e7053a) (w 0x22245538505114e 0x16a003c7cd0002 0x3b842b982250b96 0x36299821d03e6))) (q (q (w 0x1e42580071129 0x222400bc0051481 0x19e4428401f8002 0x7fa012c3fd07ea) (w 0x31c44440278002 0x1b2014c7cd0002 0x1bcc64586b30a2e 0x238446e87650bb2)) (q (w 0x1bbc3768a6b0d5a 0xfe41fa83d70dee 0x444488ab07fa 0x4fc331402b8c16) (w 0xc7406789c50dca 0x4c410286f31816 0x1a344708ab50f1e 0x1c7c38b871b0e3a)))) (q (q (q (w 0x143425d810b1c36 0x182c235802b09c6 0x14dc2ac80750a72 0x219c45580011112) (w 0x3b3413f809a8067 0x264c04881f7010e 0x2b1a01cc0d90d0a 0xcc43d80390216)) (q (w 0x22ac43380270052 0x222400f88b30a72 0x1f3400380750002 0x162c4da815c804f) (w 0x135426e80b28053 0x1062019c60b0a0a 0x2a342a089db03c6 0x1ab446787610f1e))) (q (q (w 0x1c7c38b871b0e3a 0x12ec1e186b71c36 0xcc01584e30a1a 0xc1c1878029114e) (w 0x8ac0dd859f0f7a 0x14e4013889f04b2 0x1d400f88b30c16 0x1f344558867000e)) (q (w 0x2222003c0011112 0x386a00fc0010a2e 0x145c690878b13fe 0x376c270402788aa) (w 0x69401284b90a26 0x22ac4338aa70766 0x229c2de888901c2 0x444488b3000a))))))) (q (q (q (q (q (q (w 0x40178888800b 0x1600380050f9a 0x444480171165 0x1d6c6f38e16800f) (w 0x11143a789b314d6 0x963d58894802f 0x189c014c7811262 0x1c00088890c16)) (q (w 0x34425402b800a 0x27fc036402f8002 0xc743c8878b0d5a 0x1d429c896713ca) (w 0x22ac433801f005e 0x227c00088a71112 0x1c3e6830f060e 0x1d840ee401f8056))) (q (q (w 0x1ddc3bf88fd0dfe 0x219c00f859f02ae 0x182c00288891156 0xac18783070002) (w 0xa4311401f800e 0x4444860b0b4a 0x7e00f8007000a 0x1f3414c872b0049)) (q (w 0x4444801f000a 0x445a8888803f 0x1400380a7003e 0xe02002c0011112) (w 0x1ddc3be88dd0e7e 0x7e081892c800f 0x229c294829d0e55 0x44448aa70a0a)))) (q (q (q (w 0xcb41b740258892 0x1eb4176819f17d2 0x6d432f85570d66 0x117419b889f0046) (w 0x171444982c7058a 0x1d84479848f13aa 0x237447e81071416 0x1cbc39886ad0ce2)) (q (w 0x14a41da87370e56 0x22ac43385050dea 0x444488b3000a 0x8e42580250892) (w 0x24c453879f01ad 0x13d41d58173154e 0x6343d680f3065a 0x212c00280230306))) (q (q (w 0x445982f71112 0x7141b380ac8047 0x66c425402586da 0x1c60e4029800a) (w 0x22ac00d82d5113e 0x1e7c0518112800f 0x229c43d80070336 0x182c55386510d5e)) (q (w 0x222430d80050a0a 0x212c01184490002 0x23746668626800f 0x2f14396872b11c2) (w 0x1bcc48180b88037 0x1cac47e817e8057 0x1eb44e385cf0b8a 0x66c04a80e704f6))))) (q (q (q (q (w 0x6c033802b09ba 0x219c32885050c16 0x222430d80051156 0x8c42584490002) (w 0x32fc0b94007800e 0x1eb412780b68037 0x60c0c6863f0106 0x14a42f982b909a2)) (q (w 0xb9c195818b178a 0xa740f980d70e56 0x40c2248aa7114e 0x222400288b30a0a) (w 0x8e003884b0002 0xae0008aa71111 0xcdc44f859f0fcd 0xac453826d001a))) (q (q (w 0x222401185070002 0x1c081884b0002 0x1eb40798b0a8047 0x1e3c1b289311a86) (w 0x19045ec891b05ca 0xcac04c85b119ee 0x740ef80b68057 0x1eb45f4818300fe)) (q (w 0x22240028d430a52 0x89c00082f70892 0x55420b401d8656 0x282c3b08c0b1432) (w 0x1cac397873111fa 0x227c0878111003a 0x26445588670056 0x35c11a800505ee)))) (q (q (q (w 0x44448aa7114e 0x417b84f50206 0x8c003884b1166 0xcdc123801a803b) (w 0x3cc0898329012a 0x229c43d80d70336 0x14143058aa70d5e 0x444480050ca2)) (q (w 0x212c00e861b0892 0x1b32003c0070206 0x1884019401b8472 0xd46e687ea803b) (w 0x375a011c17305aa 0x3cc3f580230be6 0xdca011c1f305ee 0x60c01186510146))) (q (q (w 0x1cac3d5852909a2 0x2a9c453800d053a 0x222428283010892 0x4003884b000a) (w 0x2245ec822e801b 0x51c70680970126 0x85a011c17301ae 0x12141b785f90382)) (q (w 0xeac04b80350182 0x3cc0b980230f3e 0x212c00284d10052 0x229c00680070602) (w 0x222445982f7154e 0x55400d40238002 0x1cc447e87611d1e 0x22ac01187ab0e56)))))) (q (q (q (q (q (w 0x342248505000e 0x270200dc0011112 0x63419b8539003a 0x66c3d6837300e6) (w 0xc1c187865101ce 0x219c00d861b0c16 0xc0442580051156 0x44448505000e)) (q (w 0xa740954005801a 0x2a9c45384490a0a 0x1405f80079112 0x222a002c8950002) (w 0x1f02006c00306d2 0x4bc445401b8012 0x7442a78370803b 0x31428280250216))) (q (q (w 0x112419684f50c9e 0x223c4548291108a 0x72011c01d0006 0x2102011c023116a) (w 0x8c0024025951e 0x62411840238002 0xce443888c50216 0x384001802310fa)) (q (w 0x8e0008005003a 0xc44780c70521 0x140118001003a 0x193c13783488053) (w 0xae001832d09ea 0x740158aa7112d 0xa400280230002 0x1400e8003004a)))) (q (q (q (w 0x32dc03b40238002 0x14144d380e70e56 0xa600183390c9e 0x21f4438883d118a) (w 0x1400e80e10046 0x2bfc33140238002 0x1a3446e82b3143a 0x14a439b872b0dba)) (q (w 0x11240ca850511a6 0xae00188a310be 0x1ec4041851d0299 0xac3e38181095e) (w 0xae001888f1152 0x8c0158aa702e9 0xae0008005003a 0xac00080bf069d))) (q (q (w 0x19fc292402b8046 0x50c0b4872b08b6 0x213c43b83b90a0a 0x38443e80030672) (w 0x6540008005003a 0xac43880230216 0x4002801d01c2 0x21f402180148047)) (q (w 0x14000801d01c2 0xf400ac02b0046 0x400280031106 0x8e000887f0892) (w 0x23f4379831d02fd 0x34d4396872b11c2 0x42c0c4814103a2 0x223c22485050c16))))) (q (q (q (q (w 0x14001885f1146 0x8c45a80150046 0x165455382908047 0xd3c00a801b000a) (w 0x3a000c0010046 0xfc00c40058a12 0x175c21f809e801f 0xae474240158baa)) (q (w 0x13745524023823a 0xbe08d82d08057 0xce0008655057d 0xd60008243116d) (w 0x9c201cc001059d 0x4e201dc001095e 0x3c201ec0010072 0x4402403f8486))) (q (q (w 0x10e09d812c8083 0x12a4120823d05ea 0xafa022c0011166 0xcc02240478002) (w 0xcc254828c8067 0xce000804508be 0x414981d70231 0xfa019c0450066)) (q (w 0x116459803f8002 0x262c01a8013090d 0x427a80ff0486 0x427a80ff11ea) (w 0xcc01e88b3096a 0x440f883228027 0x73411e80f1062a 0xffc00980010432)))) (q (q (q (w 0xc4548033003a 0x4c01e87cf112e 0xc55387c68027 0xd600082d88067) (w 0x3e401740138026 0x3bc370402f8002 0xf60f8821500ba 0x12600080ff0629)) (q (w 0x4f2025c50b0ccd 0xac18286930176 0x14fc02584dd09aa 0x22ac305850b0682) (w 0x229c305800510ce 0x225400980550016 0x1600080db0002 0x374400d80430481))) (q (q (w 0x1411e82fb08d6 0x8f4021402b8002 0x1704009404b8002 0x7a009c34d000a) (w 0x9d400fc2790366 0x220c147816b019a 0xd3402a80130952 0x12400280750006)) (q (w 0x20fa009c0010056 0x124025802b900a 0x4c002823d05f6 0x12a4015404b8002) (w 0x400280130096 0x1401d80330027 0xac407f801e8057 0xac03a828f0002)))))))) (q (q (q (q (q (q (w 0x4024834d00aa 0x20140018a8e803f 0x40028013003e 0x8f425480428027) (w 0x4c43f401f8002 0x8f417d8049003e 0x4c0ba8001000a 0x3c0b34005800a)) (q (w 0x406680f501ca 0x33c415a8018801f 0x3b4c00080b10332 0x401684ad04d6) (w 0x7e070801c8027 0x86a015c0010649 0x411140338002 0x10e000822c8077))) (q (q (w 0x3fa024c0010475 0x4076404b8002 0x13e0008100809b 0x90a028c0010479) (w 0x412640538002 0x166000826480af 0x9d202dc0010101 0x401b405d8002)) (q (w 0x17e00080ae806f 0x56a030c0010549 0x415440658002 0x1a600082aa80cf) (w 0xb22035c0010561 0x4168406d8002 0x1c600082f280df 0x9e2039c00101d5)))) (q (q (q (w 0x400540778002 0x1e600082ea8017 0x18a03dc001062d 0x408640638002) (w 0x20600080e880ff 0x3ea041c0010161 0x409b40878002 0x23600081cc8113)) (q (w 0x72a016c0010059 0x402a408f8002 0x24600081a880ab 0x3c2049c0010321) (w 0x418a40958002 0x266000834a812f 0xbd204dc001022d 0x41bc409d8002))) (q (q (w 0x28e00082f8813f 0x10a000c00106d5 0x7c17b40a5819a 0x2d444440a78f2a) (w 0x440f7805a8153 0x23402880450432 0x24c00c4045812a 0x6202dc08d00da)) (q (w 0x25c02880690102 0x20201ec03d0103 0x1443d40818132 0x5c33a80148127) (w 0x144c286833f0676 0x16f413985670eb6 0x10440d281e30a5a 0x8640088b1d0766))))) (q (q (q (q (w 0x21bc01f887d0126 0x1443b884f10ea 0x254046800b00a2 0x84a008c081012e) (w 0x1f40f8829b01de 0x254180808d00b6 0x222400588a700aa 0x9c00840158102)) (q (w 0x222400588a7008a 0x4600a87cd0102 0x4400ac2190079 0x212a008c095011a) (w 0x5400880950056 0x1f0a008c08d012a 0x8fc5fd40158072 0x2d142ee83f712ce))) (q (q (w 0x26cc5128761036e 0x178430886130a32 0x269436986d70db2 0xa3c1a0886512aa) (w 0x20c03b40178b7a 0x9e1a6806d0f3e 0x4401380170f99 0x219c24484f100aa)) (q (w 0x1f1a013c00b114e 0x4400583110072 0x5600a850b00aa 0x1f1c3e1850b03d9) (w 0x441a68653196a 0x5403d80270016 0x9e05f8010802b 0x9c42b8017111d)))) (q (q (q (w 0x122427880550016 0x1e5200ac0150022 0x9e00a800505ee 0x6bc18080830085) (w 0x6c3e6805500a2 0x3a01cc027002a 0x10c45187c71d9a 0x9f41d983af124a)) (q (w 0x1e24180830d060a 0x2edc0d78953079a 0x80c02a800b00a2 0x6c07084550022) (w 0xe400288c5002a 0x1fdc00a8888801f 0x3c002802710f6 0x21d4160886e8037))) (q (q (w 0x23f400a800b000a 0x3c14788650da6 0xfb405440278022 0xa3c013801f13a6) (w 0x3c00a80550682 0x212a007c01b0022 0x563e6800f005a 0x1cc02f80691631)) (q (w 0x3c028884b1112 0x29c31c88948037 0x122400a800510f6 0x4c0e340158036) (w 0x3c00a87b90002 0x2bdc1fd825a8003 0x1d40c48a0d1b6a 0x14dc28584490002)))))) (q (q (q (q (q (w 0x16f40088005107a 0x2104005800f108a 0x92000c00f107e 0x600780010016) (w 0x403980670145 0x13c047803a8003 0x640268076800b 0x19404c80051632)) (q (w 0x14443d802f0f9a 0x1644a88890002 0x2e08d808300fd 0x3e03880590031) (w 0x2faa008c00b0f99 0x22cc1a0850b09b6 0x19404c8055001e 0x1442588950022))) (q (q (w 0x62002c8890002 0x264048808f0046 0x4404380488023 0x2254032802b0132) (w 0x1401687cd1112 0x23c13440058002 0x264043805d00de 0x1f040ca80208023)) (q (w 0x240548881110a 0x4e0008011107e 0x4e009801110fd 0x1d744678ebb00c5) (w 0x14ec43784490baa 0x220443f85bd0b3e 0x4c008801d0152 0x4b2008c001000a)))) (q (q (q (w 0x4e2548051013a 0x17b200ac08b1189 0xcdc0f180850e76 0x1a1c03381b300f2) (w 0x14c02c800f0066 0x4c3df853b00f6 0x1f1c29780510276 0x14001800b0f8a)) (q (w 0x4403280010022 0x41c2400b8002 0x4e00080a0801f 0x15400980170f85) (w 0x223c44888570022 0x4e00280030016 0x2240d983370b31 0x3074180803700ae))) (q (q (w 0x3c44b859f0b36 0x223c2de80131082 0x14001800b111a 0x1f02002c0010022) (w 0x21fc008800900ca 0xa42002c001000a 0x136c00a88431a02 0x260008505118a)) (q (w 0x22ca005c001113d 0x38443d8655008e 0x1c425400f800a 0x271a003c0050912) (w 0x183c4b385c30882 0xa3c47480c3050e 0x219c455884b00aa 0x1c005859f0786))))) (q (q (q (q (w 0x3c30580050a0a 0xc5538898800f 0xd4006400f8002 0x3600380050912) (w 0xc5538d6f0f8d 0x14a418080308023 0x1ac22480430366 0x2a3c0ca804b00a2)) (q (w 0x440018505001e 0x14006861b0ca6 0x2a9c193400d800e 0x142448007003e) (w 0x48c259400f801a 0x1424486030012 0x186c329800d000e 0x260208007801e))) (q (q (w 0x1e543df802910f5 0xb4002848901c2 0xa42006c009000e 0x1ddc47e87cd1762) (w 0xd3404f82bb14a2 0x3e000861b005a 0x21ec6c780e70979 0x1414328800b0b3e)) (q (w 0x24006800f0c36 0x2262005c005000e 0x60008873024a 0x182008caa70009) (w 0xc9c47c809b019a 0x1c004800d0022 0xac0524011800a 0x80419388f900a2)))) (q (w 0x2c00180010022 0x1c004800d001e 0x12000c0050a0a 0x10636) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h60 h63 h64 h78 h91 h92 h100 h112 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2651712 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u60 60),(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1932 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z179,Z4125,Z179,Z179⟩,Z1190,(R Z2166 u122 122),Z3417⟩,⟨Z505,Z1500,(R u15 Z2386 15),Z3668⟩,⟨(R u15 Z749 15),(R u37 (R u1 Z1677 1) 37),Z2688,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4035,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1053 21),(R u37 Z1972 37),Z3178⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4146,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1222,(R Z2219 u123 123),Z3505⟩,⟨(R Z560 u79 79),(R u78 Z1536 78),(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨Z830,Z1757,(R u56 Z2765 56),Z3907⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4070 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u56 Z2019 56),(R Z3210 u122 122)⟩,⟨(R u65 Z437 65),Z1296,Z2299,Z3563⟩,⟨Z604,(R u63 (R u15 Z1563 15) 63),(R (R Z2563 u52 52) u58 58),Z3780⟩,⟨Z903,Z1811,(R u56 Z2813 56),Z3930⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3323⟩,⟨(R Z484 u14 14),(R u91 Z1384 91),Z2350,Z3632⟩,⟨(R u78 Z710 78),Z1636,(R Z2617 u52 52),Z3829⟩,⟨Z934,(R u101 Z1890 101),(R u57 Z2923 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),Z3105⟩,⟨⟨(R Z190 u100 100),(R Z4130 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u56 Z1195 56),Z2170,Z3436⟩,⟨(R u15 Z517 15),Z1511,(R u63 Z2390 63),Z3707⟩,⟨(R u15 Z784 15),(R u101 (R u65 Z1703 65) 101),(R (R Z2699 u100 100) u120 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4040,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1986 101),Z3186⟩,⟨⟨Z391,Z4152,Z391,Z391⟩,(R Z1232 u120 120),Z2252,Z3512⟩,⟨Z570,(R u78 Z1540 78),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1761 u100 100),Z2770,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u56 (R u36 Z2028 36) 56),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2313 101),Z3569⟩,⟨Z613,(R u91 Z1584 91),Z2580,Z3786⟩,⟨Z922,(R u36 Z1822 36),(R u63 Z2824 63),Z3934⟩⟩,⟨⟨⟨Z155,(R Z4098 u60 60),Z155,Z155⟩,(R u85 Z1156 85),Z2112,Z3331⟩,⟨(R u78 Z491 78),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2354 u14 14),Z3645⟩,⟨(R u78 Z718 78),Z1647,Z2624,Z3833⟩,⟨Z946,(R u101 Z1895 101),(R u57 Z2927 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1034,(R u101 Z1941 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z285,(R Z4135 u112 112),Z285,Z285⟩,(R u56 Z1201 56),(R (R Z2194 u44 44) u59 59),Z3446⟩,⟨(R u15 Z530 15),(R Z1521 u14 14),(R u63 (R u15 Z2398 15) 63),Z3713⟩,⟨Z794,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),Z3193⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2270 u100 100) u112 112),Z3519⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,Z2511,Z3761⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1771 36),Z2797,Z3920⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4082,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨Z463,(R (R Z1336 u92 92) u122 122),Z2329,Z3613⟩,⟨(R Z617 u92 92),Z1609,(R Z2589 u122 122),Z3792⟩,⟨Z926,(R (R u36 Z1840 36) u44 44),(R u56 Z2863 56),Z3981⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4115 u112 112),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1166 85),(R (R Z2138 u44 44) u58 58),Z3339⟩,⟨(R u78 Z497 78),(R u21 Z1455 21),Z2372,Z3654⟩,⟨(R u78 Z722 78),(R Z1654 u92 92),(R Z2641 u123 123),Z3861⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4028,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R u37 Z1962 37),(R Z3155 u127 127)⟩,⟨⟨(R u78 Z293 78),Z4141,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1214,Z2200,Z3491⟩,⟨Z547,(R u78 Z1529 78),(R u63 (R u15 Z2402 15) 63),Z3719⟩,⟨(R u78 Z814 78),Z1729,(R u101 (R u85 Z2745 85) 101),Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R Z3205 u122 122)⟩,⟨(R u1 Z408 1),(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3545⟩,⟨Z596,(R u15 Z1556 15),Z2547,Z3774⟩,⟨Z897,Z1782,(R Z2803 u120 120),Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4086 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3318⟩,⟨Z475,(R (R Z1340 u92 92) u122 122),Z2340,Z3617⟩,⟨(R u78 Z651 78),(R Z1630 u64 64),Z2594,Z3823⟩,⟨Z930,(R u37 Z1875 37),(R u56 (R Z2882 u52 52) 56),Z3987⟩⟩,⟨⟨⟨Z172,Z4119,Z172,Z172⟩,(R u85 Z1171 85),Z2145,Z3384⟩,⟨Z501,(R u85 Z1487 85),(R Z2376 u112 112),Z3661⟩,⟨(R u15 Z734 15),(R Z1658 u92 92),(R Z2646 u123 123),Z3874⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),(R u121 Z2944 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4013,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1010 u28 28),(R u101 Z1933 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z181,Z4126,Z181,Z181⟩,(R u56 Z1191 56),(R Z2167 u122 122),Z3432⟩,⟨Z512,Z1501,Z2387,Z3670⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u100 100) u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z359,Z4148,Z359,Z359⟩,Z1225,(R Z2220 u123 123),Z3508⟩,⟨Z565,Z1537,(R Z2457 u44 44),Z3742⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,(R u56 Z2766 56),Z3908⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1103 85),(R u36 Z2022 36),(R u63 Z3231 63)⟩,⟨(R u65 Z441 65),Z1305,(R u101 Z2304 101),Z3564⟩,⟨Z606,(R u63 (R u15 Z1569 15) 63),(R (R Z2565 u52 52) u58 58),Z3782⟩,⟨Z906,(R Z1813 u100 100),(R u63 (R u56 Z2814 56) 63),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z3325⟩,⟨(R u78 Z486 78),(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2351 u14 14),Z3635⟩,⟨(R u78 Z711 78),Z1641,(R (R Z2618 u52 52) u59 59),Z3830⟩,⟨Z936,(R u101 Z1891 101),(R u57 Z2924 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z191 u100 100),Z4131,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u56 Z1197 56),Z2188,Z3437⟩,⟨(R u15 Z519 15),Z1513,(R u63 (R u15 Z2392 15) 63),Z3708⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1704 65) 101),Z2700,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4041 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1987 101),Z3187⟩,⟨⟨Z396,(R Z4156 u60 60),Z396,Z396⟩,Z1235,Z2253,Z3514⟩,⟨Z576,Z1541,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1762 u100 100),Z2771,Z3913⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4076 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u36 Z2029 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z455,(R Z1313 u58 58),(R u101 Z2317 101),Z3570⟩,⟨(R Z614 u92 92),(R (R Z1603 u79 79) u127 127),Z2583,Z3787⟩,⟨Z923,(R u36 Z1825 36),Z2851,Z3935⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4099,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1157 85),Z2117,Z3333⟩,⟨(R u78 Z492 78),(R (R u91 Z1393 91) u123 123),(R Z2355 u14 14),Z3649⟩,⟨(R u78 Z719 78),Z1648,Z2630,Z3835⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),(R u57 Z2928 57),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4025 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),Z1958,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u78 Z287 78),(R Z4136 u112 112),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u56 Z1202 56),(R (R Z2195 u44 44) u59 59),Z3449⟩,⟨(R u91 Z541 91),(R Z1524 u14 14),(R u63 Z2399 63),Z3715⟩,⟨Z795,(R u36 Z1726 36),(R u37 (R u21 Z2720 21) 37),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3198⟩,⟨⟨Z403,(R Z4165 u60 60),Z403,Z403⟩,(R u121 Z1268 121),(R (R Z2271 u100 100) u112 112),Z3521⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1545 78),(R u121 Z2516 121),Z3762⟩,⟨Z883,(R u36 Z1773 36),Z2798,Z3921⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),Z2064,(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨Z469,(R (R Z1337 u92 92) u122 122),Z2330,Z3614⟩,⟨Z618,(R Z1627 u28 28),(R Z2591 u122 122),Z3810⟩,⟨Z927,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2875 56),Z3982⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4116,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1167 85),(R (R Z2140 u44 44) u58 58),Z3341⟩,⟨(R u78 Z498 78),(R u85 Z1475 85),(R u78 Z2373 78),Z3656⟩,⟨(R u78 Z723 78),(R Z1655 u92 92),(R Z2642 u123 123),Z3866⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),(R u121 Z2941 121),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4029,Z35,Z35⟩,(R Z1040 u92 92),(R u37 Z1969 37),Z3158⟩,⟨⟨(R Z296 u69 69),Z4142,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1216,Z2205,Z3495⟩,⟨(R u91 Z548 91),Z1530,(R (R (R Z2432 u79 79) u112 112) u127 127),Z3721⟩,⟨(R u78 Z815 78),Z1732,(R u101 (R u85 Z2746 85) 101),Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),Z2011,(R Z3206 u122 122)⟩,⟨(R u1 Z417 1),Z1288,(R u37 Z2281 37),Z3546⟩,⟨Z598,(R u63 Z1557 63),Z2551,Z3775⟩,⟨Z898,Z1791,Z2806,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u57 Z2076 57),Z3319⟩,⟨Z479,(R u91 Z1378 91),Z2341,Z3618⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1631 u28 28) u64 64),Z2613,Z3826⟩,⟨Z931,(R u37 Z1879 37),(R (R u56 Z2883 56) u64 64),Z3988⟩⟩,⟨⟨⟨Z173,(R Z4121 u60 60),Z173,Z173⟩,Z1182,Z2152,Z3390⟩,⟨(R u78 Z502 78),(R u85 Z1488 85),Z2382,Z3663⟩,⟨(R u15 Z743 15),Z1659,Z2675,Z3875⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z184,Z4127,Z184,Z184⟩,(R u56 Z1192 56),(R Z2168 u122 122),Z3433⟩,⟨(R u15 Z513 15),Z1504,(R u63 Z2388 63),Z3680⟩,⟨(R u15 Z782 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2696 u100 100) u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z1983,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z360,Z4149,Z360,Z360⟩,(R Z1230 u120 120),(R Z2221 u123 123),Z3509⟩,⟨Z566,(R u78 Z1538 78),(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1759 u100 100),(R u56 Z2767 56),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1104 85),(R u56 (R u36 Z2023 36) 56),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u65 Z443 65),(R (R Z1310 u28 28) u58 58),(R u101 Z2310 101),Z3566⟩,⟨Z609,(R u63 (R u15 Z1573 15) 63),(R Z2566 u58 58),Z3783⟩,⟨Z920,(R Z1814 u100 100),(R u63 (R u56 Z2815 56) 63),Z3932⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4094,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z3327⟩,⟨Z488,(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2352 u14 14),Z3639⟩,⟨(R u78 Z712 78),Z1642,(R (R Z2619 u52 52) u59 59),Z3831⟩,⟨Z942,(R u101 Z1892 101),(R u57 Z2925 57),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,(R u101 Z1938 101),(R u57 Z3111 57)⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4133 u112 112),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1199,(R (R Z2191 u44 44) u59 59),Z3439⟩,⟨Z521,Z1515,(R u63 Z2394 63),Z3710⟩,⟨(R u15 Z786 15),Z1712,(R u37 (R u21 Z2710 21) 37),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1988 101),Z3188⟩,⟨⟨Z400,(R Z4157 u60 60),Z400,Z400⟩,(R u57 Z1242 57),Z2259,Z3515⟩,⟨(R Z587 u44 44),(R u78 Z1542 78),Z2488,Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2778,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u56 (R u36 Z2030 36) 56),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z459,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3598⟩,⟨(R Z615 u92 92),Z1606,Z2586,Z3789⟩,⟨Z924,(R u36 Z1831 36),(R (R Z2856 u120 120) u127 127),(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4100,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1158 85),Z2124,Z3335⟩,⟨Z495,Z1447,Z2361,Z3652⟩,⟨(R u78 Z720 78),Z1652,Z2636,Z3840⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1037 u92 92),(R u37 Z1959 37),(R u121 Z3137 121)⟩,⟨⟨(R u78 Z288 78),(R (R Z4138 u60 60) u112 112),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1203,(R Z2196 u59 59),Z3460⟩,⟨Z542,(R Z1525 u14 14),(R u15 Z2400 15),Z3716⟩,⟨Z796,(R u36 Z1727 36),(R u101 (R u85 Z2736 85) 101),Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4047 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1998 101),Z3199⟩,⟨Z404,(R u121 Z1271 121),(R (R Z2274 u100 100) u112 112),Z3524⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1546 78),Z2537,Z3763⟩,⟨Z894,(R u36 Z1774 36),Z2799,Z3922⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u57 Z2067 57),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨Z473,(R (R Z1338 u92 92) u122 122),Z2332,Z3615⟩,⟨(R (R Z643 u5 5) u14 14),(R (R Z1628 u28 28) u64 64),(R Z2592 u122 122),Z3816⟩,⟨Z928,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3983⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4117,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1168 85),(R (R Z2141 u44 44) u58 58),Z3359⟩,⟨Z499,(R u85 Z1481 85),(R u78 Z2374 78),Z3658⟩,⟨(R u15 Z730 15),Z1656,(R Z2644 u123 123),Z3868⟩,⟨Z972,(R u37 Z1907 37),(R u121 Z2942 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4031 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R u37 Z1970 37),Z3166⟩,⟨⟨(R u15 Z308 15),Z4143,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1219,Z2211,Z3500⟩,⟨(R u91 Z554 91),(R u78 Z1532 78),Z2437,Z3722⟩,⟨(R u78 Z817 78),Z1737,Z2753,Z3903⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,(R u21 Z1081 21),(R u36 Z2016 36),(R Z3207 u122 122)⟩,⟨(R u1 Z421 1),Z1293,(R u37 Z2284 37),Z3547⟩,⟨Z600,(R u15 Z1561 15),Z2560,Z3776⟩,⟨Z899,Z1808,(R u63 (R u56 Z2811 56) 63),Z3927⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1132 21),(R u57 Z2080 57),Z3321⟩,⟨(R Z480 u14 14),(R u91 Z1379 91),Z2343,Z3619⟩,⟨(R u78 Z708 78),(R (R Z1632 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3827⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3989⟩⟩,⟨⟨⟨Z175,Z4122,Z175,Z175⟩,Z1187,Z2156,Z3399⟩,⟨(R u78 Z503 78),(R u85 Z1490 85),Z2383,Z3665⟩,⟨(R u15 Z747 15),(R u37 (R u1 Z1666 1) 37),Z2677,Z3876⟩,⟨Z985,(R u37 Z1913 37),Z3095,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R Z189 u100 100),Z4128,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1193,(R Z2169 u122 122),Z3434⟩,⟨Z516,Z1507,(R u15 Z2389 15),Z3684⟩,⟨(R u15 Z783 15),(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u100 100) u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1985 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z379,(R Z4151 u60 60),Z379,Z379⟩,(R Z1231 u120 120),(R Z2222 u123 123),Z3510⟩,⟨Z567,Z1539,(R Z2459 u64 64),Z3747⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u100 100),(R u56 Z2768 56),Z3910⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4073,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1105 85),(R u56 Z2025 56),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u65 Z447 65),(R (R Z1311 u28 28) u58 58),(R u101 Z2311 101),Z3568⟩,⟨(R Z612 u92 92),(R u91 Z1580 91),(R (R Z2567 u52 52) u58 58),Z3784⟩,⟨Z921,(R u36 Z1819 36),(R u63 Z2823 63),Z3933⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4097 u60 60),(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1145 21),(R u121 Z2106 121),Z3328⟩,⟨Z489,(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2353 u14 14),Z3644⟩,⟨(R u78 Z713 78),Z1646,(R Z2620 u59 59),Z3832⟩,⟨Z943,(R u101 Z1894 101),(R u57 Z2926 57),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u101 Z1939 101),(R u57 Z3112 57)⟩,⟨⟨(R u78 Z284 78),(R Z4134 u112 112),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u56 Z1200 56),(R (R Z2193 u44 44) u59 59),Z3445⟩,⟨(R u15 Z525 15),Z1518,(R u15 Z2395 15),Z3712⟩,⟨(R u15 Z787 15),(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),Z3192⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,(R u57 Z1245 57),Z2265,Z3517⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1543 78),(R u57 Z2490 57),Z3760⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1770 36),Z2796,Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u56 Z2031 56),Z3303⟩,⟨Z462,Z1331,(R u101 Z2322 101),Z3604⟩,⟨(R Z616 u92 92),Z1608,(R Z2588 u122 122),Z3791⟩,⟨Z925,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2862 56),Z3938⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,(R u85 Z1159 85),Z2135,Z3337⟩,⟨(R u78 Z496 78),(R u21 Z1449 21),(R u78 Z2365 78),Z3653⟩,⟨(R u78 Z721 78),(R Z1653 u92 92),Z2639,Z3854⟩,⟨(R u91 Z967 91),(R u101 Z1901 101),(R u121 Z2939 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨⟨(R u78 Z290 78),(R Z4139 u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1213,Z2198,Z3467⟩,⟨(R u91 Z546 91),Z1527,(R u63 (R u15 Z2401 15) 63),Z3718⟩,⟨Z797,(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1999 101),Z3200⟩,⟨Z405,(R u121 (R u91 Z1274 91) 121),Z2276,Z3525⟩,⟨Z595,Z1553,Z2541,Z3764⟩,⟨Z896,(R u36 Z1775 36),(R Z2802 u120 120),Z3923⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4085 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u57 Z2070 57),Z3317⟩,⟨Z474,(R Z1339 u122 122),Z2335,Z3616⟩,⟨(R u78 Z650 78),(R (R Z1629 u28 28) u64 64),(R Z2593 u122 122),Z3817⟩,⟨Z929,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3984⟩⟩,⟨⟨⟨Z162,Z4118,Z162,Z162⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),Z3375⟩,⟨Z500,(R u85 Z1482 85),(R u78 Z2375 78),Z3660⟩,⟨(R u15 Z731 15),(R Z1657 u92 92),(R Z2645 u123 123),Z3873⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),(R u121 Z2943 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1044 21),(R u37 Z1971 37),Z3168⟩,⟨⟨(R Z323 u5 5),(R Z4145 u60 60),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1220,(R Z2217 u123 123),Z3501⟩,⟨(R u91 Z558 91),Z1533,Z2439,Z3724⟩,⟨Z820,Z1755,(R u56 Z2764 56),Z3905⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,(R u21 Z1083 21),(R u56 (R u36 Z2017 36) 56),(R Z3209 u122 122)⟩,⟨(R u65 Z434 65),Z1294,(R u37 Z2285 37),Z3550⟩,⟨Z602,(R u63 Z1562 63),(R (R Z2562 u52 52) u58 58),Z3778⟩,⟨Z901,Z1810,(R u56 Z2812 56),Z3929⟩⟩,⟨⟨⟨Z139,Z4089,Z139,Z139⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3322⟩,⟨(R Z481 u14 14),(R u91 Z1381 91),Z2346,Z3620⟩,⟨(R u78 Z709 78),Z1634,(R (R Z2616 u52 52) u59 59),Z3828⟩,⟨Z933,(R u101 Z1889 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3990⟩⟩,⟨⟨⟨Z178,(R Z4124 u112 112),Z178,Z178⟩,(R u56 Z1189 56),(R Z2164 u122 122),Z3412⟩,⟨(R u78 Z504 78),(R u85 Z1493 85),(R u63 Z2385 63),Z3666⟩,⟨(R u15 Z748 15),(R u37 (R u1 Z1672 1) 37),Z2682,Z3877⟩,⟨Z989,(R u37 Z1915 37),(R (R Z3099 u122 122) u123 123),(R Z4011 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
