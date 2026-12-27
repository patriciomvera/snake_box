import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2751786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (lf 1532077) (lf 14027448463) (lf 1076488969238724782)) (node (node (lf 11342585993) (lf 17046683683) (lf 11342585993) (lf 11342585993)) (lf 483379) (lf 8255135771) (lf 1720444884831944766)) (node (node (lf 12416376969) (lf 126458870415456) (lf 12416376969) (lf 12416376969)) (lf 139100906021021) (lf 140202833862871) (lf 3211559)) (node (lf 1368227) (lf 14430036103) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 15101206733) (lf 679987)) (node (node (lf 9731956871) (lf 13087703092) (lf 9731956871) (lf 9731956871)) (lf 846777897163571364) (lf 53332555767885) (lf 141304358969569)) (node (node (lf 14698373275) (lf 139653412798566) (lf 14698373275) (lf 14698373275)) (lf 17114325179) (lf 53332689952801) (lf 3457327)) (node (lf 125906229469349) (lf 127556637982856) (lf 15638257893) (lf 3514795))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 8043744303020015894674) (lf 8389615707)) (node (node (lf 936845489248256136) (lf 15033983072) (lf 936845489248256136) (lf 936845489248256136)) (lf 136351858458792) (lf 121510733455517) (lf 3416479)) (node (lf 121508719730843) (lf 680003) (lf 6913040483) (lf 3350935)) (node (lf 6912598055) (lf 1679437) (lf 1925347) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 14228414548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401455) (lf 1540282755446358086) (lf 1711436586065690684)) (node (node (lf 46731190509573) (lf 125358553464916) (lf 46731190509573) (lf 46731190509573)) (lf 4094124085) (lf 9298167940976408625308) (lf 3178773)) (node (lf 122056126677134) (lf 15369543813) (lf 130307766132933) (lf 3162443)) (node (lf 10920940892388331929636) (lf 15906611405) (lf 1067481769849749676) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (lf 1925295) (lf 16040845519) (lf 7315726417)) (node (node (lf 9887652997286160605188) (lf 13087604776) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 837768498751226002) (lf 14832853147) (lf 141304358985951)) (node (node (lf 12349259912) (lf 138553498501216) (lf 12349259912) (lf 12349259912)) (lf 139100905906333) (lf 17114603743) (lf 3424553)) (node (lf 29140078370853) (lf 127007486173319) (lf 1071984270166999238) (lf 3359067))) (node (node (node (lf 4630585349) (lf 126453501706256) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 1728595) (lf 2056371)) (node (node (lf 13892968591) (lf 125356405981236) (lf 13892968591) (lf 13892968591)) (lf 103366442524836) (lf 53332555702301) (lf 141304291852512)) (node (node (lf 51129237069845) (lf 16913358972) (lf 51129237069845) (lf 51129237069845)) (lf 4228358177) (lf 12986944728738600452128) (lf 3473717)) (node (lf 125905692565637) (lf 745549) (lf 16712016101) (lf 3375461))) (node (node (node (lf 4764803079) (lf 16644276252) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 1531274456545771540) (lf 8255135803)) (node (node (lf 1812111379) (lf 15436636262) (lf 1812111379) (lf 1812111379)) (lf 8254890043) (lf 123709890928797) (lf 3383707)) (node (lf 120958896808090) (lf 1728707) (lf 1876069) (lf 3473729)) (node (lf 127005338443943) (lf 6241755205) (lf 7315693645) (lf 3244399))) (node (node (node (lf 1188972292462395396) (lf 15033720928) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 3288670225) (lf 12617996332616565440534) (lf 141304224653501)) (node (node (lf 10182981046450943836164) (lf 16644735060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723570860061) (lf 53332690001999) (lf 3293463)) (node (lf 999903581216882830) (lf 125908377182341) (lf 1044961022799544484) (lf 3293515)) (node (lf 101716705222823) (lf 1695823) (lf 7449927759) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 1712209) (lf 1657385143260282928)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 29140480991253) (lf 16846119067) (lf 140203773386943)) (node (node (lf 50031738724379) (lf 15772450916) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 140202699579599) (lf 3162411)) (node (lf 55528088969221) (lf 13356277897) (lf 1071983720075411622) (lf 3293533))) (node (node (node (lf 4630814725) (lf 139647641436176) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 6107619411) (lf 137454121795762)) (node (node (lf 82209907429036952849072140) (lf 16644472884) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 170428463464470) (lf 68725718556701) (lf 3195139)) (node (node (lf 51131384602653) (lf 17047683198) (lf 51131384602653) (lf 51131384602653)) (lf 175926021685296) (lf 141302345490641) (lf 3408183)) (node (lf 8412490009117514285188) (lf 12175328519692063703106) (lf 1117020816129425576) (lf 3506533))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 121510330785989) (lf 16980598971)) (node (node (lf 14161207443) (lf 2031683) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3178765)) (node (lf 10403111055) (lf 55531042021381) (lf 57731139018789) (lf 3178821)) (node (lf 1035923583082487970) (lf 100344827939109294114897932) (lf 7315497005) (lf 3408241))) (node (node (node (lf 1122439) (lf 15436374118) (lf 1122439) (lf 1122439)) (lf 97318524493969) (lf 118211594469526) (lf 1153060609606910140)) (node (node (lf 1252047976952643590) (lf 125358687682646) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 4094009373) (lf 69825364418639) (lf 3293467)) (node (lf 6509830161) (lf 56630151012359) (lf 57731273252903) (lf 3375445)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 69826438291535) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 6510223377) (lf 1007699)) (node (node (lf 112711552966797) (lf 16644374568) (lf 112711552966797) (lf 112711552966797)) (lf 1387137825643986964) (lf 68725987057755) (lf 1153061708313116862)) (node (node (lf 10537361555) (lf 15435915366) (lf 10537361555) (lf 10537361555)) (lf 1040447) (lf 9371954918371161194702) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 15638077577) (lf 7047274537) (lf 3408225))) (node (node (node (lf 11074117765) (lf 10469531676) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 14295916691) (lf 16712007864)) (node (node (lf 114908697059465) (lf 14228676692) (lf 114908697059465) (lf 114908697059465)) (lf 12416622761) (lf 123709890978005) (lf 3293443)) (node (lf 85837127663780156267462668) (lf 175925887369248) (lf 140752589668572) (lf 3522871)) (node (lf 56628003282983) (lf 1695939) (lf 876643) (lf 3424615))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14765695172) (lf 2072701)) (node (node (lf 29139004465171) (lf 17046683715) (lf 29139004465171) (lf 29139004465171)) (lf 12550824091) (lf 9298167940976811344076) (lf 3522833)) (node (lf 14966841499) (lf 15369609413) (lf 13134550210374361710628) (lf 3211591)) (node (lf 22542605918217) (lf 14027432077) (lf 139104127590605) (lf 3506545))) (node (node (node (lf 11342520453) (lf 2031651) (lf 11342520453) (lf 11342520453)) (lf 1466419) (lf 6376104027) (lf 2089087)) (node (node (lf 1761431) (lf 16644751446) (lf 1761431) (lf 1761431)) (lf 68723570810909) (lf 123710025195735) (lf 3211553)) (node (lf 319523) (lf 14430101703) (lf 13208364209916567371814) (lf 3490133)) (node (lf 483373) (lf 100949364644900102929432590) (lf 140203773452463) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (lf 1925293) (lf 14966972615) (lf 1144045712696787118)) (node (node (lf 1384585) (lf 17046986878) (lf 1384585) (lf 1384585)) (lf 417811) (lf 104576584825608357357961242) (lf 1720444884026638398)) (node (node (lf 12349259912) (lf 15033262176) (lf 12349259912) (lf 12349259912)) (lf 103915996946589) (lf 15101321431) (lf 3309863)) (node (lf 1466531) (lf 15503777927) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 872488965) (lf 117657408552976) (lf 872488965) (lf 872488965)) (lf 12685025453) (lf 14027432081) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 116560312827956) (lf 11745239183) (lf 11745239183)) (lf 103366442524850) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 981886983818403986) (lf 2031723) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325167) (lf 53332555735073) (lf 3375413)) (node (lf 125905424130181) (lf 127557309087880) (lf 16712016103) (lf 3539297))) (node (node (node (lf 1006706695) (lf 125354795368476) (lf 1006706695) (lf 1006706695)) (lf 91277957943850287122137102) (lf 1744981) (lf 8389615675)) (node (node (lf 936845489248239752) (lf 15301640259) (lf 936845489248239752) (lf 936845489248239752)) (lf 1531963) (lf 139103053766813) (lf 3449251)) (node (lf 121508719730829) (lf 811075) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 6912532487) (lf 5436448837) (lf 2056427) (lf 3178861))) (node (node (node (lf 1122313) (lf 14362001443) (lf 1122313) (lf 1122313)) (lf 3288703017) (lf 1540282755446358038) (lf 1711436586065559612)) (node (node (lf 46732801187861) (lf 126458065109076) (lf 46732801187861) (lf 46732801187861)) (lf 4094124061) (lf 1826911) (lf 3293461)) (node (lf 122058542629014) (lf 125908377247941) (lf 128108474179749) (lf 3195211)) (node (lf 10920940888539839889416) (lf 14832738445) (lf 1135037413930401964) (lf 3473779)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 14966972559) (lf 7315529777)) (node (node (lf 9887797112474236461060) (lf 116559507521576) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1482805) (lf 16846151899) (lf 141304358887647)) (node (node (lf 12349259912) (lf 139653010145376) (lf 12349259912) (lf 12349259912)) (lf 851282596235411612) (lf 140202699612375) (lf 3457321)) (node (lf 55528357437477) (lf 127008023044231) (lf 1071984270166999206) (lf 3391835))) (node (node (node (lf 4630618117) (lf 15771762704) (lf 4630618117) (lf 4630618117)) (lf 15906218149) (lf 5839167571) (lf 1859795)) (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 3422871575) (lf 68725987057693) (lf 141304157634784)) (node (node (lf 33537319477269) (lf 17046683755) (lf 33537319477269) (lf 33537319477269)) (lf 4228259873) (lf 1585320401457250336) (lf 3506485)) (node (lf 125906229436549) (lf 647235) (lf 136904835899561) (lf 3391845))) (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (lf 16040468655) (lf 1531270608053633044) (lf 114248139091603012690067514)) (node (node (lf 82814444134824463330082835) (lf 876611) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228341787) (lf 139103322218701) (lf 3178761)) (node (lf 990895282651873420) (lf 1859779) (lf 59930162520133) (lf 3506497)) (node (lf 127004935774343) (lf 7315497029) (lf 7315693613) (lf 3285391))) (node (node (node (lf 9731907719) (lf 15301640227) (lf 9731907719) (lf 9731907719)) (lf 401449) (lf 122609976533143) (lf 141304224522429)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 4094074925) (lf 69825498701911) (lf 3162395)) (node (lf 2214830097) (lf 8412670172895966150788) (lf 1062975421309026468) (lf 3342667)) (node (lf 128105521225897) (lf 5436465223) (lf 7449927727) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 6510223439) (lf 1657385142991847472)) (node (node (lf 112710479126669) (lf 126455112319016) (lf 112710479126669) (lf 112710479126669)) (lf 33538661720085) (lf 9224371956933029675162) (lf 1153061709118554334)) (node (node (lf 1270046982634954770) (lf 16644866148) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 516155) (lf 14967038159) (lf 3195179)) (node (lf 55528894341157) (lf 14027382921) (lf 1908841) (lf 3211615))) (node (node (node (lf 9463472261) (lf 10940022812) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 5839151123) (lf 141303956185273)) (node (node (lf 82209907429036952849072136) (lf 138550545711156) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 170427658059798) (lf 68725718491165) (lf 3227907)) (node (node (lf 51129237020685) (lf 139654889193596) (lf 51129237020685) (lf 51129237020685)) (lf 175926021685280) (lf 141302345474257) (lf 3424567)) (node (lf 8412526037914533249156) (lf 1695949) (lf 1925227) (lf 3539301))) (node (node (node (lf 10134560903) (lf 12080021539) (lf 10134560903) (lf 10134560903)) (lf 12819226767) (lf 120960574963908) (lf 17114816731)) (node (node (lf 12013756563) (lf 2031811) (lf 12013756563) (lf 12013756563)) (lf 12819341499) (lf 121510330736797) (lf 3293453)) (node (lf 12819062935) (lf 11953868503918561476612) (lf 59930162274341) (lf 3227973)) (node (lf 1035923583015338118) (lf 14027432133) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 11342520455) (lf 1925155) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 122060220711062) (lf 1153060609606779068)) (node (node (lf 1237139) (lf 126458199326806) (lf 1237139) (lf 1237139)) (lf 8389107757) (lf 12913153249393756520526) (lf 3440925)) (node (lf 1297089471455658000) (lf 56630687883271) (lf 56631493189671) (lf 3391829)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 69826438291503) (lf 3309947)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 15101206735) (lf 1007667)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136010772) (lf 68725718605909) (lf 1148555359906676926)) (node (node (lf 12550643867) (lf 15772467302) (lf 12550643867) (lf 12550643867)) (lf 8523341871) (lf 1843297) (lf 3326251)) (node (lf 99517413531813) (lf 127557309087940) (lf 7047258153) (lf 3440993))) (node (node (node (lf 13221601413) (lf 13087506460) (lf 13221601413) (lf 13221601413)) (lf 7449485359) (lf 14698602707) (lf 140754200363192)) (node (node (lf 792713258540826760) (lf 14362001475) (lf 792713258540826760) (lf 792713258540826760)) (lf 136901614280873) (lf 139103322218715) (lf 3318163)) (node (lf 85837127663781805736230924) (lf 1597507) (lf 140752589668560) (lf 3359035)) (node (lf 2751782919) (lf 1794255) (lf 1007723) (lf 3457383))) (node (node (node (lf 11208417415) (lf 1335363) (lf 11208417415) (lf 11208417415)) (lf 3288719401) (lf 1761367) (lf 68727732019261)) (node (node (lf 46731190509587) (lf 17047249022) (lf 46731190509587) (lf 46731190509587)) (lf 16845856923) (lf 8265136760400524181660) (lf 3391763)) (node (lf 12819030159) (lf 13758931077) (lf 13134568226422339960868) (lf 3227975)) (node (lf 57727112241189) (lf 14832738501) (lf 139104127590573) (lf 3539313))) (node (node (node (lf 1122437) (lf 2031779) (lf 1122437) (lf 1122437)) (lf 434227) (lf 6241869907) (lf 69827243663455)) (node (node (lf 14429642887) (lf 138552827412566) (lf 14429642887) (lf 14429642887)) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3178789)) (node (lf 417827) (lf 15503843527) (lf 13208337187768711561254) (lf 3539285)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 131407143362735) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (lf 1433763) (lf 16040714439) (lf 7449976881)) (node (node (lf 1155085) (lf 98967321215016) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 1228936) (lf 15772418144) (lf 1228936) (lf 1228936)) (lf 139100905971885) (lf 140202833862863) (lf 3375401)) (node (lf 1859747) (lf 127008023109831) (lf 127008828350631) (lf 3490135))) (node (node (node (lf 1409359877) (lf 123154966773776) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 15101206673) (lf 2056419)) (node (node (lf 13892722831) (lf 117659824472116) (lf 13892722831) (lf 13892722831)) (lf 101167217918116) (lf 53332555767837) (lf 141304291885304)) (node (node (lf 1286173) (lf 2031851) (lf 1286173) (lf 1286173)) (lf 139650796044462) (lf 1585320401457348688) (lf 3391797)) (node (lf 99517413499013) (lf 127557309071496) (lf 136904835915945) (lf 3309923))) (node (node (node (lf 1543577607) (lf 126454307012636) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 51132995510293) (lf 8523833435)) (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 4228358203) (lf 123709890928845) (lf 3514795)) (node (lf 103364630364300) (lf 1614019) (lf 15504023779) (lf 3408193)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 1941613) (lf 3309933))) (node (node (node (lf 22541129293831) (lf 14362632278) (lf 22541129293831) (lf 22541129293831)) (lf 26941055115281) (lf 1540278906820018198) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 14227955796) (lf 46732801122309) (lf 46732801122309)) (lf 8389107771) (lf 53332690034775) (lf 3227927)) (node (lf 122058542629006) (lf 117111747289221) (lf 1062977070778040516) (lf 3244363)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 1957999) (lf 3539315)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (lf 1053944579064430754) (lf 16040714383) (lf 1657385143260479568)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834789) (lf 14967070875) (lf 141304358887615)) (node (node (lf 1507464) (lf 126459138850916) (lf 1507464) (lf 1507464)) (lf 1135011022429913260) (lf 14967070935) (lf 3506473)) (node (lf 29139809902597) (lf 8486466157489704943750) (lf 1044962122311188646) (lf 3178845))) (node (node (node (lf 2483200005) (lf 16644177936) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 6107603027) (lf 1859763)) (node (node (lf 1187857) (lf 12080472116) (lf 1187857) (lf 1187857)) (lf 4228177943) (lf 68725718556749) (lf 3162371)) (node (node (lf 51129505521685) (lf 17047576702) (lf 51129505521685) (lf 51129505521685)) (lf 4094042145) (lf 1585320401323032608) (lf 3522869)) (node (lf 6641602578041397330052) (lf 745551) (lf 15638241449) (lf 3424613))) (node (node (node (lf 2617434119) (lf 139648446742556) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 12544200348022960848916) (lf 17114833147)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 8254906427) (lf 123709890863261) (lf 3293449)) (node (lf 990895282651873420) (lf 1613893) (lf 59930162520101) (lf 3522881)) (node (lf 127005338427527) (lf 5167947789) (lf 8389501005) (lf 3342703))) (node (node (node (lf 9731907719) (lf 15302156388) (lf 9731907719) (lf 9731907719)) (lf 3288670225) (lf 122060220809414) (lf 139104127525053)) (node (node (lf 5838659603) (lf 139652204838996) (lf 5838659603) (lf 5838659603)) (lf 4094074909) (lf 69825498701903) (lf 3244315)) (node (lf 53328528777233) (lf 1630279) (lf 1062977070777794724) (lf 3457357)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 8523735119) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 53331750412305) (lf 1657384043480219696)) (node (node (lf 95118293049477) (lf 11275165736) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136125476) (lf 1810525) (lf 1153061709118554302)) (node (node (lf 1270064576834273307) (lf 138553766936676) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 8523341883) (lf 17114587351) (lf 3244331)) (node (lf 55528894275589) (lf 14027366537) (lf 7047274597) (lf 3318163))) (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14430150867) (lf 17181909224)) (node (node (lf 82209907429036952849055752) (lf 139650057355316) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 170428463366166) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 85837127663781805736280084) (lf 1441185969645944864) (lf 1153045214564942032) (lf 3473719)) (node (lf 1368103) (lf 1679555) (lf 893035) (lf 3359079))) (node (node (node (lf 11208302727) (lf 12080930868) (lf 11208302727) (lf 11208302727)) (lf 16040583343) (lf 14765695186) (lf 17114816699)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 12685107355) (lf 139103053717661) (lf 3244303)) (node (lf 14966546583) (lf 11953940561512599404548) (lf 13134568226422340206660) (lf 3260741)) (node (lf 1384489) (lf 14832771277) (lf 68726792429613) (lf 3457393))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 97318457409704) (lf 999917328870719638) (lf 1139548160517701820)) (node (node (lf 14429642899) (lf 14362173526) (lf 14429642899) (lf 14429642899)) (lf 8389107741) (lf 12913288357932669026382) (lf 3490077)) (node (lf 1335331) (lf 12027664488512300269574) (lf 61029808136231) (lf 3424597)) (node (lf 8560118009301034107016) (lf 5302181903) (lf 110621361574202983892762670) (lf 3342715)))) (node (node (node (node (lf 1597587) (lf 9664225296) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 14027448465) (lf 811091)) (node (node (lf 918828892453732493) (lf 139649252048936) (lf 918828892453732493) (lf 918828892453732493)) (lf 103915996995749) (lf 51133398294557) (lf 141304359002361)) (node (node (lf 14698127515) (lf 16644882534) (lf 14698127515) (lf 14698127515)) (lf 8523341883) (lf 53332690051153) (lf 3457325)) (node (lf 125905692598437) (lf 114362498449544) (lf 1621353597059760168) (lf 3473761))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 14430134419) (lf 2056315)) (node (node (lf 936828446616682632) (lf 14362894422) (lf 936828446616682632) (lf 936828446616682632)) (lf 16711622837) (lf 123709890977949) (lf 3326211)) (node (lf 103914386186381) (lf 565315) (lf 140752589652176) (lf 3391803)) (node (lf 6912548903) (lf 1794243) (lf 1941739) (lf 3506535))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 47834326425623) (lf 68727731888189)) (node (node (lf 46732801122323) (lf 117661971955796) (lf 46732801122323) (lf 46732801122323)) (lf 9224227824150620029082) (lf 9298167940976811344028) (lf 3490067)) (node (lf 14966841495) (lf 15369674949) (lf 130307766132963) (lf 3293511)) (node (lf 26940786663433) (lf 15906480325) (lf 130307497500845) (lf 3359091))) (node (node (node (lf 11342585993) (lf 16912449571) (lf 11342585993) (lf 11342585993)) (lf 3959857203) (lf 8255152219) (lf 1720444884832075870)) (node (node (lf 14429642899) (lf 139652339056726) (lf 14429642899) (lf 14429642899)) (lf 103916399665309) (lf 15101321435) (lf 3227941)) (node (lf 811043) (lf 13893165191) (lf 13208364209916567142438) (lf 3359063)) (node (lf 1433773) (lf 14966989007) (lf 140203773255855) (lf 3441021))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (lf 1532079) (lf 13893165199) (lf 7449747505)) (node (node (lf 24740957888517) (lf 11274838056) (lf 24740957888517) (lf 24740957888517)) (lf 12148170899) (lf 16846135515) (lf 141304358985967)) (node (node (lf 1507478) (lf 16644833376) (lf 1507478) (lf 1507478)) (lf 139100905971869) (lf 15101321423) (lf 3408169)) (node (lf 1351717) (lf 118211393151111) (lf 131407143297191) (lf 3539287))) (node (node (node (lf 2483101701) (lf 125353990062096) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 1008921229322190992) (lf 2056403)) (node (node (lf 11745222791) (lf 123157382692916) (lf 11745222791) (lf 11745222791)) (lf 103366241173668) (lf 68725987057741) (lf 141304291885280)) (node (node (lf 51129505521691) (lf 16912449643) (lf 51129505521691) (lf 51129505521691)) (lf 4228358193) (lf 1585320401457348640) (lf 3424565)) (node (lf 125906229502117) (lf 647245) (lf 15638257833) (lf 3342691))) (node (node (node (lf 2617319431) (lf 10469859356) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 1531274456545771588) (lf 8523833403)) (node (node (lf 1543675923) (lf 15435874371) (lf 1543675923) (lf 1543675923)) (lf 4094124083) (lf 139103322218709) (lf 3547567)) (node (lf 120956816408716) (lf 1630403) (lf 8634112179769926238370) (lf 3440961)) (node (lf 96218610196615) (lf 7315529805) (lf 8389501029) (lf 3211631))) (node (node (node (lf 1188959098322862084) (lf 15033172003) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 401453) (lf 1540282755446259734) (lf 141304224653533)) (node (node (lf 10182836931262867980292) (lf 15772319828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723570860085) (lf 69825498701915) (lf 3277079)) (node (lf 122058542596238) (lf 125907840311429) (lf 1062977070778040484) (lf 3260747)) (node (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 8523735143) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 8781650092566125265038) (lf 1657385143260479536)) (node (node (lf 86321394720901) (lf 123156577386536) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834773) (lf 14698569883) (lf 141304358756543)) (node (node (lf 1269787) (lf 15301697636) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 17114587355) (lf 3522857)) (node (lf 55528894308389) (lf 14027382981) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 5704933395) (lf 1728691)) (node (node (lf 18143082831881) (lf 15772057652) (lf 18143082831881) (lf 18143082831881)) (lf 170428463464486) (lf 51132995575837) (lf 3187075)) (node (node (lf 51129505521677) (lf 16913465468) (lf 51129505521677) (lf 51129505521677)) (lf 1441185969645944864) (lf 141302345490653) (lf 3359031)) (node (lf 8412526040113757855906) (lf 745539) (lf 16712016041) (lf 3457381))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 1531274456545656852) (lf 16980599003)) (node (node (lf 12013723795) (lf 1597547) (lf 12013723795) (lf 12013723795)) (lf 8254873627) (lf 139103322218653) (lf 3326217)) (node (lf 120958896808076) (lf 55531042086981) (lf 55531981545509) (lf 3547567)) (node (lf 783718705347707014) (lf 7315628109) (lf 8389500973) (lf 3375473))) (node (node (node (lf 11342520455) (lf 15435874339) (lf 11342520455) (lf 11342520455)) (lf 401425) (lf 122060220809366) (lf 1153060609606910172)) (node (node (lf 5838659591) (lf 123159664394326) (lf 5838659591) (lf 5838659591)) (lf 8389107765) (lf 69825364451415) (lf 3277083)) (node (lf 6509830173) (lf 56630687948871) (lf 1892455) (lf 3457359)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 8523735087) (lf 3244411)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 6510223437) (lf 1007715)) (node (node (lf 112710479093893) (lf 15771959336) (lf 112710479093893) (lf 112710479093893)) (lf 1387141674136125460) (lf 53332555817045) (lf 1153061709118423230)) (node (node (lf 1270064576834265106) (lf 139653278580836) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 516143) (lf 17114587343) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 15637979273) (lf 57731273498665) (lf 3375457))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 14698586323) (lf 17181909176)) (node (node (lf 114908697059469) (lf 14227767363) (lf 114908697059469) (lf 114908697059469)) (lf 1396149972701069334) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 85837127663781805736280076) (lf 175926021586976) (lf 123709958095056) (lf 3506487)) (node (lf 3154452519) (lf 1794253) (lf 909419) (lf 3408231))) (node (node (node (lf 13355786375) (lf 548899) (lf 13355786375) (lf 13355786375)) (lf 16040452239) (lf 14295908548) (lf 9372081034554964132026)) (node (node (lf 945853788618670227) (lf 16913031292) (lf 945853788618670227) (lf 945853788618670227)) (lf 12819325083) (lf 139103053652125) (lf 3457297)) (node (lf 12819062927) (lf 14295867589) (lf 13134568226422340206628) (lf 3342661)) (node (lf 26940786663461) (lf 15906513101) (lf 110016824868412175078228012) (lf 3482023))) (node (node (node (lf 9731907717) (lf 1925283) (lf 9731907717) (lf 9731907717)) (lf 97318457409680) (lf 1794139) (lf 1153060608667254972)) (node (node (lf 1237127) (lf 15772336214) (lf 1237127) (lf 1237127)) (lf 68723570810925) (lf 12913288357382577635406) (lf 3522845)) (node (lf 303139) (lf 12027736546106338197510) (lf 13208364209916567371846) (lf 3473749)) (node (lf 385069) (lf 7449862223) (lf 140203773452495) (lf 3375485)))) (node (node (node (node (lf 873787397950718084) (lf 13087408144) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307602444) (lf 123709085573265) (lf 811059)) (node (node (lf 1216014781417381894) (lf 12080144436) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 103916265447589) (lf 68725718605853) (lf 141304359002337)) (node (node (lf 14698111123) (lf 138553901154406) (lf 14698111123) (lf 14698111123)) (lf 8523341871) (lf 53332690051105) (lf 3522861)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 882795696314450053) (lf 117658213859356) (lf 882795696314450053) (lf 882795696314450053)) (lf 7449468967) (lf 14698569875) (lf 8523849851)) (node (node (lf 7674638247921714299016) (lf 15033172035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711622825) (lf 139103053766869) (lf 3350935)) (node (lf 121506572230797) (lf 581699) (lf 1859683) (lf 3277117)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 1958123) (lf 3539303))) (node (node (node (lf 13356032135) (lf 14227767331) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 52232641372183) (lf 1711436586065690716)) (node (node (lf 29139004465157) (lf 123159530176596) (lf 29139004465157) (lf 29139004465157)) (lf 1548349) (lf 9298167940976811278492) (lf 3522835)) (node (lf 104463940632718) (lf 14295801989) (lf 128108474425541) (lf 3342663)) (node (lf 10920688686960707141640) (lf 13758931085) (lf 139104127393965) (lf 3391859))) (node (node (node (lf 1187977) (lf 16912769148) (lf 1187977) (lf 1187977)) (lf 3557187603) (lf 6241869851) (lf 1720444884832075838)) (node (node (lf 14429642887) (lf 125359358771296) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 123710025162959) (lf 3309861)) (node (lf 1351843) (lf 15503909063) (lf 13208364209366475784230) (lf 3408215)) (node (lf 1417379) (lf 16040730831) (lf 1144045712696983758) (lf 3473789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1182325c5bb0c95 0x212249ac36f09d2 0xb7c176867509aa 0x1ac03a801e926f) (w 0x1e6e3f4879a9273 0x1a0249dc19f0551 0x10ac231493d8c7e 0x89c1148144927f)) (q (w 0x197c30c84469283 0x251630c86809287 0x7a4a3c5a7073d 0x1eaa4a4c07100f6) (w 0x25363e8894b8ff6 0x1df24a7c3df0135 0x201c3974951900e 0x25563fd87f892a7))) (q (q (w 0x149c32f89578f32 0x256e0db82ae92b3 0x1c540cb81fb063e 0x1acc35786b50df6) (w 0x2aa4aec00b0d5a 0x12141df495f84ae 0x25860a2814907c6 0xac24b1c5e70cfd)) (q (w 0x1cdc4b2c6810c36 0x1e1436186c51016 0x13f41df49678f02 0x188423149698a0e) (w 0x19bc313845492d7 0x25be326866e92db 0x11ba4b8c42b0891 0x201c402497381f2)))) (q (q (q (w 0x5124bbc7f712eb 0x3dc00f49798232 0xde4239497b81e6 0x115a4bfc4ff12fb) (w 0x260e313898186be 0x197c4c2c9550fa1 0x1a744b749878c1a 0x262e15d86389313)) (q (w 0x18ea4c6c5410aed 0x264615f898f8b5e 0x264e3be88070ee1 0x1bce39387e90de5) (w 0x1d8a4cac7fb0e89 0x193433949978fda 0x266e40387969333 0x267e295899d900a))) (q (q (w 0x1f7636487dd0c45 0x268615c82bd1131 0x1c4a4d1c7e90e4d 0x1f5c3c149a58fda) (w 0x254c39149a78f76 0x26ae3fd87729353 0x16b42b249ad8f32 0x266e4cd877c935f)) (q (w 0xdfc2c649b188c2 0x26d63d0879e9367 0x26e629589b78e96 0x45a4ddc9950e49) (w 0x11c208bc481059e 0x1fa43ba42cf86fe 0x26f6281846e8903 0x114a4dfc8010cc5))))) (q (q (q (q (w 0xafc45849c186ae 0x19c24e1c9a1110a 0xe0423949c58c9a 0x1a024e4c515138f) (w 0x201c3a149cb8632 0x273e34f8998939b 0xabc4e8c9530e85 0x268c14d49d3866e)) (q (w 0x20d2197c32f0e8e 0x11624eac849057e 0x1cbc15749d786ae 0x12542e2867493b3) (w 0x277640387ce93b7 0x16bc31c49df8f6a 0x1aee35d86e893c3 0x1bd2374c9d1066d))) (q (q (w 0x1e543b446f58d8a 0x278e0fd83b10e32 0x7a4f2c2870545 0x1afc38d49e78702) (w 0x10d422a471b83f6 0x27ae4a2846093d3 0x19ca4f6c61f0ab1 0x14544b949ef860e)) (q (w 0x1b963f386e493e3 0xefa4f9c4d508a9 0xe8a4fac4c109a6 0x1c924fbc3a107a6) (w 0x234c00f49f98ff6 0x1e8439548d390f6 0x27f614c89fb8ef2 0x280613d89ff8896)))) (q (q (q (w 0x280e3d787d70eed 0x14b2502c5590896 0xe042384a07935a 0x282e4e688049413) (w 0x113a506c9bb0671 0x1e843bc4a07940e 0x279e1a389e6941f 0x28460bf818103e1)) (q (w 0x271a509c5c50ced 0x140c2394a1589f2 0x286640387b4942f 0xafc44e4a1b8f52) (w 0x287e3228680943b 0x7ea510c6210895 0x142429d47198e32 0x223c15f89069447))) (q (q (w 0x27764ee8804944b 0x19fa513c4890a71 0x72c0f94a2993ba 0x25142314a2b8b4e) (w 0x219445e897a928b 0x12ac09d4a2d81f2 0x22e4430897a945f 0x28ce4e883329463)) (q (w 0x11524d1c9a30ff9 0x1fa43fe49f593ea 0x28de4d18662946b 0x63c1358a0d0535) (w 0x28ee2e386649473 0x275a51ec4ab0cc5 0x10dc1df8a3f89a6 0xf5422c49f593ea)))))) (q (q (q (q (q (w 0xefc4a48357074a 0x1a9a520c4370872 0x121425f84870d36 0x115c22a8357077e) (w 0xa5a520c3471482 0x1fc0824a439376 0x5c44118a2d148b 0x29261358338948f)) (q (w 0x23f418c826b13a5 0x159c47849d38d3a 0x19940c3818f0b8a 0x1b0439287f9052a) (w 0x128c1778a490e8a 0x274e13d89d311f6 0x14a2525c08f0175 0x1fc0854a4d82da))) (q (q (w 0x29462b388e0949f 0x294e31f89771395 0x24e252ac9770cc1 0x254c3fb49398232) (w 0x27c4313869a94af 0x295c1574a598a2a 0x296e31f83190cc6 0x272a52ec2bd1145)) (q (w 0xc641574a5f89c6 0xc6451982ae94c3 0x298e4ca87f89467 0x1fec3834a658666) (w 0xa540f08a678e4a 0x29a60c7826b0b36 0x29ae38487e90e8d 0x3ac536c0630209)))) (q (q (q (w 0x1cbc38382b303be 0x1c8c39286c90d82 0x1462537c27b052a 0x59c0af8403091a) (w 0x6041bd8a4094e3 0x1c42520c5870b06 0x3a40fd86e10fd6 0x29d6521833894e7)) (q (w 0x28ca53bc35d0ad1 0x27aa53cc2ed02de 0x1b0c362880b0f0a 0x13ac15787330e6e) (w 0x1fa43c049eb8632 0x29ee230880b0f03 0x27ac30d86211396 0x193434949eb89d6))) (q (q (w 0x202c3f4873294fb 0x29fe34082af0e67 0x1c54540c7e70d65 0x8ac2f14a838016) (w 0x832542c5650ad2 0x1fa43844a87860a 0xbfe17f8a869513 0xec40058a810ec9)) (q (w 0x1b043fc86629503 0x2a2e4ab8662950f 0xa52546c3691509 0x1f9c3b24a8f84f6) (w 0x2a4e30b85569523 0x276254ac4eb08c1 0x130c24949d98d92 0x17642b24a97823a))))) (q (q (q (q (w 0x2a6e16f82a29533 0xaba54ec61f055d 0xc241064a9f84f6 0x2a8e0a78aa18602) (w 0x1a02552c18f0ab1 0xb5c1924aa7933a 0x1af2554c16702c2 0xa1c06b46bd8d7e)) (q (w 0x111c30e85548d7f 0x1eae36087730f56 0x203c555c9b50a49 0x111c1a68564955b) (w 0x2ac63d08784955f 0x63c0f04ab38e6e 0x44a55bc59b156b 0xc6454f40c98192))) (q (q (w 0x129407184489573 0x255e4ab852c9577 0xcca55ec7f70cc5 0x149a55fc527136e) (w 0xbbc14b49b19362 0x2b0e21584609583 0xcca532ca650cc5 0x2b1e14b8ac59376)) (q (w 0x1b26364872f153d 0x22a2564c37f1149 0x17142e3856505de 0x149a565c65f0cc6) (w 0x266c2934a8b9516 0x9140f481ce959b 0x2b4632a820c959f 0xce4569ca630cc1)))) (q (q (q (w 0x9ac0f24ad585de 0x2b6655982b295af 0xbbc56dc5cf0cc1 0x2b7e302866095bb) (w 0xa540c3818f14a1 0x17143a286c10e4a 0x29461778ad50672 0x14aa56ac50d08dd)) (q (w 0x171c32f4ae18832 0x2b9624087fc95c7 0x1de433186190891 0x1cac36186c50ffa) (w 0x1acc00546c58e4e 0x1dd422446b38d6a 0xa5c3fe86210d86 0x2a5235ac6c50cc6))) (q (q (w 0x1b0e21584491326 0x58a393c3e10ac9 0xf40d64ae78236 0x2bae1e5865e95d3) (w 0x1c26296879b0e11 0x1ce2387c6c70e1d 0x72410647398d8e 0x1cb6363872c8f37)) (q (w 0xa5a541ca8303f5 0x2bb630d86c58d8a 0x197a38ac71503f5 0x1dc43fb84490c32) (w 0x2bc630b855495df 0x8323b2c7650761 0x199217ec30305fa 0x18643314af394c6))))))) (q (q (q (q (q (q (w 0x1b043b987f9088e 0x1f563eb87d495eb 0x14b430a8af78f3a 0x245434e891695f3) (w 0x2bf631482a695f7 0x194c287811d0925 0xa7c11381ae95ff 0xa7e1358ab6835f)) (q (w 0x1f6a580c94b0e0d 0x1b1e3a686150d8e 0xa22581c2270545 0x186c4e54b0581a6) (w 0x23c0a74b0794c2 0x2c2e13c82a69613 0x159a586c11b05b9 0x186c3404b0f8bb6))) (q (q (w 0x2c4e25084469623 0x1ab635786ad0015 0x1abe36087730891 0x1b0458ac7450671) (w 0x166c48a4b178ee6 0x2c6e3eb870a9633 0x119258ec4a50a4d 0x170c5684b1f95b2)) (q (w 0x2b2e1a68aca95a3 0x2c8621584a31361 0x1dcc3fc8acb088d 0x194c287869a9597) (w 0x2c9628d86a69647 0x23c42e28619155d 0x1dcc51d86650cc6 0x2b3454a4a3b8ff2)))) (q (q (q (w 0x193434a4aaf89d6 0x2b3e0c08ace959b 0x1dca593c42b1529 0x27343be4773932a) (w 0x273613d82b2932b 0xaca594c49508a9 0x1cbc3be84650c42 0x18fc18c8a649657)) (q (w 0x2cbe1778660965b 0x26960fd89a50f25 0xacc18880eb14e1 0x4640a44b31855e) (w 0xa5c30d86629667 0x1b0439287f9166b 0x1bae3f586ea8d83 0x14aa364c6c90e85))) (q (q (w 0x1462392c4671336 0x122e20186890916 0x227228cc0eb02cd 0x35a3fcc88d09d6) (w 0xc8434d4b378232 0x20043958b349673 0x2cf64db852c9677 0x1a7445a89eb1591)) (q (w 0xdb40da82bd1166 0x160c31a85830c72 0x38c25286c29593 0x2d0603a80bc967f) (w 0x1cbc5a1c8070e09 0x22325a3c29f168b 0x9ec5984b4993d6 0x119427185189663))))) (q (q (q (q (w 0x1cdc3d087851586 0x10ac28d836d1662 0x292a598c8ed11fa 0x291c41f882300f6) (w 0x23744e9816f02e2 0xdfc5648585036a 0x8245678a41049e 0x60415f81cf049a)) (q (w 0x160c31a863900be 0x4740a449d38a36 0x2d244f589d29497 0x8245208b3106da) (w 0x73c127824d0a36 0xafc34e805f0302 0xdfc2c186350c72 0x4124e9c1b51592))) (q (q (w 0x20bc07c815f1272 0x24e2598c1711273 0x604598833704d2 0x27ac47d8319068e) (w 0x1cbc403874306da 0x29e2397c1b51572 0x9a4417493984f6 0x24e4397884a94f3)) (q (w 0x73c44d824f049a 0x6040da8639057e 0x4640af472f80be 0x2c7c07581051292) (w 0xdec4fa88eb0856 0xd1c494836d036a 0x73c127824d0302 0x17c0c08639057e)))) (q (q (q (w 0x23ec564858304f6 0x18c249cc9d306fe 0x143c582812301aa 0x3ac0b3815f0916) (w 0xce43a188071656 0x81c127824d04d6 0x6040da81cf1136 0x122e47d805f06da)) (q (w 0x122c4fac2bf0c71 0x212c176816f06fe 0x160c39789331272 0x2b24145851b0b0a) (w 0x122e2c1863513a6 0x1b1617c80e30d89 0x2c92397cac50529 0x11ba49cc48b0cb2))) (q (q (w 0xb6431849d3886a 0x182c19c4ac585b6 0x265c3c9460b8cca 0x10b427b89978762) (w 0x1fa41a68775088e 0x182c03f87fd074a 0xfb420b84191046 0x128c293852d0822)) (q (w 0x2ea305c8f51176 0xafc56781cf049e 0x291c03f808f021a 0x208c0b7883f0302) (w 0x23c5a0477582e2 0x1e643ba860a9047 0xbbc51d87fb0e8a 0xc32305c4a300be)))))) (q (q (q (q (q (w 0x51c111877585aa 0x195632a8b389477 0x40c08c8079003d 0x9ec58f80eb02c2) (w 0x6d412681cf057e 0x6041a3805f06da 0x93c28c8b2a948f 0xafc3fb81cf100e)) (q (w 0x1a6c31e86390cc6 0x291a28cc181036a 0xdb428c824d0156 0x2aa28cc2ef00be) (w 0x20c0864a47849e 0x2522567c2bf1593 0x3ac4b081050232 0x7f41038b1f061a))) (q (q (w 0x146456781cf04f6 0x6d4415881306f6 0x17c1a3836d0302 0x122c32c85870b06) (w 0x25260b8816f0516 0x3042118b23077d 0x824122824f049a 0x2b3c0e7496180fe)) (q (w 0xd1c1bd89610302 0x582592c58700be 0x208c00f897b0232 0x25ee20183fb080e) (w 0x10ac2518b251291 0x161449c86790c16 0x25ea4a4c48b0b06 0x2c9449c497b868e)))) (q (q (q (w 0x1e843a58338964b 0xce2595c52d0f3e 0x14644094b3184d2 0x149c29684e30832) (w 0x128c3bc879f1576 0xc4454f45198856 0x18f44d884e30d36 0x1e8439b88010cc6)) (q (w 0x2524592837b0a32 0x161c1b681b505de 0x19e4305842b0946 0x160c2c2848b1272) (w 0xadc55984648a33 0x20f44bd8820856f 0xefa305c16f02e2 0x61c3bcc56906b2))) (q (q (w 0x294453788e10c16 0x6d4445826b14d2 0x82413d82ef068e 0x290402f8181039e) (w 0x93434d863d0ca6 0x60415f81cf0412 0x161c2c2858300be 0x122c28c89390a36)) (q (w 0x1de2305c5830c72 0x29bc47081870a1e 0x222c13d826b14d2 0xafc0e782091482) (w 0x16142c18181036a 0x122c17785190a36 0x182c20189390d1e 0x1ffa104c05f068e))))) (q (q (q (q (w 0x186c38586610fae 0x171c1778a69053e 0x160c10486388a33 0x73c1268a588413) (w 0x17c0c08639057e 0x161c2c189390412 0x182e15e86388413 0x1c2e457851b1481)) (q (w 0x1fec34d863d1595 0x14b4590879909c6 0x10ac251841902e2 0x1de44b0881a8ef3) (w 0x22d438588a306f6 0x22940e7824d13d6 0x6040da82bd057e 0x160c02f834706da))) (q (q (w 0x82424585870b0a 0x8262c1863906fe 0x183a245c80115c5 0x1c2e33e858793ba) (w 0x272a3bcc5ef04be 0x24e6275879f8c7e 0x8262c182090c69 0x252619b89d10569)) (q (w 0xa7a4b0c5830c69 0x140c29b497b8e0e 0xd42ee81ac93d7 0xd641d285650ad2) (w 0x18e415f828b0842 0x2a1457485669483 0x245c5208a518bc6 0x73c44e81fd0a32)))) (q (q (q (w 0x6040da8639057e 0x1a8c499892d00be 0x242c2c285830516 0x1162520c9610412) (w 0x182c45a4a59869a 0x111a520c5831482 0x1ec1d24a6f95ca 0x15a42b281ad07ae)) (q (w 0x146447f8a5106b2 0x24140c081b5114e 0x782528c1d51212 0x182c5284acb8e1e) (w 0x17c0c081cf03fa 0x75434e85850b06 0x258452086a10412 0x160c51286388b0b))) (q (q (w 0x258452086a10412 0x12c436245838b0a 0x1b1640387a88b0b 0xa644b0c61f0aad) (w 0x28a6514860e944b 0x1a162bb86170d09 0x19c431482210541 0x28c0604a41844a)) (q (w 0x2ba62f3867c94a3 0x2012590c4b10891 0x277430946c58d8a 0x27763f4880a900b) (w 0x2c962cf85450b19 0x1eb259cc091029d 0x13e42364a35946a 0x2d0c3be4b418876)))))))) (q (q (q (q (q (q (q (w 0x24fc4c984488efb 0x2d2628486969327 0x11925a5c5a90c71 0x6c41504b4d934e) (w 0x180a5a7c201050a 0x8a40a74b51880a 0x17c42f989e296a7 0x2d5e30e857a96ab)) (q (w 0x277e30789df0aed 0x1f4a5acc5a30c71 0x15e43dc860f0fd2 0x15042f385c70fa7) (w 0x43401a82a496b7 0x2d7e4a6860e96bb 0x187c3d087bd0af5 0x1e1623282b70f0a))) (q (q (w 0x132c5b0c4210a79 0x1eb63f487ac96c7 0x19c2501ca030aa9 0x27743dc4b658b8a) (w 0x2284457896893bb 0x1eee3eb87ba92d3 0x13e45b3c4bd0a71 0x1ed65a187b496d3)) (q (w 0x19825a1c07b0219 0x27ec2264b6b8b8e 0x1ebe3eb87ae96db 0x11925b7c59f0c71) (w 0xd41544b5796ae 0x93402d81ce96e3 0x2dd6338892896e7 0x16325bbc5e711c5)))) (q (q (q (w 0x138c0b3405780ae 0x197c4c2861496f3 0x2dee31682a0930b 0x14f25bec62d0549) (w 0x1af40054b7f87ae 0x2e0631f89848d7b 0x198a5c1c0a302cd 0x81c1874b858962)) (q (w 0x2e260d582a4970f 0x2e2e18885e50d29 0xcd45c6ca0b0d05 0x15042bc43358bce) (w 0x2e461c183a2971f 0x11ba581cb030549 0x9ac19a4b938a02 0x2e562f3860e866b))) (q (q (w 0x53a3a6c74f0e99 0x88413a4b978072 0x2e6e31f86629733 0x1a0a5cec0a5081d) (w 0x1fa43dc4b9f93ba 0x2e8626384548f73 0xfa5d1c3fb0749 0x38c5904ba5869a)) (q (w 0x264e2158992974f 0x24f25d4c03708ad 0x18fc33f4a5594aa 0xec454887529757) (w 0x171c2e6875386aa 0x2eb6312856a9523 0x2b4410683210d2d 0xe411481b0975f))))) (q (q (q (q (w 0x257e206895e9763 0x291a4a7c03b129d 0x6045b94a4780b2 0x2ec60bf8bb096e7) (w 0xa220e8c18103a1 0x170c32b42898306 0x17fe2df85fe8caf 0x18021c6c3470719)) (q (w 0xd2c2a346018b7e 0x11061a484408a8f 0x73a1b5c34506d5 0x6040e941cf8302) (w 0x180e2df860283a7 0x178a2f0c5bd0bc1 0x5fc0d845e38b7a 0x6b60bf81ac8363))) (q (q (w 0x6ba0d9c17f0365 0xb6458241af82fe 0x2d462df8b50960b 0x7122ebc5b50bad) (w 0xcf41aa41c582f2 0xdd619f837486ab 0xd4a1bbc33f06ed 0x16dc2fa4353867a)) (q (w 0x150e2dc85428beb 0x6620cbc177032d 0x3fc4e4419982ee 0x28ae0398a2a9393) (w 0x2d3a182c3051481 0x16545ad420b8416 0x2a462da8a909483 0x25725a7c5b716a9)))) (q (q (q (w 0x1ae4005495d82ee 0x1ac6358800a8d73 0x32a005c6b70015 0x1b7406546b78db6) (w 0x32e36f80ca8db7 0x7ea36ec71103f5 0x1c5c0fd46df8e26 0x1c4638e821e83f7)) (q (w 0x90a10fc71f043d 0x1cec16842438e42 0xb4639e82d08e27 0xec238bc7610761) (w 0x1d9c1d8471d8ec6 0x1c863b483b08e3f 0xf421d8c76b0761 0x1dbc1fc43d18eda))) (q (q (w 0x1cee3c4848287f3 0x150a241c78b0905 0x1e942a1473d8f4e 0x1d863ef86228a87) (w 0x188a3b1c7e10c45 0x1f8c31147678fca 0x1da63f8864a8c47 0x192a3b5c7f50c95)) (q (w 0x1fbc325476d8fe6 0x1c4e40387128c97 0x1ada39dc8070e75 0x1fec16846b78ff6) (w 0x120e3fd848285a3 0x1b5a3b0c7fb0ec1 0x1f5c38846d78fae 0x90e3eb82428e23)))))) (q (q (q (q (q (w 0xfe21e8c7d707a1 0x1fa43b143f98fae 0x1b6e3d086da8ec7 0x1b6237bc74f0ded) (w 0x1d3c06546d98e9e 0x87e3a7821e8197 0x1c5a36ec7eb0db9 0x1fb435847178fd6)) (q (w 0x1b7e3f686de8d63 0x1bf238ec7ed0e39 0x1f9c3ad46fd8fce 0x1d563e587548e9f) (w 0x7ea005c7cb0015 0x1f2c38f41fb8f96 0x1b363ca86cc8e3f 0x1b8a369c7950da5))) (q (q (w 0x1e5437846e38f2a 0x1d6e3ca875c8de3 0x1ae23aec7950f21 0x1e5439046b98f2a) (w 0x1b3e3a086ce8e43 0x7a1dcc3b9003d 0xd1400f43498692 0x1d0642c801e868b)) (q (w 0x7a3b7c8cf003d 0xd1c00f433b8676 0xd2e1a5801e868f 0x7a1dac3b5003d) (w 0x222400f43bd877a 0x1e2e462801e8f13 0x7a3c8c8b9003d 0x236c00f479591ae)))) (q (q (q (w 0x1e9645e801e8f43 0x7a3d3c8c9003d 0x228400f47cb9182 0x1f7e40f801e8faf) (w 0xefa00fc83b003d 0x21741df401d803a 0x4e00983be8fc3 0x1f8200cc019077d)) (q (w 0x6142a343bf90ee 0x1f860c18b048a8f 0x1dba0bac1750e81 0x216c19d474190ea) (w 0xd2e0c2834a8677 0x150a39ec17d0e79 0x21443c4454382fa 0x1e26436878a8edf))) (q (q (w 0x1e523c5c8610f21 0x220c3d0479190fe 0x1e8643287a48f2b 0x1f2a3d2c8710f4d) (w 0x21543eb47a790d2 0x1f5e40b87de8f97 0x2a4200fc833003d 0x63c51247df867a)) (q (w 0x19942e2856a8fc7 0x116422b84950c56 0x1f9e0c7855a8fcb 0x1fa60c789ed0529) (w 0x116421c835f0691 0x212a3f5c4c708aa 0x2a0a3f6c2ed05de 0x6343f7c27f04fa))))) (q (q (q (q (w 0x6c23f8c29b052e 0x1fce1528b03006a 0x1fa64fc894b0fd1 0x4c00c801d11a5) (w 0x1b043a247f5924a 0xbb425883390ff7 0x258414a480781c6 0x200c3fe872d0f5a)) (q (w 0x63c2cd85c70cc2 0x207e39c82b0902f 0x8bc33948339022 0xf74313883b8bc2) (w 0x25b422a845910b3 0xa1c152485d898e 0x179c45548618342 0xbbc17a883690d3))) (q (q (w 0x20ee41d866e90eb 0x115443bc4390689 0x259c49f488988b2 0x1ca43d785569143) (w 0x166c40b82950c2e 0x19da45cc5c7031e 0x283414a48bd89aa 0x205c30d88b89183)) (q (w 0x231632389ca902f 0x232612382530175 0x1c5c0c8875106a5 0x129c20985570aaa) (w 0x185430b86410946 0x25543ea8b6b0cca 0xce43a287491296 0xd4e13585c70b36)))) (q (q (q (w 0x25542ab86170cbd 0x10b454048cf9296 0x1c3c0f348d7885e 0x258611585e091b7) (w 0x27e44d58a21052d 0x1ad657686b493db 0x28360dc81bf1505 0x183a510c64d0d2d)) (q (w 0x6f42bc4a258bca 0x287a540c5410bce 0x105c1d84a1f89ce 0x18a433a4a918826) (w 0x24404982a70bc2 0x1832576c14f1762 0x189c2384b058b92 0x2d6e0de8b8e96ab))) (q (q (w 0x276e29689db0c29 0x183a586c2851619 0x7825d9c5b50b6e 0x2a5a5dac17902ee) (w 0x2a5e327850d0876 0x35e21e80fd01ad 0x175a5dbc119050e 0x149a3e2c7210f8a)) (q (w 0x125c2738a1f133a 0x2eee14182b09773 0x244a2a5c54b0ec1 0x125c2234bbd8b36) (w 0x2f0628a8a20977f 0x1d82509c4951425 0x26d44ed4bc38a9e 0x2f163a4874b0faa))))))) (q (q (q (q (q (q (w 0xbee17d81fb0e7d 0x15ea39fc51508d9 0x2f262a08bc7837a 0x19ca5e5c37d0739) (w 0x13444e04bcd87c2 0x15042f385769383 0x2f4630d82ae979f 0x1e525e9c1bb0565)) (q (w 0x2f5649680130032 0x2f5e04780770185 0x30a5ecc4950891 0x23c03b8013083a) (w 0x2f7620b852c97b7 0x5dc0be855710d5 0x2f8607f89c697bf 0x15524b2c97512c9))) (q (q (w 0xd0c46188d50b8e 0x19844934be3867a 0x2daa5f2c5b50b76 0x128c4674be78c7e) (w 0x5440a24be98b8e 0x2fb62dd865e97d7 0x11ca504c0ff1411 0x190c3314bef8a26)) (q (w 0x1f4a174c2e917e3 0x2fce30b85eb0372 0x2fd607e80ff11a5 0x2fde11c823b0cfd) (w 0x2fe61a0833d088d 0x8e411b8bd117ed 0xa0418e82ae97f7 0x2c2e0c38b0a97fb)))) (q (q (q (w 0x2fb25ffc5b90aad 0xd3c3d54bed8b6a 0xb945f84c018ba6 0x300e578865e97e3) (w 0x2e3a602c04f0af5 0x235a11dc23b046e 0x2fe4224844f069e 0x235e0268c04889f)) (q (w 0xaba602c5151265 0x15042aa4c078622 0x16ec2db867c9813 0x30361e785549817) (w 0x2ffa607c37f0b11 0x2bc43304bff8b6a 0x304601e834495e3 0x1e22609c02d03c5))) (q (q (w 0x3056009801d0032 0xb3a60bc6ab0d2d 0x5fc6084c19886a 0xf0c1e387aa9823) (w 0x3076323867e9837 0x307e22b83db09bd 0x1a52610c01d068d 0x98c38c4c238622)) (q (w 0x643d0425b84b6 0x1e8647b801d0026 0xcdc535ca6b03c9 0x309e312869a984b) (w 0x1fd2614cb8d066d 0x19d2615c4d70986 0x254c4b24c2d8ca2 0x30be1e087f492cb))))) (q (q (q (q (w 0x1552618c64f0fe9 0x30ce32f8a35946a 0x304261ac18b0ab5 0x18942c54c378032) (w 0x30ee39c87be9873 0x299625582f514c9 0x1c82569cad30665 0x1d9261ec4ed09ce)) (q (w 0x2efa273c4ed09ce 0x27643824bbf885a 0x2c065808558987f 0x2f56496801d17a9) (w 0x1a0a620c51511d9 0x26dc2934c439022 0x311628a88d8936f 0x149a623c69d1389))) (q (q (w 0x12ac2934c498946 0x60c0bf82a09897 0x11d4315858c989b 0x128c2e387aa88eb) (w 0x31464a58554989f 0x30861bc83811841 0x314e3a189530561 0x14a262ac3330c36)) (q (w 0x316630a8c5795ee 0x316e211835b0749 0xce262ec6410cbd 0xbcc2e78c5f95e6) (w 0x318e1bf847298c3 0x31961bc851308d9 0xe8a633c06d0745 0xdac1d04c69883a)))) (q (q (q (w 0xc644b24c6b93ee 0x162412881ce98db 0x1dc62d4c6f8b1a 0xe8c4fb842698b7) (w 0x31ce2a3863098e3 0x31c663883fd0745 0xe6a63ac5c10a8d 0xe6a63bc3a3006e)) (q (w 0x6f44a44c7986d6 0x26b64d6844898f7 0x9543004c7d8a4e 0x32065108a7d18ff) (w 0xe725e6cbcd188d 0xd6e03b835b0846 0xad25b2c2df16c9 0x26ac5894c839876))) (q (q (w 0x2e3c0eb860e990b 0xd22643c7d50aae 0x267433e4c89887a 0x18fc33e499d8a4e) (w 0x4fe09f80bc9917 0x1fd2646c3ff0c05 0x8ec19b4c8f814a 0xdd602883749923)) (q (w 0x1ec63d88a0f088d 0x26ac2e9834f1285 0xc5c158494392aa 0xc5c0e082ae9927) (w 0x325e0e182b2992b 0x32661f783eb0aed 0x11b264dc5c50cc9 0x160c2c54c9d8a16)))))) (q (q (q (q (q (w 0x327e33c85890b07 0x138627083b709b9 0x2c72650c35d0361 0x106c29d4b1d82de) (w 0x261a652c5071947 0x2aa653c5e70c7e 0x32a60b1816104a6 0x2022655c3bb09fa)) (q (w 0x18fc3854cad8ec2 0x1a8c31b4caf8bce 0x20244aa8b6a9963 0x32d603f810c9967) (w 0x28a265bc6a10c6d 0x1dba514c5c70c7e 0x3dc3b74cb980e2 0x2d0c0838cbb81e6))) (q (q (w 0x32fe2208630997b 0x20ea660c4c708b1 0x1f543094cc38ac2 0x331e24a8538998b) (w 0x15a664c0f91379 0x28d4332405780aa 0x118a51ac2ef0b8e 0x2022665c5271336)) (q (w 0xbe449e863f150e 0x1d40864a878956 0x333e20c8614999b 0x2be2668c0710691) (w 0x1dba669c26f0832 0x335607980f700ea 0x1a0a66bc0f70215 0x2bdc2964cd98bce)))) (q (q (q (w 0x138c5f04cdb8c26 0x159c16f8c9a99bb 0x2e240d5862d0552 0xf42b181b09713) (w 0x41c029810c9937 0x2a2c30c8cca99bf 0x338e07c810699c3 0x15a2650c35f1941)) (q (w 0x1d441aa4b7d96fa 0x255c3324ce58d5a 0xa9458181b092af 0x17bc32389e299cf) (w 0x1184341868107e6 0x59a674c95112ea 0x8242c54ceb8156 0x254423142098b12))) (q (q (w 0x167c2a2856499db 0x3286650845899df 0x822553caa70a4d 0x15da678c59f0a8a) (w 0x119e23389a7934e 0x114a26dc3b309b5 0x277433f4cf386ba 0x33de11180ba99eb)) (q (w 0x33e62a085950aad 0xaba67dc155028d 0x18c267ec17902f6 0x9ec14b4cff8a8a) (w 0x340e18c88d89a03 0x20e2682c2ef102d 0x26ac2234d07823a 0x123424789729a13))))) (q (q (q (q (w 0x343603c810c9a17 0x30425fcc4a317f1 0x343e15482a3050e 0x340e29c86a11a05) (w 0x1152688c96708d1 0x259a689c489091e 0x20ea68ac4eb0632 0x1f846394d178b52)) (q (w 0x18d415e85a30b52 0x233424784910c6e 0xaf42d48b888923 0x38c2e3889f1186) (w 0x5bc17a81350cca 0x47408f88390676 0x1dec50786f71002 0x2e260878bf90946))) (q (q (w 0x1fdc1988adf0cfd 0x1d843ee87451012 0xd0c1a0827b05de 0x2d0a56fc3190c7e) (w 0x2b7c44f8c73857a 0x1a8435188d911aa 0x111c2528d069a33 0x236454a877f1356)) (q (w 0x22fc5c488d50d3a 0xd0419f84911a32 0x344c45b88bb067a 0x179467844919a16) (w 0x124408f833a9713 0x341e35185388923 0xa5a58ec4eb1639 0x95c0b34d0b93f6)))) (q (q (q (w 0x254454a4d198d32 0x34761af84589a37 0x234268fc4250a6d 0x1d408244918922) (w 0x23c0518aa29a43 0x1622551c8cd10b6 0x1c52691c5f706f6 0x27c2372c0f10dca)) (q (w 0x1f7455e4d25886a 0xd0c1a0827b05de 0x349e2088536957b 0x1192694c41b0a6d) (w 0x412695c341067e 0x20c1604d2d80f6 0x1a62697c105020e 0x4c19d4d318a0a))) (q (q (w 0x2db414b4d33803a 0x34d61ae845696db 0x6b269bc0e3052d 0xd743f24d398456) (w 0x34f604181089a77 0x2f1a69fc1191071 0xe826a0c343067e 0x135433a4d4386fe)) (q (w 0x31e663b8c789a8b 0x4a40fc81f0f0d 0xb545d78bcd0a2e 0x216c0918201040e) (w 0x351e326869d119a 0x34726a4c85b0fd5 0xd7c19d4d4b89aa 0xcfc0758d109a9b))))))))) (q (q (q (q (q (q (q (q (w 0x2abc45d4d118682 0x115c22c8435092a 0x351c0b788d91a9a 0x352445f8d4b1072) (w 0x352619d8341067e 0xbb422687730665 0x1dce19e834101c6 0x227c6a5c2bd0545)) (q (w 0x236418c87731a9b 0x351c252816f05aa 0x352a6a3c8390246 0x2fec3724d4f860e) (w 0xcdc158864705d6 0x1ce44ba87dd0666 0x111c3bd87710e9a 0x215c1a0833f155e))) (q (q (w 0xcf400480071196 0x1e13d83190686 0x3e445d84eb1a21 0x5c440e8075020a) (w 0xc646a7889f000e 0x168c46340079a8e 0x1dc450c8d410dcb 0x164c19e8341088e)) (q (w 0xd0c19e8aa497f7 0x34442d488c29a23 0xd0422387770f5e 0x1eca6a8c593067a) (w 0x35444434acb9596 0x1a7431b8635057e 0x35446a7889e9aa3 0x1e6a3800711b2)))) (q (q (q (w 0xd0c1a0863d0fb9 0x53c01981049aa3 0x1a0a6a9c33b0067 0x203c19b852b0c0e) (w 0x2544558874d0f2e 0x181e59384eb0f0e 0x181c45d80f91aa5 0x1a7446c8319067e)) (q (w 0x23c40e4d5391a2 0x221a6aac171029e 0xc6419b826b1322 0x19346a888d90e86) (w 0x9ec6aa8d530ce6 0x34b26a8c33b11a2 0x26541994d5381f2 0x4a4cac319164e))) (q (q (w 0x17e42fe85470bb2 0xc8c3378631159a 0x11044ca88d90c9a 0x233419f8d531176) (w 0x354c45d4547916e 0x151c34e88d9132a 0x151e45b8495067e 0x25944cac0eb0209)) (q (w 0x259618c83310e86 0x259446c869d1599 0x232405d82590496 0x147c40e80751546) (w 0x2a8409e854702e2 0x353c44f8d5105be 0x216c6a38007092a 0x352445b833b119a))))) (q (q (q (q (w 0x4a003c49111a2 0x341c29e850707ae 0x2d8c009413d8d46 0x48c2678d070a0e) (w 0x151e35188cd05aa 0x2334267813d0ced 0x4a09ec5470d46 0xb6c33984cb194a)) (q (w 0x1a8c2a3813d0246 0x12444668007117e 0x432003c33b11a2 0x48c18382bd16e2) (w 0x124400387e105b2 0x14ea003c33b11a2 0xde4238413d883e 0x233400e80cd01aa))) (q (q (w 0x17641678c7485b3 0x35406986310cea 0xaf444f4547819a 0x236418c8773020e) (w 0x22dc41c8c4702de 0x134426b83e1117e 0x3342a384950996 0x2abc46c42d985b2)) (q (w 0x22fc41c8c4702de 0x125426584d707c2 0x20e22a3c341067e 0x25443cb8b1d029e) (w 0x22dc45f88d9152a 0x1154351869d07ca 0xd0419f86730cea 0x145c34b45478a8e)))) (q (q (q (w 0xc4418c88d90d3a 0x15742fb8c749193 0x311c31886350d26 0x2abc27188d90d3a) (w 0x15761a0833f1362 0x15744b2c16f1a7d 0x157624a80d301aa 0x5ac40e85070279)) (q (w 0xa5c3798134827b 0x227c13d82ed01c6 0x20e445b813d1a96 0x22fc35184cf098e) (w 0x34c08784950aba 0x23644b28606827b 0x1a8c34e88b7117e 0xcfc09e867308aa))) (q (q (w 0x151c00e88c901aa 0x35446682d91176 0x1f743918296827b 0x9ec17680e305b3) (w 0x35342a3c3430682 0x15745d088b68abb 0x157606980d51a7e 0xa8c15d826b110d)) (q (w 0xccc19b82ed113e 0x138c34088110e9a 0x181e18c88bb08de 0x181c2758a7b0d01) (w 0x22fc4b281191072 0xd0419f83190aba 0x236406980cd01aa 0x22dc26889e88abb)))))) (q (q (q (q (q (w 0x18f4326855c8c0f 0x1f4081413d827a 0xd0419f8aae8abb 0x232634e8a208de7) (w 0x18d2551c0cd020d 0x25943794b718b46 0x2e8422a88bf092a 0x125422646f381aa)) (q (w 0x1a8c395866f141e 0x151c45f82970c7a 0x1bcc45b8b3f01c6 0xb7c19e8341067e) (w 0x151e15e889f04f6 0xcf41a080e316d9 0x157c2d18c748de7 0x1bcc45b863508ae))) (q (q (w 0x1934318866f092a 0x8bc2a388d90d3a 0xaf444f830b04f6 0x35408c88391546) (w 0x34e16a82df01a6 0x129415e8773113d 0x22fc083831912ca 0x11bc41c89bd188a)) (q (w 0x46430380cd01aa 0x11bc2388403003a 0x35446680d31176 0x1bca069c13d019a) (w 0x34c003413d894a 0x115a003c8d10922 0x1152069c45507b6 0xafc6864547983e)))) (q (q (q (w 0xda439384588c0f 0x18cc45c88c3151a 0x412393c8d5119a 0x1ec393869702aa) (w 0x2d0c55e863f11b2 0x9ec17c8607110e 0xb5416b8d4b113e 0x18ac06a83490246)) (q (w 0x12ac2a386270c5e 0x22fc46a885b1072 0x5540a986968c0f 0x2af431f88d90e4e) (w 0x221c44f827b05de 0x43408282bf057a 0xcec00388d500f6 0x1c9e315862711a2))) (q (q (w 0xcec39384951a39 0x181c08c833b1302 0x181e00388d10922 0xbbc393cc530665) (w 0x216e288897c8ee7 0x227c45cc2df1a95 0x200413d866312cb 0x2fe43b88a0f0fba)) (q (w 0x3e442d88d90c7e 0xd0c1a08c650c5e 0x22dc45f84a311a2 0x22ec00388d50c0e) (w 0x9e413d896490b7 0xd0431f87dd0cc6 0x20043b888d50686 0x3542374965941e))))) (q (q (q (q (w 0x2f8c1b383e692fb 0x171430480850822 0x5bc33281370a5a 0x43c41c84dd05ea) (w 0x1ebc3bd86f70946 0x20044d587990eee 0x235445f8bf9141e 0x16a45f14085916e)) (q (w 0x106440e8c5b0b26 0x165463188c6826f 0x355226ec8c317c6 0xf842ee81ab061a) (w 0x11bc31585650ad2 0x14b426e85a906ce 0x1ddc3d784a3026e 0x23545fc89ab0f32))) (q (q (w 0x22dc45f80850236 0x23344be833b0026 0x3112042c8bb01f2 0x128c5fc808512ca) (w 0x22ec46a88b7117e 0x4de1348336810b 0x13761bf85a313ed 0x2344248885b0109)) (q (w 0x4f2042c0070c0e 0x182c44f827b05f2 0x221c08c8bfb1072 0x128c03d80830676) (w 0x254469580eb020a 0x21446a8bf90ee2 0x234445f8607116e 0xb5c34b4085800e)))) (q (q (q (w 0x2b7c44f413d85b6 0x182c44f42d7857a 0xb6e2c988d515be 0x2364248c6a10c69) (w 0x1e7a16dc59305b6 0x2364303c63f195a 0xd0c1a084e30a12 0x16a431a460984f6)) (q (w 0x1a8440b88c30def 0x227c17782d711b2 0xb5e15f82bd110e 0x1c04288d5196e) (w 0x27742bb485b91a2 0xcfc2f3896312cb 0x9e445c497d8686 0x1ea43a687dd0662))) (q (q (w 0x221c5f1826b0f66 0x231c5b786390b4a 0xc6456f889f12fa 0xb6c42d88d90c7e) (w 0x21416b83430682 0x1e468800711aa 0x18d2042c3190cfd 0x125429b42d78b3e)) (q (w 0x185432f82db8822 0x252c3d787d10ffe 0x235446185c717c6 0x22e6262845890b7) (w 0x221c5f18a1b1a81 0x27763968298937b 0x2a8e236805d08dd 0x164c4dec5af1379))))))) (q (q (q (q (q (q (w 0x19c255ec5a90dca 0x82e16a820b0c66 0x82c0918307054d 0x1714313862f0876) (w 0x1554551889f030e 0xcf44618d110ab2 0x164c00680150686 0xe1c239420b910e)) (q (w 0x82e2d4820a85ab 0x6f42718b071889 0x1ce44a5880d0416 0x35043df87b70f76) (w 0x231c2d78593110e 0x82e0038abd0b46 0x31121c3c59912f9 0xbbc45f84a314b6))) (q (q (w 0x182c44f827b0c12 0x10d45044609837a 0x3112304c609116e 0xd0c1a0827b0c0e) (w 0x262c44f460789c6 0x2f8430488870c0e 0x182632d85548c0f 0x179c18c8b9f0aed)) (q (w 0x221a32dc69d11b2 0xcfc32d4a098b32 0xafc504465b8686 0x235431a86390cb6) (w 0x1c5f084e30c0e 0x10ec00c46078416 0x27dc238847307fa 0x282602a805b0746)))) (q (q (q (w 0x18ac23881551545 0x28242c64aa38716 0x231c1c58aa31413 0x1c466820b0c0e) (w 0x164c2cf885a8417 0x207431e826f0c6a 0x642fb841f0d26 0x14e429d84cf099a)) (q (w 0x4f400a88cd0246 0x1c3508a270d42 0x341444f413d8a12 0x230c15f860b110e) (w 0x17740d6441f91aa 0xd8c2b285dd8ad2 0x18c424784410032 0x1a1c15f860b0fc2))) (q (q (w 0x107c2a28cf10bee 0x3400a88cd0c72 0x4f445f820b000e 0x4f65b885a30d3a) (w 0x227c443859b1a21 0x33c430582bf1186 0x203c18c86830bca 0x18e43bf8ab11296)) (q (w 0x181e54a84eb0b46 0xe8a513c341067e 0x168c3054aa3991a 0x235456f889f160f) (w 0x236451388bf0d46 0x82c45d813d16e2 0x289e18c82b0827b 0x158431a4b3f84f6))))) (q (q (q (q (w 0x1a5a2b0c96d1982 0x262a5b6c69318fe 0xe1c4be88870b26 0x2b7c18c889f1317) (w 0x1a8c46c88d50c7e 0x1ce45304ba18d42 0x186c5fdc7bf17c7 0xcfc2f383870afe)) (q (w 0xe1e18c81bd0686 0xafc443457f910e 0x22fc5d0863b070e 0x15fa60fc13d118e) (w 0x4f44638c1f0b5e 0x19346528b6c983f 0x16a44de4c458a12 0x341e31a89bd8b26))) (q (q (w 0x2e8460f88d9188a 0x2e8609e88c7117e 0x2db40e8837d00c1 0x2324326832302ae) (w 0x118454a84e311b2 0x1c409e8341067e 0x82c45d8ba101ee 0x35043de8ab1000e)) (q (w 0x18d42c985af110e 0x1e09e88c71a0e 0x1a0a0abc5991a81 0xbbc3f241d18632) (w 0x182c20f889f06ba 0x61c46a89bd0c72 0x1f965fc81e1116e 0x236434e88d504d6)))) (q (q (q (w 0x26ac4aa8ab1152a 0x1efc3db87bd0e1e 0x221c0de85991a82 0x231c5d08007159e) (w 0xcfc10588bb027a 0x27ca003c8d10682 0x1c4082413d886a 0x2e865bf86768417)) (q (w 0x271e07d8503138d 0x14da60fc27b0ec1 0xd641ce4d078842 0xd7422c4d3f8842) (w 0x25fc50a80189a8f 0x352621c8454942b 0x34ce46680191a65 0x285216ac0fb05a9))) (q (q (w 0x1c407d83811a7e 0x34fe11885e2942b 0x14da6a6c4391a69 0x342c2254d4f8a0e) (w 0xff41ff86989a17 0x355627e8d329aa3 0xbe43794d578a0e 0x133446a88390de7)) (q (w 0x19ba6acc4950996 0xf4c1eb84530c4e 0x357603d839c9ab7 0x182a6afc0710719) (w 0xaf45ac88c7137a 0x227c13d8d58937b 0x131426588b7137a 0x9ec3794d598a6e)))))) (q (q (q (q (q (w 0xaf431b46f391aa 0x1bcc6b1c89f1ac3 0x133429788b71072 0x356424a84c50996) (w 0x14f435189bc8de7 0x2b7c46a48398de6 0x356635086a311b2 0x1bcc41c889f0a7a)) (q (w 0x168c4be88c68de7 0xbcc56d48398b26 0x1bce37988d092fb 0x236256dc63511a1) (w 0xafc4684d659446 0x221a2bfcd650afe 0x35942bf8387131e 0x234456d86e511a2))) (q (q (w 0x1b9611785e28aff 0x262e46a863f1315 0x1694443826b10b5 0x355c30585930b3e) (w 0x262c46388d50c7e 0x23646ac889f0632 0x15fc35186f30d42 0x20e4305457f91a2)) (q (w 0x2364681889f0c7e 0x18d429986a11ab2 0x15fc4688659157a 0x20e620d8d328de7) (w 0x193c68b485b8976 0x15fc31a885b1072 0x234437988d50d46 0x1bcc1fe8d548de7)))) (q (q (q (w 0x169431c46f38afe 0x15fc21086f29073 0x252c6888d628aff 0x231c4618d410f6e) (w 0x16bc2d185a9110e 0x184a379c6350b26 0xbbc332485b84d6 0x263e3ea86109317)) (q (w 0x221c1c38607118d 0xd0419f8639057e 0x231a303c57f117e 0x181c2c985a30cb6) (w 0x22fc33c84eb0d4e 0x3282303c6f30afe 0x33bc542822b07c2 0x2b3c45b835d14ee))) (q (q (w 0x151446a88cd17f2 0x15fc45f8639083e 0x1bcc30388d90d3a 0x196e177829487c3) (w 0xf863bf89ab07c1 0xd0419f85a308c2 0x221c3dd815695b7 0xcfc2308acf0f06)) (q (w 0x55e56d88c70682 0x1c3c4d589550fc9 0x16646a087bf0f6e 0x2b3c443826b037a) (w 0x2364379869d11aa 0x1f962bf88bf0c0e 0x1c69580eb02c5 0x33c4346815709c6))))) (q (q (q (q (w 0x1f9446383e1083e 0x1bcc34e8abd0c72 0x15fc45f860711b2 0xc5c0c48a72800f) (w 0xa5c5fc816f0626 0x1dc419c8331052a 0x232c42b87430e46 0x15fc45f8009000a)) (q (w 0x2692002c2ef04f6 0x2fc418b84f70312 0x20041988525052a 0x283c3a287990e5a) (w 0x128c5fc8af50ef6 0x221c1358d25116e 0xcf446588570756 0x1c45d88bf075e))) (q (q (w 0x15fc32c86a70cf2 0x2b3c177827b0de6 0x196455e860b113e 0x55e32c89bc8013) (w 0x16640028a190af5 0x2b3c443826b037a 0xcfc4638157113e 0x1fc1d140058686)) (q (w 0x141d5c37f02af 0x104420c881d157a 0x15fc45f86590012 0x310a002c0071176) (w 0x10f416740098e72 0xdfc5048c6e875f 0x1ea468843e18b46 0x3ac271859b18da)))) (q (q (q (w 0x1514167846d1186 0x221c44f83e10c56 0xdfc2d18acf0c16 0x235434e88d9119a) (w 0x1c45d86f3000a 0xe1c5678886800f 0x1a7446c8007118e 0x1600288d50de6)) (q (w 0xf82003c99f0d05 0x20c3f942cf8a8a 0x107e1ae839a870f 0xe8a27bc1870ad9) (w 0x5bc199457f86f6 0x1bce07c81048c0f 0x23423f2c0eb0565 0x10ec56a4005800a))) (q (q (w 0x207621d846e8fe7 0x18ac2b48d390ac9 0x22de038810a90af 0x18da463c26b0661) (w 0xe1c08448cb8d3a 0x267e11481ac870f 0xaca4d2c0770739 0x743c549bd92d6)) (q (w 0x282647380190026 0x3222539c3211619 0xe2e239846f0716 0xacc18980c71505) (w 0x29fa55ec2af192a 0x18fc5198a5b0a3e 0x92c3014a5b8632 0x68414282a095ab)))))))) (q (q (q (q (q (q (q (w 0x2c361b78b2695b7 0xe6c1d284051abd 0xf3c23c83b097f3 0xc7418f89e29887) (w 0x322601e81ac98db 0x26725cec41d1739 0x30b24cec4a30c7e 0x1af2616c20d1542)) (q (w 0x2bd2681c0dd01ca 0x108400c4d178946 0xb4c1064d2b8836 0x19cc337822f1a67) (w 0xb435e8c429a73 0xa5433182970cc2 0x1fbe3f782969a83 0x41264ec43b1939))) (q (q (w 0xbe451e4d5581ee 0x2f4c0cb4a3d8c7e 0x1c5435c86fd01de 0x86c3324d578e32) (w 0x95c20686009ab3 0xbdc6ac82949abf 0xc326acc95513f2 0xdda186c1fd040e)) (q (w 0x2d145da4d6387d6 0x13ac4a24d6594c2 0x166c2ab4d678632 0x5dc0bd865a9ad3) (w 0x35ae390876c8cb7 0x77a6b2c26b1ac9 0x298439a8b1b14da 0x5e415f884f04d6)))) (q (q (q (w 0x213a6b6c17702f6 0x9bc135881500fa 0x35b66b68106902b 0x213c0ef8a670cb5) (w 0x5e415e82bf10a6 0x20540838d6f82ee 0x220434e887d00c6 0x77a6b6c1051ada)) (q (w 0x1e439a884f1636 0x5e407981750566 0x18c075817702f6 0x432029c81500a6) (w 0x21f432d8853057a 0x359c440869d02eb 0x1cdc558873113f2 0x5e415987391022))) (q (q (w 0x1a8c0ba481582f6 0x1cc44fc881510ce 0x5e407c88630566 0x35b402980eb02f6) (w 0x5d61358bb480a7 0xbd454548158e1e 0x2d342bd4d678956 0x35b632087dc969b)) (q (w 0xa926b8c5e70af1 0x3ac0854d738c5e 0x35de0d38b0e9aeb 0x35e639a8b1b02e9) (w 0x19a6bdc3111781 0x358443c4d7d8d9e 0x35fc34e88789aff 0xaec0ba884e9aff))))) (q (q (q (q (w 0xaee39a8b1b10f2 0x2982607c545181d 0x22040bd81790576 0x1eec6b842bb9afe) (w 0x5ec0bc8a610e6a 0x2d6443c4d7182fa 0x220415d8d7110de 0x182c43c42bb9afe)) (q (w 0x220215dc2bb0b26 0x5ec0bc869d1aca 0x2e7e5cf85789acb 0x15e26b8c5af0c15) (w 0x20543d94d7f9432 0x213c43585c70aae 0x5f40bb85af0b52 0x182c2c982bb10fa))) (q (q (w 0x25c625189708577 0x21e22aec2b90ab9 0x27e432d42bb8576 0x35ba6c0c2bb10a6) (w 0xafc427826b14da 0x1cc415980eb10f2 0x29b60bd81791b02 0x15946b7c3d70749)) (q (w 0x360e1eb85649b03 0x29b643c8a6d0c71 0x16bc4358519109d 0x214c0bc8a6d0b52) (w 0x18d228cc8790576 0x8c42f04a6d80a6 0x12845ee4d8587ca 0x22043988ab89b0f)))) (q (q (q (w 0x5e431e864d0ec2 0xaec429817d02f6 0x362e31a88789b13 0x1254271852710cd) (w 0x220433988c91692 0x2ae416f83110652 0x254c4da829519fa 0x1c1c382870d13f2)) (q (w 0x213c6c5859302ea 0x5dc0bd8179057e 0xaec4298d8910f2 0x5d628c887d0856) (w 0x14c0ba863710f1 0x16a4536417590f2 0x33f62d78a6c90cf 0x213c53685931029))) (q (q (w 0xb7c534481599fa 0x5ec0bc86270ce2 0x21f467e884f1aca 0x1ecc2ab85c50a32) (w 0x164c0bb817d102a 0x115c15d885314da 0x20543d98559069a 0x5d442f817d02ee)) (q (w 0x21aa0baca6d0b26 0x14e20bac17510ce 0x9c4528417d8a12 0x205604181048a33) (w 0x1d8242fc3fd0a79 0x5d443c48678c8a 0x29464fd844882eb 0x33f631f88030cc5)))))) (q (q (q (q (q (w 0xa526b2c36d0741 0x21ba6c4cb1b0e52 0x2ed44358599059e 0x5e40ea826b053e) (w 0x218c15d885310e6 0x5d63948b1b02ea 0x16bc0ba89f5109d 0x2ae20bac175109e)) (q (w 0x5e44c8884f1af2 0x14c2c982bb10a6 0x252c2d48bde82f3 0xb7c62387070b8a) (w 0x9ac14a8881176a 0x5ec4c8884f02f2 0x5d415d885302ee 0x21f2029c0530b26))) (q (q (w 0xaec42980530cb6 0xeba029ca6d02ea 0x14c43c417581ea 0x5de2658ba080a7) (w 0x1f8408e86570c61 0xd0c2a14179958a 0xaee1a1873c82f7 0x356a1a1c3e51a7d)) (q (w 0x16d462143af87aa 0x195e2cc8a808a87 0x250a32dc595179d 0x19345e6473d895a) (w 0x1f162da87c4909f 0x2fca429c16f14c9 0x99c630425f84be 0x21ae2cb8b5a90c7)))) (q (q (q (w 0x306a427c69d109d 0x166412f486f878a 0xf6c1ef814a84bf 0x125c25083b08297) (w 0x21e62a08aa490e7 0x53a43ec01d186d 0x250e33b88819b0a 0xb1406388d71505)) (q (w 0x78414c82950472 0x1c3c3968a9f0566 0x14c0de827b0e72 0x784109829494cb) (w 0x9ec387872d14ca 0x30fc0f04213837a 0x6f42cb823b0482 0x31c35c423b90d6))) (q (q (w 0x1564159802f11ae 0x27e44a589530532 0x1413d87070e0a 0x6f42cb818f0a82) (w 0x9414c48d780a6 0x1413d872d0426 0x1ecc30285568427 0x78c0f082138426)) (q (w 0x6f42cb871911ae 0x63c13d823b0a82 0x8ee029886b0b6e 0x78443585b70425) (w 0x15040de859703c6 0x235e0ca82988427 0xa6a532c05319c9 0x125416f844913f6))))) (q (q (q (q (w 0xaca536c66f0ce2 0x130c4f74a81837a 0x25444de49ef8c9e 0x2b9459049bd92a6) (w 0x2a0e30d86210cc6 0xb1e16282c7055d 0x305254eca9d0af1 0x1e4c27a4aa59222)) (q (w 0x17242aa44f58e3a 0xec424d84468f27 0x2b1602986bd14ca 0x2b9607682830565) (w 0x26ac2568aeb088d 0x8fc2fa4aeb92aa 0x1ab437080e69643 0xae469e4ba180a6))) (q (q (w 0x2f3607a8106976b 0x2daa5e7c5f90d35 0x3cc3d34a939526 0xbbc52d4bdf81ee) (w 0x217c29c4a5b84f6 0x2fce34e8a7c90bf 0x128c292899b127d 0x3b40778ba09337)) (q (w 0x306e2678674982b 0x8de11b823f0c25 0x1f1261bc94b0fc5 0x85e3068613042e) (w 0x9ec61fcc530661 0x8b46994c438632 0x5840a3814904a6 0x134078425382c6)))) (q (q (q (w 0xe2a078c2b1055e 0x6c007850301fa 0x2016402868298a7 0x155c1e585cb13c5) (w 0x2d02630c0530ab2 0xd7c4d24b4186fe 0x1914277867c934b 0x34ce3af837699cb)) (q (w 0x14c27784f113c5 0x200c3a683309a7f 0x14ac1e285269ab7 0x2d3e0298b4e9af3) (w 0x28323f8c0530fe1 0x14c3564a0d80a6 0x2e029800a8d5b 0x1af2358c0530d61))) (q (q (w 0x14c35946bd80a6 0x1ae602986b88d67 0x1c6a38cc0530e31 0x14c38a471b80a6) (w 0x1b7602986dc8e2b 0x7ea36fc0530dbd 0x14c22741fb80a6 0x278e02989e2889f)) (q (w 0xbea12dc05304b5 0x14c67442fb80a6 0x2af60298abc99d3 0x1fba636c05318d9) (w 0x14c6a047ef80a6 0x340e0298d029a83 0x712029c0531aad 0x303a6abc6b90e06))))))) (q (q (q (q (q (q (w 0x1ae438c4c0f8b42 0x179c2ca8b9e9b17 0x1ab43654d8d8a82 0x65c35c86fe9b1f) (w 0x364e27886829b23 0x1d84227847d1ad5 0x125c63e444f9356 0x13ac3414d6b89ca)) (q (w 0x4c00c87a69b2b 0xec26cbc905003a 0x13c1f58d998d7a 0x1494017834f018e) (w 0x11242238461127e 0x203c4d58781136a 0x13ac21588091016 0xce4189825a9b37))) (q (q (w 0x5bc6254d9d8666 0x367e30f85789897 0x368639c8a190566 0xe726d1c18f0531) (w 0x169c2c54da587aa 0x8bc0a74da78c5a 0x6043cd4da98462 0x35424781228f37)) (q (w 0x1c5c3c684b48247 0xa5c0168d90896b 0x6a42b64717852a 0x7f4103830a8f1b) (w 0x36ae0638ba09b23 0x36b627484e50ec9 0x27e425880e31669 0xbb469b4b3592aa)))) (q (q (q (w 0x343c31784569b5f 0xdda687ccdf0546 0x2a7a6d8c7650e9e 0x18fc4b14db3837a) (w 0x36de2f38a289b6b 0x18ea6dcc5cf13c5 0x2aac3ec4dbb8b52 0xc7410e823a8fb3)) (q (w 0x27e413d8db3052a 0x155c3828a1912a6 0x15040c787071296 0x2b2c2ab4aab8b2e) (w 0x36f655581e09597 0xa6a473c4a311cd 0x79a6dfc7530062 0x37060c7827b1b12))) (q (q (w 0x159a699c6bd1a65 0x32242b24dc3830e 0x16f41018c898ace 0x3b423142038b82) (w 0x371e21a8cc89b8b 0x3726223802f1829 0x278a6e5c4110c29 0x3e40814dcd862e)) (q (w 0xb84175871a9b9f 0x374e4dd83309ba3 0x36f26dbc5951b6d 0x36f62cb81bd031e) (w 0x375614a818f1221 0x2d5a6c7cd8f00cd 0x9d25abc37301de 0x1bf438a4dd783aa))))) (q (q (q (q (w 0x190424d865e9bb3 0x377607c84729bb7 0x170c16f82ef16e9 0x28340f04b758b7a) (w 0x378638d87cc9bbf 0x2e3a6f1c5eb13c5 0x8ea55acab50f6a 0xb9c0c78cf91436)) (q (w 0x286e2e3881705ee 0x225c45782031222 0x9ac6de89109bcb 0xaf444b8203115e) (w 0x1a744968639057e 0x1a8c48282091236 0x379e2e085bf0c6a 0x37926f4c5c915f1))) (q (q (w 0x246c31c82bf057a 0x24a42e085bf0412 0x31c38b4de59bce 0x9ec6d982970562) (w 0x2ae44be8b6b0386 0x1cb439c863f05de 0x36d440489551022 0x6d455c4deb8632)) (q (w 0x17062e085bf0b16 0x170448d83191b69 0x1fdc4ba88030e72 0x1a84496863f16d6) (w 0x241430588af05de 0x18d46f389291bca 0x24444fa82028b83 0x321a101c60b0b82)))) (q (q (q (w 0x1ff43ff8a190f5a 0x111a2e0c5410fee 0xc9c4b149f58856 0x1f3c4068b6b0c1e) (w 0x1edc50c87bb12aa 0x321e31f85e70b8e 0x379610185af112d 0x233a4dbc9b70671)) (q (w 0x97c3cc89e30316 0x105c20986430c82 0x16cc62c89590a4e 0x33b212fc5c7119a) (w 0x155408487a901d6 0x11541a683970852 0x1254473859308b2 0x5c465a882a8b67))) (q (q (w 0x164c2d9825e9057 0xaba12fc5c70a82 0x61c152895304f2 0xcdc56588af0e86) (w 0x1a6c18881bd1436 0x171c415825f09c6 0x16fc2e1869d1252 0x15046f2826b0b26)) (q (w 0x246c47b85a91222 0x97e10186370b46 0x149c3cb8a190cad 0xc6419a45b389d6) (w 0x16cc24a867505be 0x24b435384eb1056 0x170c47b863704be 0x246c28d8de50b7a)))))) (q (q (q (q (q (w 0x80c2d489110b46 0x17244f1425f99c6 0x32dc48243358b96 0x32c448245b384be) (w 0x321c32b425f84be 0x164c48d825f1252 0x16cc4968de50406 0x259c4b5883284bf)) (q (w 0x29ec57445b38f3e 0x97c2d182028b7b 0xb7c198425f9222 0x80c2d4825e9057) (w 0x20ce0c7829484bf 0x36cc48d859f1ba9 0x1d0c3a2895313f2 0x9ac5ba827b0662))) (q (q (w 0xaf444b88af119b 0x24b434a8311057e 0x97c31985bf0b86 0x356c5b545bf8406) (w 0x36d450583308b87 0x22bc18c88cc91cf 0x16fc15f82bd112e 0x80e101825f0c66)) (q (w 0x97e0c5826303cd 0x16fe0c883510ab1 0x185244bc3151839 0x1aca437c5c910de) (w 0x1852457c7150376 0xf1c2eb48cd84d6 0x241631f8ae891ef 0x278a488ca910a55)))) (q (q (q (w 0x24a6170891b84c2 0x1c02496c0490d65 0xf1430a49598dbe 0x25664ac81c492cf) (w 0x25ae54885cd0c19 0x1c6250dc6ab0d25 0x2baa53dc31b062a 0xdc0864b758856)) (q (w 0xa6c0c487f098b3 0x375601b845899db 0x15e26f2c06b1aa9 0x179c5748de78c2e) (w 0x37be07786b29bdb 0x37c619881d7153d 0x105c5488a65177d 0x2d5e0e18b569be7))) (q (q (w 0xc5c1948d8713c5 0x8f412085789beb 0x37de07c8a448483 0x1b9e078800b0dcd) (w 0x4da6fcc1bb0d71 0x394359413782e2 0x80e10189249bf7 0x1c84492c18b0e31)) (q (w 0x12402881e49bfb 0xfb43094dff86ee 0x4ac19843ed87ee 0x380607786bc8257) (w 0x30361a78c0d088d 0x13c423083f31915 0x1c7c3c784b69c07 0x381e6b184609c0b))))) (q (q (q (q (w 0x21cc1d8834f088d 0x382e02881e29c13 0x2992706c6430cc1 0xf245324e0f867a) (w 0x384e506829e9c23 0x38562da85bb165d 0xec270bc2ed0535 0x13bc278863f16ea)) (q (w 0x2c4e1a78b129c33 0x386e17581930535 0x2b3270ec3291621 0x2e3a70fc5f90646) (w 0x357c34d41d783ae 0x1c43c84e2182ce 0x38961728e0c9c47 0x389e1b781b913c5))) (q (q (w 0x21ca714c2c90fb9 0x946094e2b8d7a 0x9401681e69827 0x16ec2dc87dc804b) (w 0x2e0e1918b829c5b 0xfae1f583f30c19 0xa6a12ec25d0e29 0xec2717c18905d6)) (q (w 0x1a0c34083f30c8a 0x38ce2f786829c63 0x257613d818912b9 0x257271ac5db0ad5) (w 0xb14340495d831e 0x1d541aa42c58c8e 0x1d561e484b70f1e 0x175a3c7c17b0fb9)))) (q (q (q (w 0x126c3b24e37879e 0x99412e4e39895a 0xbac1708dde84bb 0x1c5432487dc84cb) (w 0x377e2ba860c8c93 0x38462248e110895 0x1dae23e82c90ed5 0x2c6099812d0161)) (q (w 0xb3615782cd0fb9 0x197a71dc2ad0661 0x124705465f8c36 0x13402281e29c17) (w 0x1852022ce0b08ca 0xf3c4b34e0b8796 0xe44cf49679c0a 0x38fe03d87949c7b))) (q (q (w 0x259e1f6847912cd 0xec2720cd2710b5 0x1f72705ca911c16 0x133c29c428d851a) (w 0x1b6e07686da9c87 0x15f2722c0ed08c9 0x179c3c74e47837a 0x143a9467b8cf6)) (q (w 0x1592724c02f0f1f 0x3b45dd4e4b8c4a 0xc401481e29777 0x6b2726cae50d7a) (w 0xea41aa4e4f8bb6 0x836101820c9ca3 0x2a82546c2031519 0x80c17e4aa18406)))))))))) (q (q (q (q (q (w 0x2a161018a8485fb 0x2eba17fc20305fd 0x80c0094baf8406 0x6610180188027) (w 0x2f6a00ec2030039 0x80c6104bdb8406 0x28561018a149843 0xf8269cc2031a71)) (q (w 0x80c16743e18406 0x34ae1018d2a859f 0x94a616c2031859 0x80c43e42538406) (w 0x80e101879a90fb 0x9723cdc2810fb9 0x1acc6c781dd17fa 0xa0416641dd800a))) (q (q (w 0x2b9460980e684bb 0xec41e1852c81cf 0x145d086bd02de 0xa0471442cd805e) (w 0x78410d81989743 0x2ff607987908333 0x190c3cd4c13820e 0x38a600987ca8f37)) (q (w 0x1c62729c3f109e9 0x31b427a4e55862e 0xf946d485e098db 0xc1c72bc14f0cea) (w 0x5fc1524e598c9a 0x397600e87909cb7 0x108420d8d2b0026 0x249635c89249cbf)))) (q (q (q (w 0x3986210841b17a9 0x4c00e80190f49 0x399634f85389cc7 0x38a600e80191c51) (w 0x41a72dc1831cb5 0x356438b4e6781d6 0x4c00e876e9cd3 0x39b62a085569cd7)) (q (w 0xfa737c3230419 0x16b45be4e71811e 0x186c14a4b7d8342 0x39d652288189ce7) (w 0x397600980191cb9 0xa5438b82110661 0x39de07588148e2f 0x39e617082eb0e31))) (q (q (w 0x198a73dc2f51069 0xc8c68c4e739ce6 0x39f619186989a33 0x19d404880930bc1) (w 0x35942324e7f829e 0xdec4a34e8181d6 0xc8c5e74e83883a 0x3a161918aa0979f)) (q (w 0x3a1e34d86551cdd 0x15942b68185033a 0x3a2e68c8bae9d13 0x2ea746c2eb13c5) (w 0x53c0a88aa104e2 0x65a0a8c08f028e 0x10143494e8f8df6 0x94a748c38d0806))))) (q (q (q (q (w 0x28c0af4e93823a 0x5241298aa10d1e 0x7400c801e8d1f 0x5c4570401f8026) (w 0x53c1388aa095c3 0x3a5621180930186 0xe7a74bc11904a5 0x19042414e9987ae)) (q (w 0x3a7618486749d37 0x3a7e17581930529 0x17d45908317153d 0x39ae00c8e6a9d43) (w 0xd446cc4ea396c6 0x3a9e1f486029d4b 0x335a11ec23d0389 0x3cc74b4cd780de))) (q (q (w 0x71611f81c49d2f 0x3a5a11fc5ef0cfd 0x15046064ea98036 0x2ba2755c94b1356) (w 0xdbc7028ead8c8a 0x3ac620882169d5f 0x183a5fbcbf70661 0xfac6994eb38bde)) (q (w 0x2a7c0e286829d6b 0x3ade5a8858a838b 0xfa75cc34d073d 0x3af62b68ebb8686) (w 0x381257bcaf70c25 0x12944d64ebf8792 0x7ca4d6c42b163a 0x357c0b241f38b5e)))) (q (q (q (w 0x3b0e04a81449d83 0x37b24ccc69d1331 0x1e0c55887bb101e 0x19f45c488aa9d8b) (w 0x6745874b8995d2 0x3cc07b88d29d8f 0x3b2e25e87f49d93 0x936127824d02cd)) (q (w 0x29ce1068ad114e5 0x169c5e785f91871 0x2d0c7644ad18392 0xb342234c399a7a) (w 0x3b36527882c859b 0x3812767c5070fe9 0x67c7644e05869e 0x47c6554ed18552))) (q (q (w 0xc1c7688bb49957 0x3b4613980c0976b 0x143c3fa4ed3841a 0x252c6068e309dab) (w 0x1e6430b86bd1356 0x366c557868101c2 0x26b458e8bb909d6 0x5bc252842b0632)) (w 0x13ac68a893e9773 0x181b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,38387453493361538668937248),(4,1400689310483333182),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,981897982155915292),(18,10920940892388331790341),(25,990895282651840645),(34,846840451219166216171825692679),(41,3456759802112935745219127364654724322785640452),(43,1044962122310688903),(66,210015244730478),(88,673467491848248150193405566990),(100,1270046982634954773),(101,130869245464505973024653331),(105,14295908557),(107,118209446625427),(115,51513589113282507936275582623726927893),(120,11438233373679492153362),(139,155039394127890),(145,116010960257179),(149,11806195456741503901717),(155,1441205211233591313),(158,139102651064477),(159,66800826086393288456257672),(165,923346238124040346),(168,5131994374424251515525739073044613),(171,127557309087889),(186,15503909011),(187,1153060607928934588),(188,76776087722471078795387035),(189,222108194734179),(190,140754602959068),(203,10773348923201055662084),(204,49187358577548517910310562427864137732),(214,810742502202318980),(215,1026924631305814181),(216,1026915284316102788),(217,1026919682362613892),(226,63476925073653995207123740383405998086),(231,95668787273862),(232,210015244632158),(233,126455515504774),(235,886398317425758372751909134373),(238,6287861445940338503377849872859140),(249,9187307307807158878344),(253,1806001728584532012),(257,1040433780048076967),(260,9187550532977523703905),(261,1228935),(262,102266259734690),(265,108209781791927237704228900),(267,61147003097275227364555517762478899266),(271,130870204740245898366582796),(283,1657381842846081063),(285,108202661339683947062591529),(286,10847144917140509089798),(287,1720444884831682607),(288,13208337187768711503919),(289,128452426897000134244352014),(294,122057536102550),(297,8191345249716041629846),(301,1819512527466668073),(302,15238406774650147659814),(303,10920940921525658525704),(306,3300654586388159899675400504979053442463055876),(324,102266662445202),(326,124826092322162294972129317),(335,1333121018595975206),(347,26297162157932335048474646),(349,224307217989731),(354,1720444882952626235),(355,170428396429350),(358,32156827292259456736546466441018700466509089751046),(359,1121523316177952936),(360,126035017979635242799349786),(362,122060220784775),(363,140754200355045),(364,36875853429412795251048468),(365,123709957054545),(372,1711436584052023325),(381,307041168527758110209454997532),(382,851279847053607069),(383,1139514621721690274),(386,9445872477612233072813),(390,138551150149807),(407,18740564052032768300023828),(410,269902968825080357342314709038),(413,80273342496835),(417,16913375373),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(425,309517050082244044739005718560),(426,1459221259950268420),(429,112713230590085),(437,1026937276964839556),(442,1468220762757849127),(443,1468229558850871302),(451,1026921882258391190),(453,8523395679379461947524),(454,1035945575865442438),(469,1044962121573073041),(471,1153060607123661005),(472,15053020595190753755202),(474,923326993851793540),(476,932334193106534532),(478,986377388634980484),(479,119860593524899),(488,128452353245149422426816524),(496,1121523315976626344),(501,1657384043480211527),(502,1657381843852976176),(508,128452427041132916653998094),(527,1044961021927227590),(544,981902380739747986),(551,20941183859800062961673525163811383460534279850194700551110660),(563,272378244514564324466885181462),(570,70126220933327874010955926),(576,3449173),(577,126035018123768025208995866),(581,1927609368179417180),(584,140204444549345),(602,2150173130585465956269840052797468),(621,8265136760400524206236),(622,1121523315238346888),(624,1135030266232471708),(627,119688342092277903713206338),(634,311992929976338370547801489474),(635,1062977070777794597),(652,936844941103079560),(673,15053034108739421585474),(675,9298167939327208341660),(677,126035018191326966817792050),(686,99517144940689),(688,77380587629359780612243669),(703,1044962121103302792),(705,75264413966151874183225470),(706,562996686222671901),(707,1724939137671036976),(729,4686035996358532907030),(734,38387896242240905932324934),(735,107598235323386772274356229),(736,115154243088435586265817129),(737,4612235513111425548336),(747,13429788191944442740780),(750,4807505549463016331527576549130372),(752,130307430383788),(753,138554371571884),(762,13503584176538181550126),(767,139654017630414),(768,131407076245678),(769,139654017433774),(771,1441205211233746973),(772,881451091441421184915596673085),(773,16712007861),(785,1909593318791725106),(804,8377615646859404097766704512614444),(805,14610388828108989612090),(810,140203706269883),(811,1612358492500041769),(813,1612358492500041798),(815,1711436585126035507),(829,1022660578643478133876143570994),(834,7748766872050519959116362566647870),(839,5213210694031190230581831269531793),(854,1751936540138848260),(855,1878051627853299732),(856,1769950938648330244),(857,1787965337157812228),(858,4612100396326377136148),(859,126033542186047456325828627),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,945855437886111891),(864,15385147558008749203476),(865,38386973855493776128655380),(866,3137893),(867,1445714860993806384),(868,176475777441830),(870,3318025),(871,3350793),(873,3318029),(875,3481873),(876,3547409),(877,129660504256460463429287955),(878,1751958533056086060),(879,1769972931565568044),(881,3318037),(882,138554371571901),(883,767548818697306953360269688836),(884,170978219261984),(885,3186971),(888,3318043),(889,1761416),(890,3514653),(891,17181909221),(894,3252517),(900,1337622421817655328),(901,38387896273773801046261808),(903,3547433),(904,128452353101016640017170444),(905,124826092160020613624643610),(906,1783483730447679532),(907,435612606965043339685143058709363996901382),(908,1819512527466643500),(909,1842030525603495980),(910,14499618272979467206722),(911,14794766178158820032578),(912,14942340130748496445506),(914,29319919505397767626555414),(915,279256165601509398),(918,3547445),(919,2287666510258040504352),(921,3137847),(924,3547447),(925,124826092304153396034289690),(926,1878069770868924493),(927,140202162667718),(928,80273342496875),(934,3547457),(935,3252551),(937,262473514794756239832709087236),(938,307039356430458420304583819268),(941,3318087),(942,3318109),(944,1878068121400131634),(945,1896082519909613618),(946,14610298737421724516418),(947,1945622115810689074),(948,14757962780698666025018),(949,15053110685878018875453),(950,14905536733288342437946),(951,756685010740740136),(953,4611965270744698716182),(954,1135011022027194523),(956,38387896264764402096791593),(958,2810153),(960,3449175),(962,257522661221316976362240917526),(964,1026900988382969956),(965,954843394345042004),(966,8707908163811694452869),(967,32040223973969267557703684),(968,1134987379439861884),(969,13134550210374361784388),(970,1143994578694602878),(973,1860055372158091323),(975,210015244755038),(976,981902380337037398),(978,1035908187637710950),(979,1008886589873487968),(981,126034501659974905484714052),(982,3449189),(983,3481957),(984,1607835650211070020),(986,2941225),(988,3449191),(989,3481959),(994,307042076661112988414421516332),(997,810728206269186100),(1001,33249445004553216239992870),(1002,3481969),(1003,657604719426961424),(1004,1661881595122647120),(1006,1860053722890649650),(1007,4612176960270029594628),(1008,12081062043),(1009,881506399244266231986032812052),(1010,170434436153382),(1011,107598382910851808959569961),(1012,126034354072493372836585513),(1013,1139534415078375558),(1014,138548934582325),(1015,51177427936563469212387987540404125700),(1016,51177427936563469212387987541813526534),(1017,14698602646),(1018,136354073264332),(1020,9371909852130196578344),(1021,11843372695856515293204),(1026,38387453524886736060530736),(1027,4612068853535994019869),(1034,1384598),(1035,563005482785480745),(1038,122060489285782),(1039,188570405322774),(1041,936835043887792261),(1045,175934544527408),(1049,11363649245956354228265),(1052,136904701313193),(1053,9445872513899271258316),(1063,1148557009912176828),(1065,563017030140674077),(1067,70126147096801536703266948),(1068,77380587575316034992365765),(1069,1657385142991847465),(1070,1153060608130425045),(1071,140752589652175),(1072,1031425481885687955),(1073,68725651120160),(1075,15385156568508619440178),(1076,1035926878865449012),(1077,1612349146651205673),(1079,126044093966893233981726768),(1081,123314344747336099095494722),(1082,98966516506685),(1083,7859263343234412232836),(1084,107598235332395619655786537),(1086,981897982156251301),(1088,1067478470777864349),(1092,990909026882601092),(1099,210015244632123),(1104,4685896380921659506710),(1111,2150098843603384418182525842767876),(1115,12349259911),(1116,123709353992388),(1118,9445872506201682968733),(1120,2213848007116409045024),(1122,210015244501051),(1123,175926021685289),(1124,1148557009912316094),(1125,140204713124024),(1126,1657384043480219689),(1127,126035128867289459990429732),(1129,136349240836228),(1131,11363649242107861958661),(1133,15975348768584749056008),(1139,4686036001304657494064),(1147,13429788191944442781740),(1154,1720444885033345118),(1160,1010265461440143036158426234912),(1165,262470492037476332793191866412),(1170,17614319630945720442027993338986151940),(1172,2150158270771006118243477305565228),(1174,14647034586384019038212),(1178,12618036870511105556559),(1179,76473782579684614330622005),(1180,1720444885033295959),(1181,846777897163497605),(1182,1720444885033271358),(1183,1540282755446382614),(1184,95118830051482),(1185,9445872501804106219677),(1186,115465033918152339079282710),(1187,8523332619641111781512),(1188,279249567726436374),(1189,3416421),(1190,3023205),(1191,108313439240333),(1192,3383639),(1193,3383607),(1194,3416445),(1195,37782916796576829731733536),(1196,262474118076930293647676858374),(1197,1396149972701143081),(1198,421971238626495623837709520239032994414596),(1199,131401304367238),(1200,130307430383781),(1201,1720444884832018494),(1202,14130701413602044952646),(1203,61147003087371706902721048117766389788),(1204,1013432525396541492),(1205,67798092021283112525372815009882153026),(1206,1153060608667254997),(1207,1153061709319864540),(1208,12544348973408069525524),(1209,14899929298),(1210,3383679),(1211,3137917),(1212,103364630306956),(1213,1873552973880434726),(1214,208915598884909),(1215,123709488226454),(1216,14295908485),(1217,16846069893),(1218,37783433354957087375491120),(1219,37783433363966486458892368),(1220,1148557009912430812),(1221,1711436585126035509),(1222,13208364209916567396422),(1223,1914090322020401200),(1224,17181909161),(1225,3468402264857574031380),(1226,1114135),(1227,12950091770787864870978),(1228,1148557009912299708),(1229,37782510954693660796125206),(1230,38388006954232195318456352),(1231,810740302977540228),(1232,12416622632),(1233,3121461),(1234,959381083127947397),(1235,12654961887705280823366),(1236,2548021),(1237,3416405),(1238,4685909891720541347860),(1239,1062975421309026473),(1240,29319919527919614859722784),(1241,1044962122311327910),(1242,3514721),(1243,3579091739246187642912),(1244,1445708813008764960),(1245,2629941),(1246,1860038328989302806),(1247,1927609368179343420),(1248,139102516822221),(1249,12415565864),(1250,1153061709319864508),(1251,15101255815),(1252,17114521735),(1253,210015244730462),(1254,170427859386390),(1255,1148557008301686972),(1256,2629943),(1257,122060220833942),(1258,101715294879772),(1259,14765695181),(1260,227053312294950),(1261,61151627840759840220136887035445510176),(1262,1950087779065298964),(1263,33249445004553216240173104),(1264,16711614633),(1265,262470492037476332793191841836),(1266,103366442524819),(1267,968383332164452484),(1268,14765711573),(1269,123709823836368),(1270,15384967400829514850324),(1271,1153060607526084765),(1272,17114521810),(1273,139102516822173),(1274,1531274456680013892),(1275,127557107761288),(1276,3416373),(1277,2793781),(1278,1535756613347213332),(1279,25692699239112873404039188),(1280,3136315825087020564500),(1281,12581165904211053658180),(1282,257522057164249056065618214932),(1283,29319845709414273399390228),(1284,981901280825409620),(1285,3137857),(1286,2150190453584585897409895756611588),(1287,3514709),(1288,1044936279962443912),(1289,1153060605445120093),(1290,125909182636167),(1291,123709488152726),(1292,3383655),(1293,77078319285482021759746270),(1294,1144051206965936168),(1295,1720444883154198590),(1296,1153061709319749822),(1297,140754602959056),(1298,1657456061760471088),(1299,170432825540630),(1300,38388006954236044078727216),(1301,1040432680804884615),(1302,10134519894),(1303,703187724824897537175839735820),(1304,116558367064148),(1305,571990141380640800),(1306,37782769240641937905057845),(1307,1391681012522254396),(1308,3726512548006781517844),(1309,76170444054393367708278924),(1310,14020097521897922011165),(1311,14295867549),(1312,4686036001307274641446),(1313,1445688469291941908),(1314,1228945),(1315,113260906021007),(1316,175925887311904),(1317,120960977436829),(1318,106389051217826614903808017),(1319,12349259921),(1320,1391662868097286164),(1321,209465488941150),(1322,38388007008281438160666684),(1323,3121463),(1324,14765695045),(1325,572025878662783014),(1326,1121512867863625780),(1327,210021687222394),(1328,170432825540646),(1329,3121473),(1330,30225949706249592599789572),(1331,2531625),(1332,3726512548007385571366),(1333,11843278096073809510408),(1334,5192923331761277002917761473871892),(1335,1715922041267961924),(1336,76775054650753708889129102),(1337,77075957791451526288654493),(1338,2213848007116409012244),(1339,1044961022799683748),(1340,1134986279256465449),(1341,1819524075560099884),(1342,1153061709319880926),(1343,4686022485557972975654),(1344,1396172512689463318),(1345,37782326446705681365180436),(1346,9298203974172413624516),(1347,38388006895683748747452445),(1348,3449129),(1349,37783433305411993916112928),(1350,76170886956420413016080517),(1351,169328817643556),(1352,15053020599039849799746),(1353,940942028867007175288410308644),(1354,12618144956902162448454),(1355,139102919516317),(1356,9335097462319832735940),(1357,101167217918013),(1358,108210298332288151586324518),(1359,170428463489062),(1360,1139514621251829917),(1361,9372022477312031572104),(1362,1026940575633997924),(1363,38387896215219308503482400),(1364,1144036362820960398),(1365,10957937993567776972841),(1366,1724931989905834064),(1367,38386973855493775927328800),(1368,3514711),(1369,2810167),(1370,272378244514577812723161440294),(1371,10920927384338698674214),(1372,170432825565222),(1373,12544222866021097578525),(1374,51509735027119074365772026651791638532),(1375,3579091739246321958944),(1376,1387177408264028180),(1377,1540282755446382662),(1378,3791296842547965798877896812522907600360095748),(1379,2287666510258040471572),(1380,1507497),(1381,267426484283635801780595769380),(1382,1153061709319880894),(1383,2039977),(1384,1148544913472086185),(1385,4612235516959716245536),(1386,139654017433777),(1387,1333122667058085896),(1388,188569599918102),(1389,8449455565305607004329),(1390,1711436586065240109),(1391,69827377520693),(1392,193520556818449),(1393,1711436586065633372),(1394,170430141087763),(1395,999903583431532694),(1396,1720444884832018526),(1397,15385147574503101579341),(1398,626466576767534621641141362833),(1399,15200680126069894455316),(1400,940942028867007175288410374204),(1401,1445724207111176252),(1402,15385147558010427047996),(1403,1589831148581290032),(1404,32644834489262066062721056),(1405,9482747975546707083364),(1406,138001327235236),(1407,1148538865957093533),(1408,10957834409676634619940),(1409,101167217918125),(1410,13577299091390624038989),(1411,16711999669),(1412,990895282651799685),(1413,103366240133157),(1414,103367843513969610435764303),(1415,9335097462319832473764),(1416,1720444882952634419),(1417,12544240887016878391373),(1418,228702445502496),(1419,187470759460896),(1420,1135032458745290793),(1421,3481897),(1422,12987079838376353505309),(1423,3210102802481169088534),(1424,13503584176538181550119),(1425,140203706245310),(1426,1121523316177813670),(1427,12618144956902162473030),(1428,14295908445),(1429,3579082725449863135264),(1430,572025878327296032),(1431,1711436586065690677),(1432,1441184868859117585),(1433,120958896808083),(1434,15385147554160458506269),(1435,945853788819996819),(1436,990895283725639825),(1437,15790975927630359339028),(1438,1445708812874547232),(1439,170432825565206),(1440,127008694296791),(1441,1507461),(1442,2548009),(1443,1400675013006532646),(1444,1153061709118447806),(1445,16711983288),(1446,257522661627167870579594543126),(1447,314470321470415540720478142508),(1448,139654017376430),(1449,990895283725705373),(1450,138003139313814),(1451,13209409045030117236743),(1452,16711999672),(1453,13208364209916567396393),(1454,101167217918085),(1455,1607845547359404080),(1456,140752589652173),(1457,140754468741325),(1458,1153060609605869629),(1459,1153045214564933789),(1460,1153045214363574429),(1461,1711436586065633340),(1462,9445881521098660233422),(1463,136904701681848),(1464,17181909223),(1465,105014636109975),(1466,15385147574503235821645),(1467,1035944471051493460),(1468,104463672131679),(1469,1022420481855627428),(1470,1031432079156879529),(1471,1153051811836035277),(1472,38388006945228844220153904),(1473,1148539962515439761),(1474,14020088513048594579485),(1475,1135011021691650204),(1476,7748497031952146794153034841309236),(1477,1153061709117513791),(1478,1445725306757038142),(1479,13208364209916567396390),(1480,1044962121102721159),(1481,1148541614467727510),(1482,13577375654783514107952),(1483,990895283188768901),(1484,97318457376933),(1485,1711437685778513980),(1486,1071978770998018193),(1487,314470019275912684102266372134),(1488,1860040527677202491),(1489,1044948926359699592),(1490,738667313830600773),(1491,12544348966810663952413),(1492,117112082342021),(1493,1720444885033402430),(1494,1130533264211607716),(1495,9445881505701738938530),(1496,125355601207437),(1497,202317321011248),(1498,9335169495171838845085),(1499,118209647976595),(1500,172881056776401581562080888890767827943430),(1501,170430141284371),(1502,136354743525417),(1503,1531277205727518788),(1504,1153061709319692478),(1505,126035018155287723565793317),(1506,6511279955996864778619897759793184),(1507,13208337187768711561257),(1508,13208337187768912887849),(1509,936862535100989575),(1510,14429913235),(1511,1148555359436914863),(1512,170432557203494),(1513,1396143375027191815),(1514,1144034165945630846),(1515,936845490053587077),(1516,1531345375045763092),(1517,8043699247228908609669),(1518,1585320401323008032),(1519,123155436830816),(1520,14899929223),(1521,238052790648870),(1522,208924121587772),(1523,1711437685778587708),(1524,126035128849273411945013284),(1525,846763051743043724),(1526,208915598762076),(1527,118211393142934),(1528,208915598639163),(1529,1148557009912447198),(1530,136353871487108),(1531,115464222261428487344062511),(1532,8818588628804915822788),(1533,197370860421158),(1534,1134990128218931324),(1535,1603340298196131876),(1536,126035128849273411609469005),(1537,940942028867007175288410570820),(1538,1135029716073300092),(1539,170437120507942),(1540,13134568226422474448964),(1541,210015244607582),(1542,572010484829167638),(1543,130857387729111),(1544,108312969494662),(1545,1135008270160789628),(1546,26296571781038489540403204),(1547,77078319285482020820205758),(1548,127008023158934),(1549,9335178530961348853917),(1550,1720444884026376251),(1551,1878068121400131637),(1552,8043748802220791185540),(1553,1153061709118554175),(1554,31434358922440823179313160),(1555,1148548762098712766),(1556,4685968442362444513312),(1557,1139547059999326365),(1558,76473265944715673285705885),(1559,136354073264205),(1560,1139548711078707404),(1561,309521886043808464729033900100),(1562,107598382910851808959504425),(1563,1032535084037082625523725967380),(1564,16644505769),(1565,2941239),(1566,122408425186410819356295234),(1567,279256165601640470),(1568,1004420928631717972),(1569,571990141582049302),(1570,1153061709319815393),(1571,1148557009912430780),(1572,12987070831177568526368),(1573,1585335794821480477),(1574,103366442524835),(1575,126035128849273411945013316),(1576,15385071003414905503812),(1577,127008694263955),(1578,553976843053826070),(1579,13614134027244725207072),(1580,13221953669),(1581,127557107327109),(1582,1711436585126035547),(1583,4612172457768705720352),(1584,484579704875981214396874133141171615416356),(1585,127008492937366),(1586,14430126287),(1587,1044949476047986823),(1588,1044948926292172936),(1589,8560316187477793636484),(1590,2150173131189928839054456693186604),(1591,8560329705973257404550),(1592,8560298179126598172808),(1593,16711590021),(1594,15436906723),(1595,127557309087877),(1596,8560316187478465282246),(1597,3800308528752095395862),(1598,29319919527918515347783700),(1599,131407076245695),(1600,9445881522747927675086),(1601,197366498246678),(1602,15385021453372368724036),(1603,13245334270802591015013),(1604,71335183677961894102401192),(1605,1720444885033402462),(1606,139654017458350),(1607,1117012568046706831),(1608,886461786031288140784453672992),(1609,170427658133526),(1610,170431214927919),(1611,1396172512689307655),(1612,13208337187768711651407),(1613,1049447026616762533),(1614,140202431144134),(1615,9408961004756541432034),(1616,990909027553968293),(1617,140752589668559),(1618,17181712591),(1619,38388006945228844958449744),(1620,8191282194922742087814),(1621,8302021203960930631814),(1622,1724945734069534770),(1623,38388006945228844958466096),(1624,139104932864184),(1625,1724947384947744828),(1626,1507473),(1627,140204444491960),(1628,756685010942066728),(1629,92369111253032),(1630,12349407272),(1631,75566202636138020875944082),(1632,139103322153156),(1633,633901773896644844117984641221),(1634,1914090321751965744),(1635,140752589668445),(1636,15101255890),(1637,29319919527919614859411478),(1638,12349218949),(1639,13577290084191100600337),(1640,950348591616041092),(1641,3984965147614997905425),(1642,756687760258048040),(1643,12349415559),(1644,1720444883556876350),(1645,33249297399069380650074144),(1646,14429511775),(1647,1507463),(1648,309514329740872988338164072470),(1649,1761464),(1650,1720444884026613847),(1651,8412544059460740776068),(1652,562167573797991605099480959979389916266540),(1653,67102983902949884310978694),(1654,6247244621162532862840330308976646),(1655,1121526065091354820),(1656,1121527164602982497),(1657,125908847075538),(1658,1616862093402554430),(1659,6973648462321869226120),(1660,1603340847884836900),(1661,1004423673720004748),(1662,1945624866401779772),(1663,1126026915805282482),(1664,169328817643540),(1665,15089819494550180372486),(1666,68726255165481),(1667,123709958095053),(1668,1878051627853299780),(1669,25692699239116721896177684),(1670,12349415557),(1671,117110606332085),(1672,13134550210372281212969),(1673,14698586267),(1674,1544804497686716438),(1675,15385147560759206117436),(1676,1153061707238989974),(1677,15237582615368918777926),(1678,14765695109),(1679,123709958094993),(1680,10067517573),(1681,1148545463832297679),(1682,17114521813),(1683,123709958094929),(1684,123709958095055),(1685,123709689569415),(1686,1228933),(1687,16644472982),(1688,9445881514501254799550),(1689,30830486412040401280090116),(1690,15369674962),(1691,11363577188362316300317),(1692,77380587633858430155210914),(1693,14020556937442922307644),(1694,12349415574),(1695,2576128491667288936085707345477676),(1696,34714098371530974360876913147404806476809793323014),(1697,1044962121572974728),(1698,9335178530960543547549),(1699,15369732309),(1700,14765695123),(1701,136901815607474),(1702,15369674899),(1703,123709823779023),(1704,1153061706366836926),(1705,1761413),(1706,1114247),(1707,252559716987521837668862312452),(1708,15385147558008279416877),(1709,209461126332464),(1710,114362498449541),(1711,16040902799),(1712,17181909173),(1713,1468229559052197894),(1714,127556503273543),(1715,4612235510914549547037),(1716,13134568224772870971428),(1717,29319808824936074953621524),(1718,15237573608719688286258),(1719,1067480668794552456),(1720,16711590057),(1721,116010826244260),(1722,12349145111),(1723,9335097462319832539309),(1724,1585320401457225760),(1725,1153061709319692351),(1726,1841981044291584004),(1727,15237506058024618049574),(1728,8560320698774472654984),(1729,8560320698774741164228),(1730,15906668685),(1731,1585320400853245984),(1732,1337602078235050020),(1733,262463237744553761983627837444),(1734,4685936921015491215398),(1735,2435051291319650533380),(1736,103915929854108),(1737,14093884489945752133694),(1738,14093884489946423287870),(1739,1008926177124515936),(1740,262470492037476332790507159556),(1741,63639366426696328461942222926344003650),(1742,14906410421716219404320),(1743,13208364209916566986790),(1744,130881457479341632779501590),(1745,11363649242107862130708),(1746,995408230879887496),(1747,1071983716921057446),(1748,130306893258909),(1749,19949194611138482535448580),(1750,119687567288493311217205314),(1751,1387155418031472669),(1752,262474119257666047147430658054),(1753,1396172513494868009),(1754,1720444885033345086),(1755,4686036001307274756144),(1756,2535571103424878000936832075251758),(1757,140754200338616),(1758,4685936921012739637289),(1759,419245490346004150271289601012829079904276),(1760,31435797822528365793714184),(1761,1062977070778040357),(1762,1540282755446358035),(1763,15101255893),(1764,56494056017969720086977076164397555733),(1765,1657439569086054448),(1766,262470492037476332793527484460),(1767,14429913224),(1768,1842030525804879918),(1769,169878707732528),(1770,120960574365829),(1771,97318457409577),(1772,1319612968828518444),(1773,1711436585126027349),(1774,14899929286),(1775,111225160369696796800770087),(1776,1652879341253935148),(1777,2251609940426824538008949281472556),(1778,1187975),(1779,13208422760010325221414),(1780,257522057127387092016683155488),(1781,572025879065542709),(1782,115465624213968196417077286),(1783,14647106643978392584196),(1784,96725502829752199701405733),(1785,555397317154975466611347349097239116038148),(1786,479135186863242093145582478438426342801452),(1787,1761425),(1788,14942159959822749024260),(1789,119989023840511190087385094),(1790,17614319690372888063741565640026431525),(1791,807226369962101599172454383657),(1792,15089828501747421822980),(1793,115465033918169381509677135),(1794,168797668312490710580357389383408701423644),(1795,846849518089057877544720277510),(1796,67797524066769768370557910805874589762),(1797,67798091974239577311694488451628417072),(1798,1711436585125773371),(1799,3689691126247949647876),(1800,6896266878942124250284575321800708),(1801,402911936794673563889425295793762731180036),(1802,208915598762037),(1803,1387137824704405524),(1804,8458775002182810373307018299220034),(1805,1387164214124453908),(1806,14093884481147914051617),(1807,1153061709319823535),(1808,9408965503957450866838),(1809,1134987379641188476),(1810,208915598770235),(1811,144296839210555928168030771995941166981159),(1812,981897982156111924),(1813,2150175606465360032561454028734468),(1814,227056332455986),(1815,1387137825308483604),(1816,8276168942867201469388755357417534),(1817,1720444882952634415),(1818,9335083949869669654692),(1819,13429788191944442880044),(1820,119688268305299409180672066),(1821,1441184869328936983),(1822,98967322140813),(1823,1143994578895945854),(1824,111229477439299124309327913),(1825,1153060607929073821),(1826,1540278906820018195),(1827,13208364209916567142441),(1828,32040223973969267557703701),(1829,1130533264413204676),(1830,67963069564372894558337916189941219334),(1831,76473302878739515617616004),(1832,1459221260956901380),(1833,311992929976338370547667230786),(1834,1819512527802286124),(1835,9335178526562966798493),(1836,9408979013656687059101),(1837,12349513891),(1838,1135026966690889852),(1839,1135030815786934396),(1840,1144038015041675390),(1841,1035947774888738918),(1842,1148557008301703388),(1843,1507351),(1844,4650124622540897424097776536909538433135951878),(1845,981897982156013608),(1846,13134568226422474448932),(1847,1148522920823586978),(1848,7231862353554427674757),(1849,114859316620739711664037924),(1850,92369043390480),(1851,1384471),(1852,1819512527668027438),(1853,756690507694317608),(1854,1153061708313116847),(1855,76473782489603824013254801),(1856,103371717749089544889360466),(1857,8523328114940160647304),(1858,9408978993313641414813),(1859,9408965508355497230498),(1860,5172633490890612823478247974535337),(1861,9445881505701604638870),(1862,2150158270771006118243477641142318),(1863,14315123785353289572356),(1864,77380661420840224095264902),(1865,8191345281052458590358),(1866,626464158362407491332486602888),(1867,999920074428227731),(1868,8744801638765108428936),(1869,126035128804232467466305562),(1870,9335178530961013186717),(1871,1387164214124494893),(1872,110628150043578852197384245),(1873,77380587521267340965904424),(1874,17614319690375003757757909580850020358),(1875,139654017171535),(1876,122060555919507),(1877,126034354081518715711144013),(1878,1720444883556876379),(1879,34894767857393082219737992989214444870743651532828),(1880,61148727136755672392880617003284004930),(1881,13577375654783513657391),(1882,7464194160628135123715220610007044),(1883,76775349875234925918404774),(1884,1044949476047913029),(1885,9298226474024447312005),(1886,76170886956403917052772485),(1887,2515281263158786803703399991230492),(1888,1076486769678467226),(1889,846771848238809221),(1890,12655038448898946088998),(1891,9335097462319832473769),(1892,16644235396),(1893,9150598491985956929693),(1894,136351791104016),(1895,1117016417613070540),(1896,7674624750317173063816),(1897,515039277813558409672782889096),(1898,1148554259388285132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751786,get4 s2751786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa276bc26f1059 0x2c3c1064ed9860e 0x91417f8adb16f6 0x16b456dc1f103ea) (w 0x304a76dc1a10106 0xbf45394c1399ae 0xec45ab86bc94e7 0x3cc3c44cd7926a)) (q (w 0x3b7e1ee85e29dbb 0x19ba770c5690ace 0x3b8e41d8b7f96fe 0x311a772c74d0fb5) (w 0x1562773c84f0bc2 0x17942c545598f62 0x21144d689008f63 0x6845088ada9dd3))) (q (q (w 0x3bae0288d3295b7 0x1e12776c7310561 0x3072777c3730386 0x70c3594ef1995a) (w 0x2ee40778cca9de7 0x10ac25280db02de 0xdac4a34bb989d6 0x92c56a8c8d0766)) (q (w 0x72c51583830b1e 0x66c106436b80e6 0x66e15182a9050a 0x99c38c4a2b85fa) (w 0x254450c8cd695ab 0x17ac0e085789deb 0x36e62e68db89def 0x7277cc0f30f95)))) (q (q (q (w 0x111a77dc4bd099a 0x185c2454a039406 0x3bf62238a03141e 0x4743fa4eff8b8e) (w 0x18541f7860e9e03 0x174c1a78efc87df 0x25604a803e9dfb 0x112a781c58f1239)) (q (w 0x98419b4f058052 0x17f62fe869a9e0f 0x18bc57f87f50a2e 0x3c2e4e18ac89e13) (w 0x203c3424f0d83aa 0x11843c18ab10f76 0x17c61b784f10be2 0x3b52342c4cd1d95))) (q (q (w 0x132c7144ecb8a2e 0x6545004ed58976 0x1fbc18d8bf69e1f 0x1cb414d8e1b032a) (w 0x27b43a288090ef6 0x39475a47ef8896 0x11942a0805101ba 0x1f743ea82b3052e)) (q (w 0x1ffc39c872d12a2 0x10ac5b588030fee 0x31b25fbc27b0b8e 0x3a7c232893f07d6) (w 0x25443e88c6d8562 0x1ea44a587390e5a 0x28d42aa84ad0f66 0x185c13d85c70856))))) (q (q (q (q (w 0x3ad61778bf70c82 0x1cb44a887d518d9 0x200c3fb87ff0e72 0x13d2636c27b0856) (w 0x1f54232893f07d6 0xa5c391872912a2 0xd3c636898b088a 0x10ac5fb86411d6a)) (q (w 0x39dc13d85c705de 0x3c3433c88d10a36 0x24bc48986a509eb 0x31b61308eb297ef) (w 0x2ff2609cd0d1825 0xfec1c64eb381ee 0x163a75ac3a1074a 0xa343b84f118bca))) (q (q (w 0x119a146c44b140a 0x2fda233c4f106de 0x18145974bf7959e 0x68c1b0856c8c0b) (w 0x4644694f138b5a 0x3c5e21087f49e2b 0x14a78cc9f91cd1 0xac414a8bf1062e)) (q (w 0x1ce439689551ab2 0x9ec17787870efe 0x1d3439687169e37 0x1dfc3968e688e2f) (w 0x2d5c6814e698f0e 0x2ac4390829702f6 0x38643b08b750f76 0x1cdc27884ef13f2)))) (q (q (q (w 0xac445087310e6a 0xbbc215863f0632 0x3aec789417b84f6 0x386676481a306c2) (w 0x394c49f4ebb8106 0x3aec5fb4e5388ca 0x1e525fbcacf102a 0x3c7607b8ebb81e6)) (q (w 0x345c14a85531315 0x128c17789f912aa 0xfc47754f1f84f6 0x10ac232893f0566) (w 0x2fde5fb86aa87e3 0x1982775c27b07e1 0x25543b082950a9a 0x294c5cd454d93f2))) (q (q (w 0x5c46694a5389d6 0x2fde5678bf699a7 0x36ba790c0e31359 0x3c8e55d89fb93f6) (w 0x9140e94f2584f6 0x3c9e0fa81f103a7 0xec415985cd1bbd 0x340c39887d11522)) (q (w 0x128c0ea83731e32 0x377e78680dd04f6 0x255468b87df1315 0x39406e8eeb0e62) (w 0x13a425182ef0d6a 0x377a794c93f09ca 0x3c6c232893f09ca 0x1ad407280dd0856)))))) (q (q (q (q (q (w 0x377e78684a305de 0x2a445078641137d 0x377c0778d03158a 0x37421584170826) (w 0x128c17786b501ca 0x13a46ef49bf9e1a 0xcac38b499b9336 0x17344c586151006)) (q (w 0x1f4429685251b5a 0x3bc78c86b30f32 0x37413d81d51336 0x128c17786b501ca) (w 0x262a4cdc9bf1e1a 0x26fe2588daf1346 0xe72562c5ed13c5 0x126c4f14ddf880e))) (q (q (w 0x17944c34f2b895a 0x169c4a385890822 0x14fc2a0836d123a 0x1fdc4a887dd08ca) (w 0xfc24a3c5c715c6 0x200c3fb873912a2 0xfc2796c0dd04f6 0xa4c5f487310efe)) (q (w 0x9ec2518f2d0cca 0x155a5f4c0dd0b8e 0x1fdc3d486650526 0x171c06e8be91dea) (w 0x2fa621584a31dfa 0x155c0c98c9313c5 0x1ddc27489530f5e 0x2fa4224899315de)))) (q (q (q (w 0x251c30b86410c86 0x171c77f8efd069a 0x9ec25188d10856 0x10ac77f83511e1a) (w 0x17b469949478946 0xac42a6873095df 0x18fc177842b02f6 0x234473b831904f6)) (q (w 0x2e9a0bdcf0d125e 0x244a2a6c27b13f6 0x24c404184f51c32 0x5ee483892f02f6) (w 0x205227ac32115cd 0x294c498417b82f6 0x35b24fdc4a305de 0x149414a8a910a9e))) (q (q (w 0x200c3fb8dad0e5a 0x3bc4c58d030d66 0x3bf42e38eff0f32 0x23442158f1f128e) (w 0x1ad407280dd04f6 0x251e78682ef0946 0x39406e8f1b1e51 0x2b9e17784a30d6a)) (q (w 0x25aa5d3ce070a49 0x13a42728dad1d42 0x1f443af87cd174e 0x340c35987310f32) (w 0x2b9c0778e691e32 0x37407289471336 0x27ec33c827b0d6a 0x10ac0bd84a30106))))) (q (q (q (q (w 0x24bc17788d103aa 0x13ec3fa417b9e1a 0x25ae24a86ae928f 0x51a4cdc9f91b5d) (w 0x2fdc4c849fb823a 0xdbc6cc417b82f6 0x266c398499186e6 0x1c640c98c609337)) (q (w 0x1eec39086471dee 0x128424b894b0ec2 0x264c233877f0f06 0x9ec275842b127e) (w 0x335a233c5e70a82 0x1e043dc88d70c8a 0x202c3968eab0ec2 0x10ac66c88111012))) (q (q (w 0x3b42a0827b09d6 0x1064309446788ce 0x112a5f4c7cf15cf 0x26ac14c8e110062) (w 0x15d47814bf793f2 0x1a0c0da836d0bca 0x3bbc68182969927 0x1c7c3b4831305c2)) (q (w 0x27e475587610762 0x9ec0bd86590856 0x20b266bc5411e1a 0x2f5e12c826f17ae) (w 0x1854223876d0a95 0x148428f82e10e42 0x26ac19b833110de 0x5442618bda8a97)))) (q (q (q (w 0x9bc5eb882d0846 0x152a5ebc87b04b2 0x1cd44a987d50e86 0x278a2a5c27b0562) (w 0x152c18983171626 0x9ec4fc89ab1d3e 0x1a6c19a8a248a97 0xac41888313062e)) (q (w 0x13942a587310fa2 0x196421584e309d2 0x5ec498864d11a2 0x3bb2589cf0d04f6) (w 0x335e786827b19ae 0x35b60b8826f066d 0x3b418b81c1056d 0x113c35e871b06de))) (q (q (w 0x235c22482e10ed6 0x1d847558e9f052e 0x196421589f91356 0x1504786827b02f6) (w 0x113e2508752856f 0x2fdc22584490006 0x1bac37d4d999356 0xb840cb8497022a)) (q (w 0xc07686b705d6 0x2fdc14b82990892 0x3c9413d89f91356 0x1b1c19846fb8856) (w 0x386605280c09c0f 0x8da734cf111239 0x7146ab880d0faa 0x1ac438083191572))))))) (q (q (q (q (q (q (w 0x2c4c19382b09dfb 0xc9e786827b08be 0x108416f8a4b0025 0x2f5c29b8c430836) (w 0x21240758ec9099e 0x117e04180e3102a 0x36bc2258e050891 0x3a92525c9f91356)) (q (w 0x39dc1584e05869e 0x23442158a4b0e62 0x13bc278831904f6 0x112401887549dff) (w 0x26ac6d782990896 0x10ac158873113f2 0x3bfc73b875584f6 0x196427184ef08be))) (q (q (w 0x241c18c8f0d02f6 0xec443388089dff 0x219e2a085f119b2 0x2b0a781c36d1585) (w 0x1dfc4048ab91926 0x324e5fb85ad0e62 0xc6477f8e771141 0x5ec483869f1262)) (q (w 0x83424a8b389dff 0x26ac56884471542 0xac466b8731123a 0x21ec468817b0856) (w 0x3c464988f0d04f6 0x278c08e80a5185d 0xc44189816302ce 0x199c1194c2f91a2)))) (q (q (q (w 0x24414a814f030e 0x278c550820d05c2 0x24741a789f915a2 0xac466b8f110e62) (w 0x21ec46884f5185e 0x3c34792884904f6 0x139427484e30856 0x20b4130826704b2)) (q (w 0x13ac4988b1304de 0x3b22119c17b1dfe 0x2124041823317ae 0x2c4c2158f0d1e4a) (w 0x8ce77f84eb02f6 0x1cc43e88ea10c19 0xd3c50187ab0a82 0x21cc54883b10b92))) (q (q (w 0xd4478747ab8f9a 0x30be68186bd17af 0x8cc07780ed0f56 0x13a44688f0d0856) (w 0x8ce77f84eb09ca 0x47412c8bdb11a5 0x94c74a83370082 0x2644699882d1d2e)) (q (w 0x35b424a84a10a3e 0x2ac43a1844708ca 0x1cc439b89531356 0x21ec468842b0562) (w 0x139427484e30106 0x1ddc3ea861484a7 0x1c5422385d104ce 0x1acc4398a910762))))) (q (q (q (q (w 0x174607280dd1a06 0x18c434d85451abd 0x1f8408e81190882 0x94c188816302ce) (w 0x116c13d828b0886 0x138c2158f251092 0x5ec27589310c9a 0x94e78680e501ba)) (q (w 0x17641fd8151084d 0x3c4c1d283a10cce 0x20c43d8ec906c2 0x3a4c3fa41518b5a) (w 0xdb47448b9d0cce 0x2ac430684650bca 0x21ec39a87370faa 0x323a5edc5ad0c9a))) (q (q (w 0xc440b18167023a 0x334c4168bdb0562 0x1d4c1e084170796 0x544129834d088a) (w 0x9ec28d88d101ca 0x10ac7868f251092 0x24c427284e909c6 0x244c0bd8eff09d6)) (q (w 0x37d415842538466 0xbac17087390f32 0x112c685877b1356 0x422743cb84f6) (w 0x26ac37d8449089f 0x17947444bdb8856 0x1fd41e085d9042e 0xe7c08e84110802)))) (q (q (q (w 0xc441b6816302ce 0x1f4415884651d02 0xd345ed87310efe 0x234432c82530796) (w 0x3c94424827b0106 0x138c2158f0d03aa 0x24c432684e509d2 0x16b40bd8eff09d6)) (q (w 0x1742119c2331226 0xabc38b823705c2 0x1dec39c8a9104f6 0x21cc22387770faa) (w 0xc5c2e842539a06 0x8ca129c2530626 0x9c410642339cee 0x20b40da81ef04e6))) (q (q (w 0x100643d8d6d055e 0x20b40ce8b830419 0x100643d8d6d0802 0x7143b885751a35) (w 0x10ac6cd84470d06 0x2c9c2508e309707 0x26ac5588811088e 0x10ac39887370e72)) (q (w 0x7145598a9497b7 0xec46cd85f11c62 0x2ace78681d50856 0x35b240fc81f127d) (w 0x3c02647c1711372 0x20c43d868f1d2a 0x704324468f9856 0xabc74f8ba70a82)))))) (q (q (q (q (q (w 0x1ce439689510f32 0x9ec3bd87711356 0x323e20c8c8e8c93 0x29427a85191da5) (w 0x20b43478517083a 0x21ec40f80eb191e 0x14fc2c54d1b8106 0x1da41fc87610bca)) (q (w 0xfe613d8a910f56 0xcac14a85530c1d 0x2efc2fa8ccb0652 0x169c1fc83ad092e) (w 0x70c028804b123a 0x1c6c38a87c70d66 0x3a7c0da86df03f6 0x1cb44d587d50566))) (q (q (w 0x1e1c3bf87830e72 0x5ec32c842b127e 0x39406e827b11a2 0xc5c18986791e1a) (w 0x33e46b186148097 0x25443d787d51586 0x172c13387230e52 0x1d7c38a8e9f0326)) (q (w 0x12c0778d030d66 0x1aa468d8313062e 0x146c13d88d102f6 0x10ac77f8f251092) (w 0x3c3407280dd0466 0x1a0c2ba81c48097 0x7164a88975164e 0x9ec28d8d1b0d51)))) (q (q (q (w 0xcae2158f251092 0xa5410d8df30c29 0x1acc38a82eb04ce 0x1cb407280dd1a06) (w 0x1f543bf89ab0f0e 0x1a3c675421b8f06 0x162c1bd868b0bf2 0x70c48e85450b1a)) (q (w 0xacc0da821b0082 0x234449f87870e72 0xc5c18983110b5a 0xcac18c893102a2) (w 0x9ec02589130466 0x10ac7868f251092 0xfe60bd8eff0a36 0xaec30987d50c45))) (q (q (w 0x1da42e8893507e6 0x5ec32c842b1522 0x1c54133800b1a06 0x3c3407280dd0d66) (w 0x1a3c28b8b9c8017 0x5c42bc882d0bca 0x286439d83390c2e 0x34cc3bd87710e9a)) (q (w 0x2c1d68497177e 0x146c424891302a2 0x3c943768113055a 0x1c5413382eb0856) (w 0xdb407280dd0d66 0xfe4077821b1586 0xc4c18b83191262 0x3bfc025817b0656))))) (q (q (q (q (w 0x8cc78688d104f6 0x105c3ec8e0a8017 0x111453283a70752 0x1acc38a82670016) (w 0xc5c1fc80ef1a06 0x394025832b0626 0x23440bd8f0d01ba 0x712005c2331dfe)) (q (w 0x1ce43588ab90e02 0x28043bd8771032a 0x3bc18c842b0896 0x1122025cc0d01da) (w 0x346c0bd41c58c92 0x9ec2158f251092 0x146c35482331e1a 0x3a7c4ac421b9dfe))) (q (q (w 0x1ce439682b70566 0x75449f87870efe 0x362a1d4cf0d04f6 0x342c50082eb032a) (w 0x5c419c43f384f6 0x27e438887450116 0x64c2e582670e52 0x1b4438a82eb1c36)) (q (w 0xd3c1a886ad0d66 0x3c941d480ed07e6 0x1c92045c42b1e1a 0x14438d83291522) (w 0x1cb41598e9f052e 0x24fc24b87870e72 0xc5c04580ef1326 0x9ec468821b0626)))) (q (q (q (w 0x19e400582331e1a 0x86e77f851b0d52 0x10ac7928d1b1091 0x35ac48843a984f6) (w 0x10ac17583290e36 0x342c1a683a087e7 0x1e64561836d07e6 0x10ac04188d10efe)) (q (w 0xfe618b831304f6 0x41758dd9032d 0x27e437d82970532 0xea4189831707f2) (w 0x1aa410d89130b5a 0x3bfc28d82330016 0x5ec78681d504f6 0xa343f7400b91a2))) (q (q (w 0x9fc702861f0c36 0x1c542e48c6c8437 0x235c35e86b30762 0x1dec17582e10e5a) (w 0x8ce702844b1a16 0xa362258ebf0891 0x86c52587d10465 0x8ce72188488437)) (q (w 0x2c0bd8f0d01c6 0x3bb21d4c90709c6 0x13c427783191496 0x11222bac27b0856) (w 0x36bc3958a0f198e 0xea413d8e431092 0x2c0bd8f0d0856 0x1fd21d4c90709c6)))))))) (q (q (q (q (q (q (q (w 0x2d8c29c8ca50976 0x70c1b98b1e8ba3 0x2b4455089428c47 0x21cc6818623123a) (w 0x21ec468842b092a 0xc5c6c5468f84f6 0x3bac5ab87018626 0x254450c82b11d3e)) (q (w 0x1dec3b887390e5a 0x1524468868f088e 0x5ec792884904f6 0x39406e842b0016) (w 0x17dc615468f9e1a 0x2b445508a7d1286 0x36b43598623123a 0x374072868f069e))) (q (q (w 0x13a42a4887b11a2 0x24c4792884904f6 0x138c005817b09d6 0x1192347c42b1e1a) (w 0x1dc439c8951064e 0x10ac2258d0b0ef6 0xc9e78684eb04f6 0x1db408a80cb0ecd)) (q (w 0x335c31183130d66 0x5ec32c842b0a82 0x2c4a065cf0d04f6 0x1cc44fc82971252) (w 0x2ebc188820f0562 0x32c48e8ad11442 0x36b4390871f0dde 0x1a3c193834f06a2)))) (q (q (q (w 0x21ec468842b1e4a 0x24c413d84e509d2 0x138c005817b09d6 0x23443d540cb9e1a) (w 0x32c07780ed185e 0xea427584e909ca 0x32e4688f0d0856 0x24fc3c38739167d)) (q (w 0x241a193cf0d1262 0x142411943a996c6 0x24fc3c3872d1b5e 0x5ec786832704f6) (w 0x39dc48380cb0016 0x329427e87f48467 0x1c7e1378cce8d1f 0x3b2c55084d71285))) (q (q (w 0x247434a8a210bf2 0x37407286b90c46 0x193443d88d10856 0x1dac5e1472584f6) (w 0x264c14b82990896 0x3a7c38c871b0e4a 0xc4c18b872d1356 0x21243c3877f0622)) (q (w 0x9ec792893f103e 0x3c3421583270cf2 0x1524005817b0cb2 0x2022193c2330196) (w 0x10ac66c88671d56 0x2a445ed8efc8e4b 0x3740ea8497088a 0x3c34681831901ca))))) (q (q (q (q (w 0x1d9e26b8e948e77 0x3a0c55984770fe9 0x1da6468834d069e 0x2f6c3248b831571) (w 0x1cec3b38769088e 0x20b403e8725123a 0x1acc3af8703191e 0xc640778d030d72)) (q (w 0x10ac06e80e504f6 0x21ec468817b03aa 0x3c344988f211092 0x1db618c84668ed3) (w 0x17b46c987331df9 0x75424b88731522 0x1f1e35e83191e1a 0x1f1c22486491565))) (q (q (w 0x1af4381875908ce 0xd4435c86b30d62 0xc6407780ed069e 0x3c340ea842b0096) (w 0x119e3b4893111a2 0x1e0c29287bb1931 0xec477a89350f2e 0x17a44d389348ed3)) (q (w 0x128424b88731322 0xab432447c78856 0x172439c8ef5157a 0x280c3bd87710b96) (w 0x1acc13d842b088e 0x340c2a087c70ebe 0x1f6606e80e501de 0x3a2c052841d1da1)))) (q (q (q (w 0x21ec3b38ecb0fea 0x219e1898e548fdf 0x20b46698c8f0b96 0xd3c3b484770fde) (w 0x10ac2a087c70fb2 0x2124075800b02f6 0x39406e86b901c6 0x3c3446880ef1a06)) (q (w 0x1fd42fb8a7c8ed3 0x250c26b84c31d96 0x24743ecce1f1542 0x5ec04187690fdf) (w 0x119c2a4800b10f6 0x1da678680e31092 0x1922494c4c31091 0x3254548808b0626))) (q (q (w 0x1cc43cc84490a4a 0x9ec2a082b70f8e 0x1ac43ac86bd0d66 0x1fbc2158f0d17ae) (w 0x3c9407780ed1092 0x23440bd8f0d0856 0x19e42a4800b10f6 0x8cc193876908ce)) (q (w 0xc643aa408b8196 0x174448340cb89de 0x8cc1d4868e8467 0x5ec0058233920e) (w 0x2a841918696856f 0xc9e326887b0ce6 0x16b41b08ba30741 0x130c3fa8ec900f2)))))) (q (q (q (q (q (w 0x22c489832709ae 0x13ac4988f251092 0xadc271800b02f6 0x2712233c42b1e1a) (w 0x2a8410685d18bb6 0x119c324cd1909ea 0x13ac4988f251092 0x5ec786842b09c6)) (q (w 0x22c489800b10f6 0x1cec2924467856e 0x1e8c408841119b2 0xb7c55087170a32) (w 0x21ec468817b03aa 0x10ac79288490116 0x303407680ef04f6 0x119c647882d00fa))) (q (q (w 0x1a3e18c8f0d056e 0x1fd4106841d0a31 0x19dc328864f0bb6 0x21ec3b3868f0ce6) (w 0x1f42158f251092 0x22c4898c8f105a 0xadc233817b0016 0x234464983191e1a)) (q (w 0x10ac233808b1226 0x3b4077831904f6 0x194615b8f0d181a 0x94c40486450905) (w 0x24741a6811319b2 0x8342c7839f0586 0x2440f484090806 0x146405e80c11552)))) (q (q (q (w 0x1acc37685ad083a 0x19e446881d501ca 0x3ac07780ed1a7a 0x1f41f48495181a) (w 0x244c647882d014a 0xc64233887b0116 0x194426b84c30fea 0x10ac792884902f6)) (q (w 0x33a20f4c2b71e1a 0xbac50f8525082e 0x26ac38b89750f32 0x7a4224877b0ee2) (w 0x3bc0768651092a 0x23440ea8c0d0632 0xadc13d84670116 0x3b2a0f4c42b1e1a))) (q (q (w 0x1934193866f0bb2 0x207c188869684a7 0x135c765864901d6 0x7a4498864d04a6) (w 0x119c13d8f251092 0x21ec0bd8f0d0856 0xadc04589130016 0xd64725866e8017)) (q (w 0x15d4065408b8bb2 0x9bc57b8ae082f7 0x1af415d41e98832 0x21cc0e283b0856f) (w 0x1af4359834f0eb2 0x10ac5eb804b0d62 0x3b4077831909d6 0x366c71841c5981a))))) (q (q (q (q (w 0xc9e69c8b488587 0x32fa233c0e31099 0x84a241c7e10232 0xa6439185199432) (w 0x15d613d818f1556 0x118a328c18d12b9 0x3bc311468f95b2 0x1ce45d086508c47)) (q (w 0x1122376c77b0ee2 0xadc376473b93fa 0x1cb414b8299031a 0x1f9a15bc27b0ef6) (w 0x125422286770b8a 0x1ce418c8db28ddb 0x7745078f048eab 0xa640f081e30e56))) (q (q (w 0x1c1c6d9831d0ca2 0x9ec0028bf70e62 0x2aa20eec575037a 0xc762fd8409081a) (w 0x95412b8a711649 0x16f23b4c60304a2 0x1fbe30d827f1322 0x389a4acc04f15dd)) (q (w 0x1c3c28c495d8c8e 0x63c2ab87b30f52 0x269e2e285198a82 0x28824fec95304b9) (w 0x1a5632686950812 0x280e54a8ce51321 0x13ac50180ed127d 0x1da2501c5e70856)))) (q (q (q (w 0x16fc5014769863a 0x252c7558ab1101a 0x195c3db87bd0f76 0x2812501c5410856) (w 0x1ebc3f14a4b8c3e 0x29963bd87770e5a 0xa6a375c6eb0229 0x9f45064aa98e5a)) (q (w 0x28643ee85cb171e 0x2aae2a0877114ca 0xc8c17f85d1175d 0x2ec457e45d19442) (w 0x1bae37587509567 0x235a3a8c5510895 0x832528c0e514a2 0x199c0a740a7814e))) (q (q (w 0xe62b485650072 0x2b6607781bb0d1d 0x278a1f5c3eb1b61 0x292c5284aef8bde) (w 0xb0a525c0e506a2 0x340c69983a7075a 0xd8401c42c381ca 0x1e1c0ed89dc8073)) (q (w 0x9ec215893f0d1e 0x1594727856883b7 0x277603888d2875b 0x2bde1b081ab0ad1) (w 0x234a57ec05b0b19 0x135c735436b86d6 0x20c5084b138986 0x2c9e2fc858a9423))))))) (q (q (q (q (q (q (w 0x84a5a4c36d18d5 0x63c39a8b1b0f76 0x2e861b08d649707 0x37b25d1c4050739) (w 0x2b925d8ca1912ea 0xa5c0ee872312a6 0x10ac0de827b0c46 0x112450987e283bb)) (q (w 0x1f8e4fc89ab1296 0x1dc2509ceb70b19 0x2efe224877b1b42 0x28141a886bd0f8d) (w 0x16642158541031e 0x27b42a8829a8f8f 0x2f0e3c3877f0e5a 0x80e1068203164d))) (q (q (w 0x2a5254cc3591531 0xb1438c4b279c62 0x2ae414a8e9f036e 0x2ac439c872d101e) (w 0x1cec1618a950f0e 0xc640c78a510d72 0x10ac13d84eb15b2 0x1fd2161cc0d01da)) (q (w 0x5240a7811d0132 0x2c9a162cc2b0133 0x1af4391895112ea 0x9ec2158bd70532) (w 0x13ac18c88a101da 0x277603d89dc901f 0x2e0c6d94a518232 0xb0a5edc319164f)))) (q (q (q (w 0x36ca161c0051232 0x165c7364c2f9352 0x1ca42e287af18db 0x324e0c7829b14da) (w 0x282c5884cbf8c9a 0xc645198333198f 0x335e0b88066999f 0xd3c39184971de9)) (q (w 0x2f5c50082990e76 0x159a675c27b0856 0x14a68ccc89044e 0x36cc64a8ae50626) (w 0x1dec0c4818d0e72 0x9ec21584490e76 0x8842b34d93837a 0x130c33a4d9b9912))) (q (q (w 0xc545a74da18c9e 0x39ba340c6810cfa 0x6d42c74dd98642 0x1a0c1b68a610bca) (w 0x25444ba8a951622 0x13ac3bd87710e72 0x84c4904b118632 0x193c7354df3831e)) (q (w 0x53c019899e9beb 0x38163968cec933f 0x10ac224859b14c9 0x13ac70e8c7c9c4f) (w 0x10ac224877112ea 0x79c0238d8e9c3b 0x1e1c0b8870f053e 0x63c0028461155e))))) (q (q (q (q (w 0x392e2cd826b09d6 0x13c55b877d08c5 0x9ac7258d3300a2 0x384a3bec4eb000a) (w 0x392e49088d91256 0x392c62385c51ad1 0xa6c39d82e10c3e 0x1ddc3d7870f031e)) (q (w 0x11243bd872d1c5e 0x35a42cd8a4a9ad3 0x35a60c7873b04fe 0x35a44878d931219) (w 0x1cea725c42b000a 0x1dec396829b1c3a 0x2572727c42b0892 0x105c5748bb119ca))) (q (q (w 0x63c48685990bce 0xcfc60585251c9e 0x25d472586c309d6 0x38bc4d587990ee2) (w 0x10ac224877b0e5a 0x186c13f8aaa92bb 0x35a4525873b0bce 0x240c4808599031e)) (q (w 0x11244ae88ff117e 0xdcc3f8495d8856 0x2a842cc857b046a 0x21b4461890d141a) (w 0x187c13f827d121e 0xa6c14b818d031e 0x2864717895d05be 0x11243bd87710e5a)))) (q (q (q (w 0x2fac082495d8856 0x334c414807f0176 0x311c11282310b8a 0x2aae490859b1dce) (w 0x1e0c38787bb1be5 0x15ea3c1c4610f0e 0x1acc0df8ab70f6a 0x15042cb87831b5a)) (q (w 0x2af23c1c92b04d6 0x6f428c87b58b96 0x1e0c1b9827b1706 0x1406e80e51256) (w 0x63c2a08559069e 0x236a2acc42b0b2e 0x334c3d981bf1b1e 0x311c2e28c6d1596))) (q (q (w 0x165c2a0826b0ab2 0x1406e80e51556 0x269c6234783831e 0x1e0c480890b0b32) (w 0xb0e5ed82c28f07 0xb0c46dcbdb1201 0x5123c1c7830587 0x311c2418aab8462)) (q (w 0x336255bc64d1dce 0xc643aac7551022 0x243455b891709d6 0x116c221878311fe) (w 0x138c5d3478398ea 0x25444da88c90ebe 0x1c8c39583231a06 0x9ec53482950376)))))) (q (q (q (q (q (w 0x10ac43889211542 0x2fae0c782df000a 0x2c9e34a8311164d 0x29a2725ce850d29) (w 0xb7c5f5827b037a 0x365c593890a9cab 0x25743c18e551202 0x125426184d716e2)) (q (w 0x2a947258916964f 0x25743c18b2710da 0x125426184d716e2 0x395620e80bc964f) (w 0x7a441380a900fe 0x2a842cc85e709d6 0x21b447f8aa5121a 0x1e0c0a18b270586))) (q (q (w 0x130c26b8b7112ba 0x1f445124143892a 0x257670f8aa08f07 0x166c51c85231199) (w 0x2896326866f0b8a 0x35a43bd82df1551 0x1f1a554c18f0892 0x1ea40df87dd04fe)) (q (w 0x16642a08c6d1596 0x248446c892b04d6 0x171431e864d1216 0x63c21586770ce6) (w 0x1c8c50c8df28f8f 0x63c14d87291636 0x1ca43ea8aa9144a 0x242a512c18f0536)))) (q (q (q (w 0xb7c5128901197e 0x1f1e2158aa90f8e 0x1fc4230804f127d 0x1f3c39689511c5e) (w 0x2b342f2860f0fb6 0x8d45b684e30646 0xb7c55085c50766 0x1934339866f1076)) (q (w 0x243448b826b0b32 0x1f1c487886d1186 0x2ba41f54a258856 0x140228a951766) (w 0x1c1c3bf87d11012 0x125c135859b0fc6 0x63c21584eb0942 0x2c9e3e8860e87d7))) (q (q (w 0x9ac2cd85e70fc6 0x18f471383eb1202 0x10ac33b86730b8a 0x184c2f6833487d7) (w 0x148c18a831b119a 0x9ac2cd8a390662 0x25d427584971816 0x1d1439487d50e46)) (q (w 0x283c224800513f2 0x10ac0c7829b0e56 0x196c4b38eae997f 0x240c480826b0b36) (w 0x1124225834f197e 0x25d43ea8a0f000a 0x1c8c394872b1432 0x63c1f582df0536))))) (q (q (q (q (w 0x1c2a1f5c6590856 0x19dc33985c50c7a 0x13c39687f08e17 0x1b0c4c9877b0312) (w 0x13ac21584491c9e 0xc4586875292cf 0x1c3c4f6895103ce 0x1f6c3e887cf00c6)) (q (w 0xf941eb860f017a 0x243c337883b0b8a 0x7a4413826b1186 0xc627585990bce) (w 0x16f440883731c09 0x125c018863d0cfa 0x8d405189670942 0x209c38582df1542))) (q (q (w 0x13ac2cc85e703d2 0x230c47f890d04d6 0x28941f5890f10da 0x50c092842b16e2) (w 0x2fcc0ac81468063 0x25440224159959a 0x1ecc3d48d030e1e 0x17b43be86ed10e6)) (q (w 0x10ac275870b0b6e 0x63c00280dd01ca 0x146233ec59b04d6 0x193449086ed8b36) (w 0x1df633b86730b8a 0x31b40ac894b0f05 0x19bc41d85c507ca 0x63c5f585590c9a)))) (q (q (q (w 0x363a2acc59b04d6 0xce402281e702e2 0x1fa43a287070efe 0x3742158559088a) (w 0x9ac16f818f000a 0x19ba2acc0e50b36 0x2404485864d134e 0x2dc43be859b0ab2)) (q (w 0x57a2acc1430062 0x1a446af8cfb0906 0xedc1f28b6d02b2 0x1934337883b0766) (w 0x116c2218559122e 0x5660a18b7118ea 0x9ac33e85e70e15 0x363a2acc4eb0b36))) (q (q (w 0x1e6402281e715c2 0xb7c3f487070efe 0x39421584eb0ab2 0x9ac0c7800501ba) (w 0xb0c22288db0b36 0x15660758a448587 0x179c0f48827181a 0x23fc48684eb0b32)) (q (w 0xc45b881590586 0x171453240318286 0xbb4426859b188e 0x1cb40c7829b05be) (w 0x5bc19c41438ef6 0x23fc421826b05da 0x50e3bd874d0286 0x56647f8abb1085))))))))) (q (q (q (q (q (q (q (q (w 0x1dec420872d1c2d 0xb0e21584491c9e 0x11240ac84950f8d 0x236a0a1c42b0286) (w 0xb0c24a83eb094a 0x210a0acc143031e 0x50c0ac88ff1e42 0x1ed20a1c03116e2)) (q (w 0x2e0c0de85190c46 0x166c5b8884504f6 0x140acc843108e 0xc40a180e301ca) (w 0x398429e40318856 0x133c33981438c9e 0x31b42e58a0c8587 0x1ebc13f827d053e))) (q (q (w 0x1ca431e87dd1636 0xb7c14d8c930e46 0x150450283510586 0x63c49088d91256) (w 0xb0e2158b710b36 0x20ec1d9850916d9 0x2dc426782c30c9a 0xb0c0be89168587)) (q (w 0x171459342c3899e 0xfae2cd86770fc6 0x196c6728bff1321 0x28644ba87af04fe) (w 0x18f4391872905b2 0xfac16f8c930536 0x281419e8351069e 0x63c21585410bce)))) (q (q (q (w 0x398a28cc59b04d6 0x3b8c5b1885f0c9e 0xb0c26785190cfb 0x2d8c27e8aa48587) (w 0xb0c385ce43194a 0x2b32161c03116e2 0x193419347838c02 0xa7c0de88711242)) (q (w 0x364414d87291636 0x2aa424a877d05be 0xc9e5b8842b031e 0x1df6461890f1b25) (w 0x36441d98d390f05 0x1df424a89cf1076 0x21b448689170c9a 0x2112193cb71064e))) (q (q (w 0xa6c68882ed141a 0x1ebc2da85cb053e 0x9fc13e870f0e5a 0x292c3bd877714ca) (w 0x166c0c784490e76 0x14f421288288efb 0x21141768a3902d6 0x10ac3be84950a32)) (q (w 0x166417681dc8a33 0x1464487890d1086 0xc4161832716e2 0xb0e3268ee283bb) (w 0xb0c26781431dc5 0x19f20a1c031099e 0x2d7c67c42c3899e 0x18f413e8ef0864f))))) (q (q (q (q (w 0x172c3378a0d14f6 0x1ae419385b50b8a 0x15042f38ab5037e 0x140c7826b0b36) (w 0x50c5b882c30e16 0x374072842b099e 0x140ac803103ba 0x10ac0ee80e301ca)) (q (w 0xb245dd8d8a8063 0x1f741888c95052e 0x64c34a87390e5a 0x1cec735877b0ee2) (w 0x125426184d70892 0x2f5c2a08887112a 0x50e215827b0c46 0xf941db8483028d))) (q (q (w 0x50c0acc66f1076 0x116c221889d0c9a 0x22445b8889318ea 0x2dc444985950eda) (w 0x50e4488887112a 0x10ac0a18f251069 0x217c27e8e6a8287 0x7762678e4316c6)) (q (w 0x86a161cb711889 0x1c8c32289531776 0x188c6d782d90be2 0xb0c44e827b0632) (w 0x16540ee883505da 0x223c5b888930a82 0x225432c842b0286 0x39aa0a1c891110e)))) (q (q (q (w 0x130c26b8ab71c96 0x566326815910a2 0x22743fc83190e49 0x225422d844302b2) (w 0x165413d8835110e 0x37d441d41599122 0x223c2678b6310be 0x9ec3118d0302b2)) (q (w 0x20d45b8889318ea 0xc4443814301c6 0x92413a40318856 0x4120a1c0c3017a) (w 0x2c6c0f380631d02 0xd34391872912a2 0x168c13d8a010532 0x2b9467541598856))) (q (q (w 0x7760c78b83037a 0x166c0c781591242 0x242c46c892b04d6 0x1a74351865915f6) (w 0x302c3628bfe82b3 0x9ec56c880e8437 0x393c25084eb0856 0x17b46d842d9831e)) (q (w 0x1f5454a80450c26 0x1c8c39489511636 0x9ac51c829b0a46 0x318228cc59b031e) (w 0x33a43d78b0d062a 0xa64391872912a2 0xd440dc85cb0fde 0x179c5028ab5064e)))))) (q (q (q (q (q (w 0x86c135842b0a82 0x125c25084eb0b36 0xb62322c18f1c9e 0x13ac0c7859b0436) (w 0x291441342d9800a 0xc646068c8f01d6 0xb6616c867d89d6 0xcc40db86b91cf1)) (q (w 0x1d1455c8bbb008a 0x27e44a989511636 0xc6414c87230e52 0x63c215827b17ae) (w 0x240c362c26b0b36 0x56416c88ff117e 0x2a7a0acc0310d46 0xc5c0db829f168a))) (q (q (w 0x1d1471d893e85b3 0x29a439189f912a2 0x2b6435c8e79052a 0x9ec0c7826b0856) (w 0x152c4bd470b85b2 0x1eac68180ef0376 0x10ac38584e909ca 0x1406e80e50cb2)) (q (w 0x24ac2a5c59b04d6 0x1a8c32c8afb1216 0x1dfc02247258d3a 0x17bc56240458e0e) (w 0x13ac10d870a8edb 0x63c00280dd01ca 0x14385421b8b36 0xcc23bec6a31206)))) (q (q (q (w 0xd3c3f487ab8e8a 0x340c35c83b11cf2 0x1ed600280dd01ca 0x3bc0dd8b47167d) (w 0x9ac18c82d90f6a 0x1ed627884ef0b36 0x1a8c10d89030efa 0x23fa10dc0dd01ca)) (q (w 0x564392821b0cfa 0x39d20acc0310d46 0x3034647821b81d6 0x22743fc867d8632) (w 0x1a8c34e8159111e 0x29b2018c45b0062 0x22c2ec83db09ee 0x56637b80308117))) (q (q (w 0x1e6419b831707e5 0xd52392c2e10e8a 0xc07686b70dd6 0x1c944d58bf70896) (w 0x35ac13d8f2505c2 0x29d42158c7d0942 0x156440f435584f6 0x3c0c1d046eb84f6)) (q (w 0x342c391834d12a2 0x1fc3758329052e 0x2b641aa81711062 0x10ac135892b11b2) (w 0x361c6e646eb84f6 0x1c963a28799066e 0x3664224844f0895 0xc4c746444f9356))))) (q (q (q (q (w 0xcdc19c8d87062e 0x17942e286108efb 0x61c2a28cf10ace 0x14846c9873b1242) (w 0x1e643e8877d0a3e 0x13a4272844f0e8a 0x9ac2d4827b0dd6 0x1a7448588d91256)) (q (w 0x152421581590d46 0x2cdc3ca46eb8062 0x1f1e082807b00e2 0x1f7658f8ba10f29) (w 0x1f8e2ec84d70cdd 0x323c40f85591061 0x5c452288308fdf 0x1d1449f833901d6))) (q (q (w 0xa5439189f912a2 0xc4c73c87190312 0x2b6435c87ef062e 0x9ec135892b0856) (w 0x26c10083248fdf 0x5140b184d70152 0x46474b81611952 0x41403d80710f2a)) (q (w 0x3ad2100c883148a 0x1e5401c83610a8a 0x80407980f70202 0x4040de87dc8403) (w 0x1f1c49080eb01ee 0x3224144862b0a8a 0x19a418483011d2e 0x220c22d82010cd6)))) (q (q (q (w 0x337c75d81068403 0x1fbc27182011686 0x242c42685a904f6 0x140ac86a30d3a) (w 0x1bac07180e501ba 0x39aa100c0310856 0x1a7431a43258a1e 0x22743e3c5a90dd7)) (q (w 0x1942100c0310402 0x1dc402787391c5a 0x1b0c4c98e1d0ef6 0x19cc24a84491c9e) (w 0x13ac21582df05c2 0xcc44e5863d000a 0x3b45fb87451012 0x9ec18c8c0d01de))) (q (q (w 0x1f7600284eb0856 0xcc4717831b0fe1 0xdcc76284608fdf 0x2ae2461c599037e) (w 0x17bc0db86830e66 0x194414a48d99cf2 0x194633d89f9183a 0x2a443ce8e37131d)) (q (w 0xfcc6b58c7d0f86 0xc6c19486dd0e36 0x1427586590856 0x33c233dc2e105d6) (w 0x148c35748db8ed2 0x33644028c291012 0x1abe13585990bce 0x1c6c2f6887318f9))))))) (q (q (q (q (q (q (w 0x1122194c67b0652 0xadc2f6871b10e6 0x1a0c17582e1036e 0x20241988ab91816) (w 0x3b45fb87450e62 0xc646068ad90eaa 0x1524215826b04f6 0x336233dc00509d6)) (q (w 0x236c5fb88931012 0x303407580ed01de 0x116c33d827b0632 0x1a8c33c85490856) (w 0xca233dc00509d6 0x14275842b05d6 0xeb2194c31b062a 0x112c708834d0042))) (q (q (w 0x3b448082b70a8a 0xc644508ad90eaa 0x223c2a4842b04f6 0x236e2d48903117e) (w 0x216c30783c70f89 0x25ee4d5828c878f 0x36cc17682b70519 0x2fdc3a287310662)) (q (w 0xc6406580ed01de 0x236c27884ef04f6 0x223c45f890304d6 0x152432c842b0cf6) (w 0xd42b440cb8d46 0x1ae446c467b806e 0x13ac00280dd01ca 0x236e2758ad891b3)))) (q (q (q (w 0x16ec2dc8cad1815 0x10ac14788db11b2 0x33644ac428f89d6 0x25d454a893f0d06) (w 0xa3c198874312a2 0x1406e80e50856 0x19f418c826b09d6 0xeb2147c0cb09d6)) (q (w 0x15142c4807b0722 0x3ac4808769020a 0x19e422d88a10eaa 0x16e618c85a9111e) (w 0x77c04f80af066d 0x254c58d82430e86 0x17bc0db8ab90e6a 0x1ae43598e790daa))) (q (q (w 0x31ba04fc31904d6 0x240458f854506da 0x10431180ef0376 0xa4c04f4041911e) (w 0x254c4ba8650813f 0x27c19887430e8a 0x16e427880410d72 0x9ac2d4827b0632)) (q (w 0x14147888f1206 0x1a8c06580e501ba 0xc42a4820102b2 0x1ce412e40318856) (w 0x1dec3b8816f05f6 0x1f4c2248c7d0bd6 0x19cc2e2820f092a 0x196416f8c471dce))))) (q (q (q (q (w 0x16fc71540418c9a 0x2eec49a8b570892 0x254450c89ab1296 0xcc43a1874512a6) (w 0x19ba04fc5410856 0x1edc2e289ab17b2 0x2b342f2886b0fa6 0x6f4020809f0622)) (q (w 0x10ac5b888ab0a82 0x1934135889f115a 0x216a020c8a90b36 0x1d343ea83370a42) (w 0x1254224877b0eee 0x179418883231a72 0x1042718bf31192 0x193413588550856))) (q (q (w 0x1bdc454859b116a 0x782020c031110a 0x2d5c77b85bf124a 0x252c5448bbb013f) (w 0x254c4a88a1904ba 0xcc43a187450e8e 0x6f42a0826b0856 0x2dc462288b4815f)) (q (w 0x1060188041114e 0x2b345f9815d1489 0x334c3e9881b0bca 0x311c33985c5092a) (w 0x32e5b888ab0c9a 0x1ce438786e301cd 0x172c3df81250e32 0x18043e98b8f1b22)))) (q (q (q (w 0xc4c34a8acd0bca 0xb7c0578311062e 0x22ac2a081bd0196 0x227c456859b16e2) (w 0x1bdc45440af84d6 0x22d402080af0197 0x229a020c031110a 0xc445a80410586)) (q (w 0x2be522881a8083 0x30340f480e781d6 0x2dc443488ab0b32 0x2d8c4b4415989d6) (w 0x187c5f1415d8a72 0x7a63418b9f1022 0x229c6528ed502b9 0xc4442804102b2))) (q (q (w 0x303464780e68083 0x1a8c45384eb0632 0xc4020869d116a 0x1063968e2e8063) (w 0x1e0a073c95d1285 0xb4c18541598d2a 0x1f5471783c682bb 0x9ac3bd87770e5a)) (q (w 0xc646e98dae8403 0x804146424384f6 0x36ba12ec4f109de 0x29ec703428d84f6) (w 0x1f6a147c7210f8a 0x9ac309828f0082 0xa3e1a683ac8083 0x92161c2611cf1)))))) (q (q (q (q (q (w 0x132c4b442fb8e1e 0xf1e351853d0a76 0x288479289291a71 0x22c70f87f51d96) (w 0x1514691864d10f6 0x159c43e85648117 0x132e33384c309ae 0x3ac1aa81711d99)) (q (w 0x234449181db15b2 0x9ec160859b04d6 0xc445888990856 0x16e627a820c83b7) (w 0xe433a8ec90bb6 0x76c2718bcf1542 0x348c326887b0996 0x166448e808b0a8a))) (q (q (w 0x22c42c98899177a 0x2c5a0edc42b0062 0x16ee55d82ed02de 0x9ac2dd81db1091) (w 0xc421588b11132 0x10ac6e2870a83b7 0x147c274877c8ca3 0x25444da87450ca2)) (q (w 0x125c391872b13f2 0x9ec5eb873b0532 0x23444918913031e 0x10ac458889904d6) (w 0x2f3c2dc46518062 0x176c2ec8ec91d96 0x193443d86750072 0x16842a28d230996)))) (q (q (q (w 0x19a41848c888997 0x168404583098996 0x16ec42486510a8a 0x10ac458889904d6) (w 0x17a46f1408b8062 0x234449181dc8b73 0x7764588899123a 0x27e44f689351b7d)) (q (w 0xce43a1874512a2 0xd522ddc42b1ad6 0x2344491827b0c46 0x1e643be43558856) (w 0x13a413d844f0e8a 0x23444918d6b06aa 0x10ac458889904d6 0x76c04581dd123a))) (q (q (w 0x24c1f343558062 0x17641ac84d70846 0x147c6ba868e87cf 0xb0413d81bd1b26) (w 0xd540b8882d00fe 0x22c444c88d11246 0x22c0ee891d0856 0x8ca045c03103b6)) (q (w 0x22c0edc9070d3e 0x152a045c0311262 0xc2412941dd9246 0x15142d08d231856) (w 0x24c444c81dd1226 0xc445880e31092 0x5c44dc833883bb 0x20b416f841904a7))))) (q (q (q (q (w 0x30ac2ec83e70cea 0x193427185171d96 0x7845a28abc8613 0x6f413d829305d6) (w 0x113e0c4829486ab 0x1d144a989f9157a 0x152e0de827b0e86 0x1c540f281891b11)) (q (w 0x5c4189831700ce 0xd542a583390662 0x188c35986ad0d96 0x9921aac27b037a) (w 0x16641aa42658526 0x248c21581dd123a 0x39444c826b11a2 0xc4458808b01ba))) (q (q (w 0x217c1d4894683bb 0x241c34f84cf0a72 0x22c071884903ba 0x22e01888b11262) (w 0xbac170876d07d5 0x128424b851905be 0x10ac0c78e4f092a 0x107475c41dd84d6)) (q (w 0x7743ee435586f6 0x9ac46889230ade 0x77633c851b0d52 0x1f542918b0d042d) (w 0x1c8c39485bb12a2 0x259c67684a1092e 0x230c357831b0652 0x24742cc85e70c8a)))) (q (q (q (w 0x196421584eb03ba 0x77613588d11246 0x226449188d10d89 0x85e01888b10116) (w 0xada194cdd30535 0xc645dd8b3f01de 0xd34225877b0e72 0x21241198039075a)) (q (w 0x248c21582df05da 0x226404581dd11a2 0x16842a2856f1162 0xade01882171226) (w 0x9ec5a1828f1a15 0x16842a288b10582 0x85c489842b056e 0x217c618428f8062))) (q (q (w 0x241c26783a90ce6 0xea66638ac6856f 0x97632c842b04b9 0x1184672836f0401) (w 0x16643b8895112ea 0x161c67243eb8bce 0x1d743e184b70bae 0x12de18d8a7b0dba)) (q (w 0x18c36e81b903c9 0xdb42eb839d0f86 0x1e043ea84610c1e 0x202c40684110e1e) (w 0x12dc66c88051022 0x112c224834d0792 0xbac170825d07d6 0x9ac32c842b05da)))))))) (q (q (q (q (w 0x118225bc5e70b32 0x14664a889751d5e 0x14643a187230fdd 0xfac22584490792) (w 0x1964215825d1186 0x9762f3859904d6 0x17c4194818d0ea5 0xe7403f882c8653)) (q (w 0xce41b6841102d6 0x1f543a2846110b6 0x1c8c39489f912a2 0x1274194831b19da) (w 0x112c224834d0792 0x196421588c307d6 0x166413588d11246 0x349c02043298bce))) (q (q (w 0x112c22483c9092a 0x138c27884ef0402 0x85c25b825d0652 0xa3c48e85990bce) (w 0x196421581dd120e 0x22c444c88d11246 0x3b32020c0310116 0xc646068c8f01d6)) (q (w 0xc404584eb0582 0x248c3da870a83bb 0x80606e80e511a2 0x267c03f8b0f129d) (w 0xeb4764814f020a 0x15142d082b70072 0x226416f82011226 0x77448384cf0116)))) (q (q (q (w 0x22c402080e31092 0x399c62140398062 0xe4100c8b10582 0xc4045889904d6) (w 0x1f6c2718e408073 0x2834382870f1762 0x9ac17582e104ca 0x247410085e70b32)) (q (w 0x77448384cf0072 0x38c07280dd1092 0x2344491808b0082 0xc444c826b1162) (w 0x35424784408073 0xc646e982968083 0x19743b5408b84f6 0x7762cb887881ab))) (w 0x363a100c595190d 0x146d54217800a 0x99619f8d3284bb 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,38387453493361538668937248),(4,1400689310483333182),(5,9150346227178059522133),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,981897982155915292),(18,10920940892388331790341),(24,9335173996571569872981),(25,990895282651840645),(28,1139509673046237269),(32,117661972979867),(34,125732122554547016065908743),(37,172880225866910014581160223145815976509460),(41,3456759802112935745219127364654724322785640452),(43,1044962122310688903),(66,210015244730478),(69,571990141582049300),(74,7231902889800170012805),(76,9150575965740274655389),(79,147290537162665725123970003681112591883070501506698770851435954194),(83,837764099563708551),(87,98966113255440),(88,673467491848248150193405566990),(100,1270046982634954773),(101,1153058405884919860),(105,14295908557),(106,1837537925454864445),(107,118209446625427),(115,633902378470208091528285667485),(120,11438233373679492153362),(139,155039394127890),(145,116010960257179),(149,11806195456741503901717),(155,1441205211233591313),(158,139102651064477),(159,66800826086393288456257672),(161,7674620246167789863048),(165,923346238124040346),(168,636377653901392594624700457111),(171,127557309087889),(172,9445881522747927412910),(174,860291444757594268),(186,15503909011),(187,1153060607928934588),(188,76776087722471078795387035),(189,172884047579944536825242499694485993340948),(190,140754602959068),(203,10773348923201055662084),(204,49187358577548517910310562427864137732),(205,6936804533563708219554),(214,810742502202318980),(215,1026924631305814181),(216,1026915284316102788),(217,1026919682362613892),(226,172881056715544446208423227038663325319188),(231,95668787273862),(232,210015244632158),(233,126455716831366),(235,886398317425758372751909134373),(237,140204713115744),(238,13134545706772720951337),(244,38387453524891684802379814),(249,9187307307807158878344),(253,1806001728584532012),(256,1616862093603823717),(257,631419546256495266526410383522),(260,9187550532977523703905),(261,1228935),(262,102266259734690),(265,108209781791927237704228900),(267,81073589989720068),(269,92361661276176),(271,130870204740245898366582796),(281,140754468929632),(283,1657381842846081063),(285,108202661339683947062591529),(286,10847144917140509089798),(287,1720444884831682607),(288,13208337187768711503919),(289,4685855833679458598941),(294,122057536102550),(297,3579091732649117876241),(301,1819512527466668073),(302,1918587497101152796676),(303,10920940921525658525704),(306,3763487110841554223108),(324,102266662445202),(326,169330495365149),(335,1333121018595975206),(349,224307217989731),(353,1819512527668027441),(354,9335169507266936545437),(355,170428396429350),(358,32156827292259456736546466441018700466509089751046),(359,1121523316177952936),(360,126035017979635242799349786),(362,122060220784775),(363,140754200355045),(364,55528894357545),(365,123709957054545),(372,1711436584052023325),(381,15975348768584748933125),(382,851279847053607069),(383,1139514621721690274),(386,9445872477612233072813),(388,631425893744251072974542348336),(390,138551150149807),(398,1144045712495468694),(402,9408843893572164190248),(403,33249445004553216441319460),(405,42706581428289486470171131397764792373),(407,18740564052032768300023828),(410,269902968825080357342314709038),(413,80273342496835),(417,16913375373),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,124804368744580),(425,309517050082244044739005718560),(426,8560329695524339908677),(429,112713230590085),(437,42208019478226786686130367369223225476),(442,1468220762757849127),(443,1468229558850871302),(451,1026921882258391190),(453,8523395679379461947524),(454,1035945575865442438),(468,794795892084254042984733212692),(469,1044962121573073041),(471,1153060607123661005),(472,15053020595190753755202),(474,923326993851793540),(476,932334193106534532),(478,986377388634980484),(479,119860593524899),(483,9335174021313266614324),(485,144295842289554139534615945470119961083924),(488,128452353245149422426816524),(496,1121523315976626344),(499,1139536613564719249),(502,1657381843852976176),(503,1657384043480211504),(504,56830784619348350871507127334152060932),(505,32154218092820564882562269572097073888353856110612),(508,4638892599953395051853370762839502135457390612),(512,239480747698201031835429040150824711030694839356735538),(527,1044961021927227590),(551,11363464594523139973161),(559,5132063715993626634744784377782293),(563,9371648620261259255829),(570,70126220933327874010955926),(576,3449173),(577,619038331995242667015868227739),(581,1927609368179417180),(584,140204444549345),(602,2150173130585465956269840052797468),(613,636378258548855414921620848797),(621,8265136760400524206236),(622,1121523315238346888),(624,1135030266232471708),(627,119688342092277903713206338),(634,1148539963320803478),(635,1062977070777794597),(673,15053034108739421585474),(675,9298167939327208341660),(678,562996688168853533),(684,1187863),(686,99517144940689),(688,77380587629359780612243669),(698,4685936921012739579924),(703,1044962121103302792),(705,75264413966151874183225470),(706,562996686222671901),(729,4686035996358532907030),(732,274854729056008853637237784620),(734,38387896242240905932324934),(735,107598235323386772274356229),(736,115154243088435586265817129),(737,4612235513111425548336),(744,77380661434350473758285986),(750,4807505549463016331527576549130372),(752,130307430383788),(753,138554371571884),(760,38387232159450403762200638),(762,13503584176538181550126),(766,9408965499558397722799),(767,139654017630414),(768,131407076245678),(769,139654017433774),(770,14020088513050339352625),(771,1441205211233746973),(772,881451091441421184915596673085),(773,16712007861),(785,463918595878305799),(804,633902378470199081026603688086),(805,14610388828108989612090),(810,140203706269883),(811,1612358492500041769),(813,1612358492500041798),(815,1711436585126035507),(829,1044961022799061125),(832,7748194942240954539450896461873196),(834,1117016417478754461),(839,3468379744108309430294),(842,1153061709319626942),(854,1751936540138848260),(855,2576121064631774428569597479559188),(856,1769950938648330244),(857,1787965337157812228),(858,4612100396326377136148),(859,126033542186047456325828627),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,945855437886111891),(864,15385147558008749203476),(865,38386973855493776128655380),(867,1445714860993806384),(868,176475777441830),(870,3318025),(871,3350793),(873,3318029),(875,3481873),(876,3547409),(877,129660504256460463429287955),(878,1751958533056086060),(879,1769972931565568044),(882,138554371571901),(883,767548818697306953360269688836),(884,170978219261984),(885,140204713124072),(886,486445391383273513),(888,3318043),(889,1761416),(890,3514653),(891,17181909221),(893,69288037761435769936337488502994403334),(894,3252517),(896,32038969473756369778688004),(900,1337622421817655328),(903,3547433),(904,128452353101016640017170444),(905,124826092160020613624643610),(906,1783483730447679532),(907,71946493676245762537683182017566621702),(908,1819512527466643500),(909,1842030525603495980),(910,14499618272979467206722),(911,1657384043480358929),(912,14942340130748496445506),(914,566247472795002339792206377938209353334816),(915,279256165601509398),(918,3547445),(919,2287666510258040504352),(921,3137847),(924,3547447),(925,27808430166953311500271636),(926,1878069770868924493),(927,140202162667718),(928,80273342496875),(934,3547457),(935,3252551),(936,102762568938409255967694868),(941,3318087),(944,1878068121400131634),(945,1896082519909613618),(946,14610298737421724516418),(947,76472122016892924221071496),(948,628948804407828314971084341398),(950,314470321581096005162735452204),(951,756685010740740136),(953,4611965270744698716182),(954,1135011022027194523),(956,38387896264764402096791593),(960,3449175),(962,257522661221316976362240917526),(964,1026900988382969956),(965,954843394345042004),(966,8707908163811694452869),(967,32040223973969267557703684),(968,1134987379439861884),(969,13134550210374361784388),(970,1143994578694602878),(973,1860055372158091323),(975,210015244755038),(976,981902380337037398),(978,1035908187637710950),(979,1008886589873487968),(981,228702579818544),(982,3449189),(983,3481957),(984,1044962122310926447),(988,3449191),(989,3481959),(995,140204713124069),(997,810728206269186100),(1001,33249445004553216239992870),(1002,3481969),(1003,657604719426961424),(1004,633902378470284654371755278493),(1007,4612176960270029594628),(1008,12081062043),(1009,9445872513899338244253),(1010,170434436153382),(1011,107598382910851808959569961),(1012,126034354072493372836585513),(1013,1139534415078375558),(1014,138548934582325),(1016,51177427936563469212387987541813526534),(1017,14698602646),(1018,136354073264332),(1020,9371909852130196578344),(1021,11843372695856515293204),(1026,38387453524886736060530736),(1027,4612068853535994019869),(1031,1416241616613740103339403002113753665908146182),(1034,1384598),(1035,563005482785480745),(1038,122060489285782),(1039,3468379745758382276630),(1041,936835043887792261),(1045,175934544527408),(1049,11363649245956354228265),(1052,136904701313193),(1053,9445872513899271258316),(1063,1148557009912176828),(1065,563017030140674077),(1067,70126147096801536703266948),(1068,77380587575316034992365765),(1069,1657385142991847465),(1070,1153060608130425045),(1071,140752589652175),(1072,1031425481885687955),(1073,68725651120160),(1075,222108462866476),(1076,1035926878865449012),(1077,1612349146651205673),(1079,126044093966893233981726768),(1081,123314344747336099095494722),(1082,98966516506685),(1083,7859263343234412232836),(1086,981897982156251301),(1088,1067478470777864349),(1092,990909026882601092),(1099,210015244632123),(1104,4685896380921659506710),(1111,2150098843603384418182525842767876),(1115,12349259911),(1116,123709353992388),(1118,9445872506201682968733),(1120,2213848007116409045024),(1122,210015244501051),(1123,175926021685289),(1124,1148557009912316094),(1125,140204713124024),(1126,1657384043480219689),(1127,126035128867289459990429732),(1129,136349240836228),(1131,11363649242107861958661),(1139,4686036001304657494064),(1147,13429788191944442781740),(1154,1720444885033345118),(1160,1010265461440143036158426234912),(1165,262470492037476332793191866412),(1170,17614319630945720442027993338986151940),(1174,14647034586384019038212),(1178,12618036870511105556559),(1179,76473782579684614330622005),(1180,1720444885033295959),(1181,846777897163497605),(1182,1720444885033271358),(1183,1540282755446382614),(1184,95118830051482),(1185,9445872501804106219677),(1186,115465033918152339079282710),(1188,279249567726436374),(1189,3416421),(1190,3023205),(1192,3383639),(1193,3383607),(1194,3416445),(1195,37782916796576829731733536),(1197,1396149972701143081),(1199,131401304367238),(1200,130307430383781),(1201,1720444884832018494),(1202,14130701413602044952646),(1204,1013432525396541492),(1205,1878122546353291284),(1206,1153060608667254997),(1207,1153061709319864540),(1208,12544348973408069525524),(1209,14899929298),(1210,3383679),(1211,3137917),(1212,103364630306956),(1213,567611593208233152931525969316554872160276),(1214,208915598884909),(1215,123709488226454),(1216,14295908485),(1217,16846069893),(1218,37783433354957087375491120),(1219,37783433363966486458892368),(1220,1148557009912430812),(1221,1711436585126035509),(1222,13208364209916567396422),(1223,1914090322020401200),(1224,2150190460839210870385628521054212),(1225,3468402264857574031380),(1226,1114135),(1227,12950091770787864870978),(1228,1148557009912299708),(1229,1400666216913584157),(1230,38388006954232195318456352),(1232,12416622632),(1233,3121461),(1234,959381083127947397),(1236,2548021),(1237,3416405),(1238,4685909891720541347860),(1239,1062975421309026473),(1240,29319919527919614859722784),(1241,1044962122311327910),(1242,3514721),(1243,3579091739246187642912),(1245,2629941),(1246,1860038328989302806),(1247,4612172453919945277469),(1248,139102516822221),(1249,12415565864),(1250,1153061709319864508),(1251,15101255815),(1252,17114521735),(1253,210015244730462),(1254,170427859386390),(1256,2629943),(1257,122060220833942),(1258,101715294879772),(1259,14765695181),(1260,227053312294950),(1261,61151627840759840220136887035445510176),(1262,16644194441),(1263,33249445004553216240173104),(1264,16711614633),(1265,262470492037476332793191841836),(1266,103366442524819),(1267,968383332164452484),(1268,14765711573),(1269,123709823836368),(1271,1153060607526084765),(1272,17114521810),(1273,139102516822173),(1274,1531274456680013892),(1275,127557107761288),(1276,3416373),(1277,120960977182860),(1278,1860040527677186086),(1279,25692699239112873404039188),(1281,21103644626026188297306249258498277417),(1282,257522057164249056065618214932),(1283,29319845709414273399390228),(1284,981901280825409620),(1285,3137857),(1287,3514709),(1288,127555698237603),(1289,9371990951566763212966),(1290,125909182636167),(1291,123709488152726),(1292,3383655),(1293,77078319285482021759746270),(1294,1144051206965936168),(1295,1720444883154198590),(1297,140754602959056),(1299,170432825540630),(1300,38388006954236044078727216),(1301,6789217066326523396253),(1302,10134519894),(1303,703187724824897537175839735820),(1304,116558367064148),(1305,571990141380640800),(1306,37782769240641937905057845),(1307,1391681012522254396),(1309,76170444054393367708278924),(1310,14020097521897922011165),(1311,14295867549),(1312,4686036001307274641446),(1313,1445688469291941908),(1314,1228945),(1315,113260906021007),(1316,175925887311904),(1318,106389051217826614903808017),(1319,12349259921),(1320,136349979205769),(1321,4686035998008136097852),(1322,38388007008281438160666684),(1323,3121463),(1324,14765695045),(1325,572025878662783014),(1326,1121512867863625780),(1327,210021687222394),(1328,170432825540646),(1329,3121473),(1331,2531625),(1332,3726512548007385571366),(1333,11843278096073809510408),(1335,1715922041267961924),(1336,76775054650753708889129102),(1337,9408654724793481052317),(1339,1044961022799683748),(1340,1134986279256465449),(1341,1819524075560099884),(1342,1153061709319880926),(1343,4686022485557972975654),(1344,1396172512689463318),(1345,37782326446705681365180436),(1346,9298203974172413624516),(1347,38388006895683748747452445),(1348,3449129),(1349,37783433305411993916112928),(1350,76170886956420413016080517),(1351,169328817643556),(1352,15053020599039849799746),(1353,940942028867007175288410308644),(1354,12618144956902162448454),(1355,139102919516317),(1356,1139538264443338957),(1357,101167217918013),(1358,108210298332288151586324518),(1359,170428463489062),(1360,1139514621251829917),(1361,9372022477312031572104),(1362,1026940575633997924),(1363,38387896215219308503482400),(1365,1067456477390938266),(1366,1724931989905834064),(1367,38386973855493775927328800),(1368,3514711),(1369,9261292449083476476045),(1370,272378244514577812723161440294),(1372,170432825565222),(1373,12544222866021097578525),(1374,51509735027119074365772026651791638532),(1375,3579091739246321958944),(1376,1387177408264028180),(1377,1540282755446382662),(1379,2287666510258040471572),(1380,1507497),(1381,267426484283635801780595769380),(1382,1153061709319880894),(1383,2039977),(1384,1148544913472086185),(1385,4612235516959716245536),(1386,1819512527466668078),(1387,1333122667058085896),(1388,3468379744108309454855),(1389,76473118411300978417803400),(1390,1711436586065240109),(1391,69827377520693),(1393,1711436586065633372),(1394,170430141087763),(1395,13577299091390355341329),(1396,1720444884832018526),(1397,15385147574503101579341),(1398,626466576767534621641141362833),(1399,2576140874392338483305826174320684),(1400,940942028867007175288410374204),(1401,1445724207111176252),(1402,15385147558010427047996),(1403,1044961022799421573),(1404,32644834489262066062721056),(1405,9482747975546707083364),(1406,8560329705973257265287),(1407,1148538865957093533),(1408,10957834409676634619940),(1409,101167217918125),(1410,13577299091390624038989),(1411,16711999669),(1412,990895282651799685),(1413,103366240133157),(1416,103069486451798677796872274),(1417,9335047910075655233576),(1418,228702445502496),(1420,1135032458745290793),(1421,3481897),(1422,12987079838376353505309),(1423,3210102802481169088534),(1424,13503584176538181550119),(1425,140203706245310),(1426,1121523316177813670),(1428,14295908445),(1429,3579082725449863135264),(1430,572025878327296032),(1431,1711436586065690677),(1432,1441184868859117585),(1433,120958896808083),(1434,15385147554160458506269),(1435,945853788819996819),(1436,990895283725639825),(1437,15790975927630359339028),(1438,1445708812874547232),(1439,170432825565206),(1440,127008694296791),(1441,1507461),(1442,2548009),(1444,8560316187473632854087),(1445,16711983288),(1446,257522661627167870579594543126),(1447,314470321470415540720478142508),(1448,139654017376430),(1449,990895283725705373),(1450,138003139313814),(1451,13209409045030117236743),(1452,16711999672),(1453,13208364209916567396393),(1454,101167217918085),(1456,140752589652173),(1458,1153060609605869629),(1459,1153045214564933789),(1460,1153045214363574429),(1461,1711436586065633340),(1462,9445881521098660233422),(1463,136904701681848),(1464,17181909223),(1465,105014636109975),(1466,15385147574503235821645),(1467,1035944471051493460),(1468,104463672131679),(1469,1022420481855627428),(1470,1031432079156879529),(1471,9445872513899069931725),(1472,38388006945228844220153904),(1473,1400676115739484201),(1474,14020088513048594579485),(1475,1135011021691650204),(1476,7748497031952146794153034841309236),(1477,1153061709117513791),(1478,1445725306757038142),(1479,13208364209916567396390),(1480,1044962121102721159),(1481,1148541614467727510),(1482,13577375654783514107952),(1483,990895283188768901),(1484,97318457376933),(1485,1711437685778513980),(1486,1071978770998018193),(1489,1076474674043977864),(1490,738667313830600773),(1491,58492969205788484080612352138458841094),(1492,117112082342021),(1493,1720444885033402430),(1494,1130533264211607716),(1495,9445881505701738938530),(1496,15237582619218283315238),(1497,202317321011248),(1498,9335169495171838845085),(1499,118209647976595),(1500,21103644626025583686777452257173807125),(1501,170430141284371),(1502,136354743525417),(1503,2231322579063089544568691319029780),(1504,1153061709319692478),(1505,103669263303120226372460564),(1506,6511279955996864778619897759793184),(1507,13208337187768711561257),(1508,13208337187768912887849),(1509,936862535100989575),(1510,14429913235),(1511,1148555359436914863),(1512,170432557203494),(1513,1396143375027191815),(1514,1144034165945630846),(1515,3726625153941189591045),(1517,572013784303312937),(1518,1585320401323008032),(1519,123155436830816),(1520,14899929223),(1522,208924121587772),(1523,1711437685778587708),(1524,15200612569876795883537),(1526,208915598762076),(1527,118211393142934),(1528,208915598639163),(1529,1148557009912447198),(1530,136353871487108),(1531,69288037731723697135179020372218626054),(1532,8818588628804915822788),(1533,197370860421158),(1534,1134990128218931324),(1536,126035128849273411609469005),(1537,940942028867007175288410570820),(1538,1135029716073300092),(1539,170437120507942),(1540,13134568226422474448964),(1541,210015244607582),(1542,572010484829167638),(1543,130857387729111),(1544,108312969494662),(1545,138550814515324),(1546,26296571781038489540403204),(1547,77078319285482020820205758),(1548,127008023158934),(1549,9335178530961348853917),(1550,1720444884026376251),(1551,1878068121400131637),(1552,8043748802220791185540),(1553,1153061709118554175),(1554,31434358922440823179313160),(1555,1148548762098712766),(1556,4685968442362444513312),(1557,1139547059999326365),(1558,76473265944715673285705885),(1559,1391668913867497513),(1561,309521886043808464729033900100),(1562,107598382910851808959504425),(1563,1032535084037082625523725967380),(1564,16644505769),(1565,2941239),(1566,122408425186410819356295234),(1567,279256165601640470),(1568,1004420928631717972),(1569,571990141582049302),(1571,1148557009912430780),(1572,12987070831177568526368),(1573,1585335794821480477),(1574,103366442524835),(1575,126035128849273411945013316),(1576,15385071003414905503812),(1577,127008694263955),(1578,553976843053826070),(1579,13614134027244725207072),(1580,13221953669),(1581,127557107327109),(1582,1711436585126035547),(1583,4612172457768705720352),(1585,127008492937366),(1586,14430126287),(1587,1044949476047986823),(1588,1044948926292172936),(1589,8560316187477793636484),(1591,8560329705973257404550),(1592,8560298179126598172808),(1593,16711590021),(1594,15436906723),(1595,127557309087877),(1596,8560316187478465282246),(1597,3800308528752095395862),(1598,29319919527918515347783700),(1599,131407076245695),(1600,9445881522747927675086),(1601,197366498246678),(1602,15385021453372368724036),(1604,71335183677961894102401192),(1605,1720444885033402462),(1606,139654017458350),(1607,53332622688273),(1608,886461786031288140784453672992),(1610,170431214927919),(1611,1396172512689307655),(1612,13208337187768711651407),(1613,1049447026616762533),(1614,140202431144134),(1615,9408961004756541432034),(1616,990909027553968293),(1617,140752589668559),(1618,17181712591),(1619,38388006945228844958449744),(1620,8191282194922742087814),(1621,8302021203960930631814),(1623,38388006945228844958466096),(1624,139104932864184),(1625,1724947384947744828),(1626,1507473),(1627,140204444491960),(1628,756685010942066728),(1629,92369111253032),(1630,12349407272),(1632,139103322153156),(1633,633901773896644844117984641221),(1634,1914090321751965744),(1636,15101255890),(1637,29319919527919614859411478),(1638,12349218949),(1639,572008833749401632),(1640,950348591616041092),(1641,486445940870971409),(1642,756687760258048040),(1643,9740317738225044078596),(1644,1720444883556876350),(1645,33249297399069380650074144),(1646,14429511775),(1647,1507463),(1648,309514329740872988338164072470),(1649,1761464),(1650,1720444884026613847),(1651,8412544059460740776068),(1655,1121526065091354820),(1656,1121527164602982497),(1657,125908847075538),(1658,1616862093402554430),(1659,6973648462321869226120),(1660,1603340847884836900),(1662,1945624866401779772),(1663,1126026915805282482),(1664,169328817643540),(1665,15089819494550180372486),(1666,68726255165481),(1667,123709958095053),(1668,1878051627853299780),(1670,12349415557),(1671,117110606332085),(1673,14698586267),(1674,1544804497686716438),(1675,15385147560759206117436),(1676,71335183677961894706446504),(1677,2865992888067310253670929730953075666876612658),(1678,14765695109),(1679,123709958094993),(1680,10067517573),(1681,1148545463832297679),(1682,17114521813),(1683,123709958094929),(1684,123709958095055),(1685,123709689569415),(1686,1228933),(1687,16644472982),(1688,9445881514501254799550),(1690,15369674962),(1691,11363577188362316300317),(1692,77380587633858430155210914),(1693,14020556937442922307644),(1694,12349415574),(1695,2576128491667288936085707345477676),(1696,34714098371530974360876913147404806476809793323014),(1697,1044962121572974728),(1698,9335178530960543547549),(1699,15369732309),(1700,14765695123),(1701,136901815607474),(1702,15369674899),(1703,123709823779023),(1704,1153061706366836926),(1705,1761413),(1706,1114247),(1707,252559716987521837668862312452),(1708,15385147558008279416877),(1709,209461126332464),(1710,114362498449541),(1711,16040902799),(1712,17181909173),(1713,1468229559052197894),(1714,127556503273543),(1715,4612235510914549547037),(1717,29319808824936074953621524),(1718,175928370511889),(1719,1067480668794552456),(1720,16711590057),(1721,116010826244260),(1722,12349145111),(1723,9335097462319832539309),(1724,1585320401457225760),(1725,1153061709319692351),(1726,1841981044291584004),(1727,15237506058024618049574),(1728,8560320698774472654984),(1729,8560320698774741164228),(1730,15906668685),(1731,1585320400853245984),(1734,4685936921015491215398),(1736,103915929854108),(1738,14093884489946423287870),(1739,1008926177124515936),(1741,71335183677961894102442152),(1742,14906410421716219404320),(1743,13208364209916566986790),(1744,1139540462795194525),(1745,11363649242107862130708),(1746,995408230879887496),(1747,1071983716921057446),(1748,130306893258909),(1750,119687567288493311217205314),(1751,1387155418031472669),(1752,262474119257666047147430658054),(1753,1396172513494868009),(1754,1720444885033345086),(1755,4686036001307274756144),(1756,309517956961044677848063229998),(1757,140754200338616),(1758,4685936921012739637289),(1760,31435797822528365793714184),(1761,1062977070778040357),(1762,1540282755446358035),(1763,15101255893),(1764,56494056017969720086977076164397555733),(1765,1657439569086054448),(1767,14429913224),(1768,1842030525804879918),(1769,169878707732528),(1770,120960574365829),(1771,97318457409577),(1772,140200551743650),(1773,1711436585126027349),(1774,14899929286),(1775,936862535101046920),(1776,1652879341253935148),(1778,1187975),(1779,13208422760010325221414),(1780,257522057127387092016683155488),(1781,572025879065542709),(1782,115465624213968196417077286),(1783,14647106643978392584196),(1784,96725502829752199701405733),(1787,1761425),(1788,14942159959822749024260),(1789,119989023840511190087385094),(1790,17614319690372888063741565640026431525),(1791,807226369962101599172454383657),(1792,15089828501747421822980),(1793,115465033918169381509677135),(1796,67797524066769768370557910805874589762),(1797,67798091974239577311694488451628417072),(1798,1711436585125773371),(1799,3689691126247949647876),(1800,6896266878942124250284575321800708),(1801,402911936794673563889425295793762731180036),(1802,208915598762037),(1804,936862533758886024),(1805,1387164214124453908),(1808,9408965503957450866838),(1809,1134987379641188476),(1810,208915598770235),(1812,981897982156111924),(1815,1387137825308483604),(1816,8276168942867201469388755357417534),(1817,1720444882952634415),(1818,9335083949869669654692),(1820,119688268305299409180672066),(1821,1441184869328936983),(1822,98967322140813),(1823,1143994578895945854),(1826,1540278906820018195),(1827,13208364209916567142441),(1828,32040223973969267557703701),(1830,67963069564372894558337916189941219334),(1832,1459221260956901380),(1833,465527215438950560121555613528082893783062),(1834,932324846989312136),(1835,9335178526562966798493),(1836,9408979013656687059101),(1837,12349513891),(1838,1135026966690889852),(1839,1135030815786934396),(1840,1144038015041675390),(1841,1035947774888738918),(1842,1148557008301703388),(1843,1507351),(1844,9150630004536279687270),(1845,981897982156013608),(1848,7231862353554427674757),(1849,114859316620739711664037924),(1851,1384471),(1852,1819512527668027438),(1853,756690507694317608),(1854,1153061708313116847),(1855,76473782489603824013254801),(1859,9408965508355497230498),(1861,9445881505701604638870),(1863,14315123785353289572356),(1864,77380661420840224095264902),(1868,8744801638765108428936),(1869,126035128804232467466305562),(1870,9335178530961013186717),(1871,1387164214124494893),(1873,77380587521267340965904424),(1874,17614319690375003757757909580850020358),(1875,139654017171535),(1876,122060555919507),(1878,1720444883556876379),(1880,61148727136755672392880617003284004930),(1881,138548599619708),(1882,8560325195776425787526),(1886,76170886956403917052772485),(1888,1076486769678467226),(1889,846771848238809221),(1891,9335097462319832473769),(1892,16644235396),(1893,140204377366732),(1895,1117016417613070540),(1898,9335065932723052249140),(1899,16644177969),(1900,1139511872942538909),(1901,9335083926778918805666),(1902,1026903737162039396),(1903,138554371514540),(1904,9298203974172413362340),(1905,9445872513899271299292),(1906,3023169),(1908,569520123673129509918369030164),(1911,31435871731117794428895239),(1913,14647178701573504253956),(1914,4605248180502201430216288426346504338872090628),(1915,1612345848116297775),(1916,810730955048255540),(1917,1013431426018943123),(1921,1540340480276619349),(1923,175926021578784),(1924,5172633493912336950582229276680349),(1925,11341824040),(1930,1116979029653635204),(1931,1117016417277452494),(1934,139648111247486),(1935,15385147562959034818613),(1937,3579051201351513423901),(1938,436895898602479645),(1939,70126183868677649702387846),(1941,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32aa147c2830db5 0xae476d4015802a 0xca672d8a2a856f 0x2a0a0cdcc4d0335) (w 0xcfc6d843ad8962 0xae615c8c3887d7 0x36e218ec5f70639 0x16d419a44418b6a)) (q (w 0x123e19f8990866b 0x16e224ec0ef1ddd 0x10c46b544b78b6e 0x14662cb8ab48863) (w 0xc9a040c0810ecd 0x63c10943278b2a 0x152e2cc85c08427 0x3c222c3c33f1c61))) (q (q (w 0xcf470545b98c52 0xfc600283f0867b 0x2cd2147c433051d 0x302c2c345bb85f2) (w 0x16e619185b88b0f 0x2dc219ecbb30679 0x2c1c01845c18d46 0x1c1c4b586748baf)) (q (w 0x18a456581e10b8a 0xc1c76c8d4b030e 0xbc43924645857a 0x1d344fe83390ca3) (w 0x1dec3b889ab09d2 0x1294218844918fa 0x242a32ec42b02de 0x1914426865d1962)))) (q (q (q (w 0x15042cb82bd04d6 0x6f4495842b122e 0x361c0138ef48c8b 0x1e6457281e103ca) (w 0x1dc44d587390e1e 0x10ac22484310ef6 0x182a218c599037a 0x2274322865d8b52)) (q (w 0x27a322c0051242 0x28644fe87af15ca 0x1ddc39c870f12a2 0x6f4215877b0ee2) (w 0xaf4465409f8a82 0xc42eb86450cfb 0x19161e483ea8baf 0x25ec39846c58376))) (q (q (w 0xac448184ef09e2 0x41c0758c0d1142 0xaf46588d4b04f2 0x10ac32c8125060e) (w 0x211c50146d58632 0x150a36dc9ad1086 0x112c39c870f1c9a 0x27c3df87d30892)) (q (w 0x9ac32b85e71b1a 0x1b6c2f8849d1206 0xc6421585410b2e 0x26b4421449d837a) (w 0x1a8c774849d11fe 0x7a224ec6d51ac2 0x197424e41e98bce 0xc42eb8005160e))))) (q (q (q (q (w 0x3ac5278818893b 0x223c2758c0d191e 0xaf418c8d610d46 0x12762eb8031093a) (w 0x16fc50281b71249 0x186c30b864714c2 0x1af42c38ac28a87 0x3bc076895112ea)) (q (w 0xc6419888a10e86 0x16fe15f88388b0f 0x203a24ecacf0939 0x7140258551074e) (w 0x303407784eb000a 0x2fdc3a882988097 0x1e1c3bf872d1356 0x175e2d48916838b))) (q (q (w 0x162a241c11d0905 0x2ae407581b50ed2 0x17c62a28679167e 0x3b8a32ecca51d45) (w 0x22a36ac64f0976 0x2c6c10946db85da 0x13f476746e39432 0x27e470d87188e17)) (q (w 0x346c18983f9062e 0xddc1f48c2b01ce 0x24c42b7887b08c2 0x164c2a481d50096) (w 0x2c0e28f251092 0x1ae413d89230072 0x3bc07686b10eb2 0x12744588bd711a2)))) (q (q (q (w 0x2241e840e78856 0x281c107877702e2 0xd3c2e4820d0892 0x2b4427a88731522) (w 0x138c27484e51b5a 0x1af435986d101ce 0x234407780ed0d5a 0x2f5c792884910f6)) (q (w 0x75402589310856 0x248c01c800b1162 0x1e5c1f94089893a 0xc4c18b89511786) (w 0x9ec215881f08c6 0x1cec24a8e5681cf 0x2b441e58aa10aa2 0x39c27184e909ca))) (q (q (w 0x21ec468808901cf 0x10ac792884904f6 0x12c498864d0a92 0xe400588b103aa) (w 0x22624e89071246 0x234404480eb01cd 0x3c94424827b10f6 0x24c432685490856)) (q (w 0x2c45881d50096 0x127448389230072 0x12c2ca891c8097 0x127449180390016) (w 0x6d42b88e688097 0x2a5455c868306da 0x1bec0e287311012 0x9ec2c988d10856)))))) (q (q (q (q (q (w 0x3b407784eb0632 0x189433a4089981a 0x2c0ea808881cf 0x1592044c49d1246) (w 0x5220a5c5d90296 0x3b2c32a85f71856 0x120c10183010296 0x193443d85451d8e)) (q (w 0xc241f38ed68297 0xc4471041c59d96 0x193427a84010407 0x1bec39887450106) (w 0x754468827b0c46 0x2c2c9814b123a 0x714221845b1246 0x244c01c80891262))) (q (q (w 0x10ac79288490096 0xc0624e88b1120e 0x3ac159857108c9 0x1bec398877f0602) (w 0x247431181d511a2 0x244c04489310296 0x241c79288490096 0xe4491800b0b26)) (q (w 0x22c413d844308b6 0x2282025c42b093a 0xe473b831902f6 0x22c4025851b1262) (w 0x127432c892311a2 0x1274025851b03b6 0x22603883a28097 0x5ee2f685e704c9)))) (q (q (q (w 0x26ac230844b06a2 0x150c4e5430192a2 0xd4439c89750f5e 0x9943bd87710eee) (w 0x30ac361844907d2 0x21241838943092a 0x1abc4d680ed01de 0x241c35484eb181a)) (q (w 0x12c46889230856 0x24c42cd85490632 0xc043a24309893a 0x10ac19b8c290e86) (w 0xc0607780ed0632 0xcc1058f150291 0x3a92019c4cf060e 0x26ac3ea844b10de))) (q (q (w 0x1d143a484f109de 0x20b40b583370602 0x3bc0198849148a 0x248c21580eb01da) (w 0x9ac18c804b11a2 0x226418489310b36 0x6ec1f54301893a 0xad4232865710de)) (q (w 0x254c4a88a190faa 0x10ac3a187450e92 0x228427784f10b36 0x108420d80128797) (w 0x220429b8ec91b42 0x9921e8c4cf0066 0xad45dd84650376 0x3b2439c89510042))))) (q (q (q (q (w 0x29143bd8771013e 0x5ac098882d0892 0xcc416f83d11092 0x138c27883cb066e) (w 0x166c18483011142 0x248c215889904d6 0x152418c804b11a2 0xdaa098c49d1262)) (q (w 0xc06183893b13ca 0x127402582b90261 0x1fd41aa844a8263 0x27bc1f385a11622) (w 0x26b43578849123a 0x20b403f86a90856 0xadc44c84eb191e 0x21ec02581311226))) (q (q (w 0x127448389310632 0x25c69480128613 0x5247648155023a 0x133c1838033029e) (w 0x112423e86448067 0x26ac56189cb0896 0x17b42f3895112ea 0xcdc61487430e8a)) (q (w 0x3bc522882d02d6 0x248c21588a101d6 0x212444c826b0632 0xac69380b482ab) (w 0x11247088029092a 0x1d244d586d70896 0x20b40b583370e8a 0x3ac07680ef148a)))) (q (q (q (w 0x226413588d10856 0x1b1422443559092 0x26ac15a84650896 0x1d0c3a2895312a2) (w 0x2914416816b066e 0x15142d08af71d92 0x9ac491842b123a 0x14da1b5c8491132)) (q (w 0x125425787d51d62 0x166415a8bbf0e6a 0xd541b581bd0bce 0x55427184f109de) (w 0x244c18c88d10856 0xc2401988491132 0x19640988913056e 0x1274498804b10f6))) (q (q (w 0x55661d857a8263 0xc2628b85f71739 0x2b0c72c8c2b06da 0x254448e8849105a) (w 0x1dc404f816f02e2 0x248c215844918fa 0x4c4025849d11a2 0xd562cd854904d6)) (q (w 0x12542528e591091 0x12c24e835506d7 0x85a1aac5490262 0xf460f281e1004e) (w 0x132c48e81bd0b32 0x212418381c50c92 0x1dec0b781710e1e 0x9ac43d844918fa))))))) (q (q (q (q (q (q (w 0x2a4191816687e7 0x4742ed87f514e6 0x53c0a4867507ca 0x12944248307038a) (w 0xfe6326887b092a 0xc84142812105b9 0x2f3c17f820d0243 0x35dc54c8ecb0fea)) (q (w 0x166448e85451a46 0xb76326887b0b26 0xbfc10681210fe9 0x2f3c6918d771532) (w 0x193443d85a10a8a 0x107409f81608243 0x4fe03f8c2b014a 0xd5448983f907e5))) (q (q (w 0x3ac44c804b0856 0x4c40ed80ef01da 0xc4409b43f3893a 0x17dc41684018d36) (w 0x193472c8c2b027e 0xce4189865088fb 0x21240b78483866e 0x27c3a6891d08fa)) (q (w 0x2344491877b1356 0x11f62cd854904d6 0x152423e836b0891 0x4c4025849d0856) (w 0x5c438783d086d7 0x10ac22484310ef6 0x24741e8c1bd04d6 0x244c1fc82dd0242)))) (q (q (q (w 0x138c27484e506d6 0x3b407781db07e6 0x12c468892301d6 0xdae24e88990262) (w 0xa9c2ec85b914e5 0xc1c0d586751b52 0x12941fc88491d92 0xfce326887b092a)) (q (w 0x12c1aa89131326 0x7821aac49d0262 0x35b441643f98b32 0xdec34d8b9d0622) (w 0x27c3a6891d0bee 0x125461584490ef6 0x2344491842b1cb2 0x4c4326804b093a))) (q (q (w 0x10c62cd854904d6 0x1dec4d5874d0905 0x21240b784a50892 0x2344491842b0862) (w 0xf42218c26b093a 0x254450c8ae516ae 0x11243bd87710e72 0x48448e81bd0856)) (q (w 0x10c448982dd07e6 0xd5427184e909ca 0x4c402588d11246 0x76c1b5849d1132) (w 0x66a16ec49d0262 0x138c568819b85fe 0x5bc252891d18fa 0x2ed448988490b2a))))) (q (q (q (q (w 0x10ac0ed89a1056e 0x248c00581d510f6 0xb7424e804b0262 0x4c65e7819a8097) (w 0x58a0cdcde10be9 0x141465142b7823a 0xd561d4833285bb 0x21cc5488de90761)) (q (w 0x2be4387819886d7 0x7820ccc6ff0f46 0x24421d4c2b3168a 0x332c4a884970f2e) (w 0xdaa1e8c42b08c6 0xdae1e884e909ca 0xf460de8c830cad 0x352c0c382790751))) (q (q (w 0xea615e83071db2 0x111c1a7848f1699 0x6f42158541013e 0x175c30544318b32) (w 0x129466584e50862 0x213407080db02de 0x6f42cc8e670752 0x2274495892104d6)) (q (w 0x2c1c15e80050856 0xaf47338c0c8753 0x16a41d043a98752 0x23fc03d846386c2) (w 0x1e141e887a706da 0x41c07580f701e6 0x240418c81bd0b32 0x2c1c1d4888f1216)))) (q (q (q (w 0x12c2158031057a 0xa7c6fc8e788753 0xc1c57643d185b2 0x4ae095833688fb) (w 0x1254241cd090e0d 0x97423e8351004a 0x2ef44168bb91092 0x10ac489826b191e)) (q (w 0xa2c46889230096 0x13ac18c88a101de 0x241c44c89310072 0x96c095447d8752) (w 0x1e8c55f874d05c6 0x2c740b784a50d72 0x3c5212dc4eb01c2 0x914538815f00c2))) (q (q (w 0x3040488275048e 0x1fd4052841d017a 0x27bc416807f07ce 0x97401086a9191e) (w 0x3bc23e825b1092 0xc6445080eb018e 0x24c427580390516 0x248c4688899120e)) (q (w 0x96e025845b0752 0x17421d4c5e510d5 0x19f401c447d8d3a 0x3b2c73e449d84b6) (w 0x35b2257c87b14e6 0x132e0b88419167a 0x2440a28153027d 0x1a6c18884cb105a)))))) (q (q (q (q (q (w 0x19345e785f714e6 0x145c24a830710f6 0xc8c2fe413f9856 0x17943e945438a2e) (w 0x19344e286930b8a 0x1a6c1ff8bf88ae3 0xdb45ce45b98a2e 0x1a342658785105a)) (q (w 0x116c2b885b90622 0x247428b83070c9a 0x111c1a6802f182a 0x16c40de8541013e) (w 0x1254615813f123a 0x248c145842b1cb2 0xe4092891311a2 0x96c5de826b0096))) (q (q (w 0x36b209fc49d1132 0x25444da8ba71b0e 0x15c621587050e1a 0x79c15684cb042d) (w 0x26c2156c26b03c2 0x1af43af8d631b5a 0xc5c19a45b98d66 0x1f6c15a860f0626)) (q (w 0x1746382870f12a6 0x37fc0f08b0b163d 0x13946d6874f0ba2 0x16e407781bb1996) (w 0x9ac66d84170826 0x2c841fb8ba68b73 0x1d2c0f28951136a 0x132c19b82170e86)))) (q (q (q (w 0x15c4156818b10ce 0x1ae435e87c90ebe 0x10ac13580ef0d66 0x1a6c1888948855b) (w 0x332c35e84e30376 0x16e42f282ad06d6 0x10ac13586790ade 0x1d34433812a855b)) (q (w 0x149c4db87a305e2 0x5bc35986b91b5a 0x332c272843086d7 0x111c1a7836b01de) (w 0x36c070842b013e 0x27e13584a502de 0xbfc4db84e3179d 0x27c48e82ad05be))) (q (q (w 0x5bc252826b177a 0x4fc42480e101b6 0xe4326804b1226 0x21ec468892304b6) (w 0x48204fc49d1132 0x96c01c849d038a 0xbec3d1413f813e 0xab66658527182a)) (q (w 0x305401784830049 0x92c13a42fb8856 0x1fc05e80c10122 0x336c2088419105a) (w 0x24742cc85e51abe 0xc4437440c19132 0x92e13c869b0566 0x26d45728b570599))))) (q (q (q (q (w 0x26ac4a989511432 0x78438387050e1a 0x30412582a7030e 0xab427484e505f6) (w 0x2344491828b0856 0x16640de826b024a 0x3952060c899123a 0xab6048824b814a)) (q (w 0x6ac73842cd858a 0x28c0b38ec906c2 0x1fc1668a730646 0x7140608171105a) (w 0xe4183887b0c9a 0x27c09f83f30096 0x30624e825b0072 0x4842d08a991d95))) (q (q (w 0x105c0cc41218a8a 0x9ac1b586b91b0e 0x12940b780db01c2 0xdcc30f8b4c827f) (w 0x166409f80ef0c46 0x2124090891d037a 0x226404f85490182 0xa2c24e892311a2)) (q (w 0x96c025842b0072 0x27c33e8906813f 0x327a04fc25b0072 0x3062a2859f0bee) (w 0xc404f82bd1961 0x48623388b48063 0x51a09fc0e31089 0x2acc60d4199891a)))) (q (q (q (w 0xc1c2678881029e 0x8ca12dc039013e 0x8ce018809f0a36 0xb442f681110ec9) (w 0x1c5416f8c1d0c8e 0x6dc1558287054e 0x97c0f288d3030e 0x1acc031807b03ce)) (q (w 0x3bc437820b020a 0x25d454487d501d6 0x1d143a387490796 0x248c18c812b0e86) (w 0x9ac06d80e111a2 0x96c42480391226 0x2ef434f89310096 0xc444c809f0466))) (q (q (w 0xc4019809e8223 0x2a40e740338072 0xc741bd840f0b1e 0x234c00a801d0836) (w 0x3b243858a450416 0x15142d08af71532 0xaae6f3896284b7 0x179c2cc82d1837a)) (q (w 0x28644ba825b123a 0x9ac18c812b0e86 0x1a7c49881111132 0x212401c809f0466) (w 0xc602580310066 0x3212019c37b0611 0xcc42c38745069e 0xe618c84eb0856)))))))) (q (q (q (q (q (q (q (w 0xc642f980091929 0x994753858e8013 0x2a7c54a81b506da 0x204440587390f02) (w 0x19e411a85ef0d06 0x39e438b409f89d6 0x2666c80091022 0xd12088cacf0061)) (q (w 0x218456d836100e6 0x21ec3ec407396fa 0xce416f8e568257 0x9bc29587a30e9a) (w 0x20441681710832 0x30b2040c87b09ae 0x17dc1628c2b0bc2 0x3b2c5e7869b1542))) (q (q (w 0xc468d83110102 0x9ec095864d10f6 0x12c08880e31092 0xb144408c2c8103) (w 0x4ae43d8aa11856 0xc440da86c91ad9 0x2e7434d858f105a 0x2f3c09585f706f6)) (q (w 0x2c2c9808109c6 0x38c42489230062 0x52c32681110096 0xc400585930886) (w 0x38c424845b1246 0x206088804b1162 0x3dc1b08e910741 0x20c43d86491d92)))) (q (q (q (w 0x132c416412b8c9a 0x83427482cd10e6 0xc44191832b1542 0x20c43d88d11246) (w 0x12c07188490062 0x54427a8e210222 0x340c48981c50256 0x20448e86230b2a)) (q (w 0x2344215845b0c9a 0x9ec491800b0b26 0x38c42489070062 0x206088804b1162) (w 0x29fc01c864715a9 0x27c6ab859d1cf2 0x9ec2c9842b0ade 0x3bc35c831909d6))) (q (q (w 0x16540044039981a 0x1ae43e08039123a 0x303418c80ef1a06 0x9ec040893109d6) (w 0xc400588d103aa 0x39406e89071246 0x26088804b1162 0xe613382610e35)) (q (w 0x20601881d51341 0x7242fc8da70545 0x1cc19483070602 0x5ec0e8409f90f6) (w 0x332c3cb804f12ea 0x24c42758b1d155e 0x4ae252816f0856 0xfd413780690165))))) (q (q (q (q (w 0x1b6441686cb0826 0x1e8c2ae86ad04ca 0x149c4d880eb009e 0x2ce46881d51996) (w 0x193405984e30261 0x36c0b784a50256 0x247404f884901c2 0x20403989130b2a)) (q (w 0x12c21584430012 0xc4005859310f6 0x2608889071246 0xc6445084e308bd) (w 0x20540ed80eb1262 0x12c01880090a36 0x2608888b10222 0x44400482b90061))) (q (q (w 0x2e20d8d4e8013 0x3be2018c22716a5 0x10e459b404b81ee 0x2064fc8c3680e7) (w 0x27e29c83af12d1 0x159411586671941 0x2ce1ae8a770c6a 0x36e25f84d11cd5)) (q (w 0x1c62070c43913e5 0xb0c19b41118da6 0x59a095ca7b0666 0x168453b4131814a) (w 0x13443fa414b8a8a 0x91c1064151897e 0x71621083a482f7 0x135425f84d1003d)))) (q (q (q (w 0x8ce1338a7a83a3 0x91e26384cf1079 0x96e17182f10e31 0x8ce19982330671) (w 0x4ac11981f71cf1 0x8ce21283a48257 0xae617582670115 0x27cc22c885912d9)) (q (w 0x741a242c389aa 0xda41b183bf0032 0xcfc1a08460858b 0xa4e1498330859b) (w 0xb8e0c7818900a5 0x10e421b83bf068d 0xdec1c1835f06ae 0x168c1d183a508aa))) (q (q (w 0x15c0c0834885f7 0xe4431584390b1a 0xbec22a8459006e 0x1ccc4a242fb8b46) (w 0x13ac18c8b3f1a2a 0x1413d82e28603 0x12fc2688e2885c7 0xec01b80bc8613)) (q (w 0x1ab437080e8863b 0x10cc6e240e9800a 0xc7c0db8a9e8653 0x9ac1378818863f) (w 0x13546a382c28657 0xd0605080bc867f 0x621b5c87b0fd5 0xdaa1e5c3d307fe)))))) (q (q (q (q (q (w 0x1f2a1b5cd2f01ee 0xfce07980f71a3a 0x241a1fac0ef17a5 0x16c082436b86d6) (w 0xe2404d8b2500d6 0x1e9c6cb8da91102 0x189c01d83df1a8a 0x27cc07084591a26)) (q (w 0x210426a8149029e 0x17c2070c2df05da 0x27e441988ff0b3e 0xcc43a1874512a6) (w 0x116c070827b0632 0x242c2df888f04d6 0x3861b585c1114e 0x28221b5c00911d2))) (q (q (w 0xbb40bb824710be 0x374c419417785be 0x1b541358177048f 0x222c13d831911c2) (w 0xdac35185bf05ae 0x38445188ed11be 0x9ec41940e18012 0x8ee50c823a82ef)) (q (w 0x114a1b5c0df11ad 0x10c625f8389886e 0x20ca22fc4370c61 0x120e13d86ed16ca) (w 0x2c7c159861d02a9 0x20ec1ee845882ab 0x14d2246c64d12de 0x108429a449d8836)))) (q (q (q (w 0x14ae263856089eb 0x120a1dfc3bf0691 0x12a4296455d985e 0x1d403587ca8953) (w 0x41421c8cd08ac3 0xd122b8cd1d08aa 0x15c422c80f701e6 0xca407445719a3a)) (q (w 0x9d611182748b0f 0x15c22cec07f0749 0x99c43345b989aa 0x12a22e8c3390666) (w 0x22046a244a9882e 0xca470045e189aa 0xdbc4c642cd859a 0x172c61a45f18bd2))) (q (q (w 0xbc413183388be7 0x17f642b845285e3 0x39aa30ec5a10749 0x2f52322c423083a) (w 0x3392323c423083a 0xc5c78346498bce 0x1c8412dc5d104b6 0x20c2d683a48ca3)) (q (w 0x3b46f7467d86ba 0x15fe20e857e8d5f 0x1742358c62b1531 0x3862361c7211cf2) (w 0x1d6c38146c5883a 0x1b462d68a768d93 0x156e01380290ab5 0x1b4e1eb83d30ac9))))) (q (q (q (q (w 0xe3400c86b11381 0x19f421883a107f6 0xd22358c35d0106 0x1a7c24646d58026) (w 0x21442b8448d898e 0x10dc57f46d9898e 0x1ae43578c968dc3 0x1ba618988670e2a)) (q (w 0x1e9a37dc4fd1cc5 0x258415346ff9a92 0x189c2f047038cea 0x19a63348d188bc3) (w 0x15aa38bc0c701d1 0x245a392c1ab06d2 0x1cba39dc9210dda 0x204a3a8c2ed02de))) (q (q (w 0x20ca3a9c16f02e2 0x5bc17683391376 0x1d7618c889c8eab 0x18bc6a283dd0e05) (w 0xc1c4f984590c4e 0x1fa458a430789aa 0x1d7e24484d88e07 0x2ecc13585af1129)) (q (w 0x16644ef47678b26 0xdfc455476984d6 0x22942cc80f908e6 0x14a427184e907da) (w 0x1438d84411522 0xc5c4ad43ed915a 0x2fc430d864107da 0x1f544da86630cca)))) (q (q (q (w 0x1d243a5895312aa 0x218c19c87430e8a 0xbd40b784ab04d6 0xfb615e82bf110a) (w 0xad40e780eb0499 0x16242c581b500be 0x138c2f288a90a8a 0x25543cf867f16d6)) (q (w 0x1d0c3a2895312ea 0x9ac47383311156 0x1a8445a863f0632 0x221417a83ed114e) (w 0x18cc15f88371166 0x6dc457424d857a 0x4a438982af0ed7 0x1d0c4a980050cc6))) (q (q (w 0xa540c6818912aa 0x27e413d829701b2 0x4a613583310e8a 0x4a4321876b153d) (w 0x1d0c4a9800501b2 0xa540c68189052e 0xcc43a289f904f6 0x1714597412984d6)) (q (w 0x151442685670c7e 0x210442188450d42 0xa545f281870252 0x27e413d82470c66) (w 0x254c6d9874512aa 0x1fb413583310e86 0x95412b8b788253 0x162c2f28b510d06))))))) (q (q (q (q (q (q (w 0x2ae407581b5164a 0x15143508933167e 0x4a448a8909123e 0x25d413d82470c66) (w 0xcc43a189531b66 0x4a612687ed04d6 0x1d9471c849f01d1 0x2132389c0050d66)) (q (w 0x19fa3bbc8410d42 0x1cb44ba88030c0a 0x9ec14b808b0e46 0x15146e146058c7e) (w 0x4b42e288910e5e 0x18fc5cd8b2f16d6 0x8fc0268d568efb 0x1ce44ba8b3f1572))) (q (q (w 0x37c3be88030fee 0x37ac449860501b2 0x223c350889d0c7e 0x14094889b106a) (w 0x9ec3f68633057e 0x12444474129849a 0xb8c14a477d8eba 0x1e0e13d87390e5a)) (q (w 0x173c178812d0cc9 0x1ae44fc88670e8a 0x9ec17183f5052a 0x36406f87831006) (w 0x34ea3c2c3170626 0x1cc44fc8295030e 0x23bc3c188030f0a 0x36406f88df1a4a)))) (q (q (q (w 0xc5c13d800501c6 0x341447f89030626 0x15a41ee8d968f4f 0x59c31584070ace) (w 0x3e44f8881d08e6 0x62402988ef0a2a 0x240c13d8005030e 0xf8471047b591fe)) (q (w 0x3e44f886270c56 0x4bc33247c18a2a 0x1ae443385cf0e22 0xc5c18880050f6a) (w 0x1ca468289030626 0x1cb4401872312a6 0xa5c4fc87450672 0x4be135827b0f4e))) (q (q (w 0x21e2e780870e21 0x59c28782c50bf9 0xfa437f80f70142 0x127c25889e311be) (w 0x240c00284950966 0x17f61ae8cee893f 0x11340de88df1202 0x4e4011802b03be)) (q (w 0x199430c81170b8a 0x219c378849f0cc6 0x4bc010818d010e 0x240c18983170622) (w 0x1ca458d8d0511fe 0x200c3958a0f0dea 0xce40b588250e5a 0x1e9c14b89f90e8a))))) (q (q (q (q (w 0x8e248826b04f6 0x1a2c60880f702c5 0x15146778c9f0ace 0x6f433289010b8a) (w 0xa3c572810f024e 0x23bc1fa8023018a 0x1d1440183390f82 0x1cac4fc872d12a6)) (q (w 0x23fc3d382970e46 0x1244484826b1a0a 0x93413d87ed057a 0x1df418c87770622) (w 0x8e15f86330252 0x283c226835d11d9 0x1152043c34d1676 0xb14062c4370972))) (q (q (w 0x186404380e311da 0x12dc6bf8722810f 0x248414a81bd0b32 0x9ec2b68cef030e) (w 0x190422083e9010e 0x245c00286630c2e 0x17342e785c51a0a 0x15943158452810f)) (q (w 0x125425888ed06ba 0x18ac664410f8b8a 0x61c3c2856711fa 0x1ce43968295052e) (w 0x171408780871006 0xc4c18b827b000a 0xc6468289171256 0x1e146e388fc810f)))) (q (q (q (w 0x1cb46d7829711da 0x24ac13d80050e72 0x351c476410f8632 0x200c33284950962) (w 0x341448b8087021e 0x1df4011890b1266 0xafc09483190eee 0x8e12687ed0c66)) (q (w 0x1992043c26b0ea9 0x14fc2b3410f92aa 0x1eec0f08579030e 0x166c30741179636) (w 0x17c0e741298b8e 0x14e2097c58b0b12 0x3b9430841398976 0x9ec4cd8b3e83bf))) (q (q (w 0x236088808c851f 0x44645180091149 0xb162b382291911 0x328a24fcc770691) (w 0x2450444bb89fe 0x18ac2c846ff8f42 0x11b2388c46d0b23 0x4e23aac5690c56)) (q (w 0x2d5433744f989f2 0x13b42f686828eef 0x1b8626086e08efb 0x1e1617982e51a7d) (w 0x16223d3c867187d 0x155a3dac5450b3e 0x202c4a587b903ae 0x24142f38caf1012)))))) (q (q (q (q (q (w 0x206a0ebc5c70a82 0x3cc3eb47c180fe 0x41c66f807f00f6 0xbdc22747c5821a) (w 0x1f2631780d2889f 0x7841e2821913c5 0x11b210cc26b0c2a 0x170a1e2c3470692)) (q (w 0x2c122e1c3190c7e 0x167c2b447d7882e 0x1f7617783308fb3 0x21fc6828ee110d9) (w 0x6140bf81ff0dd6 0x258c2cc8de68fd3 0x1cd439c87bb1022 0x1fa23f5c1bd1b66))) (q (q (w 0x1f413b47e98b52 0x5c0ff81ed1e4e 0x7b6102818102fe 0x3414436859f1dc1) (w 0x6140bf81ff0cb2 0x31c0168d5683ff 0xaf415247ef809a 0x7b20bfc17f0306)) (q (w 0x15bc0c1c2bf0b5e 0x1fac3b741ed90f6 0x1f2c2f3831903da 0x6c008801702fe) (w 0x1fa443641ed90f6 0x1cd458d829f0fd3 0x1f2c0f687951b66 0x6c0de887b02fe)))) (q (q (q (w 0x5623f5c0170022 0x34143f4480f8d3a 0x1fac188880f10fe 0x7b43ca856f040a) (w 0x6c43d817f0f96 0x21420f6c0170022 0x21ec2b781ed0306 0xafc2d28a108307)) (q (w 0x168c34e8a1283db 0x8140c2818116e2 0x7b43b781ff10fe 0x5fc3e5818310e2) (w 0x5c008801b10f6 0x5e4cb84f28023 0x154c22c84950cc9 0x1334683401b869a))) (q (q (w 0x37407286e682ff 0x3746fd418184f6 0x6162628b608307 0x7b62bc83750aed) (w 0x1ca20ffc49918b9 0x1162102c7230dc6 0x12445a843758992 0x13ce2cf8b250b16)) (q (w 0x285a2a9c4b90a71 0x126c33145a581f2 0x1b9e28a8bf28dc7 0x16bc37547e98bca) (w 0x1dce13d87728fd7 0x204e1a483470e7d 0xd1c40ac0f908e1 0x180a40fc0110692))))) (q (q (q (q (w 0x20e62c6858904a2 0x2a1241dc5a318dd 0x34143c448598b52 0x1064136861490c3) (w 0x1e4442c886090db 0x207c1a2834b0dfe 0x441de83b50772 0xd141a4845690c3)) (q (w 0x218646988610022 0x1fd42d780830741 0xd1c1a288610ede 0x441da83b9077a) (w 0x21846b887ca90c3 0x168c2c6486191a6 0xd2c0da81bd0f4a 0x12dc1e188cc90df))) (q (q (w 0x1f542aa818b10d6 0x1cd44a588cf0f76 0xf0e2e3833b0e62 0x2b2c0c581910dd1) (w 0x2b94157826b062e 0x207c3d0833b0e82 0x20ec3d2876f10de 0xed41dc83bd10c2)) (q (w 0xf0c1a58011068e 0x186c30b86410c86 0x196442c87890b8e 0x20ec3d2876f068a) (w 0xee41de88610fea 0xd2c0088347076a 0x1e6c22e82b28787 0x2b9435c87190502)))) (q (q (q (w 0x155c1b9818b0322 0x28643d685eb0af6 0x1fdc3fe854b0e72 0xf0c2a08ae31006) (w 0x1d04437883b0f4a 0x21843b783470676 0x1fd442c87890b8e 0x1e841a583450cb2)) (q (w 0xef41da83b9103e 0x1a840be433b8022 0x1e9452087950787 0xd1c41d826b10de) (w 0xd2c32c88590f12 0xed4430876f068a 0x1e2c2518d970022 0xee41a2834908a6))) (q (q (w 0x125400883bd076a 0x1bfa19dc8d30676 0xd1419d879108ae 0xee41de881f0692) (w 0x1e9219dc011076a 0xcec2c9859918de 0xd1c1a588610ede 0xc42b5433b8022)) (q (w 0x186423240319b52 0xed6329845e8697 0x2a121dcc423073d 0x11761cd83bd9b06) (w 0xf5c0d68035073d 0xe7e54285650456 0x117e53d8e330e31 0x9062a082411921))))))))) (q (q (q (q (q (q (q (q (w 0x742a5c0130675 0xd022bdc4211a56 0x34142eb434180da 0x19945318a488e83) (w 0x168c1bd8c788f13 0x1e864aa8e728f17 0x1e823d2c1711661 0x3e44e947a193f2)) (q (w 0x14ae295885c903f 0x189c1ee8cc30c69 0x217622a845912da 0x339a430c2bd1a1d) (w 0x218414e82bd16ba 0x10e466f8794853b 0xaf414e81ab1a6a 0xaf478e8d3c853b))) (q (q (w 0x22d4476829d033e 0x28405f429d9262 0x6f42a08aca8143 0x351c01e81b290c3) (w 0x6f44e6486f88b2 0x21e601e845890e3 0x432440c35d10ad 0x220469a48a1806a)) (q (w 0x6cc2a485d71103 0x2132457c28b1142 0xbbc1768933117a 0x22f40c38a8e917b) (w 0xa2c0d6822b044e 0xfe613583f8917b 0x6f445e87291636 0x22740c382d71242)))) (q (q (q (w 0x53a45ec28b0366 0x2a3c176884d09aa 0x16640f0870713f2 0x22740de86a704d6) (w 0xbbc39748c38a36 0x230c2fe89208e5f 0x8ac1138229117a 0xa2c0c381b3035a)) (q (w 0x191c1ea84268367 0xe8475a83a506f6 0x10dc006851b0c66 0x24ca2fec457086a) (w 0x1d0449082050906 0x17f431a8b710bae 0x21e422b8627113a 0x22bc0d98035007a))) (q (q (w 0x131c43c88bc8367 0x17f60d9890b0d46 0x41a3a0c28b10dd 0x17f445e8f1d0046) (w 0x6cc48587410992 0x8c730853a90df 0x141c4378035021a 0x131425c84c917aa)) (q (w 0x6cc48585fd0e82 0x17f613587dc8367 0x24c20d9c1b31261 0xe920d9c1b3159e) (w 0x6cc14e474187aa 0x102423641b391da 0x1024239429d8b12 0x2bf46374409880a))))) (q (q (q (q (w 0x134c260801290df 0x22f60668144915f 0x115a173c2e70ed5 0x1c43ca48c3886e) (w 0x51c3ba814e919f 0x7643f28104828f 0x5ac19c41d980c6 0x15143ec477585ea)) (q (w 0x1f9626084548fb3 0xbb442689f31265 0x185c30448d385de 0x236626485368c13) (w 0x160e2a285830f69 0x3403d861d0719 0x1e7c1fb867e8c3b 0x36402689750e26))) (q (q (w 0x1c9c2598743005a 0x2cb4199872f158e 0xc6431f827b1466 0x25040d644b385ea) (w 0x232c65b89088f6b 0x242c658893291b7 0x316422b48db91b6 0x2dbc6d9891e9223)) (q (w 0xcc43a1891512a6 0x249613d826b048e 0x21da494ccb11825 0x337c0868455006e) (w 0x249201bc4c906ea 0x24a401b889b0fda 0x21fc28d88db0632 0xe5c08643759962)))) (q (q (q (w 0x337c1a4439788ae 0x24421cbc3970872 0x18e41cb88a11ae6 0x32c443f83751166) (w 0xe5e43a878886eb 0x137a43bc0f508e1 0x107a43fc3b30776 0x5c43e0441f8b52)) (q (w 0x30841bc80129143 0x16c068849e91b7 0x20e4204829d07fe 0xdfc6788545164a) (w 0x22a42cd89c280b7 0x22c42c9885500b6 0x22ac2cc89c280b7 0x1bac35188a700b6))) (q (q (w 0x44445886390c6a 0xf54714405b8b26 0x22e2068c48507fa 0xc64473429d86c6) (w 0x196412686f686c7 0x131c04f83c6893f 0x25a429c409f8d46 0x22cc24f84c9053a)) (q (w 0x132429e429d813e 0x170c5c088750822 0x43c3e843c78b8e 0x104426488cd10ea) (w 0x22d42848a230a72 0x22a42e3859b078e 0x9ac04f88b3053a 0x288a04fc6371386)))))) (q (q (q (q (q (w 0x1ffc45a87d51b96 0x43e2e386650b86 0x12f44b48ca31c51 0x2e0445a429d899a) (w 0xa7429e817d0822 0x171c2cd810f10ea 0x18dc4e1826b1152 0x16646cf8a60821f)) (q (w 0x22120bec5e7037a 0x202c3dc817d1e16 0xc646da88110e72 0x1a8445a86a31166) (w 0xa76564888482fb 0x51a0bec17d0ded 0xc604b83670062 0xf1e2a283611509))) (q (q (w 0x15141e384cd0061 0xd0c37288bc8063 0x1ed43ec856707ba 0x17401887cb019a) (w 0x167c2a285bf10de 0x5f44558b6f049a 0x31ba018c6f70d46 0x2a1408280570722)) (q (w 0x22ac2cf85450b7e 0xc437b86a302fa 0xd642ee8cee819b 0x15142cf85bf019a) (w 0x412066c17d1156 0x151401880cd0cf6 0xc60be88ab0b3e 0x2b8c3cf84790431)))) (q (q (q (w 0x255458d87d51022 0xad439887350e72 0x170c17285c70c7e 0x9ac51485ed0bde) (w 0x12d2066c59b0632 0x2b8c217847b0792 0x252c4aa87610aaa 0xa0c29f82b10e62)) (q (w 0x3340da876b0b16 0x17942f68d2d01d6 0x18fc2e382e505e6 0x22cc09285c31452) (w 0x93418c826b0b36 0x18e445a88850d46 0x227c24885bf0c6a 0xc4454851b115a))) (q (q (w 0x33d443540cd8042 0x270c18c886902fb 0x33445580311152 0x86624888b50c7e) (w 0x22a42ca820116b5 0x3434442442f8062 0x22d410c8869085e 0x33606688ab0922)) (q (w 0x22cc10cc6a30c69 0x347408840cd819a 0x11e63138cc8885f 0x217c27c8e2916fe) (w 0x10be45986a3085e 0x11ee76a84bb0221 0x22cc351842f098e 0x127e319810e885f))))) (q (q (q (q (w 0x2d0a25acaf30ee9 0x3340188495093e 0x18cc5a1449f885e 0x22d40eb84e30a72) (w 0x168c44288ab0786 0x10bc06685930b5e 0x33624f80311152 0x22d2217cc5515a5)) (q (w 0xc4087449f8a12 0x4422eec52f092a 0x116c2ee88b3098e 0x177428188a48bbb) (w 0x1fdc4ba8a5e8bbb 0x22a424f863f15c6 0x21d4659467b8062 0xc4454863f0f3e))) (q (q (w 0x22aa3b0c49f09c6 0x34ac2cd81d705f6 0x10e421b89c30f96 0x22a442a8455006e) (w 0x177427180cd0062 0x3caa01bc761093e 0x170c2f682e505e6 0x9ac3bc83191452)) (q (w 0x18fc4e181d78b36 0x18fc0eb45dd8b8e 0x19ec01b88a30b8e 0xc445484e3093e) (w 0x177414e889f115a 0x22b444f80371146 0x127c27180311152 0x1a8c29540378cf6)))) (q (q (q (w 0xa7601b88b303af 0x22cc14e85030221 0xa7629c8037806e 0x1254018810f1165) (w 0x43e14e847b053a 0xdc29c8495013d 0x3d43e5409f821e 0x80432d410f81f6)) (q (w 0x11ee32b89c2853b 0x80404186571109 0x22d435188b31156 0xc4454809f0d42) (w 0x221412c81f2893f 0x127c18c81bd1b6e 0x8045c781b508f6 0x22cc45588690b2a))) (q (q (w 0x22d401888a90d46 0x2d640f9c09f0d42 0x13243c58efa893f 0xdc0bf8ea90a66) (w 0x127c01181f30062 0x1f2c04f86a30a36 0x334025820b019a 0x12fc260824c8063)) (q (w 0x27e4c0804a806f 0x38a41b287411a39 0x10dc4378209080a 0x18e4080809f0c56) (w 0x12c2df8031114e 0x7ce669881a819b 0x261c3e8861718a1 0x21fa24fc5c70c1a))))))) (q (q (q (q (q (q (w 0x332203c4071046 0x101c1c640cd8b46 0x104420c839d1036 0x101e03d800d114e) (w 0x1ec20e8ddf1045 0x186c39c8a808a57 0x9b430a89850fb6 0x165443f852b1036)) (q (w 0x12542e380310cb2 0x38a41c68da48bbb 0x3403d84070bba 0x12c32c88ab0062) (w 0x10dc06680eb08a2 0x27c567888507e6 0x106418c8804813f 0x13ac2ca8cb51036))) (q (q (w 0xc4453826b0bce 0x22121f9c8cb116a 0x22cc1f9840793c2 0x177618c8d8c87e7) (w 0x145c50c83a90d25 0x1a5418883370e86 0x12fc41b8e2902de 0x1a7442e82c309a2)) (q (w 0x1772161c5490c9a 0x6f416188b509d6 0x229c1f989c304d6 0x1c7a161c8b30062) (w 0x1f5450f88c5066a 0x1d242f785ed12ea 0x1d4c6b68c290e86 0xc642dc8a451036)))) (q (q (q (w 0x9ac37588b509d6 0x334442859b0b46 0x215416188ab0b7e 0x22cc01888a7113e) (w 0x1d344158c468587 0x21ac3e987bf0b8a 0x6f413585950a82 0x1a746bd88b50fd2)) (q (w 0xb0c08843a9916a 0x1a74065845b1166 0x32e69288a51166 0x22ca1f9c7c71165) (w 0x1a4437346578fd6 0x22ac2c08ddc8cf7 0x44431a88850752 0x32c1f988a90d3a))) (q (q (w 0x19ec4598bf30cf2 0x22cc32b80cb0222 0x1a7406581111782 0x18ac40a40cb9166) (w 0xb421d4c37f07c2 0x25d41d488ab10d2 0xc6419b87431432 0x75402d80cb116a)) (q (w 0x16e459811104d6 0x1d3c38e84e71d59 0x110c02d42d18eb2 0xfce567888480b7) (w 0x37dc40d405b80b6 0x110c088805b02e2 0x2f440be405b9166 0x21ac3df8739037a))))) (q (q (q (q (w 0x16c01888a68223 0x13ac40f88a480b7 0xc642cc81e909c6 0x22ac0de8031114e) (w 0x16c45180cb116a 0xb0c454417d910a 0x30a42f28cf10587 0x13ac2dc883702de)) (q (w 0x229c18c88a310aa 0x9ac06588b50062 0x3062065c8b300b6 0x5f406588a5019a) (w 0x32e442805b1146 0x166418c81bd03d1 0x3194184845482fb 0x16c45188b3086a))) (q (q (w 0x16fc35882c28613 0x32c2d78309114a 0x16e459805b1146 0xe2c07f80fd0789) (w 0x1ce43dc8a9c8197 0xb0e281853881ff 0x25d45718b891151 0x18fc3cc879712aa)) (q (w 0x1654604430980b6 0xa043b543c58b8e 0x204407f880a89cf 0xb440f640ff8cfe) (w 0x160608e816485a3 0x18ea32bcae31151 0x1040bc467b8b46 0x47c08c84de82f3)))) (q (q (q (w 0x1ac3e5804b02c2 0xf5406880b900ea 0x1a4631584568173 0x24fc017804f04b9) (w 0x2544224844708c2 0x14943cc87971356 0x2072027c42b09d6 0x3b0434d425d81f2)) (q (w 0x1ac620e8e2888c3 0x229c373c0311161 0x2db45b888b08e3b 0x1d0606884870776) (w 0x2292184c4eb0611 0x1d3e296830904ba 0x228c12e804f1149 0x1d3c0b788370982))) (q (q (w 0x12542088741116a 0x13e458871d01a2 0x270a358c3d50d62 0x354431b8311026e) (w 0x1e8c184874d116a 0x1c740278e29092a 0x5c429688b107aa 0xc2638e84950822)) (q (w 0xc2618486b11035 0x2294358c43508d9 0x146c26c80d10612 0x22c402d86590e3a) (w 0xf540278e2907f6 0x13ac5568938809f 0x2e9424f4309892a 0xf1c45481af0b36)))))) (q (q (q (q (q (w 0x56c34d85e50c02 0x51418682750176 0x18cc32c804b011e 0x12c5a18acf1386) (w 0x22c402d88a1020a 0x2dc6ec816482b7 0x199416f81450122 0x305466584e90fbe)) (q (w 0x25542238449005e 0x56c29687991356 0x49426088a30856 0x34424a8855113e) (w 0x109c244848708ee 0x16c7148309116a 0xf5402788b10822 0x22a205bc71d0a36))) (q (q (w 0x18e444285a906a6 0x22b444f8037159e 0x138443a816f00b6 0xf5471480b7106e) (w 0x16c38e851b0cb2 0x216201bc04f1162 0x2de69a835d0c56 0x22a42e3859b15f1)) (q (w 0x19645678885016e 0x107440d826f00b6 0xeec26c84950822 0x1c7428d83d5006e) (w 0x2de458805b0cb2 0x22a454683690d21 0x414319809f0096 0x5c440d80b9021a)))) (q (q (q (w 0xdc1dd84d9016e 0x16c32c83d508b6 0x13c38e851b1162 0xfec35884d8806f) (w 0x38a2027c3d50776 0xdc452804f04ba 0x16c32c871d0a36 0xde1ea80d11162)) (q (w 0x2932027c4e31bb9 0x144c714409f8832 0x3f419d40b78a1a 0x34627189728173) (w 0x15142d082510b19 0x56e2ff860306fe 0x22c20d7c07b19a1 0x349445a430980b6))) (q (q (w 0x255416b865686a7 0x1e7c0be88091156 0x196435386371386 0x2ca407c89d309c6) (w 0x18fc33c8031086a 0xd4e458805b06a6 0x2db21b4c4c113f5 0x95453e44878ca6)) (q (w 0x127e32686971a72 0xf661ec83e30a6d 0x1f4a09bc319026d 0xc642f380ff0c2e) (w 0x252c4aa8af087c7 0x95612a860289c3 0x1c822ffc2bf1135 0x198c2788a7b079e))))) (q (q (q (q (w 0x3394645867f0cc2 0x1c8c39689751006 0x88c0bd43cf8c7e 0x108c1a0417b85a6) (w 0x18de0b78d668683 0x2cfc07880c70531 0xc6413d87350e52 0x11241e48e0e8caf)) (q (w 0x2b5c44643c98896 0x17dc1da80188cc3 0x222c004888c876b 0x1c760d38e348d63) (w 0xeb62c280e30759 0x1616474800911f1 0xf7e1f283df19dd 0xe0c1ac8e9919dd))) (q (q (w 0xf962a2859f00ae 0x1d06216849b1d35 0x1d3e25c84c51cd5 0x6b23acc2690ee9) (w 0x1b2411e47618c3a 0x167c2c1423d86ee 0xa8c143833a86ef 0x1fd22c1c2a90356)) (q (w 0x2e6a364c4b9098a 0xc6417a833114c6 0x976286825c8ed7 0x21da27ac4c509e9) (w 0x2b7c6f5450d887a 0xeb617c83ac8ef3 0x3a2a028c0510479 0x1514279423d8022)))) (q (q (q (w 0x1e2e1d9878a89e7 0x12d22cbc59710c1 0x140c044b585ea 0x1e842e284f68303) (w 0x25541a684451316 0x89c0a744f785de 0x51a3dace3d028e 0x39223f4c3431b52)) (q (w 0x1126223844917da 0x4642a547eb96ea 0x7f45c34805823a 0x23c400488e0902b) (w 0x17ec646839a9057 0x17ee2d1820906f6 0x9ec6ac8867157d 0xbc60a86b905de))) (q (q (w 0x3bc07689ab088e 0x312463e8ccb0f32 0xfa017c4a30856 0xf4c0a3814f044e) (w 0x18fc57143d387aa 0x16841b0856890b3 0x15142d089b290c3 0xd06049834090d3)) (q (w 0x399243ac31901fd 0x1bec29c48778a02 0x247435184cf10be 0x247435183af0df7) (w 0x14f4479800911c6 0xebe48e84cf0d46 0xb0e35184cf0585 0x1bec0bf8503075d)))))))) (q (q (q (q (q (q (w 0xade28782b6875f 0x154a37dcd6100b5 0x21fe72f855389fa 0x245444d8bdb123d) (w 0x22e62d485af0b46 0x22f629c83d50a75 0x24462ff8ac91135 0xc44071816b065d)) (q (w 0x63c34b884b0fda 0x194c5b3882f14f2 0x1bdc72f8425122a 0x142437d89110a76) (w 0x23ac43f8a22865f 0x2dc448f432f865e 0x36bc39189531b66 0x397429e84cd1096))) (q (q (w 0x22cc13d89111cbe 0xcbc4998319057a 0x109453c824290ff 0x2d9c29d884b0fda) (w 0x24cc488887f09fa 0x329415e88b3065e 0x3974262853c8487 0x90c47585531cbe)) (q (w 0xe640864243994a 0x247a1ccc2430c76 0x36ec33d89150aea 0x38c19789331222) (w 0x212c26288eb1166 0x13f42838e5d099a 0xcbe1cc853d0a76 0x90c197828b0df5)))) (q (q (q (w 0xcbe53c81e68487 0x10841ccc8050291 0x310c16f87ed0836 0x1a8449980eb01ee) (w 0x90c299891104d6 0x5410587908a0f 0x32a408e8022802b 0x109400a800d020e)) (q (w 0x90c298851b1cbe 0x41a00ac41b0a0e 0x2ff2283c05b057a 0x14c615e80f71686) (w 0x5600a805b0a0e 0x1f9a298c53100b5 0x245416c859b066a 0xd341b084ef09e2))) (q (q (w 0x1ec1b683a508d2 0x3dc079879118ee 0x235447d842b1172 0x9ac62182e1002a) (w 0x2ac4398894b1222 0x24cc2988b3f0e6e 0x3e412180eb0d42 0xf8c2e2811688d3)) (q (w 0x16642f381bd04d6 0x1e4477d8b32822f 0x1fb4696810500e2 0x24543c5824705be) (w 0x54221891104d6 0x24cc18c827b08d2 0x1ed200ac2430d42 0xe441bd87d91df6))))) (q (q (q (q (w 0x41403887911076 0x2d2c2a280231a5a 0x11a448881d5002a 0x5628d82430516) (w 0x2f6c39a81171229 0x22e400a891f1b66 0x1a8449989110632 0x5623485070486)) (q (w 0x36f448f8e5f05f5 0x18ac21b8567122a 0x132422a87e90f6a 0xaf401186331166) (w 0x9ac00a88eb06ea 0x146c12186a11266 0x44200ac91103aa 0xf6c63c41118bce))) (q (q (w 0x16645ca41178736 0xdd608c87908487 0x236a1c8c4c91a39 0x12f424943e382fe) (w 0x12e46794469823a 0x1d346f84493886e 0x6f428c45078e72 0x14c600a892e8a33)) (q (w 0xdd6696837502c5 0x9ec1ba8f231095 0x2dc4305868d1166 0x2424215846501d6) (w 0xf4a2bac92f0a62 0xf1c1b0861d07be 0x18e41ba81011d66 0xdd62a2883b0c16)))) (q (q (q (w 0x1645b8868d02cd 0x33c41c1886f0b1a 0x151449785311212 0x212c55d88b28cf7) (w 0x1dfc4d583750c16 0x19ec41d836d0aea 0x1514060842b08b6 0x14c4484892f19e2)) (q (w 0xdd43468b7086eb 0x14c4484892f19e2 0xdd43458b7086eb 0x24bc298890919e2) (w 0x226c58c859306eb 0x15d42cc891e8aeb 0x1a9c5b845759136 0x1bee49785310cf7))) (q (q (w 0x226c2ba8599123e 0x247c33c86fa8aeb 0xdd62cf83748df7 0x63c48a878b925e) (w 0x394422347919136 0x307c16480d50c96 0xf443ab89ab0576 0x340c07280dd0d66)) (q (w 0x1c3c39682950532 0x235449387870efe 0x226c13d842b15b2 0x35648f89330f22) (w 0xb2646a892707a1 0x1d141358e3b053d 0x192e1648a8f13f2 0x27e414a82d91cf1)))))) (q (q (w 0x39435c864b0e0e 0x192e13d88d5124e 0x2c6c031807f065d 0xd3439485a30742) (w 0x9ec32589ff0532 0xcbc1ba8914865f 0x2b0c49f832906da 0x10ac56c879101aa)) (q (w 0x247c13d85751136 0xfc206ac933125e 0x254c4a883f50c96 0x39406e82c90e0a) (w 0x63c13d88331b46 0x247c499878b122a 0x2c99136 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,38387453493361538668937248),(4,16979255381),(5,15101296847),(8,163),(9,119860593524869),(10,138555177050236),(11,262472306053458114634320543810),(12,119860593524871),(13,114855811739370655255592997),(14,119860593524883),(15,981897982155915292),(17,9482761497894420971616),(18,10920940892388331790341),(23,2535563673064706809012201162276892),(24,136904298627124),(25,140203236384913),(27,121510062096436),(28,224857241894961),(32,117661972979867),(34,125732122554547016065908743),(37,98966181019700),(39,14430027871),(40,3763487110844574400551),(41,3456759802112935745219127364654724322785640452),(43,1044962122310688903),(45,136901278269492),(57,959364587702108307),(64,126034501659974902867107860),(66,210015244730478),(67,3726679181193598279709),(68,127557309087879),(69,571990141582049300),(70,262466260059102798556430442500),(74,7231902889800170012805),(76,9150575965740274655389),(79,12986944728738600034321),(80,7674638247921580048519),(83,837764099563708551),(87,98966113255440),(88,673467491848248150193405566990),(89,76473745614135025456554152),(91,1004420928095289396),(92,118207634522244),(96,1148554809681158351),(98,15101288661),(100,1270046982634954773),(101,1040453574143000708),(102,9187518997331348480052),(104,14430126175),(105,14295908557),(106,5111583206059159404417017279324213),(107,118209446625427),(109,9335047913926496157736),(112,9372085527155850346583),(115,1139540463332327612),(116,3099179116718851145732),(120,11438233373679492153362),(127,38387896273771601955635238),(135,968372886065676340),(136,572013784303386665),(139,8560316192426536075462),(144,9371756723147742289941),(145,116010960257179),(148,13577366648683569217577),(149,14906410433264178602016),(151,8781695141208057561256),(152,999912929481638033),(155,1441221706256818193),(156,1153060607929073883),(158,139102651064477),(159,8486204891529061244949),(161,7674620246167789863048),(163,9298149904035226034316),(165,127008962683044),(168,1139547059999383758),(170,31435871731111196553953302),(171,127557309087889),(172,9445881522747927412910),(173,1144045712361316558),(174,860291444757594268),(186,15503909011),(187,1387164214594281513),(188,628949710622501109484049637531),(189,105016045478050),(190,69825901346857),(191,123709957972125),(192,93694924242954495826501638),(193,14647097636781151133702),(194,140752589594829),(203,10773348923201055662084),(204,1004423677880803468),(205,311994441502579288907440308268),(214,810742502202318980),(215,116009349562505),(216,1026915284316102788),(217,139649050722388),(226,1044958822367002760),(231,95668787273862),(232,1139532216055480348),(233,126455716831366),(235,139104932864213),(236,1396143375027314697),(237,140204713115744),(238,13134545706772720951337),(239,1445715960773869616),(244,4685941425714630213670),(246,886463599641382996314285588558),(249,54406975031397482083614772),(253,1806001728584532012),(255,1711436585126076507),(256,1616862093603823717),(257,9408965503957450539071),(258,1391668916484743209),(260,9187550532977523703905),(261,1228935),(262,102266259734690),(265,13209201878897367883817),(267,81073589989720068),(268,139104932921569),(269,92361661276176),(271,130870204740245898366582796),(281,1044958821762605192),(283,1657381842846081063),(285,124825391359385098214801449),(286,1153061707238965398),(287,1720444884831682607),(288,108210667240147478122979360),(289,13577375654783446548521),(291,30527664611779644701933609),(293,113809185407112),(294,9482761497894420971572),(297,3579091732649117876241),(298,139654017433791),(301,1819630178431926301),(302,1794263),(303,10920940921525658525704),(306,3763487110841554223108),(314,103915728519336),(324,102266662445202),(326,169330495365149),(327,572003885477240854),(329,11806195459491289669653),(334,572025879065829446),(335,1333121018595975206),(341,945894393560854487196821340198),(342,932340241158774920),(347,1148538314254688406),(348,69822545502228),(349,224307217989731),(353,1139547610023649437),(354,71335183677961894102368397),(355,170428396429350),(356,6247606130484047884057737425494069),(358,15090976935049859096580),(359,1121523316177952936),(360,34897343597547565584627032956023066920596131119170),(362,122060220784775),(363,140754200355045),(364,55528894357545),(365,123709957054545),(366,140754602959055),(369,51509734987502575367690101888523583492),(371,20771337532983820851159295846537904132),(372,1711436584052023325),(376,1441176622521909277),(381,1121523315573956816),(382,851279847053607069),(383,1139514621721690274),(384,572010484828905494),(386,9445872477612233072813),(387,1139536064345972893),(388,12080611380),(390,138551150149807),(398,936857034120347781),(399,1396185707030372393),(402,9408843893572164190248),(403,4058770141607484588068),(404,188022797295635),(405,11275468849),(410,32946955232168386186657838),(413,9798992004),(414,1010270297069634516180458315824),(415,140754468642973),(416,112710479126663),(417,16913375373),(418,887298196832829572),(419,896305396087570564),(420,950348591616016516),(421,1540298698364862486),(425,118211795648564),(426,38386863039906499495460884),(429,112713230590085),(433,572025879065493552),(436,120410818715788),(437,11363649242107862032389),(443,1121527164602982526),(451,1026921882258391190),(452,120960977641668),(453,8523395679379461947524),(454,1035945575865442438),(456,123709353599109),(459,54407417829818643465445408),(460,8117495246118244819078),(463,5111741693517791356361587926827173),(468,136904701567144),(469,1044962121573073041),(470,68725181423645),(471,1139537164662710374),(472,15053020595190753755202),(474,631421661876679606973020651655),(476,8560212596989648576648),(478,9298203974172413665476),(479,65894242622850078675615876),(481,140204444491996),(482,1603350193733673028),(483,9298203975272126578821),(484,841829452995864751357164568580),(485,1076480171736342663),(487,6267579042081335271672296522612780),(488,6003855716497035136342498396487684),(489,623984953737882327398438994053),(492,123709957972109),(495,1121523316177870989),(496,1121523315976626344),(497,68010268689594547740885149),(498,1121523316177870983),(499,1139536613564719249),(501,32040297760945562395926534),(502,9187311783364406968349),(503,1657384043480211504),(504,6937351638104046737235724407554052),(505,136901277679656),(506,1396163716596441095),(508,1333122117302272036),(512,792358703388087824163717586961),(515,1121497474365030440),(516,131406069620886),(527,1121522215592526022),(535,4612172441276031172630),(536,139102919499972),(544,37782953658532082238308398),(548,63145226128563981892316692146670911564),(551,11363757328498919055401),(558,9298203974172413575364),(559,122115601665565293843791916),(560,9408965503957450866842),(561,1121522214585303173),(563,9371648620261259255829),(564,9224385468831423414429),(570,70126220933327874010955926),(572,16846168279),(573,13208701992533003903028),(574,77078356174456123116920994),(576,3449173),(577,762648444787428043440544718889),(579,9445881510103007060174),(581,1927609368179417180),(582,1148557008503054549),(583,262474421489161483201370275844),(584,140204444549345),(585,125909182669013),(590,1153045214564942031),(591,9445881522747390787746),(596,1585320400316006429),(599,633902378285772162791825047709),(601,4686036002953320726557),(602,4612172457767900258321),(603,33551491928950896100589612),(605,140752589611215),(613,53332488470545),(621,8265136760400524206236),(622,1121523315238346888),(624,126035128867289459990233148),(627,262463237486290336104581316612),(633,9187519006130461589670),(634,1153045214564884685),(635,1032512118910716580204273639445),(636,1153060607929049303),(643,15975159623998274609189),(646,14430027923),(652,4058747622506614882345),(661,932352885542494341),(664,16913277052),(673,140204511453359),(675,9298167939327208341660),(677,981897982155833478),(678,562996688168853533),(681,140752589643989),(684,1187863),(685,13134568226422339477509),(686,633901773896041289189545123881),(688,810728207007424564),(696,14765695138),(698,9297915686063780323413),(701,123709689569486),(703,1044962121035686024),(704,999919526551462030),(705,1031427681110368390),(706,139104865665236),(707,846779399838072838405339791364),(712,1071983719068778662),(715,3984960646211441074212),(718,127557309071505),(722,15101255878),(729,4686035996358532907030),(732,139102516428957),(733,1878069769794920477),(734,38387896242240905932324934),(735,16711999657),(736,139104932913377),(737,572025878931275824),(744,1819630178432155680),(747,1144051210187161700),(750,572013784303648806),(752,9335079439124223459485),(753,138554371571884),(760,13208337187768913027151),(761,13134550210372348256297),(762,13503584176538181550126),(765,76775977064533432580210785),(766,1441220604396478505),(767,1135044007711178792),(768,131407076245678),(769,139654017433774),(770,4686035978764534849556),(771,1441205211233746973),(772,107599010185720359486521405),(773,16712007861),(782,69218899316263053487014021),(785,463918595878305799),(795,563017030140936221),(802,981899629007347752),(803,1144034166146474110),(804,1720444883556851799),(805,343025230938974473162388745816175060074502),(808,792313664997628419433094709277),(810,140203706269883),(811,15644091045026868928548),(813,1612358492500041798),(814,9445872500154704396328),(815,1711436585126035507),(816,89468406614608024390909960),(820,636377653311096785366848798888),(829,1144052860529205472),(830,125908377272489),(832,7748194942240954539450896461873196),(834,1117016417478754461),(839,3468379744108309430294),(840,15235457220),(842,1153061709319626942),(854,1751936540138848260),(855,1787976885251268612),(856,1139528367697362984),(857,1787965337157812228),(858,4612100396326377136148),(859,126033542186047456325828627),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,945855437886111891),(864,15385147558008749203476),(865,6490633543660572011995913267822624),(866,113811265822856),(867,1445714860993806384),(868,1117016417478811854),(870,3318025),(871,3350793),(872,1031448573777354916),(873,1044961022799651021),(874,65894242622850079749456006),(875,3481873),(876,1139534415078424616),(877,571986292955652116),(878,1751958533056086060),(879,1769972931565568044),(880,140202431127709),(881,14020088513048997437500),(882,138554371571901),(883,15100969012),(884,421967749342211455522458737093282501902340),(885,140204713124072),(886,486445391383273513),(888,3318043),(889,1761416),(890,3514653),(891,17181909221),(893,138546988941414),(894,3252517),(895,9335034403677772824780),(896,32038969473756369778688004),(897,257522056057331805708100116512),(900,1337622421817655328),(901,136354543165644),(903,3547433),(904,8781690632659889864870),(905,2535563671855190644012429787316228),(906,1783483730447679532),(907,3099179117818564100100),(908,1819512527466643500),(909,1842030525603495980),(910,9335083949869669720237),(911,1657384043480358929),(912,14942340130748496445506),(914,8707894651364685815941),(915,279256165601509398),(918,3547445),(919,4611965270744698748960),(921,3137847),(924,3547447),(925,76775276074692850508800041),(926,1878069770868924493),(927,140202162667718),(928,15385147559110341468186),(934,3547457),(935,8302030245798761267240),(936,3578947602616963858461),(937,85771571437601),(938,70126147146351579172995236),(940,1441220602986995729),(941,3318087),(942,139649251532840),(943,9298167940976408625307),(944,38053492330043721684457495403789877413),(945,1896082519909613618),(946,14610298737421724516418),(947,202326851526763),(948,4058770141607283441705),(949,572025878327197725),(950,314470321581096005162735452204),(951,756685010740740136),(953,562984041838805014),(954,1441220603456757777),(955,77380587570808036982833302),(956,69827377815605),(958,1720444883154100286),(960,3449175),(961,71946615422696261560994911438455848964),(962,2576175536713622981926657091674158),(964,4612172457768705663008),(965,631425590885606840572339478613),(966,8707908163811694452869),(967,32040223973969267557703684),(969,13134550210374361784388),(970,1143994578694602878),(973,1860055372158091323),(975,210015244755038),(976,15385147558008749203492),(978,1441205211099373585),(979,122105418761064641724776470),(981,228702579818544),(982,3449189),(983,3481957),(984,1044962122310926447),(986,9298149904034957664413),(988,3449191),(989,3481959),(992,98965240840208),(994,1507344),(995,140204713124069),(996,14295867571),(997,810728206269186100),(1001,33249445004553216239992870),(1002,3481969),(1003,13577299091390624178253),(1004,1121523316177797284),(1006,1441220604396478512),(1007,4612176960270029594628),(1008,12081062043),(1009,9445872513899338244253),(1010,120410819149981),(1012,1135037412990681245),(1013,4650222659586080175621638772194707298239266894),(1014,138548934582325),(1015,252559716987521837670137520149),(1016,51177427936563469212387987541813526534),(1017,14698602646),(1018,136354073264332),(1020,9371909852130196578344),(1021,11843372695856515293204),(1026,927853683961716870),(1027,4612068853535994019869),(1031,9408979025202230313134),(1033,9408807840581996822660),(1034,138551150108828),(1035,563005482785480745),(1038,122060489285782),(1039,14899929301),(1041,936835043887792261),(1045,1139536064413335652),(1049,11363649245956354228265),(1052,9371990951566763475142),(1053,9187519004479382159494),(1063,1148557009912176828),(1065,563017030140674077),(1067,70126147096801536703266948),(1068,1711437685778587740),(1069,1657385142991847465),(1070,1153060609539670229),(1071,140752589652175),(1072,1040457423171911813),(1073,68725651120160),(1075,222108462866476),(1076,127008962699430),(1077,1612349146651205673),(1078,13577290084191100542993),(1079,8560329705973257404567),(1080,1396172512890789910),(1081,123314344747336099095494722),(1082,4686022494356885004326),(1083,1148557008301686999),(1084,120960574595205),(1086,981897982156251301),(1088,8560320691625969123460),(1092,990909026882601092),(1099,210015244632123),(1104,810723255983177761),(1111,995412629462950021),(1115,12349259911),(1118,140752589668557),(1120,2213848007116409045024),(1121,14698586308),(1122,210015244501051),(1123,175926021685289),(1124,1148557009912316094),(1125,140204713124024),(1126,1657384043480219689),(1127,1143994578895929470),(1129,9371905371622259269685),(1131,11363649242107861958661),(1132,1013431976244936861),(1133,981902929958592674),(1139,4686036001304657494064),(1147,13429788191944442781740),(1154,1720444885033345118),(1160,138555176222760),(1165,262470492037476332793191866412),(1174,14647034586384019038212),(1178,12618036870511105556559),(1179,76473782579684614330622005),(1180,1720444885033295959),(1182,1720444885033271358),(1183,1540282755446382614),(1184,95118830051482),(1188,279249567726436374),(1189,3416421),(1190,3023205),(1192,3383639),(1193,3383607),(1194,3416445),(1195,37782916796576829731733536),(1199,131401304367238),(1201,1720444884832018494),(1202,14130701413602044952646),(1208,12544348973408069525524),(1209,14899929298),(1210,3383679),(1211,3137917),(1212,103364630306956),(1214,208915598884909),(1215,123709488226454),(1216,14295908485),(1217,16846069893),(1218,37783433354957087375491120),(1219,37783433363966486458892368),(1220,1148557009912430812),(1221,1711436585126035509),(1223,1914090322020401200),(1225,3468402264857574031380),(1226,1114135),(1228,1148557009912299708),(1230,38388006954232195318456352),(1232,12416622632),(1233,3121461),(1234,959381083127947397),(1236,2548021),(1237,3416405),(1239,1062975421309026473),(1240,29319919527919614859722784),(1242,3514721),(1243,3579091739246187642912),(1246,1860038328989302806),(1247,4612172453919945277469),(1248,139102516822221),(1249,12415565864),(1251,15101255815),(1252,17114521735),(1253,210015244730462),(1256,2629943),(1258,101715294879772),(1259,14765695181),(1260,227053312294950),(1261,61151627840759840220136887035445510176),(1262,16644194441),(1265,262470492037476332793191841836),(1266,103366442524819),(1267,968383332164452484),(1268,14765711573),(1269,123709823836368),(1272,17114521810),(1273,139102516822173),(1274,1531274456680013892),(1275,127557107761288),(1276,3416373),(1279,25692699239112873404039188),(1285,3137857),(1287,3514709),(1290,125909182636167),(1292,3383655),(1293,77078319285482021759746270),(1294,1144051206965936168),(1295,1720444883154198590),(1299,170432825540630),(1300,38388006954236044078727216),(1302,10134519894),(1303,703187724824897537175839735820),(1304,116558367064148),(1305,571990141380640800),(1306,37782769240641937905057845),(1307,1391681012522254396),(1309,76170444054393367708278924),(1310,14020097521897922011165),(1311,14295867549),(1313,1445688469291941908),(1314,1228945),(1315,113260906021007),(1316,175925887311904),(1319,12349259921),(1320,136349979205769),(1321,4686035998008136097852),(1322,38388007008281438160666684),(1323,3121463),(1324,14765695045),(1325,572025878662783014),(1326,1121512867863625780),(1328,170432825540646),(1329,3121473),(1331,2531625),(1332,3726512548007385571366),(1333,11843278096073809510408),(1335,1715922041267961924),(1337,9408654724793481052317),(1340,1134986279256465449),(1341,1819524075560099884),(1342,1153061709319880926),(1343,4686022485557972975654),(1346,9298203974172413624516),(1347,38388006895683748747452445),(1348,3449129),(1349,37783433305411993916112928),(1351,169328817643556),(1352,15053020599039849799746),(1353,940942028867007175288410308644),(1355,139102919516317),(1356,1139538264443338957),(1357,101167217918013),(1359,170428463489062),(1360,1139514621251829917),(1361,9372022477312031572104),(1362,1026940575633997924),(1363,38387896215219308503482400),(1365,1067456477390938266),(1368,3514711),(1372,170432825565222),(1374,51509735027119074365772026651791638532),(1376,1387177408264028180),(1377,1540282755446382662),(1379,2287666510258040471572),(1382,1153061709319880894),(1383,2039977),(1388,3468379744108309454855),(1390,1711436586065240109),(1393,1711436586065633372),(1394,170430141087763),(1395,13577299091390355341329),(1396,1720444884832018526),(1397,15385147574503101579341),(1399,2576140874392338483305826174320684),(1402,15385147558010427047996),(1403,1044961022799421573),(1404,32644834489262066062721056),(1405,9482747975546707083364),(1408,10957834409676634619940),(1409,101167217918125),(1411,16711999669),(1412,990895282651799685),(1417,9335047910075655233576),(1421,3481897),(1425,140203706245310),(1426,1121523316177813670),(1428,14295908445),(1429,3579082725449863135264),(1431,1711436586065690677),(1433,120958896808083),(1436,990895283725639825),(1437,15790975927630359339028),(1439,170432825565206),(1440,127008694296791),(1441,1507461),(1444,8560316187473632854087),(1445,16711983288),(1447,314470321470415540720478142508),(1448,139654017376430),(1452,16711999672),(1454,101167217918085),(1460,1153045214363574429),(1461,1711436586065633340),(1462,9445881521098660233422),(1463,136904701681848),(1464,17181909223),(1465,105014636109975),(1467,1035944471051493460),(1469,1022420481855627428),(1473,1400676115739484201),(1474,14020088513048594579485),(1477,1153061709117513791),(1478,1445725306757038142),(1480,1044962121102721159),(1481,1148541614467727510),(1483,990895283188768901),(1484,97318457376933),(1485,1711437685778513980),(1489,1076474674043977864),(1492,117112082342021),(1493,1720444885033402430),(1494,1130533264211607716),(1495,9445881505701738938530),(1496,15237582619218283315238),(1497,202317321011248),(1499,118209647976595),(1502,136354743525417),(1506,6511279955996864778619897759793184),(1507,13208337187768711561257),(1508,13208337187768912887849),(1509,936862535100989575),(1510,14429913235),(1514,1144034165945630846),(1518,1585320401323008032),(1519,123155436830816),(1520,14899929223),(1523,1711437685778587708),(1524,15200612569876795883537),(1527,118211393142934),(1528,208915598639163),(1529,1148557009912447198),(1530,136353871487108),(1531,69288037731723697135179020372218626054),(1533,197370860421158),(1536,126035128849273411609469005),(1537,940942028867007175288410570820),(1538,1135029716073300092),(1539,170437120507942),(1540,13134568226422474448964),(1542,572010484829167638),(1543,130857387729111),(1547,77078319285482020820205758),(1548,127008023158934),(1551,1878068121400131637),(1553,1153061709118554175),(1554,31434358922440823179313160),(1555,1148548762098712766),(1556,4685968442362444513312),(1558,76473265944715673285705885),(1561,309521886043808464729033900100),(1566,122408425186410819356295234),(1568,1004420928631717972),(1569,571990141582049302),(1571,1148557009912430780),(1573,1585335794821480477),(1575,126035128849273411945013316),(1577,127008694263955),(1579,13614134027244725207072),(1581,127557107327109),(1583,4612172457768705720352),(1585,127008492937366),(1586,14430126287),(1587,1044949476047986823),(1588,1044948926292172936),(1589,8560316187477793636484),(1591,8560329705973257404550),(1592,8560298179126598172808),(1593,16711590021),(1594,15436906723),(1595,127557309087877),(1597,3800308528752095395862),(1598,29319919527918515347783700),(1599,131407076245695),(1600,9445881522747927675086),(1604,71335183677961894102401192),(1605,1720444885033402462),(1606,139654017458350),(1607,53332622688273),(1610,170431214927919),(1612,13208337187768711651407),(1613,1049447026616762533),(1614,140202431144134),(1615,9408961004756541432034),(1618,17181712591),(1619,38388006945228844958449744),(1623,38388006945228844958466096),(1624,139104932864184),(1626,1507473),(1627,140204444491960),(1628,756685010942066728),(1629,92369111253032),(1630,12349407272),(1632,139103322153156),(1634,1914090321751965744),(1637,29319919527919614859411478),(1638,12349218949),(1639,572008833749401632),(1641,486445940870971409),(1642,756687760258048040),(1643,9740317738225044078596),(1644,1720444883556876350),(1645,33249297399069380650074144),(1646,14429511775),(1647,1507463),(1648,309514329740872988338164072470),(1649,1761464),(1651,8412544059460740776068),(1655,1121526065091354820),(1656,1121527164602982497),(1657,125908847075538),(1659,6973648462321869226120),(1660,1603340847884836900),(1662,1945624866401779772),(1663,1126026915805282482),(1664,169328817643540),(1665,15089819494550180372486),(1666,68726255165481),(1675,15385147560759206117436),(1678,14765695109),(1679,123709958094993),(1680,10067517573),(1681,1148545463832297679),(1682,17114521813),(1685,123709689569415),(1686,1228933),(1687,16644472982),(1688,9445881514501254799550),(1690,15369674962),(1691,11363577188362316300317),(1695,2576128491667288936085707345477676),(1696,34714098371530974360876913147404806476809793323014),(1697,1044962121572974728),(1698,9335178530960543547549),(1699,15369732309),(1700,14765695123),(1701,136901815607474),(1702,15369674899),(1704,1153061706366836926),(1705,1761413),(1706,1114247),(1708,15385147558008279416877),(1709,209461126332464),(1710,114362498449541),(1711,16040902799),(1712,17181909173),(1714,127556503273543),(1718,175928370511889),(1719,1067480668794552456),(1721,116010826244260),(1722,12349145111),(1724,1585320401457225760),(1726,1841981044291584004),(1728,8560320698774472654984),(1730,15906668685),(1736,103915929854108),(1738,14093884489946423287870),(1739,1008926177124515936),(1741,71335183677961894102442152),(1742,14906410421716219404320),(1745,11363649242107862130708),(1748,130306893258909),(1750,119687567288493311217205314),(1751,1387155418031472669),(1753,1396172513494868009),(1754,1720444885033345086),(1760,31435797822528365793714184),(1763,15101255893),(1764,56494056017969720086977076164397555733),(1767,14429913224),(1768,1842030525804879918),(1770,120960574365829),(1771,97318457409577),(1772,140200551743650),(1773,1711436585126027349),(1774,14899929286),(1778,1187975),(1779,13208422760010325221414),(1782,115465624213968196417077286),(1787,1761425),(1790,17614319690372888063741565640026431525),(1793,115465033918169381509677135),(1796,67797524066769768370557910805874589762),(1798,1711436585125773371),(1799,3689691126247949647876),(1801,402911936794673563889425295793762731180036),(1802,208915598762037),(1808,9408965503957450866838),(1809,1134987379641188476),(1810,208915598770235),(1812,981897982156111924),(1815,1387137825308483604),(1820,119688268305299409180672066),(1822,98967322140813),(1823,1143994578895945854),(1826,1540278906820018195),(1827,13208364209916567142441),(1833,465527215438950560121555613528082893783062),(1838,1135026966690889852),(1840,1144038015041675390),(1841,1035947774888738918),(1843,1507351),(1845,981897982156013608),(1848,7231862353554427674757),(1852,1819512527668027438),(1853,756690507694317608),(1855,76473782489603824013254801),(1859,9408965508355497230498),(1863,14315123785353289572356),(1870,9335178530961013186717),(1871,1387164214124494893),(1876,122060555919507),(1881,138548599619708),(1882,8560325195776425787526),(1886,76170886956403917052772485),(1889,846771848238809221),(1892,16644235396),(1893,140204377366732),(1902,1026903737162039396),(1903,138554371514540),(1906,3023169),(1913,14647178701573504253956),(1915,1612345848116297775),(1917,1013431426018943123),(1921,1540340480276619349),(1931,1117016417277452494),(1934,139648111247486),(1935,15385147562959034818613),(1941,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3c35e83eb1c89 0x10ac68189ff06a2 0x283c0228e0904f6 0x1c8c39589f912a2) (w 0x1e2c48a818f0592 0x24cc06a84e909ca 0x2354493891f0df6 0x226c29889090856)) (q (w 0xaca06ac8b30aea 0x9ec0de8b830c96 0xb2410282988593 0x226c0de8b8315ca) (w 0xb26215827b0c46 0x2b940f180290791 0x1cac4a98b1b141e 0x27fc14c87230e52))) (q (q (w 0x10ac13d8623037a 0x106438481e08053 0x29144178a7902e2 0x226c298890901d6) (w 0x9b410b432f8aea 0xcba0f1c1e303c2 0x2544159893510e6 0x340c0f1870512a6)) (q (w 0xb2401480e501ba 0x6f42ba88d5124e 0x9ec06a86231136 0x10ac29889091166) (w 0x2fdc3a182928053 0x219c157873112a6 0x63c13d892704d6 0x23540c686b90312)))) (q (q (q (w 0x188c0de80ed03c7 0x3b644d842b04f6 0x78c1a680dd0895 0x2c6c0f280630742) (w 0x1cc439a826b1356 0x3b40aa82b306da 0x9ec31181bd0aea 0x245449785a90856)) (q (w 0x354014889b031e 0x325437440299166 0x3b61ac83b881ab 0x78e329811d08c1) (w 0xa1c10bc07b1c45 0xa2149c3870212 0xa4c759892f18e6 0xa415e86390b52))) (q (q (w 0x143c34b4029925e 0x2b3c01442938ca6 0x18bc5ae4029925e 0x43475982c99752) (w 0xd741cf432f820e 0x24ba1a8c5450296 0x4642a34375857a 0xe1e21c86bf023e)) (q (w 0x22da197c375065d 0x10f45c9437581f6 0x85c085439f81ea 0x23ec49782bd179a) (w 0x3e419788eb0052 0xcbc475802911f6 0xbcc2ea8c5e842f 0x1f04086426384c6))))) (q (q (q (q (w 0xee61378774865f 0xb9418a8d5b1c19 0xfae32c867a8793 0xc2445888ab0dce) (w 0x18ac1da82088897 0x168c5948a3f0c5e 0x11864a68554876b 0x34746a483b50f95)) (q (w 0x12ac41b84951146 0x1a845b843b58612 0x112c1da88a70a63 0x29121dac8b11156) (w 0xe5a066c8a3019a 0x319a225c83702de 0x3340f945558706 0x166c1da86e7114e))) (q (q (w 0x22ac45883090b8e 0x283c1a5848a819b 0x10ac62784470efe 0x22941b6834d01d6) (w 0xeac1d183a5020a 0x128c20c881b0f82 0x166c2088031114e 0x22c406685a30612)) (q (w 0x2c2402541f39156 0x206c1d28105006e 0xd3457c8cd31142 0x112c33282df0c12) (w 0xc445384a3130a 0x1f444aa894b0b46 0x171c2cd826b0c2a 0x22c406681f30612)))) (q (q (q (w 0x17ac38d40cd9156 0x19042cd833d0252 0x116445141f38c86 0x2f1a19ec4950946) (w 0xdb406685410f76 0x1c7c3e0834d073a 0xc242e388cd0822 0x22c401888a70b36)) (q (w 0x199417981f28697 0xd2c3ff833d15c6 0x9ac06688ad069a 0xc242e388cd0826) (w 0x22c401888a70b36 0x644024806683e7 0x6f42cb8bc703ca 0x7fc1d886cf0a82))) (q (q (w 0x1ebc3878a190ffe 0x7cc60487b30f52 0x233438f8413082e 0x3342cd889f115a) (w 0x22c401888a704d6 0xcba024c3090b8e 0xc4453833d19a6 0x252c604834d1162)) (q (w 0x171c06680490fa2 0xaba033c59b0612 0x197c319863d1846 0x18c19e83a115c6) (w 0x2f1c0f285e506da 0x11ec45a81bd10d6 0x2864604834d00ce 0x1ce4387894b12aa)))))) (q (q (q (q (q (w 0x1243ed87d10f9e 0x9ac4588031114e 0x150418485c70b36 0x6e42bc4049819a) (w 0xd4c45140678bd6 0x12445440cd8946 0x1c9a0f9c5a90373 0x11620ffc2e50502)) (q (w 0x1a8437b428186ca 0xcbe258876a8613 0xd2e236862b08b9 0x16a1b2c7e10c61) (w 0x33601888a7019a 0x143407c85610209 0x20443a681371036 0x229c28a88b50f3e))) (q (q (w 0x2b3c442805b0062 0x32463e43ab89c6 0x2d3c378842d0e82 0x1e6417282f314f6) (w 0x2a2c31b8aa7133a 0x227c456863f0a4e 0x228c27180cd114e 0xf0402d88b506a6)) (q (w 0x22ac05b85150062 0x2ba05bc3ab06fe 0xc445380b702e2 0x4da057c3ab08d6) (w 0x43a05bc8110e9a 0x326239834b06c2 0xd2446d83611b01 0x2074315843d035e)))) (q (q (q (w 0x3241c080f908de 0x2bc02d865910aa 0x2b3c44281b90b52 0xecc1dd84d8815f) (w 0xe9401b84588193 0xfcc0dc85a906ba 0x12c08240cd80c6 0x1192025c3a106c2)) (q (w 0x10ac3b88951132a 0x1ed43ec410f86da 0xe946aa80371d6a 0x12c0878447069a) (w 0x10ac44281f30cb2 0x229c05788a50946 0x93401bc05b0062 0x196445486390c6a))) (q (q (w 0x22140f988a300b6 0x12403180cd159e 0x2caa025cacf110a 0x3360b782f50956) (w 0x38a401b8101056d 0xafc1ae83591146 0x229c67885f70d1a 0x12445482d70d4e)) (q (w 0xc402d86591386 0x8ac1eb8760806f 0x1f646778a8508ba 0x1a9c2fb8037021f) (w 0x196416b854519e2 0x2bc01888a700b6 0x7cc02488a9057e 0x22846b240379386))))) (q (q (q (q (w 0xcf429f852d178e 0x7cc02488a90aca 0x1c344da87051432 0x1c3c3ed88cd0b8a) (w 0x12c13581bd03ca 0x229c01b88ab0b32 0x6e64e1805b0062 0x228c126c4a313e9)) (q (w 0x229c02d834d06ba 0x1f041d2433d8062 0xcf40dc84110832 0x6f40f287071356) (w 0x7cc01b88ab0b32 0x229c024826b1152 0x12c05788a50062 0x2dc49c40379386))) (q (q (w 0xde01b88368093 0x101c01b81f30c71 0x7cc4424037806e 0x181a025c639159e) (w 0xfb402540af8632 0x16c01888a7006e 0xde02083648063 0x1b72020c64d0d55)) (q (w 0x16841a8404b862e 0x2de21b845480b7 0x121a0dcc50911b1 0xc445841f38776) (w 0xcf616488888063 0xd2e07182f91a01 0xac401280c707a1 0x1d1c4a980811512)))) (q (q (q (w 0x166c13587430e8a 0x335a040c27b0632 0x7840f381bb0ab6 0xcdc32b8b1b0f5e) (w 0x63c2cd88bb0102 0x91c73c86bb0d9a 0x23d418c826b04f6 0x1b3466b408185b2)) (q (w 0xc6413d82471cf2 0x7840dd81e705b2 0x79e0c7859b04d6 0x9407889a911ad) (w 0x195c58d81e70006 0x39e435d818f0b36 0xc64135827b048e 0xcd2001c2d911ea))) (q (q (w 0x1d0c2f68975143e 0x30f400183371852 0xb8473c80810b92 0x23d413d82d9048e) (w 0xe18c826b1176 0x23aa040c6530d2d 0x8c5b840f1894a 0x3b720f3c51b16b2)) (q (w 0xd4668e8a451aaa 0x29141a9c0f71db9 0x2a3a1c0c08f06cb 0x2a921d5c72d0a0e) (w 0xa0c27343b587fa 0xf46079833a8507 0xa447543ed99be 0x142c0f943f391f6))))))) (q (q (q (q (q (q (w 0x9ec1028da2880f 0x112e31f8a54885b 0x11a222ec9c70675 0xb42c3446989fa) (w 0x414038833a88d7 0x142c40e447b9a5a 0xbe42588a36890f 0x139e26289d68917)) (q (w 0x20f227ec3750675 0x2aaa283c4a30956 0x8be4a08567045e 0x2d446468089039d) (w 0x167c2a2812f09e6 0x1122044c2d70d42 0x13a42e689ab12aa 0x26dc3c4874509ca))) (q (q (w 0x128c215826b1492 0x1f745318b2e8893 0x180c0fe8c8889e7 0x77e0ef83388ab7) (w 0x13e22b0c5e31911 0xd9c00944f98d46 0x15d630d8b2e86cf 0x2022bcc0151211)) (q (w 0x30f4095408189f6 0x34746a4833a8257 0xe841af833a8b0f 0xdfc0ba80fb0202) (w 0x19da301c5a31832 0x40463844cf899e 0xdfc315846d08e2 0x3414018460987c2)))) (q (q (q (w 0x15d62ba82968c97 0x20fa32bcd051085 0x311a32fc83d0012 0x23ea34bc2df0b8a) (w 0x255454946bb9a0a 0x4a366c5c71296 0x2a8a367c4cd097a 0x2c9441d825100aa)) (q (w 0x9ac09440558a8a 0x94613d8ac08253 0x1b7600489710051 0x158464484cd0fd1) (w 0x151404481e703fa 0x1b744858d05122e 0x168c128872b141e 0xc447e80090052))) (q (q (w 0x79e567889d160e 0x23f4004851b0cf5 0x15841ef81448cf7 0x245c044822f061a) (w 0xc444e81791a0a 0x151468289168113 0x227401885a30112 0x79c090867b1216)) (q (w 0x240148acf160e 0xea2044c44311fa 0x1a9a044c0890b7e 0x3c7408241218a66) (w 0x2c1c325400f801e 0x3524335893302f3 0x52c48b85bf113a 0x2244768b710366))))) (q (q (q (q (w 0xf7e14382a683cf 0x20c4134859b1b81 0x52c48b88d300fe 0x18c21c85bf113a) (w 0x79c1ef8031001e 0x3e04488ed0366 0x79e03b806d0f29 0x1a9c2b0c4bf08a9)) (q (w 0x15543238425086e 0x22447685a316e2 0x109421886a68aab 0xcec1af83a50c8e) (w 0x23b45b885a30aaa 0x242a2aac00f0112 0x24cc2998411019a 0xf544268bd50862))) (q (q (w 0xdec19d8d1d115e 0x9a41d283a10706 0x21a218c89d1062 0xa9c018808784f6) (w 0xf2c42682090c5a 0x48425f84d50cd6 0x52c48b85331216 0xe0c1d1889d0366)) (q (w 0x1554218835f0676 0x168c0078b710b7e 0x1152090c08911da 0x109c1ff82090c56) (w 0xcec1c183a306ae 0x2dc42df843106be 0x22447685a3001e 0x4862aa890b0242)))) (q (q (q (w 0x171c29f84611199 0x106c00a88390b36 0xe8c20881210b82 0xd341af833b0706) (w 0x2dc42d185550862 0x23b40d9814b122e 0x3c2df889d0112 0x14cc1c48e608243)) (q (w 0x18ac02b83488713 0xf2e2d184531a3a 0xf5421386910bf5 0xe541c4890b0796) (w 0x2244768b711106 0x79e007812103ce 0x168c1cd83831c7d 0x79e0f3800f0242))) (q (q (w 0x4840f3835f119d 0x3e04488ed001e 0xd22044c2cb13c5 0x1ae0828d2100d6) (w 0x4860a380a519ed 0x51e15e8d7308a9 0x171c4a589551805 0xe26433872683cf)) (q (w 0xa0600988af0501 0x94a0ffc31303fd 0x173448d425384de 0xe56133866517e2) (w 0x1c9c563802d0d5d 0xbbc13d80050e5e 0x32e28a80ca8797 0x219c077802d0d71)))))) (q (q (q (q (q (w 0x2b9414a82971d3e 0x1ce43968a9f0566 0x5a2213c27b000a 0x3dc1e84431806e) (w 0x118618c860487a3 0x6022aac1831b59 0x2ae414c8181809a 0xc6439c872d167e)) (q (w 0xbac3b6429984f6 0x30346e489708bf7 0x294c40482ef1356 0x128c21580051272) (w 0xa542a884468c8f 0x200c3fe872d0902 0x192e17785c71316 0x1fdc39c895107e1))) (q (q (w 0x60459f43f19006 0x296c5cd88030e72 0xaba33dc2ef0632 0x60613d82b10302) (w 0x6d423a46918e72 0x11d659f8ab901d6 0x15140978b5100a9 0xc5c0cd412f8b3e)) (q (w 0xa0c15a46e78632 0x3a141c0050562 0x17dc69842b58632 0x39ac6828aa48dd3) (w 0x14244648579117a 0xb5c3748d610062 0x20618886a10102 0x59c0068d2112bd)))) (q (q (q (w 0xda065c0f90196 0x1ba669681631102 0xf1c04b83d30c39 0x404079833b06c2) (w 0x167c5b7883b0dd2 0xadc6cb40978a8a 0x32c04b83e501ee 0xddc011868b0d0e)) (q (w 0x205c47f8b6f0182 0x223c33c828b05de 0xc204bc69d0af2 0x2dc404b80cb960e) (w 0x16fc18882b50102 0x1a745b840818022 0x223c47f8d050af2 0xad65ac82bd0062))) (q (q (w 0xb5c1bb868d012d 0x2d6415e8031056a 0x25e2df80110cf2 0x17443742b587d6) (w 0xec04d834900d6 0x35141ee814f1b52 0x27cc22c86270c56 0xbb442084d51a92)) (q (w 0x237c2d1860b0062 0x23ba04dc2df0012 0x3e4082807f0c12 0x168c04d88ef0c72) (w 0xc413c8d4a8137 0xade0758b3f0562 0xd9c6cb85d919dd 0xadc1c2881d0716))))) (q (q (q (q (w 0x18d4018866908ea 0xade2cf85450c16 0xd9e0da87b10d05 0x3862cf860b01c1) (w 0xc427183671571 0x384477860b056e 0x254c00785450b3e 0x9ac198874312ea)) (q (w 0x32a070c88f0136 0x27e407088ff02ee 0x9ac04d83310e8a 0x25c15a8579111e) (w 0x25e04080110b7e 0x2ae42f681bb1a81 0x254c4fc879f010a 0x200c40880c70b6a))) (q (q (w 0x310c27987430e8a 0x1413585fd0756 0xbbc302827b0c7e 0x159c3da8022810b) (w 0x22442a2859f05ae 0x198c5f385c5092a 0xc4177863f165e 0x1fba04dc579057a)) (q (w 0x2cfc55c8295047e 0x1fdc39c872d12ea 0x1814042809b1006 0xaf4018827b05de) (w 0x142b7863f16b2 0x20404b85c10af2 0x14c400740818b7e 0x43a040c0970102)))) (q (q (q (w 0x2162a285a30c16 0xa5400282f705cd 0x3041ae8084812f 0x182403f8d428137) (w 0x146c2df85a316b2 0x40423840c78102 0xf841bf84dd0c56 0x43e07c8bee81c3)) (q (w 0x1f920ddc2f50891 0x6c366423f886e 0x6e4aa85c709c2 0x51401f83db0ebd) (w 0x28c13a8b99029e 0xd9403a88230186 0x210c0b781ba84eb 0x146c44888e104ea))) (q (q (w 0x8946cd41bb8cb2 0x1fc30580c30286 0x50e2df85450b3e 0x6ee04085bf0376) (w 0x1fc1af83530209 0x50c13ac5a30b3a 0xd0c16241438376 0x16fc2cf85450c16)) (q (w 0x10ac2a680ca8377 0xe04421827511c2 0x50e32c81430376 0x5a20ddc0571721) (w 0x1a3401b834501e6 0x52c353868b0d0e 0x1514008851b0fb2 0x182c5b8808119e2)))))))) (q (q (q (q (q (q (q (w 0x1a340b4414b8b3e 0x21f4007811f0a1e 0x33bc4ba83591272 0x3cc14a822b0e46) (w 0xdec1a38187035a 0x6ec637895f0296 0x182c018827b05de 0x196400885bf16e2)) (q (w 0x204678859f0a8a 0xdec1b0861c823f 0x167c08f800d18de 0x238208fc5bf0a8a) (w 0x14b424a84a305f6 0x10643d2874b136a 0x168c305803105de 0x2042df889102e2))) (q (q (w 0x47e0a1811f104e 0x1254251857111c1 0x1e943a687a30a5a 0x168c305803105de) (w 0x1044040801102e2 0xd920a1c5bf1122 0x2a920a5c35100ea 0xda40a584d3083a)) (q (w 0x1104308414b8702 0xcdc5f883170dce 0x1e743a689550faa 0x13a427287a30f32) (w 0x128c01788630a5a 0x14421814b11c2 0x334135890f0822 0x209c20880810ade)))) (q (q (q (w 0x16fc448826b0286 0x5bc0a5884282d3 0x50c413808102d2 0x1e0c40186648287) (w 0x52e0fc81f70b9e 0x1ce41d583f50e01 0x1e3a0b4c27b000a 0x262c27484e50b9a)) (q (w 0x1e8c40184470a4a 0x3940a581690ef6 0x243c17786b501ba 0x2384065842b0946) (w 0x224420880810286 0x10c20a1c11f0b7e 0x1a2c343868d00b2 0x1a9c592883b10de))) (q (q (w 0x2dc4305835d071e 0x167c67883ff010a 0x16fc08f81430a8a 0x16632c80810a36) (w 0x2141b08a2d02c5 0x30404d868d006e 0x2dc4353868b0d0e 0x15142df86590a36)) (q (w 0x2c1c04088f119e2 0x5e4446405980b2 0x86a042c0590b7e 0x39406e83f119a6) (w 0x10ac35a898b0c96 0x2042df856f0946 0x171c177827b010a 0x39aa042c0591a0a))))) (q (q (q (q (w 0x206426984c10066 0x5bc0b8857113aa 0x262c3158b288183 0x1d142f28955193e) (w 0x9bc20c833903be 0x4a08fc2ef0102 0x1dbc62d835f1186 0xcc52280f701e6)) (q (w 0x16fc060811f1032 0xaf401880110102 0x146c5b886a70b46 0x21444586590102) (w 0x1642df85c71a0a 0x1665ac82bd0062 0xaf45e68ccd09f9 0x18ac39f86a6810b))) (q (q (w 0x16fc1f0837f16e2 0x16432c80810a36 0x30657d8b7080b3 0x16fc167867900b2) (w 0x1bac04d83f281e7 0x3042cf80590b7e 0x26e33c805901e6 0x167c2a2860b0ab5)) (q (w 0x397405986fe8183 0x3cc54c86a681e7 0xb3c16b8055080a 0x146c2df854519e2) (w 0x3ce2d180590102 0x18ac1bd89c11549 0x17940da82090b1e 0x5bc1768c29199e)))) (q (q (q (w 0x13ac47085b91086 0x3c18c80110012 0x245413580310102 0x182c079889100b2) (w 0x47e2df809b0b46 0x18ac0ab83b508d9 0xf841bf80e10c12 0x3cc5ac811f11e2)) (q (w 0x20428d85bf0b46 0x47e12e80f38136 0x2447084370ac1 0x16448a811f11e2) (w 0x2cc542411f81e6 0x57a059c3b706ba 0x95467f8289019e 0x81c1dd864f006e))) (q (q (w 0x2cc1f9812f04ae 0x3cc2a2859f0c16 0x33c42df809b00b2 0x197a067c081023e) (w 0x61c71e814d0ea2 0x33c21f834910c2 0x30433480370cce 0x9ec05983f30c9e)) (q (w 0x15430583830062 0x1642df801116e2 0xeec04d800f0632 0x33c42cf854501e6) (w 0x47c1678081023e 0x1a7424f40378b7e 0x216042803080ab 0x18542ab84171bf9)))))) (q (q (q (q (q (w 0x272c46283350c2e 0x25d44a587d5143e 0x1d242db85ef0bda 0xcdc61487430e8a) (w 0x26e18c826b000a 0x7a001c0031119 0xe9200fc1d1016e 0x15fc00f83570846)) (q (w 0x168c040875300fe 0x7c2f089f2803f 0x21c123809b05be 0x1524040826b0b36) (w 0x1a740078319006e 0x182c018827b16e2 0xffc104401f8b46 0x18ac1ab82fb0032))) (q (q (w 0x27cc22c823f0b0e 0x2ce2d1808109aa 0x25d435c88c508bd 0x64c06c8743009a) (w 0xccc5198727032a 0x5bc176875106aa 0x22540598835016f 0x16fc0408005003e)) (q (w 0x2dc434e800f0632 0x168c305803104f6 0x3c04084eb006e 0xa00fcb710d3a) (w 0x182c018801f0c06 0x2042df869d001e 0x2dc42d18639006e 0xd34580829e803f)))) (q (q (q (w 0x14fc2c78457036a 0x348c1bd85f70c56 0x212c11f8a3f1cba 0x63c353859b010e) (w 0x7c44d82170062 0x20428d85bf16e2 0x7e2d1803700b2 0x1642df83a907e5)) (q (w 0x26a459f4059803e 0x41416f80eb052a 0x193c13d807f1cfe 0x5c404d40b38986) (w 0x2427588210b36 0x146c30480030d62 0x18e400f80370102 0x168c375800f0b7e))) (q (q (w 0x23943b640c180b2 0x1bfc0048d950782 0xc6450f80050006 0x3840098c6a8007) (w 0x2a3c170800306fe 0x1ce44fc88111d3e 0x4140758b3f0e62 0x7c2a480810166)) (q (w 0x1bac007803704f6 0x18e4060807f0afe 0xe2df85a300b2 0xec23684c30331) (w 0x31c3158c6b1cd6 0x1ac41f0837f01c2 0xdc2a48003031e 0x30403f857f003e))))) (q (q (q (q (w 0x168c2df80590c72 0x7c1d486b08007 0x197a059c0590b7e 0x2cc0c787510752) (w 0x1bac00783190006 0x7c2d185bf0102 0x32c01b827b00b2 0x28c19181648007)) (q (w 0x5140488a72801f 0x642a5401f801e 0x106c69586d4806f 0x15c1d040598842) (w 0x4c1df40578706 0x2ce73d889a8103 0x30622a88791ae5 0x133477d84bd006d))) (q (q (w 0x7600e8036818f 0x5a01bc5ed000d 0x29bc571401787ee 0x202065c4ad069e) (w 0x121400e40198032 0x193434e884f0ce6 0x130c26b801c8103 0x3861708ac6819f)) (q (w 0x3ce25f84d10039 0x1ce439680970565 0xbbc230409784f6 0x4be27d801c823f) (w 0x1a841e182dd018d 0x52e4bb8be68287 0x4b414b414d920a 0xbd413d84b31736)))) (q (q (q (w 0x1d6c1088a7a82f3 0x7b46da8cf90c1e 0x32644ba87ad0faa 0x261c3fb87fd0ffe) (w 0x179c100854110b2 0x66631f85950b8e 0x11ba09cc6a30271 0x2b1a07ec43d01fa)) (q (w 0x720e8c27b0632 0x131c09c84f5093a 0x64c19341398d46 0xb420efc2670b96) (w 0x25d43ea877d0fae 0x179c39187291432 0x225a0f6c5950a82 0x60438a87391022))) (q (q (w 0x6f41fc41f78306 0x223c248889c83f3 0x26fc0a188348413 0x1bdc44885c704f6) (w 0x1d3a108c88f0d42 0x95635083c305ba 0x84644782111116 0x2202025c3130095)) (q (w 0x6bc3058eb5001a 0xd742d4800308ae 0x222c42882579a9a 0xd7c75a427588b6) (w 0xad6112878c8513 0xade00184fb03e5 0x1492162cd610061 0x151a167c41309d2))))))) (q (q (q (q (q (q (w 0xc92168c6270ca6 0x145c09842d78a2e 0x43e1bc810e8263 0xb765848b330edd) (w 0xb9e44980031131 0x224a17bc6a11ac1 0x227435285e70006 0x35843bc803085f7)) (q (w 0xc44986790d4e 0x2db2192c89b0a36 0x11ea193c9f10c4e 0xcd607c89f1087a) (w 0x20d2192c325113a 0x32d41954345947e 0x20d40b7833906a3 0x182c64d845909a6))) (q (q (w 0x1f241528b031536 0x27a1a9c0311386 0x180440c865509c6 0xc3c49c889d196a) (w 0x12542698835102a 0x2c0c3058c9b08b2 0x270c3e482a3054a 0xc444683b30006)) (q (w 0x1d0c4ba889b064a 0x27e1a9874b136a 0x139427482150111 0x312c51781350472) (w 0x1e6437a83330672 0x12ac3608b3b0e8a 0x1b2c034408985de 0x9ec31140698d5a)))) (q (q (q (w 0x221c4d88dad0d66 0x8560018893112a 0x123c32084e50c6d 0x12ac06c80df042a) (w 0xd140018893112a 0x8561e080d30852 0x221c10a80890689 0x22644683c1112a)) (q (w 0x3524035ccbb00d5 0x2064269828101a6 0x2240b78171106a 0xecc44d8851013e) (w 0x2912044c325076e 0xe341ad809f9976 0x20641d980031bca 0x334a069c32502e2))) (q (q (w 0x270c65e42158b8e 0xbc31185548503 0xeb435a842b04f6 0x221c140802f85de) (w 0xc44983c1112a 0x224445889b0946 0x2260698325111a 0x224c44a8887005d)) (q (w 0x1ad2017c4a30006 0x43c73540d385de 0x17344ab428184ba 0x171c61942a3882e) (w 0x150434486350b26 0xc3e31e80031126 0x10a440c81711995 0x3ac65d8981134a))))) (q (q (q (q (w 0x100c24a84e3111a 0x164c10a434587fa 0x22444d28c771032 0x334c40c4215883e) (w 0x164c3b7806d0b8e 0x115c1cd839d0872 0x22721a9c41f1122 0x1edc4048ded0a2e)) (q (w 0x1842c981b503ce 0x102c27180710746 0xff4201841f1122 0xc2030c0031126) (w 0x165451a81e7850e 0x224c2a0830f0c62 0xbbc52942878006 0xa1c44e83870062))) (q (q (w 0xd3422880610ede 0x31d41a2821506a6 0xc44d841f1122 0x146c24a8325111a) (w 0x121473583fd0806 0xcf408640618112 0xc442889c319be 0x18e42b18ce6842b)) (q (w 0x30422a84590c5e 0x30601889c3028e 0x51e32084991515 0x26dc3cc89550729) (w 0x225444384a71af2 0x145c3ae4287828e 0x51c14387650796 0xbbc2718895110e)))) (q (q (q (w 0x1aa143c88d07d2 0xa1c0b88819063a 0x10e4735840b07fa 0x30422c8455086e) (w 0x22444d885100c2 0x18dc3234061864a 0x138c16b889d0c7e 0x22444d80611116)) (q (w 0x278a030c325111a 0x9043ff82671c4a 0x1d143db87af0672 0x16542e3801b1812) (w 0xd74735889107d2 0x221c22c823f069a 0xc4498089112a 0x20d42538499092a))) (q (q (w 0x226c251888b0956 0x125417780c080d7 0x226c03584a31116 0x30651d80ba80d7) (w 0x39ac6ea803b0241 0x116411f876f05ba 0x20641458ea91bca 0x20d40358171042a)) (q (w 0x125425184ab1116 0x1ae44d80610112 0x1dbc6ea803b0181 0x3aa422c82dd0516) (w 0x20d40308de5042a 0xee0b8881902de 0x88c0b08cd50175 0x208a060c0910282)))))) (q (q (q (q (q (w 0x4643b781218c8a 0xeec04880c1028a 0xec0b788351bca 0x5c440c8061014a) (w 0x4c40908cba8077 0x294c44e803b1bb2 0xeec035885105de 0x226c192888d014a)) (q (w 0x5c440c816f106a 0x41c6668cba8077 0x5c440c803b1386 0x20646f2876e8077) (w 0x324754812102e2 0x146c1dd80a50076 0x20640b7883500c2 0x5ec05d403b82e2))) (q (q (w 0x78c44e40a582ca 0x214410682d30c8e 0xcc205dc8350006 0x1fe40f18311072a) (w 0x1e6440089350a4a 0x2bd450787450efe 0x30c1a68411049a 0x2ec1138223007e)) (q (w 0x51416f80a50146 0x22544438075011e 0x2064001889310a2 0x10ac41a811d08ee) (w 0x222c04fc09f111a 0x5bc73581711032 0x20d401d8e6b047e 0xc94044889b02de)))) (q (q (q (w 0x27a01dc06b00c2 0x8fc4458125015a 0x132c18881e2813f 0x27c40c8647113a) (w 0x8fc44581250006 0x32f204fce6b111a 0xa8c01740a59342 0x2234052803105de)) (q (w 0x226c192806b0076 0x2964e187c4805f 0x171c2ca898b0e3e 0x25543ea82751122) (w 0x224c29387990f3a 0xbbc05240ad8006 0x171c2ca82a319a6 0xc44982751122))) (q (q (w 0x41c1648cba814b 0x2ee01889c3021a 0x1c841e5886310cd 0x2b405284e51b5a) (w 0xfa44468895110e 0x22404f888b0176 0x226c030806b0076 0x28f2017c325005e)) (q (w 0x22743fc890512ee 0x171c13a88908113 0x27e4aa85bb1316 0x223404f87991895) (w 0xc94017883500d6 0x364779409f9136 0x3ac159871501be 0x388413d83131a02))))) (q (q (q (q (w 0x224431851b05a2 0x1cc40018893106a 0x1cb419982390622 0x13a427283951006) (w 0x22344438895013e 0xbc05987450672 0xc94030806b0076 0x1bf46d640619136)) (q (w 0x37c2e385cd032e 0x255436087a11316 0x27c1d6888b00c2 0x223444a888710c6) (w 0xec01780b3106a 0xee44d832500d6 0x206419584190199 0x20d401d89c3196a))) (q (q (w 0xc2017c89b005e 0x694018403b8606 0x1ae15e803080c3 0xc2044c2a10061) (w 0xa9c018409f854a 0x2b61548030814b 0xc2a060c19f0061 0xa1401840c98516)) (q (w 0x5060d080308243 0xc20b2c1a70061 0xa2c160417b8356 0x67e14581ac832f) (w 0x1f820d0c2fd0061 0x182c01841a58516 0x6ae1828030834f 0xc20d6cb030061)))) (q (q (q (w 0x2dec018421585fe 0x8e65db8030844f 0xc2120c28b0619 0xa2c42b424d8d7e) (w 0xa161458d9084eb 0xc2143ca730061 0x12bc01842a188fa 0xa9e57b8030854b)) (q (w 0xc20aec28b02b9 0xc1c01842a98e4a 0xb061458d2e857b 0xe5a164c9e50061) (w 0x160c01842d18516 0xb7638e803085a7 0x16a10bc2170061 0x35cc018405b8516))) (q (q (w 0xbf61ef80308517 0xc200fc01f0061 0xc471403185ee 0x9ec69b42f791d2) (w 0xc0e2a2886085ff 0x18fc33f80171279 0x1304269801c802f 0xc1e11d8704860b)) (q (w 0x10634d80410d31 0x31ea185c2f50f11 0x24479430d84d6 0xee4416430f85ee) (w 0xcf63fd8a48863b 0x278a1a2c41b0af5 0x25546ed8f2b1802 0x2ce414343538b8e))))))))) (q (q (q (q (q (q (q (q (w 0x8e422e435b8342 0xd145a081f286cb 0x14f20f9c5010a76 0x12ec3428b691e2e) (w 0xda62758bb086cf 0x1a6a1bbc5151bb9 0x17dc2d3871116e6 0x18ac31384731a46)) (q (w 0x6821c2c37f08da 0xa8a007c01f001e 0x25542ba401f894e 0x46419d42a393f2) (w 0x2d0c1f68106870f 0xa600480288717 0x1c4a1c7c2f91709 0x3ec08243958bda))) (q (q (w 0xbb4393439780e2 0x2b3c12b439b84f6 0x4421d1c8dd10ca 0x1a8c35d41118632) (w 0xeb60de8a5a8753 0xbbc41f84cf11f5 0x17140bb82df05da 0x22341d486ed040a)) (q (w 0x2b3c478800311e6 0x444446417791f2 0x23c400188f3159e 0x5dc0358cb711fa) (w 0x52c6da417791f2 0x186c5fd8de68297 0xea618c80ff040b 0x1cd407f87bb1bcd)))) (q (q (q (w 0x3fe18c8ab90bce 0x16642f381bd10e9 0x23ec47e863f076b 0x223437b86a30d42) (w 0x23e40bb800311e6 0xafc2d58638876f 0x5de47c8177076e 0xede251867b01a5)) (q (w 0x3a3a1ddcacf11f1 0x1a4454783bf8096 0x2a821e1c0e50e5a 0x19bc33880cf0a86) (w 0x1bdc47c43c78c9a 0x23cc28c83cb91e2 0x23e447e869d0006 0xf4e1dd888d04d6))) (q (q (w 0x2b34188855d0795 0xc47983d30bca 0x1a7432683bb111a 0x6f407f88f911fa) (w 0x223447c800311e6 0x1aec47843cb8776 0xf4e1dd83cb111a 0x34c17784f71a2d)) (q (w 0xf862d483df8946 0x1c1c33081d903f1 0xf2c47d83e10e62 0x6f41e9817711de) (w 0xc47983bb111a 0xf4c1d1827b11f2 0xc479859911f2 0x5de1dd888d11f2))))) (q (q (q (q (w 0x1ac0838b431459 0x1ca0bbc8f902ee 0x19b42f1407383ce 0xe8e0cb810c83b3) (w 0x6a42b58231007d 0x1aa466086a48353 0xe942d483a28463 0x35340d7867d06ba)) (q (w 0x76405243a38022 0x6a41d1817b0552 0xecc1be83471a8e 0x6bc1ce862b0c5e) (w 0x6a61ae8d4d0022 0x6a41c6805d0209 0xe741d285a1086a 0x353400881af06ba))) (q (q (w 0x351c1ea84de80bb 0x353421b805d00b2 0xf5c2f141a98022 0xd7436889af033a) (w 0x1d120cec05d0c56 0xbbc44c87a50f42 0x329c50d893083b3 0x7640c3856b0b8a)) (q (w 0xff4416805b123a 0x241c1ff841d07f6 0x95c24a8019125e 0xd740d48459147e) (w 0x164208862b0c4e 0x353421b801100ba 0x4a02dc19d086a 0x9d41ea801387f6)))) (q (q (q (w 0x16c2c98d470742 0x6bc21b835d033a 0x16e02e8d4d0022 0xe841eb83fb0031) (w 0x18ac1ae85ad135e 0x353400881af086e 0x2a64009419d80ba 0x4e31583a104ea)) (q (w 0x36ca079c0f308b1 0x1a6c3a1831112a6 0x189c11889370f4a 0x13ac62b86128353) (w 0x6a441641d98bce 0x6a644c8907123a 0x21240b6826d03b1 0x2264483891d105a))) (q (q (w 0x29f40d9816d82ee 0x116424a84d50352 0x10d431584430ad6 0x8c60de83688353) (w 0x1d3411884011261 0x9b430a87db0f9e 0x2264483891d105a 0xff40d485c502ee)) (q (w 0x168407983ff083a 0x16c00985930b52 0x6bc21a862706ba 0x4402e80590822) (w 0x4e0ce8d4d086e 0x13540b68e871261 0x24c202dc49505ba 0x1aac0b8869303b2)))))) (q (q (q (q (q (w 0x5dc24a841100b6 0x20b4136891d120e 0xe842c985a11132 0xffc20e83fb07fa) (w 0x351c1ea82570032 0x17402c819d0026 0x18ac21b8435035e 0x35341ae80110c4e)) (q (w 0x34ac5e5801c8027 0x33cc1ae8493098a 0x26046a6833b00e2 0x4c69a40598026) (w 0x10e421b80188027 0x16e03680a08033 0x7202ec0a9081d 0xbc44c406d883a))) (q (q (w 0xcea054c88f0143 0x16c05f82fd00ee 0x311c1508d850456 0x206416f82ed04b2) (w 0x35b4199833707fe 0x357c1888c7f1bb2 0xc4288bf31192 0x32d202dc89902de)) (q (w 0xccc40c82ed1386 0x5bc02d875d1ada 0x1de1a2853680b7 0x18601d80610149) (w 0x2ca205fc1650149 0x158400e40f3886a 0x5b621a89c118ca 0x5b41928dc7111d)))) (q (q (q (w 0x200c56e416d9132 0x67631f872d079e 0xc44987790175 0x132422a40bb9132) (w 0x2ec12a889c8353 0xd1429a40bb9132 0x2ec09c801483b3 0x157c63a40bb9132)) (q (w 0x48c0d2863108ae 0x1034326800302c2 0x1a74428849f01b6 0x232c4e186eb17e6) (w 0x223c01788c90642 0xe6c07588990176 0x5bc09288cb1386 0x223c01788c90622))) (q (q (w 0x16a06dc8990176 0x224c66c88110e9a 0x1fe444e802f0006 0x1d7405d888f02da) (w 0x16e202dc89901b6 0xbc02d883510a2 0x16e44c80bb111e 0xbb440c806b1969)) (q (w 0x1d3441a86071ada 0xc6466c88110b72 0x138c001889310a2 0x1b64447889900b6) (w 0x16c26882d68177 0x2ec44e869d10ba 0x5e423540bb9132 0x25543c08d01052a))))) (q (q (q (q (w 0x202440581c30e5a 0x18fc49e8a7f1022 0x110c44a889d0eba 0x16c271816d111a) (w 0x226417780031126 0x84413d80bb1136 0x2ec017889b058a 0x29641e240db9132)) (q (w 0x322c404894b0a5e 0x36c350889d05f6 0x16c271802f111e 0xc44980bb1136) (w 0x4c448405b9132 0x270c1a8405b80b6 0xb4a05dc77906c6 0xb7c17789c319be))) (q (q (w 0x1a0a05dc0bb01b7 0x48e2f386790eba 0x99c307821d0661 0x16a454c82808273) (w 0x22342e286750c4a 0x226c02d888b0052 0x11dc735416185be 0xe94361837906b2)) (q (w 0x16a403f81a702ae 0x221c44a84170826 0x1a8c29e41578822 0xcac1968157111e) (w 0x584306860f0822 0x222c014888d1136 0xf0c680415780b6 0x55c198832b010a)))) (q (q (q (w 0xa44468549112a 0x4e4396805b1116 0x1a8c37b40858e9a 0x7a40e080848273) (w 0x204440687d50eba 0x22642f386790246 0x86c59f40858176 0x20443a687391ada)) (q (w 0x223c0d3875d19b2 0x226404285930432 0x21633c80bb1136 0x144428585d91cd5) (w 0xbc02a86b11312 0x227402d88511132 0xc2444c40bb810a 0x21444e80bb111e))) (q (q (w 0x194c21d8468810b 0x21604282e68177 0x214271862b12e5 0x34606880848247) (w 0x16a423180350ea9 0xd46b7415786c2 0x15940ab856911b6 0x10ec66e834906c2)) (q (w 0x16a409180d1087a 0x21427188511132 0xbc184888e806b 0x16c01a86b11132) (w 0x16a43bc81a6810b 0xc449888b0052 0x21444e805b1132 0x74201ac035111a))))))) (q (q (q (q (q (q (w 0xa2042c0e305da 0xe5c3b740d18c8e 0x48e07c8d2d0472 0x48c1db8b131135) (w 0x3444468035021e 0x48e02d888b024a 0x2140abc5a9034d 0x5bc44c805b1116)) (q (w 0xba042c123106a 0x21444e88990f8e 0x255406d8b9a810b 0xd424a8ae91012) (w 0x82431f80031126 0xa404288990b52 0x1faa06dc05b1116 0xa421589ab12aa))) (q (q (w 0x20243ae89628247 0xd424a85490246 0x224c014863f0922 0x36c27884ef0006) (w 0x222c44c85a90412 0x36e042888f00b6 0xd426684bd1cd5 0x1bda091c085111e)) (q (w 0x223c5a581390046 0x35720b0c899010a 0x25fc07a876f06c2 0x12f409188db0836) (w 0x223450a8161099a 0xd4042888f01b6 0x18cc44c403590a2 0x45c07a876f1686)))) (q (q (q (w 0x25fc27f82d50976 0x12f473588db0836 0xd402d8851099a 0x16941c989ea810b) (w 0x21407c80db820a 0x143465c8c6a810b 0x15208bc03500b6 0xbc42881238a2a)) (q (w 0x70c0fb829682c3 0x1d7413d80ff03da 0x225416f8aa1046a 0x1654017888710a2) (w 0x224c44e85e703be 0x224402d888b0006 0xd46c2814f006a 0x223c44c816108b6))) (q (q (w 0x18cc1ba416d810a 0x45e28681170ede 0x20641958a1917d1 0x223c1b68a450cb6) (w 0xd44488595010a 0x45c3bb41798bce 0x5b407c8d2d02f2 0x227401780031126)) (q (w 0x214447889902c2 0x45c4e18ce2822f 0x43c06780a0822f 0x21608b8085111e) (w 0xd4448859505cd 0x45e1a289ea8143 0x98413382e506a5 0x32bc0a685f11012))))) (q (q (q (q (w 0x171c10085e71916 0x1e140a541618052 0x584065875d1dee 0x50c44e863f0402) (w 0xc44985410142 0x224444388951132 0x22342158029006a 0x2a402d888b010a)) (q (w 0x21602d80850d62 0xa7444e82ff0061 0x1fc212839d06da 0xee41e28819069a) (w 0x1ff43a6872d0f5a 0x2a405986651006 0x171c44c80031126 0x224400480290962))) (q (q (w 0x20d402d888b006a 0x1cb417f40a1810a 0x199444e88030062 0x226c05985c70332) (w 0x222c01a8891112a 0x224c042883500b6 0x1972054c0a10006 0x28444686a309f2)) (q (w 0x226c25880a88167 0x20d402d888b0166 0x136c02a40a9810a 0xc34e84071902) (w 0x28444688510a2a 0x214447805b005e 0xa340358cbc805f 0x2274443875d03da)))) (q (q (q (w 0x224c447805b1116 0x21441a80a10006 0xbc44a80351122 0x122c6d7402f8152) (w 0x283c22686210c32 0xbc44c40359676 0x16e1bf85a4805f 0x2163fa80031cc5)) (q (w 0x19340ac82850ce5 0x3e42dc85848143 0x25d415540a990f6 0x1b8a059c5e71432) (w 0x3c4425414b8c82 0x2447e40f18a0e 0x2cc382415991da 0x743f180c88167))) (q (q (w 0xa4c0fe82070102 0xc40786951192 0xd2040c69d0c9a 0x7d4017403581c6) (w 0x5060a0802e8193 0xba04fc1e7013d 0x18fc1c7406f80de 0x2b3c40b802e82c3)) (q (w 0x5e60f8802e82db 0x720ccc02d0e2d 0xada0d2c50b0a22 0x14441c241a78d42) (w 0x1d603a8e708383 0x19a0e1c00316d9 0x16dc0cd40678b32 0x77e0018c168337)))))) (q (q (q (q (q (w 0x1020f4c5b70dcd 0xbbc15140418006 0x78e28781e283db 0xf1a0f8c41904a5) (w 0x63417141f58022 0xd617c803483ef 0xba100c27b0f4d 0x82631d8207857e)) (q (w 0xba108c273005d 0x16bc017421b8b56 0x8c62d6802e843b 0xba129c5a7005d) (w 0x7ac017425584e2 0x1f603e802e83d7 0xba041c083005d 0x304017407980f2))) (q (q (w 0x71e0e3802e8183 0xba0e4c1c9005d 0x68c01741cb8396 0xbe0f7802e8347) (w 0x6c20e7c1d5039d 0x7540cf41b183aa 0x7be0ea85b0833f 0x67a0cbc1d5032d)) (q (w 0x7562b285690456 0x294a12bc2070c71 0x182136c0d105ea 0x17e402040618c52) (w 0xec76140418646 0x24620a9cdd902a6 0x262a138c9230006 0x10f440942738946)))) (q (q (q (w 0x110c2c289f11392 0x174213ac92f10f6 0x354c2c242819486 0x9d6497844304ea) (w 0xa160d183611d79 0xcea144c00d0511 0x56c1ff81bb18ee 0xdfc60785a10a8a)) (q (w 0x6ee07c82c082b7 0x1a4a10dc21b04ad 0x145407c81c30812 0x60c03281728527) (w 0xc4c36f87150df2 0x7942278d01062e 0x1c143918a49118e 0x9ec48188bf0e86))) (q (q (w 0x8020b9c26b05de 0x8063b287210d5e 0x198c33286410b9a 0xc4c0fb429d85de) (w 0xabc5728c9503f2 0x1ca44a98b1b03ef 0xa860de827b0e46 0x2d2c37b86eb0045)) (q (w 0x301c34d42a38b52 0x391c5e385e50c3e 0xaa60de89531432 0x2b20bac17502b5) (w 0x87431c42ab8182 0x75631581d4855f 0x9ac2cc80b303c9 0x3240e981788167))))) (q (q (q (q (w 0x46c053833a83a7 0x29e0b181670232 0x3475a803d03a5 0x20c103800308b6) (w 0x2f7c084400d843a 0x360068083040e 0xf60848b4317bd 0x171c2cb8187013d)) (q (w 0x2d2c48488ff1a0a 0x46e00189011196 0x46c48583190165 0x209419d81bd04d2) (w 0x18c038807f00f6 0x340018901007a 0x39406e8712807b 0x2e6c701862315d6))) (q (q (w 0x10ac31f82ef04a2 0x23fc00988df0052 0x1eec55888110426 0x1ce44fc89551636) (w 0x298439887350e6e 0x6f4035827b1206 0xc480800d007a 0x3944a98abc8167)) (q (w 0x944227862302e6 0x242421585990542 0xa8c37588df024a 0x240c45f85a90026) (w 0xf40de806b04f6 0x242c0018901001a 0xa84241411b8166 0x3414484864d0d3a)))) (q (q (q (w 0x2cc485811b11fe 0x2404481803d00d6 0x672006c00d0006 0x34483403d8bce) (w 0x16640de80fe8167 0xd740ea845281ff 0x27a4477411b8b52 0x64c2ab400d801a)) (q (w 0x62c14141738baa 0x14e425c83448327 0x1414097419d8a76 0xcea097c185033a) (w 0x3220cec06f00f2 0x23ba0eac2250456 0xe41d842138166 0xb601683be8073))) (q (q (w 0x1a6a112c3710aed 0x121c00e422b8bca 0x2b9a141c10f01f2 0x1a7c0f942b784de) (w 0xa16118828483e7 0x199215fc34f0f25 0x38e40a587650b9a 0x5e402f81d285a7)) (q (w 0x383c2f4822480bf 0x198c2e687df0c2e 0x128c68b814b0cca 0x68c181422592aa) (w 0xb5e287801c85ab 0x30a044c1210111 0xcea048c0910422 0x20c08641218396)))))))) (q (q (q (q (q (q (w 0x189c1b682a88397 0x3ac108c46f08e6 0x216c47b860e85bb 0x231a171c5e50f86) (w 0xb8c34d42038406 0xcdc17883110096 0x2e5c052404b84d6 0xee01d80be85c7)) (q (w 0xea05fc0f91a41 0xe0c143833b03ce 0xa9c2c5858d0bf2 0x2f72173c5450b42) (w 0x8e423d42f1894e 0x15c2fc81ce8473 0x303c43485a10a8a 0xb5c11e405786b2))) (q (q (w 0x1d419d41318262 0x6841ad897907b6 0xd0406180bd0492 0x3a03ac07f0126) (w 0x375a007c50f023a 0x7a2110c2490442 0x1fc20f4c12907de 0x113a000c001004a)) (q (w 0xbbc3d5402584f6 0xbbc1d5424987be 0x8c40d180c885af 0x9f407042fb80f2) (w 0xde276803681c3 0x9f66b68ee5056d 0x1c61484130071 0xe46628748800f)))) (q (q (q (w 0xe6276851d0256 0x3841aa85fb000d 0x48e0088122800f 0x8743758a1d0c71) (w 0xe4003412b8376 0xe6250849701c2 0x373a17ec21d04ad 0x2bba17fc20700fa)) (q (w 0x384003803909da 0xc6425084970572 0xe66fb882c800f 0x13451940e184fa) (w 0x21cc6e886bd0e4e 0x39407085ef0bda 0x9ec491800701ba 0x5c401c40078632))) (q (q (w 0x4ac17e80070073 0x27440c04007800a 0x74418c8333009b 0x4ae32c827481c3) (w 0x37444f18a91006d 0xbac18c84a1092e 0x14744c7403785c2 0x17bc19b8c290e92)) (q (w 0x19dc2e2803704c2 0x125418c80e105be 0x24c435488d11246 0xde28d845b0256) (w 0x5c441680a91489 0x39c54c4037806e 0x164c12b40a98bb2 0x23a2003c007006e))))) (q (q (q (q (w 0x15201bc007027a 0x38600888ed1882 0x2082073c2071b9d 0x72095c17105fe) (w 0x60600888db18d2 0xe9412a83dd1859 0x24c21180910186 0x208403e8a970302)) (q (w 0x2ddc10e831904fa 0x1c01b800301c2 0x24609e8011092a 0x7413783e71041) (w 0x2a5c27185131852 0x68c05c846e83a3 0x176454c856d0c56 0x118a05ccbe106b2))) (q (q (w 0x11b421e833b00f2 0x7445f080b911b6 0x23b418c8b77152e 0x4ac2ca88e10dd6) (w 0x442c9800305ee 0x1c01b8091027a 0x12944f488e8800f 0x1e00384951092)) (q (w 0x69405085df02b9 0x262402a89990d3a 0x1a01bc0110006 0x53448e400785fa) (w 0x138c28a8c191262 0x3474489881f17ea 0x128c17788e90026 0x2460038495125e)))) (q (q (q (w 0x3f419d807901cd 0x128c4768c411392 0x128c17b877901e6 0x373a050c09101e6) (w 0x1c05085ff0106 0x34b44f340078122 0x310407c83771d52 0x3c417b83ad11da)) (q (w 0x125432c84a313d2 0x323a048c011000e 0x1c3c70940a189c6 0x1c0c3d982eb05c2) (w 0x2e62cc826b03ba 0x15434e87e30349 0x247a02ac0110c9a 0x282073c0030246))) (q (q (w 0x11ec4148ea90632 0x39c49080f91bee 0xc2528845092a 0x24424a89e905ee) (w 0x3fc07040a18376 0x12544f488eb13d2 0x2840dd8091000e 0x3e407e847a81c3)) (q (w 0x184a073c0ff180a 0x60c29187650bd2 0xa7c5d981bf0172 0x1ecc4a5870f0fa2) (w 0x374250849703ba 0x9ac002844501ca 0x48c48b40b98b32 0x2a6431680d681e7)))))) (q (q (q (w 0x43c23d801d0232 0x3cc2d48a9701f2 0x3fc07384950172 0xdc07f84668173) (w 0x110c24a80b901e2 0x216a06bc42d0173 0xb8419b84b70a46 0x38841018e2f0622)) (q (w 0x189c3a187230f9e 0x30144f880f90422 0x125c00188d51266 0x166413580b90942) (w 0x189474e819e8173 0xd642ec8a990ada 0x175c0878d2d003a 0x3cc02a8a9701f2))) (q (q (w 0x3fc24a80d70172 0x2e607f884c80ab 0x129402a80f1006e 0x1c24a80e10886) (w 0x1e05081bb0122 0x23b202ac3af1201 0x27a446f80ff10ee 0x862048c00300aa)) (q (w 0x27a446f80a1843a 0x24600384950122 0x1a840d3850103b1 0x237c3bc88ed01af) (w 0x2442bc89e905ee 0x48c007092a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3434717672510530833112377367758066559683469317),(1,2040039),(2,67),(3,118204010307637),(4,16979255381),(5,15101296847),(6,1121519467283259488),(7,9408825854981244592180),(8,163),(9,1876181),(10,138555177050236),(11,63473212974266446591045718230008610878),(12,117112150016204),(13,15385543892920852848700),(14,14631420108),(15,563003284903133216),(17,9482761497894420971616),(18,1387177408263987241),(20,8322211925),(22,32040223852353383504846869),(23,8560081975006121230376),(24,140204444491828),(25,140203236384913),(26,4612100396326914007069),(27,77078356174451174844629045),(28,136353871044641),(29,1031422182813835316),(30,6267579042081187684208907964088373),(32,1148544913606688943),(34,125732122554547016065908743),(36,4686035998007800176657),(37,4103772720333506977003769702374716565300183069),(38,11843197051622891364373),(39,14430027871),(40,3763487110844574400551),(41,3456759802112935745219127364654724322785640452),(42,1139537160098857056),(43,9408879935014305374249),(44,15369773269),(45,15503990999),(46,8781650092566125265071),(47,70126183936239890450153512),(48,1130498624762978356),(51,1612345298024521769),(52,2435150371610964312068),(53,16711622708),(54,119860794851473),(55,9195020328),(57,959353042360229940),(58,631412291742067650546422128692),(59,123709958095066),(60,9195003944),(62,9731907624),(64,9408979025202163204149),(65,1122344),(66,119860593524838),(67,454916892235472925),(68,846779546632224820),(69,571990141582049300),(70,262466260059102798556430442500),(72,9187446908945145954357),(74,7231902889800170012805),(75,8782592875429484397964748338118660),(76,9150575965740274655389),(77,38387232150448702870593568),(79,101166076813364),(80,139104932864040),(82,103366039732276),(83,67102393526068135712702596),(84,9335097462319430082748),(86,103366442385460),(87,1441221706256973853),(88,673467491848248150193405566990),(89,15033172055),(91,21103644618596734414470503298916302877),(92,9371648607614727954460),(93,1148541614736203933),(95,14429593733),(96,90718635196456),(98,15101288661),(99,123709890871453),(100,8560118009300698333224),(101,4612235513112969232461),(102,563003285104361501),(103,139103053660317),(104,572010484829167644),(105,563000536660877332),(106,51509735027125421816706388805197905924),(107,1148554809278431447),(109,123709823836310),(116,3099179116718851145732),(118,8560320687229130383496),(126,14899929235),(127,69825901010985),(135,1761487),(136,69825901404201),(139,123709823860951),(141,75264081870705449968771113),(143,69827377405972),(144,1040423332942479400),(148,1657393389731881001),(151,140754602959061),(152,77380661213652648184692881),(155,1441221706256818193),(156,139104932896993),(158,139102651064477),(159,8486204891529061244949),(160,125905154768936),(161,140204444491933),(163,4612122919274396745760),(165,1711436583985127484),(168,1139547059999383758),(169,77076068386338228367564852),(170,31435871731111196553953302),(171,16711983156),(172,1144053407936053374),(173,1144041314314805394),(176,14020097521897116704797),(178,125905692565556),(180,8782545827965852218809440375291908),(182,1121465033470476341),(185,107599010100150317097590829),(186,139653480751319),(187,1753174),(188,8560118003803140194344),(189,125905155432500),(190,69825901346857),(191,123709957972125),(192,8560271153131190100104),(193,14647097636781151133702),(194,140752589594829),(201,767554864617677106719284707332),(203,136351857418281),(204,3099219652964123844614),(205,38085258954455229361668140),(206,9799016488),(208,851275997957562420),(209,125905155432488),(212,123709354033309),(213,9445872477611964604468),(214,101167016550452),(215,116009349562505),(216,1026915284114505769),(217,139649050722388),(220,1148541614333493405),(221,16644759605),(224,140203236450511),(225,9445881521099935301838),(226,1044958822367002760),(227,96218475716648),(228,127005338427432),(229,1507368),(231,95668719894569),(233,70126183868674899044253736),(234,8744801627218558124072),(235,139104932864213),(237,140204713115744),(239,77078319285472674971369662),(241,1148544363515068573),(243,12013690932),(244,500916415485813317082488235242960711942185),(245,128105521225768),(246,1878069771338424340),(247,1117020816129425449),(248,53332622671889),(249,140204712927447),(250,1153061709319864477),(251,6288279869675609417455553472700454),(252,162734633459748),(253,1806001728584532012),(255,68723436421142),(256,144294679154193265947890660727594902978564),(257,792358703388051795370255548457),(258,4686026997956512374822),(259,16711622696),(260,140754200363048),(261,1228935),(262,102266259734690),(264,1022615549662047264793841950761),(265,15034138720),(266,1139514621251829812),(267,16912449588),(269,16711983144),(270,16712015912),(271,130870204740245898366582796),(272,97317853192233),(274,567650473512495455160381093440062635524100),(275,1022420481855488052),(277,1148555358832672879),(279,8560320698772324851866),(280,15638241320),(281,1044958821762605192),(283,1657381842846081063),(284,118208037306420),(285,124825391359385098214801449),(286,1153061707238965398),(287,14698586269),(288,138551150108725),(289,13577375654783446548521),(291,30527664611779644701933609),(292,574473393843712299398093774896),(293,113809185407112),(294,945840594210676788),(296,169333179719700),(297,15638257704),(301,1819630178431926301),(302,1794263),(303,10920940921525658525704),(305,4612140932570307436576),(306,3763487110841554223108),(310,4686035998008136097877),(312,876646),(313,14020088505352818696245),(320,122105418761066291126337556),(321,17114521804),(322,1135033009306640424),(323,9408623198495906701364),(324,8560325195777566638213),(325,116010826104884),(326,169330495365149),(327,572003885477240854),(329,1153061709118644439),(332,15975452372269852434468),(334,517249969057423829026163666150993563058180),(335,1333121018595975206),(336,11400565275743691907113),(337,1148554809546342496),(338,633902378285772162791220944948),(339,1044961022799028276),(340,1022615550695096432830133616681),(341,846777893941313576),(342,932340241158774920),(343,16711614504),(346,8560320682279919001733),(347,1657385142991986705),(349,224307217989731),(350,1139536064345776180),(351,13134550210374361849933),(352,16644227125),(353,1139547610023649437),(354,17181909044),(355,170428396429350),(356,103366442246196),(358,15090976935049859096580),(359,1585320401323089999),(360,47152719137428306049441824),(361,980563363679048014214071861308),(362,127008962027560),(363,1950127362289344553),(364,55528894357545),(365,123709957054545),(366,1022615549662047239505006895127),(369,8117414167029220417588),(371,77077544427610248706236468),(372,1711436584052023325),(376,1585335794821341216),(379,14227914836),(381,1031425481549848616),(382,2039848),(384,572010484828905494),(386,121510330744989),(387,89766542590560852148322345),(388,140204444524769),(389,4612172457767430520861),(390,463904849231347734),(391,1139537163924963430),(398,1441288229865103389),(399,1396185707030372393),(403,9445881510103007027406),(404,188022797295635),(407,572025877857435677),(410,2089175),(413,9798992004),(414,37782326334111841719156756),(415,140754468642973),(417,16913375373),(418,15101280465),(421,1387177410411536413),(425,567611759361752436411184634296069907660844),(429,77077138351540448231825460),(434,1013428124195520564),(435,1153057859149947037),(437,11363649242107862032389),(443,17114521798),(448,1026907036435193956),(451,86322065752196),(452,122105418761064641456242710),(453,184),(456,123709353599109),(458,21104030009140724628161822016833372164),(460,8117495246118244819078),(461,279252316102828054),(463,140202833797267),(468,572017632795746342),(471,1139537164662710374),(472,15053020595190753755202),(474,69827176489001),(476,175930249289745),(478,9298203974172413665476),(484,572025879401029680),(488,1237124),(492,123709957972109),(495,126039077015468333349904437),(497,68010268689594547740885149),(503,1657384043480211504),(505,138552828133500),(506,1396163716596441095),(531,130870131137938629734080550),(534,463926290513469460),(535,4612172441276031172630),(544,37782953658532082238308398),(549,4686036004055584063548),(551,11363757328498919055401),(563,9371648620261259255829),(572,16846168279),(573,1228946),(576,3449173),(577,762648444787428043440544718889),(582,1148557008503054549),(583,262474421489161483201370275844),(584,140204444549345),(596,1585320400316006429),(601,4686036002953320726557),(602,4612172457767900258321),(603,33551491928950896100589612),(613,53332488470545),(624,126035128867289459990233148),(627,15101239501),(635,1032512118910716580204273639445),(636,1139547610023682263),(643,954848891298914397),(661,932352885542494341),(673,140204511453359),(681,140752589643989),(684,1187863),(696,14765695138),(700,138555176222816),(704,999919526551462030),(706,139104865665236),(712,1071983719068778662),(715,3984960646211441074212),(722,15101255878),(729,4686035996358532907030),(732,139102516428957),(733,1878069769794920477),(734,38387896242240905932324934),(737,572025878931275824),(750,572013784303648806),(753,138554371571884),(761,13134550210372348256297),(762,13503584176538181550126),(768,131407076245678),(771,1441205211233746973),(785,463918595878305799),(804,1720444883556851799),(808,792313664997628419433094709277),(811,8412417927876459175964),(813,1612358492500041798),(815,1139528367697264668),(832,7748194942240954539450896461873196),(834,1117016417478754461),(839,3468379744108309430294),(843,1148557009911390269),(855,1787976885251268612),(858,4612100396326377136148),(859,126033542186047456325828627),(860,1823994134176776196),(864,15385147558008749203476),(865,6490633543660572011995913267822624),(866,113811265822856),(867,1445714860993806384),(868,1117016417478811854),(870,15385147564608570490916),(871,1013431426018943109),(873,1044961022799651021),(875,3481873),(877,571986292955652116),(878,1531277205459083284),(880,140202431127709),(882,138554371571901),(885,140204713124072),(886,486445391383273513),(888,3318043),(889,1761416),(890,3514653),(891,17181909221),(901,136354543165644),(903,3547433),(905,2535563671855190644012429787316228),(906,1783483730447679532),(908,1819512527466643500),(912,14942340130748496445506),(918,3547445),(921,3137847),(924,3547447),(925,76775276074692850508800041),(926,1878069770868924493),(928,15385147559110341468186),(934,3547457),(936,3578947602616963858461),(937,85771571437601),(940,1441220602986995729),(945,1896082519909613618),(947,202326851526763),(948,4058770141607283441705),(953,562984041838805014),(956,69827377815605),(958,1720444883154100286),(961,71946615422696261560994911438455848964),(964,4612172457768705663008),(967,32040223973969267557703684),(973,1860055372158091323),(975,210015244755038),(976,15385147558008749203492),(982,3449189),(988,3449191),(989,3481959),(1001,33249445004553216239992870),(1002,3481969),(1007,4612176960270029594628),(1014,138548934582325),(1016,51177427936563469212387987541813526534),(1017,14698602646),(1018,136354073264332),(1026,927853683961716870),(1027,4612068853535994019869),(1034,138551150108828),(1035,563005482785480745),(1038,122060489285782),(1041,936835043887792261),(1045,1139536064413335652),(1049,11363649245956354228265),(1065,563017030140674077),(1071,140752589652175),(1073,68725651120160),(1075,222108462866476),(1078,13577290084191100542993),(1080,1396172512890789910),(1083,1148557008301686999),(1120,2213848007116409045024),(1123,175926021685289),(1125,140204713124024),(1126,1657384043480219689),(1133,981902929958592674),(1139,4686036001304657494064),(1154,1720444885033345118),(1160,138555176222760),(1174,14647034586384019038212),(1178,12618036870511105556559),(1180,1720444885033295959),(1183,1540282755446382614),(1188,279249567726436374),(1192,3383639),(1193,3383607),(1194,3416445),(1199,131401304367238),(1202,14130701413602044952646),(1210,3383679),(1214,208915598884909),(1217,16846069893),(1221,1711436585126035509),(1225,3468402264857574031380),(1233,3121461),(1237,3416405),(1242,3514721),(1243,3579091739246187642912),(1246,1860038328989302806),(1247,4612172453919945277469),(1249,12415565864),(1260,227053312294950),(1261,61151627840759840220136887035445510176),(1262,16644194441),(1265,262470492037476332793191841836),(1267,968383332164452484),(1268,14765711573),(1272,17114521810),(1275,127557107761288),(1276,3416373),(1285,3137857),(1290,125909182636167),(1292,3383655),(1295,1720444883154198590),(1299,170432825540630),(1300,38388006954236044078727216),(1304,116558367064148),(1311,14295867549),(1314,1228945),(1315,113260906021007),(1316,175925887311904),(1319,12349259921),(1320,136349979205769),(1323,3121463),(1326,1121512867863625780),(1329,3121473),(1331,2531625),(1332,3726512548007385571366),(1333,11843278096073809510408),(1341,1819524075560099884),(1347,38388006895683748747452445),(1348,3449129),(1349,37783433305411993916112928),(1351,169328817643556),(1352,15053020599039849799746),(1355,139102919516317),(1368,3514711),(1372,170432825565222),(1374,51509735027119074365772026651791638532),(1377,1540282755446382662),(1388,3468379744108309454855),(1394,170430141087763),(1405,9482747975546707083364),(1412,990895282651799685),(1425,140203706245310),(1437,15790975927630359339028),(1439,170432825565206),(1441,1507461),(1444,8560316187473632854087),(1445,16711983288),(1461,1711436586065633340),(1473,1400676115739484201),(1477,1153061709117513791),(1478,1445725306757038142),(1485,1711437685778513980),(1489,1076474674043977864),(1493,1720444885033402430),(1494,1130533264211607716),(1495,9445881505701738938530),(1497,202317321011248),(1502,136354743525417),(1506,6511279955996864778619897759793184),(1507,13208337187768711561257),(1508,13208337187768912887849),(1523,1711437685778587708),(1551,1878068121400131637),(1554,31434358922440823179313160),(1555,1148548762098712766),(1569,571990141582049302),(1577,127008694263955),(1581,127557107327109),(1585,127008492937366),(1614,140202431144134),(1618,17181712591),(1624,139104932864184),(1626,1507473),(1627,140204444491960),(1641,486445940870971409),(1644,1720444883556876350),(1645,33249297399069380650074144),(1648,309514329740872988338164072470),(1649,1761464),(1662,1945624866401779772),(1664,169328817643540),(1665,15089819494550180372486),(1666,68726255165481),(1675,15385147560759206117436),(1678,14765695109),(1679,123709958094993),(1681,1148545463832297679),(1682,17114521813),(1686,1228933),(1695,2576128491667288936085707345477676),(1702,15369674899),(1704,1153061706366836926),(1708,15385147558008279416877),(1718,175928370511889),(1722,12349145111),(1726,1841981044291584004),(1728,8560320698774472654984),(1738,14093884489946423287870),(1742,14906410421716219404320),(1750,119687567288493311217205314),(1763,15101255893),(1764,56494056017969720086977076164397555733),(1768,1842030525804879918),(1771,97318457409577),(1772,140200551743650),(1802,208915598762037),(1810,208915598770235),(1815,1387137825308483604),(1833,465527215438950560121555613528082893783062),(1843,1507351),(1871,1387164214124494893),(1882,8560325195776425787526),(1886,76170886956403917052772485),(1892,16644235396),(1893,140204377366732),(1903,138554371514540),(1915,1612345848116297775),(1921,1540340480276619349),(1934,139648111247486),(1935,15385147562959034818613),(1941,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3fc070c3351215 0x1c17e800300aa 0x1ccc00b40e78586 0x22fc48183191572) (w 0x240422d81bd01c2 0x81c67140178006 0x15e4256849b002e 0x5e048800701ce)) (q (w 0x140c2d2825d07c5 0x5e00b80918022 0x238a006c00d11bd 0x38600180ff13d2) (w 0x35c07089e911d9 0x1de447640e1801a 0x32c42bc89e905ee 0x3406b80e1040e))) (q (q (w 0x38607f890a801b 0xdc17e80031202 0x125442084b10af2 0x4fc13586da806f) (w 0x39e00180ff108a 0x245c2ec84790cdd 0x13e442f801d085a 0x248425885790d46)) (q (w 0xc073884d08ce 0x35e24a803701ae 0x1fb4258816d1085 0x81c10d8cb10af2) (w 0x5c006803701ae 0x23a2006c007092a 0x2a5c03b40179b8e 0x125400389070a06)))) (q (q (q (w 0x1a941b34037801a 0xdc33c8007120e 0x2ec08b4037801a 0x241c01b8931092a) (w 0xa3a01bc007001a 0x125400b80db01d6 0x3448380371092 0x34944744017800e)) (q (w 0x24c443b892f0962 0x241c01b8849002e 0x1e24a8007001a 0x72006c4150a51) (w 0xad42f140178fe6 0xde11882fb0ada 0x83203bc0790509 0x440d040bb8022))) (q (q (w 0x36e008821481af 0x236a073c011175d 0x4414340f18022 0x45e00885b881e7) (w 0x3762091c0110ae1 0x440d7412b8022 0x576008835a829b 0x29a0cfc01113cd)) (q (w 0x440a940a78022 0x68600882e682a7 0x3a03ac01100e9 0xf34046400f8022) (w 0x4d409d82cb0056 0x9843a286f50666 0xd42dd8b3b04de 0xbb44918863100e))))) (q (q (q (q (w 0xa344744011925e 0x244c3a2801313f2 0xbb40b780871492 0x16e02d891c811b) (w 0xcca09ac5db0255 0x1d3436087a1005a 0x218c29687a30f32 0xb5c67e402d85de)) (q (w 0x1b6a09dc31905de 0x247c1d78845027e 0x24846e388e30276 0xa4a09fc26b0006) (w 0xd2a0d2c64d0d3a 0x8ca0b0c1611346 0xb1c18341a780fa 0x6f42e5829f14d2))) (q (q (w 0x6be48b873b1706 0x10f40a683591b01 0x5364f882830c56 0x2c240a284890301) (w 0x3ec19d808f18b6 0x1fc2d48a4501ea 0x22c0268330811f 0x2074078404d8632)) (q (w 0x278c27183c108e6 0x287c3be852901d6 0x25d44da831f167e 0x10643a1874b12a6) (w 0x23c4148171026e 0xbac17082ed108a 0xc64480804d05be 0x2484471826b027e)))) (q (q (q (w 0x14001845b1232 0x2a3a026c01305fa 0x15b40c381f914ce 0x97400e83590bb2) (w 0x2a2045c5a9021e 0x43c12e801d019e 0xb7c2d480ff109a 0x146c353808b05da)) (q (w 0x4e4070408b8dee 0x8a045c08b0af2 0x1964353851b0122 0x1345a586f70116) (w 0x6ec2d4814d05fa 0x287c1d84023800e 0x7440883c10efa 0x116c087825d0532))) (q (q (w 0x4f44718319000a 0x91c3a88dd1108a 0x4fc18c82d91202 0x2484135891904f6) (w 0xbf4682891f031e 0x136001890d0006 0x22e38282e10475 0x23e13d80ff035d)) (q (w 0x8c17e804d0006 0x247a003c0070376 0xc4868d05034a 0xa7c1778afa809b) (w 0x8443a187050406 0x27c428a86270386 0x19e400180f9021e 0xbf402681bd0b32)))))) (q (q (q (q (q (w 0x1e0dd8023000e 0x14f429c86d30e15 0x13655889348047 0x2461b784f10b79) (w 0x1044f1820f01cd 0x10628d84e309d2 0x2a637083450371 0x452067c6c70671)) (q (w 0x10cc35b812708fe 0x7ec38c86ef0d72 0x9ec0de815481c3 0xafc0b989e281cf) (w 0x16542a0879b1dee 0x1eec11240f19432 0x166443887310e6a 0x1ad407280dd102e))) (q (q (w 0x1cc41fa40f58946 0x36b43c781831a2e 0x9ec25186b501ca 0x25a07dc4e909ca) (w 0x200c1b08ebd030e 0x173408186651d92 0x3ec06e80e50b42 0x205c35a891d1226)) (q (w 0x196449188d101ea 0x25e251800711f2 0xaec3c18643183d 0x37407287870efe) (w 0x24fc40b8d03036e 0x2b64347899301ea 0x3ee251842b04f6 0x162c2c6838312bd)))) (q (q (q (w 0x16842a28d23148e 0xc6413d80b68207 0x2dc08b8848816f 0x24bc2c280131226) (w 0x24c4275892311a2 0x66208ac00711f2 0xc04128829501de 0x2a1c40880d10e5a)) (q (w 0xc6408a82ef1272 0x23e449884eb04f6 0x277408240d1800e 0xe6c74f8866822b) (w 0x1c843a286af13f2 0x9ec0b786511b5a 0x1b0a093c4e909ca 0x414e413785e2))) (q (q (w 0xb5c4aa8d59062e 0x1f6c3e8870f0e5a 0x613d82ef04d6 0x94454781990711) (w 0x254c4fc83f5004a 0x9ec6ce87430e8a 0x12a4093413d85de 0x23043a58195136a)) (q (w 0x4fe176827b0672 0x49c39080df0501 0x13a427282ed04f6 0x354129891c824f) (w 0x61c06c802f805e 0x2a3c14b836b036a 0x1ce439684270c0e 0x49c25487a30e9a))))) (q (q (q (q (w 0x234409f825904ce 0x9ec00388f91246 0x48a09fc2ed0106 0xba0a2c527092a) (w 0x6d41948259030e 0xce45478e9f06d6 0x1cb421389510c0e 0x1e8c3cb874d0e72)) (q (w 0x1c47c892311a2 0x514176808304f6 0xbe0098913027e 0x4cc05a804300d1) (w 0xa5c29480d90162 0x6544fc86d7136a 0x23043a287490e96 0x9ec13784190672))) (q (q (w 0x35445d1404385da 0x1dcc1af83110d32 0x3b2c3fa80eb1d92 0x1b84160892f0d56) (w 0xbc4248117147e 0xbe068851b0106 0x34144248117125d 0x4c489802f011a)) (q (w 0x219c3218852805f 0x14aa034c72113c6 0xb043fa8ec906be 0x20b44248a3f0dc2) (w 0x344017817102de 0xce4531829c805f 0x1d14361408d85de 0xb4118841707be)))) (q (q (q (w 0x23413084e51226 0x34c072886309d2 0xbc47480290946 0x2344491800711f2) (w 0x1d143cc8136805b 0x234130802d1e3e 0x248c46884e509d2 0x128c43180d301ca)) (q (w 0x23e401788e90052 0x1abc38a402d800e 0x26dc670864304c2 0x232058c8631516) (w 0x2c4274802d04d6 0xbbc49188d110c6 0xa425180d301ca 0xbc474800711f2))) (q (q (w 0x1dc7648a44805b 0x1e6c11b8040811b 0xd3c2a78551123a 0x1eb4547844701e2) (w 0x1ff439684270902 0x1f4413988030fee 0x248c4688f1f0b8e 0x128c177842b01a2)) (q (w 0x146c35588e90052 0x13a4272802f0b0a 0xb4290800711f2 0x2c60758a4e8083) (w 0x244c0468197012e 0x23a401482ef0082 0x5c4416807f11f2 0x1c0178585005a))))))) (q (q (q (q (q (q (w 0x5c4046882c8083 0x1c0178585005a 0x15cc3208762811b 0xb3421382651522) (w 0x149440187fd01de 0x9cc49f8ac3059e 0x3c7c2e3877f0f32 0x374177842b04f6)) (q (w 0xa425180d301ca 0x65c05880fa812f 0x10404b8913011a 0xa4177892311a2) (w 0x1c47c802f11d2 0xb60168171105a 0x154c65281850fe9 0x1062638122805f))) (q (q (w 0xb4483802f0d4a 0x23a40b08028805f 0x1c47c8931005e 0x3b24160402f9092) (w 0xe9204bcd1d011b 0x20b41af86c503d6 0xb0408683b91d92 0x14cc4c588030e9a)) (q (w 0x171c04b84950d92 0x20c09780591226 0x241c42481db125e 0x69a04bc02d005e) (w 0x5ac489882d0462 0xd400885c7069a 0x23a407184b1137e 0xbc0ed892f012e)))) (q (q (q (w 0x9ec01689071092 0xbe76481048023 0xba01ac80305a5 0xb448388e90722) (w 0x2403b808c805f 0x23e40088083005e 0x295c5134077800e 0x126c729409797ce)) (q (w 0x7b4069877f095a 0x394a058c0290856 0x255439e8ab10296 0xa421587310e6e) (w 0x52412080aa816b 0x347c3fa88050b02 0xb4483817f0016 0x119406a80508017))) (q (q (w 0x1fdc39689511d3e 0x31c4c583e91006 0xac4188800b092a 0x2c406e80b50566) (w 0x24215892311a2 0x1424764802101ee 0xb0407580971262 0xbbc03b89130b8e)) (q (w 0x44041802f0052 0x241c13d800711f2 0x71401b400b805a 0x4611883610346) (w 0x2eaa016c0c70131 0x232017c3311416 0x2e00581971686 0xde03e82070219))))) (q (q (q (q (w 0x33a028c00702ed 0x105c2e480c904b2 0x49c103821d0106 0x245c04782ed0b2a) (w 0x24ac47681b30026 0x1401484eb1242 0x2dc48640778006 0x246418789210026)) (q (w 0x2c0018005000e 0xde01b883080fb 0x3fc047801311d9 0x1f448f408d8006) (w 0x2ba03ec00b0006 0x25e2f38319171a 0xdc0098043122d 0x2c176809711da))) (q (q (w 0xa403e808d000a 0x5bc028800b00ee 0x8743758910806f 0x24340de81f68087) (w 0x1a7437586f70ece 0x245203bc27b0006 0x1dc1f9807d8026 0x1d244a98a890faa)) (q (w 0x21c52487430e8e 0xbb4003800b0086 0xde028803702de 0x82203bc0131219) (w 0xbf40054087843a 0x16642478bc6811b 0x17342da800300ee 0x238c0338052812f)))) (q (q (q (w 0xa4430b8641012e 0x25543d0866305d2 0x1d0c3a289531432 0x201c06c80df0b6a) (w 0xb446828a4910c6 0x1417c826b067a 0xdc255808d0006 0xde0b7800b00a2)) (q (w 0x81c4268d750601 0x1c41f80430106 0x1a5c53440438016 0x10c0de808f0dda) (w 0x212c41e80131086 0x2114003883f0052 0x10e13d800b0006 0x26ac21584f7088d))) (q (q (w 0x34043a28507107a 0xa8452485a90026 0x10c17782fd0cae 0xc4228007107e) (w 0x14e01b800b108e 0x4c41e855901e9 0x10c17782fd0cae 0xdc42280530ea6)) (q (w 0x1c109800b0006 0x10e2788440806f 0x4ec08f812d0965 0x19e050800a80a7) (w 0x29a40ac82a31055 0xc3c13d81bd01fe 0xc003806703ae 0x2c01b851b0af2)))))) (q (q (q (q (q (w 0x1de448b406785da 0x5b403b8059011f 0xbe401b80030922 0x25e033800b043a) (w 0x81c65b81611241 0x3c7204cc00311c6 0x81c041810b0022 0x87424886590ef2)) (q (w 0x1a8404340118132 0x264008808f010f 0xdc005809702da 0x4ba008c06705f2) (w 0x341403b808f0d42 0xdc02c800b0006 0x248202cc01100ce 0xa32029c91900a6))) (q (q (w 0x23b449580978542 0x25a029c0530ef2 0x1bdc470890d121e 0x341402880530d42) (w 0xdc02c800b0006 0x197a008c01100ce 0x1c28d857903ae 0x14600880370016)) (q (w 0x21143bc80871099 0xdc028800b0006 0x124405c40538022 0x14402986570b52) (w 0xc01b8011108a 0x18ac1de40118016 0xde1ae83a508a6 0xc6451387331b29)))) (q (q (q (w 0x46a028c5e704f6 0x45c00840539a3a 0x20cc74f808a80b3 0x63c13d82a103f2) (w 0x16448f892700fa 0x2c0bb8003011a 0x232c0ac4059800e 0x23ac001830f00a2)) (q (w 0x81c00381770052 0x2c1038e670016 0x20ac09a808080a3 0x193434e81f50906) (w 0x14407f82a102b2 0x23ac18788df11ca 0xa4008800300b2 0x146003800b02ee))) (q (q (w 0x56202cc1d70029 0x16405080ff0286 0x14428d801500aa 0x440058003000e) (w 0x3ad41be8304802b 0x35340ce80370742 0xde10e800306ba 0x1400f87210279)) (q (w 0x664347405185de 0xe04125405595b2 0x1440b8882700fe 0x28fc11f890f003a) (w 0x110c00881250026 0x139404680151a0a 0x1c0bb821309d2 0x10cc0b4880280b3))))) (q (q (q (q (w 0x2a3c0c68055053a 0xfa424a802504a2 0x243c00e81230542 0x6f40098a3f047e) (w 0x110c008812504f6 0x1dc13582ef000a 0xc04680151a0a 0x16400381770016)) (q (w 0xdc248808e80b3 0x19640088007043a 0xbbc02c816d00ee 0xde0058003002a) (w 0xdc0298143011d 0xc177816d00ee 0x164264800b002a 0x89439840378022))) (q (q (w 0x940b48abd0f7e 0x9ec0de82a10c46 0x3742158d0505de 0x14e25180d301ca) (w 0x3cac69f836f0b79 0x16631f842b095a 0x81c0838b431461 0x173400088cc80cf)) (q (w 0x144100851f0a42 0x1417784e509d2 0xdcc073400184d6 0x10cc52280e901d6) (w 0x40f880551042 0x940de859904f6 0xa84547818d04a2 0x238c03382ef11ca)))) (q (q (q (w 0x44092800b0006 0x1c0bb8015006e 0x1e0c0c180348003 0xc4c18b83f5059e) (w 0x92413d87310f32 0x37407285a907be 0x9ac68280d3121a 0xbbc001891905fa)) (q (w 0x1f7a012c4a3000a 0x9cc0a587bd009a 0xbbc4aa82251a2e 0x2ecc02940358856) (w 0x37407280350fa2 0x9ac682859901a6 0x42518025011a 0x1c002821302ee))) (q (q (w 0x23b2000c0150016 0x238a012c8e10612 0xe5201ac0030ef2 0x374072802f01de) (w 0x47c18c8c43095a 0xbbc00189190276 0x123c4b2402f84d6 0x9fc69f8681031a)) (q (w 0xa5c717829b0c3e 0x179c2cc863f007a 0x9ac47383150636 0x34fc3a0404d85de) (w 0x44c2e687b7009a 0xdcc37887690aee 0x187c13f87f114f6 0x179c2cc82971c5e)))))))) (q (q (q (q (q (q (q (w 0x9ac47383150636 0x11201ec2ef007a 0x1c4c0c4897d12aa 0x14256809100b2) (w 0xc6c2cc842b0c7e 0xbbc13588e7062a 0x90a022c0e501ba 0x1f5448286490086)) (q (w 0x10e3fb87ff12ea 0x2e6c70a80450079 0x239c18d83150086 0x9ac1778035005e) (w 0x17a42be402f800a 0xa7201ac48f0402 0x52c01a83a7095a 0x3740b487bf1006))) (q (q (w 0x113c14a8251031a 0x166413d81bd0542 0x940a189211256 0x34140028177005e) (w 0x1c177808d04d6 0x44092800b0006 0x60008037002a 0x1b2003c4e5028d)) (q (w 0x314c0ad400b8846 0x3e408780168023 0x159a00ac37f13ee 0x40394017844e) (w 0xbe000809e804b 0xd600086a70589 0xde19d807903a5 0x2ea01ec0011385)))) (q (q (q (w 0x6ac0e380db0112 0x403780c902f2 0x5e40e480da8087 0xcec01b80790556) (w 0x10e000809f0086 0x5dc022c03d19c5 0x407c8238809b 0x1d0c30d89d880a3)) (q (w 0x5bc17a88530666 0x1560b7884480a7 0x18fc0ba83b51239 0x327404240598cf2) (w 0x24740e0805706fe 0x1454087832680af 0x16449880570ade 0x428d82170d56))) (q (q (w 0x6f42cc820480b3 0x2474033c5e7076a 0x12a036c67902ea 0x21243a187cf02de) (w 0x145407c80510422 0x24c402b864d0b32 0x152402c865900da 0x12e47c8923009a)) (q (w 0x13601484a304d9 0x218c18b841300d1 0x1460b78053019a 0x5a029c2d50241) (w 0x504064822303aa 0x3b409840178002 0x3dc00b812b04ee 0x914029803700be))))) (q (q (q (q (w 0x8c404180c902f2 0x270c0008141013e 0x1aac474804d1262 0x146c009845b0b0a) (w 0x372436e40178002 0x1c1427189ab137a 0x4ac76480a70e0e 0x61c0b2817b03f2)) (q (w 0xa4251842b024a 0x40de801311d2 0x132c5c58cda80a7 0x15e31481710832) (w 0x574005807509b1 0x29402b882d001e 0x428d801301ae 0xb7c4aa814a80b3))) (q (q (w 0xc4c0528799096e 0x14b44318cdb0b9a 0x106466984cb00ae 0x15e00084a302e2) (w 0x1d47648ecb014d 0x3c051800b1046 0x7f41918057105a 0x116c2c2805300b2)) (q (w 0x23a401484a304d6 0x3b7a029c0010026 0x1642b3856903fa 0x162202bc51b0d56) (w 0x17e427189511e06 0x784079823d0e0a 0x3b2402b818702ca 0x16840d082a7036a)))) (q (q (q (w 0x128c029891d0a8a 0x161435588e90052 0x9ac28d801308b6 0x6dc03440538002) (w 0x7c003841300a2 0x5bc17a80cd10c6 0x474117400784d6 0x15a41ee80850bc6)) (q (w 0xe1c0af401f8ace 0x3cc095824f039a 0xa9c764801f02ca 0x24742a281a11a46) (w 0x161402985930b32 0x2124000801308b6 0x1344988017000e 0x23a449180290946))) (q (q (w 0x5e02580050026 0x5c00fc00102ad 0x12e000806a802f 0x292026c02902ed) (w 0x405640518002 0x15e00081e680a7 0x5ea02cc00102c9 0x452e405f8002)) (q (w 0x1ae00080d680d3 0x36a039c0010359 0x416240778002 0x1f6000824c80f3) (w 0xa92040c00101e5 0x415340858002 0x22600082bc810f 0xa2a045c0010591)))))) (q (q (q (q (q (w 0x410b408d8002 0xc60008030811f 0x502048c00106c9 0x406040978002) (w 0x27e00082aa8133 0x182050c00102a5 0x401d40618002 0x1d600080748077)) (q (w 0x3a051c00105c5 0x285401b40018002 0x25c01e802f0462 0xbe00f8906801f) (w 0xe2a01bc12b02c5 0x1b9402840978096 0xd84043856d0c5a 0x140c048817f00be))) (q (q (w 0xbe00b802e8123 0xbc33c8011001e 0xbc09c806c801f 0x24ba036c08f001e) (w 0x16a404840a58af2 0xcbc32c891d108a 0x18fc1da801305ee 0xbc007826b00da)) (q (w 0x3e01786790022 0xbda008c03d0395 0x8a033c01300ce 0x15142d08ca50d0a) (w 0x19e4352891d1092 0xed4135832f0cb2 0x44033804d0c7e 0x3e04b802f001e)))) (q (q (q (w 0xd0c2b5862b13e1 0xcec02f8361007e 0xe7c0f98a1513ba 0x5c483800f1262) (w 0xec01b402391f2 0xbe23d80570232 0x2eb42a181e30039 0xfc04a83430102)) (q (w 0x284080805f06c2 0xe2c0bf802f07a2 0xee201bc56f0a12 0x414416806314d6) (w 0xa41e8826b148a 0x309c36286008077 0x2054095809d1bae 0x15ac3168051045a))) (q (q (w 0xd8401f834307b2 0x142401d805f00f6 0x6f42cc80371092 0xba01bc0090ade) (w 0x1684043850907a2 0x1642b3402f8a8a 0x12d40b385c50256 0x16842a2882d0206)) (q (w 0x12c41e88a450a12 0x1684043802f1092 0xa401b891d0a8a 0x8c13588e91262) (w 0x4c00b800f120e 0x1d0a007c01f0022 0x9ac19b830d05ba 0x24741bf804e8027))))) (q (q (q (q (w 0x244c02281110136 0x5e00789070072 0x165404180151239 0x244c00b8593177a) (w 0xcea00ac8f9001e 0xea200bc08b013e 0x338a00fc5e7037a 0x5dc00a80238096)) (q (w 0xbe0078912802b 0xc6441685590b65 0x6c201bc4eb0092 0x1154317808d00e6) (w 0x20b201dc00f1a3a 0x20343ea82b7196a 0x13ac2ca85e719b2 0x264764403f8632))) (q (q (w 0xfc48e82530086 0x1aa401780830212 0x54047803d0cf2 0x21240b7809a807f) (w 0xbc01f833f0b36 0x1aa400a84eb011e 0x5401488e90cf2 0x5c037810c807f)) (q (w 0x171c18c844b05be 0x54275802f007a 0xdc00a4017807e 0xaba00bc017007e) (w 0xc486804b02fa 0x15404d402f801e 0xba01bc59b0222 0xbf400b402f89d6)))) (q (q (q (w 0x22401b802e807f 0xc00a84eb011e 0xbe007803f002e 0x19643538079002d) (w 0x196a017c679005e 0x5e43dc80991692 0x336404181b51016 0x238427583190bba)) (q (w 0x13417b821d040e 0xbc00a845b002e 0x13417b817d001e 0xbc00a84eb08b6) (w 0xbc32c8034805f 0x5200bc679002e 0x6c200ac0170166 0x53c05180510452))) (q (q (w 0x5200bc62f001e 0x2ef400f817700b6 0xbe007838b007a 0xde007801f1219) (w 0x8e017802302ed 0xda00fc01f05ed 0x244c001890d0b32 0xde008802f801e)) (q (w 0x6a201ec0410029 0xbd442484c9002e 0xf405285c305be 0x9ac00a80370a36) (w 0x34fa00ac0970022 0xd4c404879f0196 0x9c417985ef0bda 0xc6408885c31452))))))) (q (q (q (q (q (q (w 0x10ac31f85c70792 0xbc2cd801f0052 0x8c00a801104d6 0xd5c00c4015800a) (w 0x5e0a8845508b2 0x662ea82f3085d 0x24c4040806b0059 0x9419d401f802a)) (q (w 0x8e696810500e2 0x452016c0650d71 0x32012c0eb004a 0x198c32089e309d2) (w 0x25544da85d305d2 0x9a43a2874b096a 0x5bc13182f50eb2 0x23a2006c0110956))) (q (q (w 0x19ac01a402f8062 0x12c01d805300f2 0x24c400880150366 0xa241e84035802a) (w 0x260c05081de806f 0x8c18283d10a2e 0x794013802c8047 0x1c3c12d8ae503f2)) (q (w 0x6f4135874d0e72 0xdc52240278022 0x150c03b402d80fe 0x9c3d187db13b6) (w 0x5bc016882d0832 0x24740f781171092 0x19344918bbd04d6 0x9e0078011002e)))) (q (q (q (w 0x10641888bc51ad9 0x20b43a9869b00ee 0xcc28b81170a86 0x193400b80270bee) (w 0x3c0088bbd04d6 0x14413c82b2802f 0x1f6c16f80250e72 0x3443680cf1092)) (q (w 0xb4416841902e2 0x1f4c2cb85eb030e 0x24740f78541037a 0x171c4918bbd04d6) (w 0x3600780111226 0xc2a011c0230245 0x8c42484ab02de 0x5c04785c7001a))) (q (q (w 0x440bb82131226 0x34940028097001e 0xc4864005806a 0x445de859b0b32) (w 0x1a41c54003801e 0x24c2002c00511d2 0x23a006c015012e 0xc7200bc00f091a)) (q (w 0xbd400d8745005a 0x2a4489884903de 0x15bc6e380030062 0x3400b800f0022) (w 0xcc4164023800a 0xbd400d87450772 0x244c424891d003a 0x31401884e70152))))) (q (q (q (q (w 0x5c011800f0006 0x23b2006c005001a 0x54002800d005e 0x3600a8930800b) (w 0xc443e7822b056d 0x2fc00982a9105a 0x318c1b6819f123a 0x3e41bb80fd0c4e)) (q (w 0x23e401c851513e2 0x241c0018011001a 0x41452881628027 0x214156801c802f) (w 0x1f4c0c385e500ea 0x244c2a081bd0b2e 0x44000800b00fe 0x88405e401b801e))) (q (q (w 0x7403a80930186 0x2c00d891d0066 0x2124416807f0002 0x9ac2e3800719a6) (w 0x244c46889230d56 0x4c01484a30012 0x14008800d120e 0x1bca000c003001e)) (q (w 0x34000839f13ba 0xd4c3ea83ee800f 0x25243a28749036e 0xc0ff8019066e) (w 0x4400285c704d6 0x7944968bc88013 0x1cc438387b715ca 0x62c0c883530e2a)))) (q (q (q (w 0x1f4c2f585e90b2e 0xc2e38541037a 0x1fda005c0050022 0x15040058e250f36) (w 0x442e3826b0856 0x6dc1a9400b800a 0x4ac031820f184a 0x5c0828e2507de)) (q (w 0x1d2407589550faa 0x248c19b80090e8a 0x171c135800311a2 0x3c00280111226) (w 0x4e36783988013 0x66c1a987d10251 0xb7c179801307d2 0x5400280110006))) (q (q (w 0x1e2416d80ce8033 0x5c07b8ec90032 0x241888313062e 0x9ac00188d11246) (w 0x14240bf89130b8e 0x1642004c00f0022 0x73c03e837b0bee 0x82c1918119003e)) (q (w 0x44284801708f6 0x204030869a802f 0x6400982350bee 0x1b32009c50905be) (w 0x1d0c3a289530326 0x660088003118e 0x382009c2e50025 0x111430d80b507ea)))))) (q (q (q (w 0x25542708b6b0cca 0x1400885c70006 0x1f440f4401b802a 0x171c13580030036) (w 0x6418b83130016 0xdec02e40198022 0x17e45918345003a 0x4c00c820f0102)) (q (w 0x3dc76480210142 0x5fc004801701d6 0x2344005891d0a36 0x3c28489231226) (w 0xac0238d7c8013 0x97c2f987cd03c2 0x66c2fa818b043e 0x4a41f78313062e))) (q (q (w 0x1c3c3d687d5118e 0x200c3fe87ff0e9a 0xbd425884b50cca 0x9ac00180091092) (w 0x23e4026800b0b8e 0x44491891311a2 0x1c0078005002a 0x4b8001001a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h12 h27 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h80 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1988 101),(R Z2855 u120 120)⟩,⟨⟨(R u100 Z186 100),Z4015,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2296 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z599 76),Z4134,(R u76 Z599 76),(R u76 Z599 76)⟩,Z1536,Z2414,Z3500⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1800 100),Z2626,Z3719⟩⟩,⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R u85 Z1103 85),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z331 79),Z4037,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1336 u122 122),Z2340,Z3296⟩,⟨⟨(R u79 Z660 79),Z4153,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u79 Z1595 79),Z2444,Z3540⟩,⟨Z924,(R (R u100 Z1868 100) u108 108),(R u100 Z2676 100),Z3763⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,(R u21 Z1144 21),Z2112,(R u57 Z3111 57)⟩,⟨⟨(R Z404 u80 80),Z4086,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1442 u91 91) u96 96),Z2362,Z3331⟩,⟨Z707,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57),Z3613⟩,⟨(R u27 Z954 27),Z1905,(R u101 (R u85 Z2745 85) 101),Z3800⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2191 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z477,Z4116,Z477,Z477⟩,(R u32 Z1501 32),Z2381,Z3412⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1754 100),Z2579,Z3661⟩,⟨(R Z1011 u28 28),(R u101 Z1939 101),(R Z2802 u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u56 Z2871 56)⟩,⟨⟨(R Z268 u5 5),Z4021,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1282 u91 91),(R u101 Z2311 101),Z3240⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4139,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,Z1546,(R u79 Z2418 79),Z3510⟩,⟨Z894,Z1810,(R Z2641 u123 123),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),Z2064,(R u121 Z2941 121)⟩,⟨⟨(R u79 Z346 79),Z4042,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1340 u74 74) u122 122),Z2344,(R (R Z3315 u96 96) u120 120)⟩,⟨⟨Z678,Z4159,Z678,Z678⟩,(R u32 Z1609 32),(R Z2459 u64 64),Z3568⟩,⟨Z928,(R u37 Z1875 37),(R u100 Z2687 100),Z3775⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3958 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),(R (R Z2140 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z411 1),Z4090,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1456 21),Z2368,Z3341⟩,⟨(R (R Z720 u74 74) u80 80),(R u101 (R u65 Z1703 65) 101),Z2541,Z3617⟩,⟨Z969,(R u37 Z1910 37),(R u56 Z2765 56),Z3821⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4000,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R u32 Z1199 32),(R Z2196 u59 59),Z3199⟩,⟨⟨(R Z481 u12 12),(R Z4121 u60 60),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1510,Z2387,Z3428⟩,⟨(R u79 Z776 79),Z1758,(R Z2591 u122 122),Z3668⟩,⟨Z1020,Z1958,(R u56 Z2812 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1077 21),Z2011,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,Z1296,(R u101 Z2322 101),Z3257⟩,⟨⟨Z628,Z4143,Z628,Z628⟩,Z1553,Z2425,Z3517⟩,⟨Z899,(R u100 Z1848 100),(R Z2646 u123 123),Z3747⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3917,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z377,(R Z4047 u60 60),Z377,Z377⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2348,Z3319⟩,⟨⟨Z687,(R Z4166 u60 60),Z687,Z687⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2469,Z3574⟩,⟨Z932,(R u37 (R Z1888 u5 5) 37),(R Z2695 u120 120),Z3782⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3982,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2148,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z447 65),(R Z4097 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1470,Z2372,Z3372⟩,⟨(R u79 Z761 79),Z1732,Z2557,Z3632⟩,⟨(R Z984 u91 91),Z1931,(R u56 Z2769 56),Z3827⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4004,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1214,(R (R Z2220 u108 108) u123 123),(R Z3206 u122 122)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4125,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u32 Z1514 32),Z2399,Z3447⟩,⟨(R u32 Z797 32),Z1784,Z2604,Z3707⟩,⟨Z1039,(R u37 Z1969 37),Z2823,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨Z293,(R Z4031 u60 60),Z293,Z293⟩,(R (R Z1312 u28 28) u58 58),Z2332,(R Z3262 u123 123)⟩,⟨⟨(R u79 Z645 79),Z4148,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u32 (R u27 Z1560 27) 32),Z2429,Z3524⟩,⟨Z908,(R u100 Z1863 100),(R u56 Z2654 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1131 21),(R u121 Z2100 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z386,Z4082,Z386,Z386⟩,(R u76 Z1434 76),Z2356,Z3325⟩,⟨Z696,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2484 u80 80) u108 108),Z3579⟩,⟨Z943,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R (R (R Z2169 u74 74) u108 108) u122 122),Z3158⟩,⟨⟨Z465,Z4101,Z465,Z465⟩,(R u85 Z1490 85),Z2376,Z3399⟩,⟨(R u79 Z766 79),(R u100 Z1750 100),(R Z2565 u58 58),Z3644⟩,⟨Z992,(R u101 Z1935 101),Z2796,Z3831⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4011 u60 60),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1235,(R u37 Z2278 37),Z3211⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4130 u60 60),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,Z1519,Z2409,Z3470⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),(R Z2616 u59 59),Z3713⟩,⟨(R u21 Z1046 21),Z1983,Z2850,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u101 Z1995 101),(R Z2856 u120 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4016,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 (R u27 Z1251 27) 57),Z2299,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z4135,(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,Z1543,(R u79 Z2415 79),Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1801 100),Z2630,Z3721⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1104 85),(R u100 Z2050 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4039,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1337 u74 74) u122 122),Z2341,Z3302⟩,⟨⟨(R Z669 u69 69),(R Z4156 u60 60),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u79 Z1599 79),Z2450,Z3563⟩,⟨Z925,(R (R u100 Z1869 100) u108 108),(R u100 Z2681 100),Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3953,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1154,Z2117,(R u57 Z3112 57)⟩,⟨⟨(R Z405 u80 80),Z4087,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1447,Z2365,Z3333⟩,⟨Z717,(R u37 (R u1 Z1678 1) 37),Z2511,Z3614⟩,⟨(R u27 Z956 27),(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3810⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,(R u32 Z1193 32),(R (R Z2193 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z478,Z4117,Z478,Z478⟩,(R u32 Z1503 32),Z2382,Z3418⟩,⟨(R (R u79 Z773 79) u80 80),Z1755,Z2583,Z3663⟩,⟨(R Z1013 u28 28),(R u101 Z1940 101),(R Z2803 u120 120),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3883,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u56 Z2875 56)⟩,⟨⟨(R Z269 u5 5),Z4023,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1288,(R u101 Z2316 101),Z3245⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4140,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,(R Z1547 u96 96),Z2420,Z3512⟩,⟨Z896,Z1811,(R Z2642 u123 123),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3913,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1109 85),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u27 Z1355 27),Z2345,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z683,Z4160,Z683,Z683⟩,(R u32 Z1614 32),(R (R Z2460 u44 44) u64 64),Z3569⟩,⟨Z929,(R u37 Z1878 37),Z2688,Z3776⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),Z3129⟩,⟨⟨Z429,Z4091,Z429,Z429⟩,(R u21 Z1461 21),Z2369,Z3351⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1704 65) 101),Z2547,Z3618⟩,⟨Z972,(R u37 Z1911 37),(R u56 Z2766 56),Z3823⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4001,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u56 (R u32 Z1200 32) 56),Z2214,Z3200⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R u32 Z1511 32),Z2388,Z3441⟩,⟨(R u32 Z791 32),Z1763,(R Z2592 u122 122),Z3670⟩,⟨Z1033,(R u37 Z1959 37),(R u56 Z2813 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),(R u56 Z2019 56),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z288,Z4027,Z288,Z288⟩,Z1305,Z2325,(R Z3258 u123 123)⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4145 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u32 (R u27 Z1554 27) 32),(R u79 Z2426 79),Z3519⟩,⟨Z901,(R u100 Z1851 100),Z2647,Z3752⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3942,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u57 Z2080 57),Z3096⟩,⟨⟨Z378,Z4048,Z378,Z378⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2349,Z3321⟩,⟨⟨Z689,Z4167,Z689,Z689⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2475,Z3575⟩,⟨Z933,(R u101 Z1889 101),Z2700,Z3783⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3983,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1169 85),(R (R Z2164 u108 108) u122 122),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z449 65),(R Z4098 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1475 85),Z2373,Z3378⟩,⟨(R u79 Z762 79),(R Z1734 u36 36),Z2560,Z3635⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),Z2770,Z3828⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4006,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1220,(R (R Z2221 u108 108) u123 123),(R Z3207 u122 122)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4126,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R u32 Z1515 32),(R Z2404 u15 15),Z3454⟩,⟨(R (R Z799 u12 12) u15 15),Z1785,Z2610,Z3708⟩,⟨Z1040,(R u37 Z1970 37),Z2824,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R u100 Z2042 100),(R u57 Z2925 57)⟩,⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1314 u28 28) u58 58),Z2335,(R Z3263 u123 123)⟩,⟨⟨(R u79 Z647 79),Z4149,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 Z1562 32),Z2435,Z3525⟩,⟨Z920,(R (R u100 Z1865 100) u108 108),(R u56 Z2660 56),Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3948,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z400 u80 80),Z4083,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1435,Z2358,Z3326⟩,⟨Z697,Z1659,(R (R Z2486 u80 80) u108 108),Z3589⟩,⟨(R u27 Z944 27),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3991,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1187 32),Z2170,Z3167⟩,⟨⟨Z466,Z4102,Z466,Z466⟩,(R u85 Z1493 85),Z2377,Z3403⟩,⟨(R u79 Z767 79),(R u100 Z1751 100),(R Z2567 u58 58),Z3645⟩,⟨Z993,(R u101 Z1936 101),Z2797,Z3832⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4012 u60 60),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u57 (R u27 Z1239 27) 57),(R u37 Z2281 37),Z3225⟩,⟨⟨(R u76 Z547 76),Z4131,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1525,Z2411,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),(R Z2618 u59 59),Z3715⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),Z2851,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1065 85),(R u101 Z1996 101),(R u56 Z2863 56)⟩,⟨⟨Z247,Z4017,Z247,Z247⟩,(R u121 Z1268 121),(R u101 Z2304 101),(R Z3237 u59 59)⟩,⟨⟨(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),Z4136,(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u74 74) 76) u80 80) u108 108)⟩,Z1544,Z2416,Z3508⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2636,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z335 79),Z4040,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1338 u74 74) u122 122),Z2342,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z671,(R Z4157 u60 60),Z671,Z671⟩,(R (R Z1601 u91 91) u96 96),(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨Z926,(R (R u100 Z1870 100) u108 108),Z2682,Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3954,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),Z2135,(R u57 Z3117 57)⟩,⟨⟨Z406,Z4088,Z406,Z406⟩,(R u21 Z1449 21),Z2366,Z3337⟩,⟨(R (R Z718 u74 74) u80 80),(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3615⟩,⟨Z959,(R u37 Z1907 37),Z2753,Z3816⟩⟩,⟨⟨⟨Z147,Z3998,Z147,Z147⟩,Z1194,(R (R Z2194 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z479,Z4118,Z479,Z479⟩,(R u32 Z1504 32),Z2383,Z3425⟩,⟨(R (R u79 Z774 79) u80 80),Z1756,(R Z2588 u122 122),Z3665⟩,⟨(R Z1014 u28 28),(R u101 Z1941 101),Z2806,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1293,(R u101 Z2317 101),Z3246⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),Z4141,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u108 108)⟩,(R Z1548 u96 96),(R u79 Z2421 79),Z3514⟩,⟨Z897,Z1817,(R Z2644 u123 123),Z3742⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3915 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,(R u27 Z1358 27),Z2346,Z3317⟩,⟨⟨Z684,Z4161,Z684,Z684⟩,(R u32 Z1620 32),(R (R Z2461 u44 44) u64 64),Z3570⟩,⟨Z930,(R u37 Z1879 37),(R u100 Z2689 100),Z3778⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1462 21),Z2370,Z3357⟩,⟨(R Z722 u74 74),Z1712,Z2548,Z3619⟩,⟨Z981,(R u37 Z1912 37),(R u56 Z2767 56),Z3825⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4002,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u56 Z1201 56),(R (R Z2217 u108 108) u123 123),Z3204⟩,⟨⟨(R u27 Z528 27),Z4123,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u32 Z1512 32),Z2390,Z3445⟩,⟨Z792,Z1765,(R Z2593 u122 122),Z3675⟩,⟨Z1037,(R u37 Z1960 37),(R u56 Z2814 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1079 21),Z2020,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z290,Z4028,Z290,Z290⟩,(R (R Z1310 u28 28) u58 58),Z2329,(R Z3259 u123 123)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4146,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u32 Z1557 32),(R u79 Z2427 79),Z3521⟩,⟨Z903,(R u100 Z1857 100),(R u56 Z2648 56),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3943,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u121 Z2093 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z379,Z4049,Z379,Z379⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2351,Z3322⟩,⟨Z694,(R (R u32 Z1630 32) u64 64),(R Z2482 u108 108),Z3577⟩,⟨Z936,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3984,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1170 85),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z450 65),Z4099,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1481 85),Z2374,Z3385⟩,⟨(R u79 Z763 79),(R Z1735 u36 36),(R Z2562 u58 58),Z3637⟩,⟨Z989,(R u101 Z1933 101),Z2771,Z3829⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4007,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1230 u96 96) u120 120),(R Z2222 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R u76 Z542 76),Z4127,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u32 Z1516 32),(R Z2406 u15 15),Z3456⟩,⟨Z830,(R Z1787 u36 36),Z2613,Z3710⟩,⟨Z1041,(R u37 Z1971 37),Z2832,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u100 Z2044 100),(R u57 Z2926 57)⟩,⟨⟨(R Z297 u69 69),Z4033,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1319,Z2336,Z3291⟩,⟨⟨(R u79 Z648 79),(R Z4151 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u27 Z1566 27),Z2437,Z3531⟩,⟨Z922,(R (R u100 Z1866 100) u108 108),(R (R Z2671 u36 36) u60 60),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),(R u121 Z2106 121),Z3105⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u76 Z1436 76),Z2359,Z3327⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),(R (R Z2487 u80 80) u108 108),Z3591⟩,⟨(R u27 Z945 27),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,Z2185,Z3168⟩,⟨⟨Z469,Z4114,Z469,Z469⟩,Z1496,Z2378,Z3408⟩,⟨(R u79 Z769 79),(R u100 Z1752 100),Z2568,Z3649⟩,⟨Z995,(R u101 Z1937 101),Z2798,Z3833⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4013,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u57 Z1242 57),(R u37 Z2284 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4132,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1532,(R u79 Z2412 79),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1798 100),(R Z2619 u59 59),Z3716⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),Z2852,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u56 Z2869 56)⟩,⟨⟨Z264,Z4020,Z264,Z264⟩,(R u121 Z1271 121),(R u101 Z2310 101),Z3239⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R Z4138 u60 60),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u108 108)⟩,Z1545,(R u79 Z2417 79),Z3509⟩,⟨Z883,Z1809,Z2639,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R Z2061 u120 120),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z343 79),Z4041,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1339 u74 74) u122 122),Z2343,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z675,Z4158,Z675,Z675⟩,(R u32 Z1608 32),(R (R Z2458 u44 44) u64 64),Z3566⟩,⟨Z927,(R u37 Z1873 37),(R u100 Z2683 100),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R (R Z2138 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z408 1),Z4089,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1452 21),Z2367,Z3339⟩,⟨(R (R Z719 u74 74) u80 80),(R u101 (R u65 Z1698 65) 101),Z2537,Z3616⟩,⟨Z968,(R u37 Z1908 37),(R u56 Z2764 56),Z3820⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3999,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2195 u44 44) u59 59),Z3198⟩,⟨⟨(R Z480 u12 12),Z4119,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1507,Z2385,Z3427⟩,⟨(R (R u79 Z775 79) u80 80),Z1757,(R Z2589 u122 122),Z3666⟩,⟨(R Z1015 u28 28),Z1957,(R u56 Z2811 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2009,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z284,Z4025,Z284,Z284⟩,Z1294,(R u101 Z2320 101),Z3247⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,(R Z1550 u96 96),(R u79 Z2424 79),Z3515⟩,⟨Z898,(R u100 Z1845 100),(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3916,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨Z358,Z4045,Z358,Z358⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2347,Z3318⟩,⟨⟨Z686,(R Z4165 u60 60),Z686,Z686⟩,(R u32 (R Z1627 u28 28) 32),Z2464,Z3572⟩,⟨Z931,(R u37 Z1882 37),(R u100 Z2693 100),Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3981,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),(R (R Z2143 u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u21 Z1467 21),Z2371,Z3359⟩,⟨(R (R Z723 u74 74) u80 80),Z1729,Z2551,Z3620⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u56 Z2768 56),Z3826⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4003,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2219 u108 108) u123 123),(R Z3205 u122 122)⟩,⟨⟨(R u27 Z532 27),Z4124,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u32 Z1513 32),Z2394,Z3446⟩,⟨(R u32 Z793 32),Z1782,Z2594,Z3684⟩,⟨Z1038,(R u37 Z1961 37),(R u56 Z2815 56),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨⟨Z291,Z4029,Z291,Z291⟩,(R (R Z1311 u28 28) u58 58),Z2330,(R Z3260 u123 123)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4147,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u32 (R u27 Z1558 27) 32),(R u79 Z2428 79),Z3522⟩,⟨Z906,(R u100 Z1860 100),Z2651,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z383,Z4081,Z383,Z383⟩,(R (R u27 Z1367 27) u59 59),Z2353,Z3323⟩,⟨Z695,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2483 u80 80) u108 108),Z3578⟩,⟨(R u27 Z941 27),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3989,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1171 85),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3155⟩,⟨⟨(R Z455 u74 74),Z4100,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u85 Z1487 85),Z2375,Z3395⟩,⟨(R u79 Z764 79),(R u100 Z1749 100),(R Z2563 u58 58),Z3641⟩,⟨Z990,(R u101 Z1934 101),Z2778,Z3830⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4008,(R u100 Z180 100),(R u100 Z180 100)⟩,(R (R Z1232 u96 96) u120 120),Z2276,(R Z3210 u122 122)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4128,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1518,(R Z2408 u15 15),Z3458⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),(R Z2615 u59 59),Z3712⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),Z2849,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1102,Z2046,(R u57 Z2927 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4036,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1325,Z2339,Z3293⟩,⟨⟨(R u79 Z657 79),Z4152,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u27 Z1571 27),Z2439,Z3534⟩,⟨Z923,(R u100 Z1867 100),Z2675,Z3762⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3951,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1142 21),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z402,Z4085,Z402,Z402⟩,(R u76 Z1440 76),Z2361,Z3328⟩,⟨Z706,(R u37 (R u1 Z1672 1) 37),Z2488,Z3602⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1189 56),Z2188,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z476,Z4115,Z476,Z476⟩,Z1500,Z2379,Z3410⟩,⟨(R (R u79 Z771 79) u80 80),(R u100 Z1753 100),Z2570,Z3651⟩,⟨(R Z1010 u28 28),(R u101 Z1938 101),Z2799,Z3835⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4014,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u57 Z1245 57),(R u37 Z2285 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z556 79),Z4133,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1533,Z2413,Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1799 100),(R Z2620 u59 59),Z3718⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R Z2853 u120 120),Z3877⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
