import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2505799 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 483373) (lf 14027448463) (lf 140203907735783)) (node (node (lf 1206988890464952324) (lf 139653412798566) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 132504104607919) (lf 123709622509781) (lf 2056315)) (node (lf 100615582834823) (lf 12819325083) (lf 15101321431) (lf 3187075)) (node (lf 6778331173) (lf 55530505150469) (lf 131407277777095) (lf 3162439))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 12396716473473078771788) (lf 508967238281003088)) (node (lf 113811198713999) (lf 450611) (lf 16846151899) (lf 68726792364093)) (node (lf 119309428007061) (lf 69823350956087) (lf 53332555735073) (lf 3227925)) (node (lf 56627600613383) (lf 1468229558850871302) (lf 7584161893) (lf 3277149))) (node (node (node (lf 4765048839) (lf 1736788) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 14295916691) (lf 9445818464107209818288)) (node (lf 936845489248256136) (lf 4026826772) (lf 123709890978005) (lf 69827243663423)) (node (lf 14698373275) (lf 12953575599) (lf 194620404039779) (lf 3162407)) (node (lf 127005875298439) (lf 5436448837) (lf 68727060930637) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605737) (lf 9003002018649834291348) (lf 2056419)) (node (lf 5704425477) (lf 9076653868811560468630) (lf 1826911) (lf 9408965512754617893054)) (node (lf 122056126677134) (lf 35738289143856) (lf 9003074085041039229092) (lf 3244349)) (node (lf 101716705222823) (lf 14832738445) (lf 130307497500845) (lf 117657408552976)))) (node (node (node (node (lf 1106053) (lf 1376296) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 16040845519) (lf 140203907735727)) (node (lf 13758505101) (lf 132503030833321) (lf 123159866687700) (lf 8523833435)) (node (lf 14429642899) (lf 4362575931) (lf 140202699612375) (lf 3260675)) (node (lf 6778298373) (lf 125908377247941) (lf 9076870068535266394278) (lf 3342663))) (node (node (node (lf 11074117765) (lf 131953610063926) (lf 11074117765) (lf 11074117765)) (lf 1062946280693858444) (lf 123709085573265) (lf 132507192107217)) (node (lf 927837190414786694) (lf 3691405331) (lf 53332555817045) (lf 563017030879117372)) (node (lf 7969822186296669536392) (lf 11732417495893935570990) (lf 53332488618016) (lf 3293467)) (node (lf 10846928735012546469894) (lf 127008023044231) (lf 132506789404901) (lf 3244383))) (node (node (node (lf 13355786375) (lf 1884262) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 981902380739747986) (lf 1007667)) (node (lf 10134659219) (lf 4161200178) (lf 14832853205) (lf 69827176546366)) (node (lf 14832328853) (lf 140200551866551) (lf 59930162520133) (lf 3309863)) (node (lf 1384489) (lf 7315497029) (lf 68726792429613) (lf 3252619))) (node (node (node (lf 84122371432583) (lf 139652339056726) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446957) (lf 712774) (lf 1859763)) (node (lf 14295408787) (lf 106115288604825) (lf 69825498701911) (lf 141304358904033)) (node (lf 35736342700049) (lf 141300197744825) (lf 9003074085041038983332) (lf 3211583)) (node (lf 101716705222821) (lf 5436465223) (lf 1957999) (lf 138548129792016)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1712209) (lf 131407143362735)) (node (lf 918828891648401540) (lf 106114751733905) (lf 1794139) (lf 16980599003)) (node (lf 14429905047) (lf 8389140541) (lf 14967038159) (lf 3178761)) (node (lf 125905424130181) (lf 116561924366468) (lf 9076870067985174806694) (lf 3260747))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 3288719375) (lf 132505178579089) (lf 141303419347177)) (node (lf 44533509529617) (lf 102266796662930) (lf 68725987057749) (lf 141304224719069)) (node (lf 155035032051730) (lf 11732696719620923899950) (lf 141302345441489) (lf 3244321)) (node (lf 100617059377319) (lf 745549) (lf 131957033582820) (lf 3162467))) (node (node (node (lf 13355901063) (lf 117661971955796) (lf 13355901063) (lf 13355901063)) (lf 8781505959783715618958) (lf 6174711828) (lf 2056437)) (node (lf 12013756563) (lf 105015777091751) (lf 15101305045) (lf 141304358887615)) (node (lf 14765211788) (lf 17114325175) (lf 57731139018789) (lf 3244331)) (node (lf 26940786663433) (lf 14027432133) (lf 139104396091621) (lf 3309947))) (node (node (node (lf 92918464454789) (lf 138553498501216) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446929) (lf 135804250415303) (lf 16980549845)) (node (lf 14295408773) (lf 105565532782744) (lf 12913153249393756520526) (lf 141304224686273)) (node (lf 1297071879269580816) (lf 1153027620231119024) (lf 61029808365639) (lf 3326271)) (node (lf 128105521160329) (lf 7449731143) (lf 69826572574799) (lf 105563317338136)))) (node (node (node (node (lf 2483200005) (lf 139649252048936) (lf 2483200005) (lf 2483200005)) (lf 4094009357) (lf 62128917192781) (lf 1974385)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 6376087579) (lf 16846119099)) (node (lf 2147688468) (lf 1564735) (lf 1843297) (lf 3162383)) (node (lf 30239724216359) (lf 56630151012359) (lf 57731273498665) (lf 3293521))) (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 1080987069898670224) (lf 141303419314353)) (node (lf 97316511015053) (lf 4093943829) (lf 12839492374438441861204) (lf 1153060609606910172)) (node (lf 1532059) (lf 140200686117051) (lf 1153045214564909264) (lf 3195173)) (node (lf 127004935774343) (lf 1794253) (lf 1941613) (lf 3178861))) (node (node (node (lf 13745036271623) (lf 131955623329876) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688745) (lf 8117540287063797563540) (lf 2056439)) (node (lf 46730922074131) (lf 9076653869361651925158) (lf 139103053717709) (lf 9445881521099734106302)) (node (lf 12819062927) (lf 35738356260913) (lf 468429893160960036) (lf 3178801)) (node (lf 468400752277372964) (lf 14832738501) (lf 139104396091565) (lf 100065222246416))) (node (node (node (lf 756688309476966532) (lf 138553766936676) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751783081) (lf 9076798002144061571222) (lf 17114783927)) (node (lf 118207768879251) (lf 8254890043) (lf 140202833862875) (lf 1157564759124345024)) (node (lf 1351717) (lf 140750441873584) (lf 495453140528414790) (lf 3227973)) (node (lf 8560118005452542083208) (lf 4058707078566841466894) (lf 69826438094895) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 483375) (lf 14966972615) (lf 132507192058063)) (node (node (lf 1207006484530044932) (lf 138554572243056) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 132503030849681) (lf 119311441764505) (lf 8523849851)) (node (lf 118207768879239) (lf 16845889723) (lf 140202833862863) (lf 3195139)) (node (lf 55528088969221) (lf 55531042021381) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 12396644407632502292496) (lf 508967238281003056)) (node (lf 11745222791) (lf 483379) (lf 14967070875) (lf 68727664902236)) (node (lf 828746454143238280) (lf 69823350956079) (lf 53332622934096) (lf 3293461)) (node (lf 30239724199943) (lf 127008023109831) (lf 62129454227497) (lf 3293533))) (node (node (node (lf 315272865576452103) (lf 1753174) (lf 315272865576452103) (lf 315272865576452103)) (lf 12819243183) (lf 14698602707) (lf 9445818464106941382832)) (node (lf 936845489248239752) (lf 1499191) (lf 139103322218715) (lf 69827243532351)) (node (lf 14698111123) (lf 140200686117039) (lf 15504023779) (lf 3211559)) (node (lf 819750800968704134) (lf 6241787981) (lf 68727060930605) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 126458199326806) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055115281) (lf 1761367) (lf 2056403)) (node (lf 10182981044251920580612) (lf 106115288719529) (lf 53332690034775) (lf 141304359002353)) (node (lf 122058542629014) (lf 35738289143840) (lf 8707908163813707907236) (lf 3277117)) (node (lf 97318121824393) (lf 15906480269) (lf 139104127393965) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 12483674284) (lf 14966972559) (lf 132507191861423)) (node (lf 11610988677) (lf 106114751766673) (lf 119311374647448) (lf 8523833403)) (node (lf 118209782145171) (lf 68723839311931) (lf 14967070935) (lf 3293443)) (node (lf 10773348923201055662084) (lf 117111747289221) (lf 8781695141208057757862) (lf 3162443))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 132505178595473) (lf 132507192107185)) (node (lf 1187857) (lf 12550856883) (lf 68725987057755) (lf 68726725247036)) (node (lf 972878684850667656) (lf 96114251527134608856891438) (lf 141302345490649) (lf 3326235)) (node (lf 10847144912193109426215) (lf 117661570228358) (lf 128108608659625) (lf 3293535))) (node (node (node (lf 11208351879) (lf 1966192) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 1744981) (lf 811059)) (node (lf 10403094675) (lf 3691397158) (lf 16980353243) (lf 69827176415294)) (node (lf 14832328845) (lf 17114325179) (lf 59930162520101) (lf 3326247)) (node (lf 26940786663461) (lf 5167947789) (lf 13429734148748914294828) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 125359358771296) (lf 92918464454791) (lf 92918464454791)) (lf 35737416572945) (lf 6308945990) (lf 1728691)) (node (lf 10268876933) (lf 105565532897448) (lf 69825498701903) (lf 141304358904001)) (node (lf 53328528744465) (lf 141300197744817) (lf 1892455) (lf 3244351)) (node (lf 101716168319113) (lf 6376005711) (lf 69826572574823) (lf 139647641436176)))) (node (node (node (node (lf 1409359877) (lf 126455112319016) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 62128917192783) (lf 1144046262788341934)) (node (lf 1216014783430656015) (lf 132504104607913) (lf 6376104027) (lf 16980598971)) (node (lf 118209782145159) (lf 68723839311917) (lf 17114587351) (lf 3211529)) (node (lf 125905692565637) (lf 125358017388676) (lf 1908841) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 132506252353681) (lf 141303419347121)) (node (lf 2951623176328392572936) (lf 4094058533) (lf 68725987057741) (lf 9445872513900345131228)) (node (lf 155037179535378) (lf 11732696719070832541742) (lf 1013431976714764496) (lf 3293473)) (node (lf 127005338443943) (lf 745551) (lf 128108541542568) (lf 3228003))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (lf 1450033) (lf 5704810516) (lf 2007267)) (node (lf 7748434236364146507923) (lf 135802102669479) (lf 139103322218701) (lf 140204578824383)) (node (lf 14765162636) (lf 17114325167) (lf 59930162274341) (lf 3260715)) (node (lf 57727649128487) (lf 14832771277) (lf 132507057823949) (lf 3342715))) (node (node (node (lf 92919001325701) (lf 139653010145376) (lf 92919001325701) (lf 92919001325701)) (lf 91880723694654925561987088) (lf 122609976533143) (lf 16443547861)) (node (lf 954846693886673028) (lf 4228358203) (lf 12913288357932669026382) (lf 141304224555201)) (node (lf 1297089471455625232) (lf 140750441922744) (lf 61029808365607) (lf 3350935)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 69826572574767) (lf 1245208)))) (node (node (node (node (lf 4630683653) (lf 105565330604086) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 53331750395921) (lf 62129856946257)) (node (lf 113809185431687) (lf 8855301943827497287824) (lf 549490837760466970) (lf 2072701)) (node (lf 1677885448) (lf 35738356244535) (lf 53332690051153) (lf 3211535)) (node (lf 56628003282983) (lf 56630687883271) (lf 7584161895) (lf 3342673))) (node (node (node (lf 4764803079) (lf 131954281152576) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 1080987069898653840) (lf 9445818464107210014928)) (node (lf 792713258540826760) (lf 4026941476) (lf 12839492374438441861196) (lf 1139548161054703836)) (node (lf 1794203) (lf 106115691372719) (lf 1153045214430691536) (lf 3227941)) (node (lf 100617059360903) (lf 1794255) (lf 68727060930661) (lf 3244397))) (node (node (node (lf 22541129293831) (lf 138552693194836) (lf 22541129293831) (lf 22541129293831)) (lf 35737416622097) (lf 9003002018649834406036) (lf 2023651)) (node (lf 5704425491) (lf 9076653869361651925142) (lf 14832804045) (lf 9445881521099733975230)) (node (lf 14966546575) (lf 35738356260897) (lf 486445941139210276) (lf 3211569)) (node (lf 468396903785332744) (lf 15906480325) (lf 132507057627309) (lf 105562780467216))) (node (node (node (lf 756688309946753158) (lf 139653278580836) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524493969) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 10268893319) (lf 4228341787) (lf 15101321435) (lf 1157564758318907584)) (node (lf 3020234789) (lf 1613893) (lf 495453140528414758) (lf 3260741)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 13503521126143398363182) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 100066832859176) (lf 155655) (lf 155655)) (lf 163831125229612) (lf 16040714439) (lf 132507192058031)) (node (node (lf 9731940485) (lf 139654083887216) (lf 9731940485) (lf 9731940485)) (lf 106114751766697) (lf 123709622509721) (lf 8389615707)) (node (lf 118209782161559) (lf 12550824091) (lf 15101321423) (lf 3227907)) (node (lf 3020201989) (lf 1459212463857246212) (lf 131407143297191) (lf 3227975))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 12396716465226540220432) (lf 508967238012370992)) (node (lf 13892706439) (lf 417811) (lf 9224371956933029675162) (lf 68727664902204)) (node (lf 972861642219094152) (lf 69823216705591) (lf 53332622934048) (lf 3162395)) (node (lf 56628540203047) (lf 118211393151111) (lf 7047258153) (lf 3342685))) (node (node (node (lf 10134560903) (lf 1835104) (lf 10134560903) (lf 10134560903)) (lf 16040468655) (lf 14430134419) (lf 9445818463007429755056)) (node (lf 1204243) (lf 34638307680295) (lf 15101305051) (lf 69826438225983)) (node (lf 14698373275) (lf 17114341567) (lf 15436906723) (lf 3227943)) (node (lf 1035923583082487942) (lf 7315529805) (lf 62129722466349) (lf 3309935))) (node (node (node (lf 9740061023700435124228) (lf 131955757547606) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695672361) (lf 6308945990) (lf 2056371)) (node (lf 10268876947) (lf 106115288719513) (lf 69825498701915) (lf 141304359002337)) (node (lf 122058542629006) (lf 35738289045536) (lf 9003056068993060733092) (lf 3309885)) (node (lf 101716168335497) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 125353990062096)))) (node (node (node (node (lf 1204359) (lf 117659019165736) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 16040714383) (lf 140203773452495)) (node (lf 13758472325) (lf 132504104607917) (lf 123159866687640) (lf 13946306041455445753914)) (node (lf 12282159239) (lf 8389107771) (lf 17114587355) (lf 3326211)) (node (lf 95119098552453) (lf 125907840311429) (lf 9076843046387410583718) (lf 3195211))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 132506252353741) (lf 141303419363561)) (node (lf 26940249612301) (lf 12282388627) (lf 68725718605909) (lf 141304224768237)) (node (lf 972878684850651272) (lf 11732696719620923932726) (lf 141302345490641) (lf 3178785)) (node (lf 10847144907794660253702) (lf 126457663250566) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 13355835527) (lf 2064508) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 51132995510293) (lf 8188084274)) (node (lf 12013707411) (lf 4161200166) (lf 123709890928845) (lf 69826371108926)) (node (lf 120956615032972) (lf 12819292335) (lf 55531981545509) (lf 3162411)) (node (lf 22542605918217) (lf 7315628109) (lf 13429788193594314162220) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 126458870415456) (lf 92919001325703) (lf 92919001325703)) (lf 62126769446953) (lf 119311441748119) (lf 9224480056518695862450)) (node (lf 14295441557) (lf 105565532897432) (lf 69825364451415) (lf 141304358772929)) (node (lf 53330676293657) (lf 141300197695665) (lf 61029942616135) (lf 3277119)) (node (lf 128105521160357) (lf 7449747535) (lf 62129856897103) (lf 92369177608216)))) (node (node (node (node (lf 2483101701) (lf 131952670539816) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 53331750412305) (lf 1080995317645164718)) (node (lf 1216014783430647814) (lf 132503030800529) (lf 8255152219) (lf 17114816731)) (node (lf 1253401) (lf 8389107757) (lf 17114587343) (lf 3178765)) (node (lf 94569275629700) (lf 1630279) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1080987069898670284) (lf 132507057660081)) (node (lf 2951695233922430500872) (lf 4094058517) (lf 68725718556749) (lf 1153060609606975724)) (node (lf 155037179789339) (lf 106115691405495) (lf 1153045214564942040) (lf 3326241)) (node (lf 100616656707719) (lf 181425459019852) (lf 131957033582760) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 125358553464916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622121) (lf 50583239688212) (lf 2007251)) (node (lf 1220629) (lf 100617327796375) (lf 15101305037) (lf 140203773386943)) (node (lf 10403111055) (lf 9371810785588751548590) (lf 486445941139456068) (lf 3309867)) (node (lf 26940786647049) (lf 15906513101) (lf 132507057823917) (lf 83572547584016))) (node (node (node (lf 92919001391241) (lf 126459138850916) (lf 92919001391241) (lf 92919001391241)) (lf 91882494582086001678942224) (lf 9076798002144061571270) (lf 17114783975)) (node (lf 10268893331) (lf 4094124083) (lf 12913288357382577635406) (lf 141303419248833)) (node (lf 1297089473536073752) (lf 140750441922736) (lf 56631493189671) (lf 3178821)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 69826438291535) (lf 116558433779736)))) (node (node (node (node (lf 4630814725) (lf 1490998) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 62127843418129) (lf 62129856946225)) (node (lf 11745239183) (lf 8855301943827363070096) (lf 14967087323) (lf 68727732019261)) (node (lf 2147688456) (lf 69823350956091) (lf 53332690051105) (lf 3244303)) (node (lf 30239321546759) (lf 1468229559387799623) (lf 62129454243881) (lf 3178845))) (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 7449600047) (lf 14430150867) (lf 9445818464107210014896)) (node (lf 936828446616682632) (lf 4026941460) (lf 12839492372788973043788) (lf 1153060609204256988)) (node (lf 12550627475) (lf 12953575607) (lf 1859683) (lf 3309861)) (node (lf 127005875364007) (lf 14631420108) (lf 62129722662989) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 139652204838996) (lf 22541666164743) (lf 22541666164743)) (lf 62126769446959) (lf 9002984002601856041108) (lf 2023635)) (node (lf 1677893637) (lf 9076626847213796245654) (lf 16980353237) (lf 9445881521099197104318)) (node (lf 14966841499) (lf 35738356162593) (lf 130307766132933) (lf 3309873)) (node (lf 468400752277372936) (lf 13758931085) (lf 139104127590605) (lf 1179664))) (node (node (node (lf 756688309946753156) (lf 131956831289446) (lf 756688309946753156) (lf 756688309946753156)) (lf 132503030849705) (lf 9076798002144061472918) (lf 16577781943)) (node (lf 12282175639) (lf 8254906427) (lf 123710025162959) (lf 1157563658807279808)) (node (lf 55528357437477) (lf 55531042086981) (lf 468430992672604198) (lf 3293509)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 13503584177088541343790) (lf 126454038577176))))) (node (node (node (node (node (lf 141838207991812) (lf 105564391079976) (lf 141838207991812) (lf 141838207991812)) (lf 1433773) (lf 13893165199) (lf 140203907735759)) (node (node (lf 11611021453) (lf 139654889193596) (lf 11611021453) (lf 11611021453)) (lf 97318390276241) (lf 123709622493337) (lf 8389615675)) (node (lf 12282159251) (lf 1126004372998078618) (lf 17114603743) (lf 3252619)) (node (lf 6778363941) (lf 1459221259950268420) (lf 9076870068535266394310) (lf 3293511))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 132506252353743) (lf 508966138500743216)) (node (lf 13892968591) (lf 3959873587) (lf 1810525) (lf 68727664771132)) (node (lf 972878684850667668) (lf 69823216672815) (lf 53332622835744) (lf 3277083)) (node (lf 56628540137479) (lf 127007486173319) (lf 7584161833) (lf 3211615))) (node (node (node (lf 11208302727) (lf 1867876) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 14698569875) (lf 1007715)) (node (lf 27489535688723) (lf 34088551858214) (lf 139103053766869) (lf 69827176546398)) (node (lf 10403094669) (lf 12819325111) (lf 1876069) (lf 3260711)) (node (lf 1035927981531652230) (lf 6241755205) (lf 68726792429645) (lf 3342703))) (node (node (node (lf 9740061028098481635332) (lf 138552827412566) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35737416605713) (lf 770135) (lf 1859795)) (node (lf 117108257235091) (lf 101717107875993) (lf 53332690001999) (lf 141304359002305)) (node (lf 122058542596238) (lf 35738154827808) (lf 9003074083391570215076) (lf 3326269)) (node (lf 128105521160359) (lf 1695823) (lf 1135039063399170220) (lf 131951059927056)))) (node (node (node (node (lf 9798992004) (lf 123156577386536) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 8781650092566125265038) (lf 140203773452463)) (node (lf 13758734477) (lf 132503030833297) (lf 123159866671256) (lf 17114833147)) (node (lf 14429642887) (lf 4362575917) (lf 140202699579599) (lf 3350935)) (node (lf 125905692598437) (lf 125908377182341) (lf 9076870068535266164902) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1572928) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 123709085556881) (lf 132507192074417)) (node (lf 44532435656713) (lf 12550824083) (lf 53332555767885) (lf 141304224768221)) (node (lf 1269787) (lf 11732696719620923932718) (lf 141302345474265) (lf 3211553)) (node (lf 10847144912193109417990) (lf 647245) (lf 132506789388457) (lf 3342687))) (node (node (node (lf 11208417415) (lf 2080894) (lf 11208417415) (lf 11208417415)) (lf 16040452239) (lf 6174711876) (lf 2023669)) (node (lf 12013723795) (lf 105015777091763) (lf 139103322218709) (lf 141304358887647)) (node (lf 14765211796) (lf 140200551833775) (lf 59930430971973) (lf 3195179)) (node (lf 57727112241189) (lf 3984911095072614285324) (lf 13429788191944442740780) (lf 3277179))) (node (node (node (lf 84122371432581) (lf 131956428636256) (lf 84122371432581) (lf 84122371432581)) (lf 62125695639569) (lf 122610110881991) (lf 16980549861)) (node (lf 117108257235077) (lf 101717040758936) (lf 69825364418639) (lf 141304224686305)) (node (lf 53330676293649) (lf 106115624272048) (lf 61029942616103) (lf 3309887)) (node (lf 128105521225897) (lf 6375989319) (lf 62129856897071) (lf 100065759117336)))) (node (node (node (node (lf 4630585349) (lf 138549740404776) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 62127843434513) (lf 1144046262788145326)) (node (lf 9731956871) (lf 132504104607889) (lf 8255168603) (lf 17114816699)) (node (lf 18143619751945) (lf 11658900736126696767532) (lf 9371954918371161194702) (lf 3195149)) (node (lf 1368103) (lf 56630687948871) (lf 7047274597) (lf 3211601))) (node (node (node (lf 1006706695) (lf 125357211287616) (lf 1006706695) (lf 1006706695)) (lf 3154436111) (lf 1080978823360118928) (lf 141303419314385)) (node (lf 2951695242168969052172) (lf 3422855189) (lf 12839366271999406669900) (lf 1153060609606975708)) (node (lf 1269907) (lf 12953575611) (lf 1153045214564942032) (lf 3178789)) (node (lf 127005875314855) (lf 1695949) (lf 131957033566376) (lf 3342691))) (node (node (node (lf 1122313) (lf 126458065109076) (lf 1122313) (lf 1122313)) (lf 26941189333009) (lf 9003002018649834406084) (lf 2007219)) (node (lf 1677893651) (lf 7010591510958326464662) (lf 16980386013) (lf 9445881521099734106334)) (node (lf 12819062935) (lf 1581121) (lf 486445941139456036) (lf 3326251)) (node (lf 216195324652584968) (lf 14027432077) (lf 139104396091597) (lf 92368640737296))) (node (node (node (lf 756683911430455428) (lf 131956697071716) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494649641645491191824) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 100615582834835) (lf 4094124059) (lf 123710025195735) (lf 1157564759124345056)) (node (lf 1297089473536073744) (lf 1153027620231119024) (lf 61029808136231) (lf 3195205)) (node (lf 8560081976655523119240) (lf 6375989263) (lf 69826438291503) (lf 117657945423896)))) (node (node (node (node (lf 2508919334607006007301) (lf 116560447045686) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879686285) (lf 62128917192721) (lf 62129722499121)) (node (lf 13892722831) (lf 1466419) (lf 16846135515) (lf 68727731888189)) (node (lf 17593863929864) (lf 35738356211759) (lf 53332689952801) (lf 3178773)) (node (lf 56628540153895) (lf 1468220762757849094) (lf 7047274537) (lf 3244381))) (node (node (node (lf 4764852231) (lf 139650862661696) (lf 4764852231) (lf 4764852231)) (lf 4058562945784431820814) (lf 14698586323) (lf 8892402629997261095088)) (node (lf 936845489248256140) (lf 3355738132) (lf 12839492374438441812044) (lf 2089087)) (node (lf 14698111123) (lf 140200686117047) (lf 6913040483) (lf 3326245)) (node (lf 127005338427527) (lf 1679437) (lf 62129722662957) (lf 3342701))) (node (node (node (lf 22541666164741) (lf 123159664394326) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688721) (lf 9003002017000365523092) (lf 2023603)) (node (lf 5704458261) (lf 9076653869361651826838) (lf 16980353229) (lf 9445881518900173848766)) (node (lf 104463940632718) (lf 35738221944865) (lf 9003074085041039229124) (lf 3178813)) (node (lf 468400752277356552) (lf 15906611405) (lf 139104127590573) (lf 116557896908816))) (node (node (node (lf 1155085) (lf 138553901154406) (lf 1155085) (lf 1155085)) (lf 106114751783057) (lf 9076798001593970114710) (lf 16577650871)) (node (lf 14429659287) (lf 4501284810151336230938) (lf 140202833862871) (lf 3162371)) (node (lf 2751766533) (lf 46734412128261) (lf 495453140528185382) (lf 3342661)) (node (lf 385069) (lf 16040730831) (lf 13503584176538181550126) (lf 131951596797976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22261cb84e708c9 0x222e413859b1051 0xb5e16b865f05bd 0x1b2a16fc0df0231) (w 0xd0c105488d8d06 0xf7404843438672 0x1af432886b8911f 0x1af606f82bc8d73)) (q (w 0x143c23a48918542 0x194c2b448938cee 0x66416345638ac6 0x1d440c58205064e) (w 0x1c1438087070e6e 0x2a22b4c0070dfe 0x19a42c44895849e 0x17ac36448978cbe))) (q (q (w 0x197433186d69133 0x174401783929137 0x1a44359845708b6 0xb2244ec43f0ce2) (w 0x13ec1de489f8c92 0x195422c48a18a0a 0x198c22d445988c2 0x228e33886b308c3)) (q (w 0x1aca452c2a10591 0xd52453c6710d1e 0x11e21aac2af055a 0x22ae07f88a98cee) (w 0x3a456c6830d4d 0x22c607a88af81f6 0x11de23b865d08f9 0xb4612382d1038d)))) (q (q (q (w 0x82a23ec7c30e8d 0x15e23a3c3370682 0x1b9c35b48b38a7e 0x174445348b58d1e) (w 0x20f441f883b106e 0x1f343c648b79062 0x22ee34786b69173 0x22ea45ec6ed0a69)) (q (w 0xd4c10548bf8dca 0x211424388409183 0x23162cd86249187 0x231e42284851085) (w 0xb6a464c35105ad 0x206a465c67906a2 0x2012466c80705ce 0x233646682e505d2))) (q (q (w 0x1fbc3f682e30fe1 0x19fc16d47ed919a 0x234634186c6919f 0x11e2469c2a1057d) (w 0x1a0c36448d58a02 0x236634786b491af 0x82a46dc3210d95 0x8dc16348dd850a)) (q (w 0xa4c1bc42378476 0x23862dc86ba91bf 0x174435c48e3894e 0x195c33286b491cb) (w 0x1d543d6879291cf 0x1192474c205076a 0xa4c1b843f387e6 0x23b61a2837691d7))))) (q (q (q (q (w 0x1d5a477c4a70d6d 0xb6a3abc2050e1e 0x6d416b48f18cf2 0xb6a47ac33d11e7) (w 0x192c2ac48f7855a 0x23ee349820a91f3 0x116a455c5131155 0x82a47ec4dd0ce2)) (q (w 0x195435b48ff843a 0x240e2eb86b89203 0x4dc069490589be 0x3a4484c2ad120f) (w 0x24360d882d69217 0x11ea487c3490415 0x14fc2ac49118cd6 0x24562dc86b89227))) (q (q (w 0x245e14986f106f1 0x1b2a48cc50108ed 0x19ac16e491b8d12 0x1a44252491d8cba) (w 0x248614f82dc923f 0x1b323aac7550409 0x4fc25249238bd6 0x17ac2bc413f888e)) (q (w 0xa2432249258a7e 0x3dc00749278bb2 0xe8c42149298202 0x24b619082c69257) (w 0x3ac497c0e5001d 0x24ce13883669263 0x145a49ac0eb0259 0x59c0af84030946)))) (q (q (q (w 0x1a6634c866c8a2f 0x17ec1da88b90f81 0x24e632488da926f 0x1c1249dc68f0dad) (w 0x1c3a8893d8f92 0x159411285e6927f 0x24f43c749418abe 0xaea49ec3b5000e)) (q (w 0x1f243c749438542 0x251e3238556928b 0x12924a4c4e908c9 0x15824a5c13b0996) (w 0xa84163494d8bba 0x254604480bc929f 0x19b2386c70f0e19 0xdec2af470f8556))) (q (q (w 0x6040ec4953889e 0x82a4abc5a312ab 0x1a0c35149598556 0x2576190894e92b7) (w 0xdca4afc6910cd9 0x16ec4144961866a 0x176c1de4963904a 0x2596321863d07f6)) (q (w 0x259e32182210c75 0x78612081e10385 0xd9a4b4c6970415 0x170c352496b8622) (w 0x25be20f852692db 0x1a4b8c5b90d45 0xdd2382c7070e0a 0x58a383c2470482)))))) (q (q (q (q (q (w 0x16ec42549738272 0x18408e4975908e 0x25e618886a692ef 0x18fa4bdc7570f8d) (w 0xf24351497d8b72 0x26064ac82da92ff 0xc0c3364983837a 0x6f410589830556)) (q (w 0x26160d9820a8607 0x5424c3c3190d91 0x37c46949898272 0x2636148836e9317) (w 0xaf249fc93f0409 0x25e4188898f8c92 0x8124c9c0df1323 0x192c16347518ea2))) (q (q (w 0x20240db881c932b 0x26663238554932f 0x12923c7c78f0769 0x1a54286899b8276) (w 0x267e2f08560933b 0xafa4abc26d12ad 0x34415849a181be 0x268e20f87dc81a3)) (q (w 0x15824d2c08502a5 0x192436549a78bbe 0x1c0437f80069353 0x1c0609b81628dff) (w 0x113a4d5c33d06dd 0x4ec1de49ad86f6 0x26c61558306935f 0x25ea4d9c68f0db1)))) (q (q (q (w 0x1b2c11e85fb063a 0xa8416549b58d8e 0x354253845a936f 0x26ee1c785649373) (w 0x1b824dec5bb0d45 0x37408f49bf86a2 0x270e09b814e9383 0x1a9a4e2c087017d)) (q (w 0x1f2c39249c78c92 0x272614780be8e4b 0x241a4e5c38f08b1 0x110448549cd81d2) (w 0x273e1a586e09217 0x274640d81b7100d 0x2ec06080890869 0x275603780bc93a7))) (q (q (w 0x53a4ebc4dd08b5 0x10f423c49d98276 0x170c18a86a493b7 0xed445c87a693bb) (w 0x275227ac4f51173 0x1a5c4e749d5810a 0x2a612480a8939f 0x26ba4efc26b06cd)) (q (w 0x22840b38163080e 0x278e1bd845893c3 0x188a4f2c3fb0a65 0x10f422e49e78b72) (w 0x27ae325855693d3 0xf5431e49ed857e 0x27406049ef8c86 0x27ce2f586c693e3))))) (q (q (q (q (w 0x27d619a833b0415 0x11d24fbc60f0415 0x13fc36d49f989fa 0x1f724fdc67f067e) (w 0x141c36d49fd80c2 0x280629f857a93ff 0xb723bbc7cd0eed 0x185a501c05100a6)) (q (w 0x17dc4744a05880a 0x150c2c44a078bea 0xa044b0820a9413 0x15e24b0c379051a) (w 0xa343a34a0b8c8e 0x14e2506c37306f2 0x140429c4a0f884e 0x109c27e85389423))) (q (q (w 0x13dc26285349427 0x90408081c4942b 0x1a9250bc2d905b6 0x16ec2ad4a198b76) (w 0x4ac01181269437 0xde41458746943b 0x2741284a1f86e6 0x288e0de82d89443)) (q (w 0x1ada512c5e90d8d 0xcd41054a2789ae 0x28ae09c83069453 0x28b633c833f05b1) (w 0x27ea517c48113b5 0x4e40a749fb8dda 0x28ce2cf88489463 0x215a51ac5d10d69)))) (q (q (q (w 0x23fa51bc8590bd6 0x1242c648ff8486 0x28ee27081669473 0x14ea51ec5eb11a1) (w 0x1c340034a3f87aa 0x290611085668e1b 0x21da521c31906e5 0xb72522c5a70b4a)) (q (w 0x9bc3f54a478382 0x2740b34a49910a 0x243e1a7890e9497 0x22a2526c4270c85) (w 0xc6416b4a4f89fe 0x17ac3114a51832e 0x29562f486e094a7 0xd3416b824902cd))) (q (q (w 0x296612082d694af 0x15f252dc02902a5 0x25a436c4a5d8a7e 0x1fa4137888294bf) (w 0x11c02580ba94c3 0x212c13787dc94c7 0x299e2f5857e94cb 0x161a534c4cf08b5)) (q (w 0x29641bb4a6b8a86 0xcf416b4a598676 0x1b6c304896894db 0x25143bc4a6f8dbe) (w 0x17044a2c387076a 0x169c4254a718b76 0x273c4608a6e94e7 0x159a53ac6750c02))))))) (q (q (q (q (q (q (w 0xd2c36d4a778cc2 0x1b7a53cc9690416 0x225236ec6dd0cb2 0xac44746df881a) (w 0x2a602580a8911f 0x23d2068c30501a1 0x19bc4a64305821a 0x23d633789a6912b)) (q (w 0x260a4a6c6731375 0x13bc1f949838cfa 0xc0e33e830287e7 0x1a385c70b000d) (w 0x1c2400347038e06 0x1c263a68204800f 0x8123a6c74f0409 0x1e2c1da42058ea6))) (q (q (w 0x1d4e3c683b48e9f 0xed23c5c7910769 0x1e541da478d8f26 0x1e463d98540876b) (w 0x15023c9c7b70a81 0x1ec42a047958f6a 0x1ec63e7868c8a83 0x1a323d9c7d30d19)) (q (w 0x1f2c38c468d8fa2 0x1d063e587408e33 0x1c223c0c7cb0f01 0x1f2c3a747098f96) (w 0x15063e585408e9f 0x1ce238bc7cd0e2d 0x1f3438147398f9a 0x1d363e6874c8e07)))) (q (q (q (w 0x1c823a9c7cd0ea5 0x1f2439d47218f92 0x1d163e487448e77 0x1e123bcc7c90ef1) (w 0x1f243c847858f92 0x1dee3e1877a8f23 0x812003c7c3000d 0x1f0c3c542058f86)) (q (w 0x1c8e3d687228f17 0x1cca394c7ad0e51 0x1eb43be47338f5a 0x1e1e3d687868efb) (w 0x1e8a3ccc7ad0f31 0x1eb43d547a38f5a 0x1c2e3d6870a8f57 0x1dc23c6c7ad0f19))) (q (q (w 0x1dcc39f47718ee6 0x1cae3b9872a8e7f 0x1d9a3a5c7730e95 0x1dcc39a47678ee6) (w 0xc1617183048e6b 0x22723b9c98305ad 0x6044f647ad8772 0x1ede0c0855a8f6b)) (q (w 0x1f0e0c088f90575 0x24fa3e4c5a5108d 0x5fc3e5c2a50546 0x16323e6c2c1057a) (w 0x1f460db87cf8cfa 0x18ee2e9842d0c75 0x19c422d86630d6d 0x227615082bc8fa7))))) (q (q (q (q (w 0x23a247cc90f11e1 0x180431e49838792 0x9c41b249a78b5a 0x20942d088289377) (w 0x29ee2d0884693db 0x29f62cb85a110f9 0x162253fc441001d 0x77a540c601036e)) (q (w 0xd141b94a8380c2 0x2a0e1378a82950b 0x28a2543c1810575 0xde41b9827f0516) (w 0x2a261bd845e9453 0x2a2e50c8649150d 0x1a042c885e90d91 0x1dd41c24a8d8cc2))) (q (q (w 0x155c32386a2951f 0x2a4e20c85289523 0x23ea54ac4e108fd 0x23ee35c86b70442) (w 0x24fa54bc98f0d4d 0x1b6a54cc19b0342 0x9fc1054a9b8d1e 0xc641b74a9d8516)) (q (w 0x2a86043820a953f 0x1642551c19f0af5 0x139448d4aa58c2e 0x104c20c83b49237) (w 0x2aa6344849a954f 0x2a9c555c6890d8d 0x2abe2de8620955b 0xef2558c66308f5)))) (q (q (q (w 0x13945554ab3813e 0x2ad60cf8a009557 0x238e29488e30c4d 0x2ade3a687690665) (w 0x252a55cc26d06cd 0x252e348850b0886 0xef255dc6e7109d 0x1ef42e74abd8136)) (q (w 0x13ac1da4abf8f1a 0x2a9c2948527095e 0x2b0e15482c89583 0x1d42562c0d508a5) (w 0x12a42274ac78332 0x1492565c3871593 0x2a6a566c4a909ca 0x2b4633b8acf8a26))) (q (q (w 0x2452569c6771535 0x80c1984ad5894e 0x7422a432d865a 0x2b5e2a6864c8663) (w 0x2b6619e83451059 0x2a4a56dc4a708a1 0x1b142914a93895e 0x144c1a28ad295bb)) (q (w 0x1e7425e4adf8dce 0x2b8624984bd8e9e 0x1ada571c4dd0d75 0x154c3134ae587be) (w 0x2ba632482c695cf 0x2a6a575c19d0595 0x16e43104aed8dce 0x2bc61a2837495df)))))) (q (q (q (q (q (w 0x25c579c0870175 0x2bde247847695eb 0x188257cc3f50c41 0x16ec2aa4afb8bd6) (w 0x2bfe3418a1895fb 0xde41b7833f0ded 0x16ec2588a909603 0x1a8c32482ca9607)) (q (w 0x2c1e153864c960b 0xcbc584c2050ed9 0xe4a586c2f31617 0x117c587c3dd0056) (w 0x2c4e28884769623 0x1b8258ac6870d4d 0x66c2bd4b178cee 0x8cc3644b198bde))) (q (q (w 0x8cc3664b1b845e 0x1b9c46c4b1d845e 0x2c863a98796963f 0x2bc2591c05d0239) (w 0x1ee42e64b258dd6 0x1d1c1ba4b278e9e 0x8b45748b1a9653 0x1c243ac4ae9845e)) (q (w 0x1092596c2771657 0x84c2e64b2f9642 0xe14386877e9663 0xd345104b338036) (w 0x2cd6371893a9443 0x15f259bc3511535 0x42c0074b398c96 0x8b41664b3b8226)))) (q (q (q (w 0x8bc1634b3d845e 0x2d0629f864c967f 0x113a5a1c2110d55 0xc2c58a4b4586fa) (w 0x2d26289883e968f 0x2d2e119822d1401 0x15e25a6c53f0aad 0x1b6a5a7c3ef07ea)) (q (w 0x1a3c1a886770a26 0x20f441f881b16a3 0x2d561e28b3096a7 0x190a5abc513110d) (w 0xf342ad4b598c02 0xca43644b5b878e 0x2d7e08882e096bb 0x199435b4b618cfe))) (q (q (w 0x2d963ab87be96c7 0x1a2c3654b319662 0x20ea5b4c31d16cf 0x22125b5c6e30dce) (w 0x2dae5b5883f0de2 0x221a5b6c44d1665 0x2dac441883d0dd6 0x2dbe30086dc96d7)) (q (w 0x212a5b8c43d08bd 0x22ec4274b738dc6 0x2dde289884e96eb 0x2b3e33b86e3159d) (w 0x1aca5bcc31b0ea1 0x152c3264b7b8b72 0x149c1f686c696fb 0xc741b14b7f89d6))))) (q (q (q (q (w 0x2e0e4cc86a49703 0x3a5c2c5131059 0xf241da4b878062 0x2d0e1098b429713) (w 0x1b6c37086010df9 0x2e360e682ca9717 0x20ba5c7c6eb06e9 0xc643654b9182da)) (q (w 0x2e5627084769727 0x2e525cbc3c1089d 0x13ac3654b95872a 0x2e6e34586c89733) (w 0x2e7604f842b017d 0x103a4c3c5e9130d 0x27c21586030746 0x43c007440f8a22))) (q (q (w 0x2e8637188ba973f 0xd14537828d06e9 0x1ef42e54ba38dd6 0x1f1c2fd4ba58f1a) (w 0x2ea634286a6974f 0x1d525c0c30b1701 0xd925d5c25504c2 0x6f42c44bad8646)) (q (w 0x14541de4baf8c0a 0x2ece21e847e9763 0x82a5dacb6911d1 0x1a4c35d4bb7868e) (w 0x24e649c82c89773 0xa34140834314bd 0xa5c1ba4a5f8dd6 0x2ad41f8857c9777)))) (q (q (q (w 0x2ef60cf853f0b32 0x1ad25dfc085017d 0x153c3514bc18d26 0x19842c34bc3889e) (w 0xd4c5374bc58dae 0x13ac272878c978f 0x13ac272878e9793 0x2f3628883bc9797)) (q (w 0x189a5e7c1111195 0x10143704bd18b76 0x2f5620d852897a7 0x2f5e14682810415) (w 0x2a9a5ecc4b1089d 0xf042aa4bdb8ece 0x2f7e189836697bb 0x70a49cc3211271))) (q (q (w 0x2f862c685870496 0x18525f1c4df02a5 0x2f96569893b049a 0x54a5f3c445001d) (w 0x13644534be98112 0xd4c36c4beb8bae 0xd345114bed8c12 0x2fbe04b80ba9447)) (q (w 0x82a59ecb3d06c9 0xe4a5f8c28904fa 0x2d3c2934bf387b6 0x2fd6020839e969f) (w 0x2fde1c3877d0f79 0x86c00d8bf98b96 0x6941634bfb88a2 0x69c1654bfd863e)))))))) (q (q (q (q (q (q (q (w 0x30063aa870b17ff 0x2d3c1f683e90af1 0x300e038800e969f 0x11d2602c26706cd) (w 0x16b45404c078a12 0x302618886a49503 0xef2605c4050759 0xeaa606c4cd0982)) (q (w 0x303e028840308e6 0x304638487b90b95 0x1162609c32106c5 0x17443594c15899e) (w 0xa661108298982f 0xdca60cc33d06e5 0xa6435c4c1b867e 0x4dc007429986f2))) (q (q (w 0x291e33e8a46983b 0x297a60fc6ed1835 0x235252fc6750c02 0x28e246ac48501fe) (w 0x41423c4a39808e 0x20442d088149843 0x30960dd82d69847 0x258260dc6e71835)) (q (w 0x1a40074c278de2 0x30ae20f86269853 0xeb2616c41f0a51 0xdca617c4790806) (w 0x1140964c318686 0x1a0c5e14c33824e 0x1bfc3ba83869787 0x30de36f86e0986b)))) (q (q (q (w 0x294a61cc5df0d75 0xa2c1b74c3b8b36 0x30de3328c368517 0x158261ec4b11159) (w 0x1bc0914c3f8a86 0x4340074c4181d6 0x11ea622c1071887 0x137445a4c47887a)) (q (w 0x312e12986229893 0xfe2626c0df08a1 0x2a741b743f387e6 0x314626786b8989f) (w 0x155a629c113188d 0xd9a62ac53f0b2a 0x114262bc3131686 0x150c3364c598926))) (q (q (w 0x31761888a8a98b7 0x116a62fc6830c99 0x24d2630c457005e 0x5b408c4c6380e6) (w 0x319e150864c98cb 0x1ec2634c24f02cd 0xc3c1b34205840a 0x19d430086d68f63)) (q (w 0x10f424188aa98d7 0x31be208853298db 0xef24f2c4fd13c9 0x140c36e4c71884e) (w 0x59a63ac60718e7 0x19ec23d4c778802 0x31ee174812698f3 0x1ada63ec60d0b21))))) (q (q (q (q (w 0x141c36e4c7f8cde 0x320e28a86dc9903 0x19c45714c858c0e 0x177c33788d895c7) (w 0x32263388a68990f 0x492645c5dd0d75 0x8607581530042 0x11ea5f6c68f17d9)) (q (w 0x48a646c4790806 0xe8c4494c8f80ea 0x324e13583649923 0x116264ac68311b5) (w 0x14423c4c97899a 0xe9423b4c9988ea 0x327618888909937 0x161c0df84090c2d))) (q (q (w 0x43c23f4c9f8b1a 0x17442eb83929943 0x329607d81669947 0x49264ac4e91929) (w 0x5ac4b74ca781da 0x32ae0cb82cc9953 0x275a656c3a508fd 0x120c4ebc67101da)) (q (w 0x1d1c1b74caf887a 0x32ce07d8ca69963 0x305a65ac4110a45 0x16e45714c178cde) (w 0x19643318c98996f 0x28fe51f86b89973 0x235a65dc6f30a69 0xa4c3224cbd8bd6)))) (q (q (q (w 0x3306015814c997f 0x116a661c061023d 0x17445e04cc58882 0x326e0818c9a9783) (w 0x89c2f34cc789fa 0x332e2a185649993 0x116a666c4f7123d 0x19bc51a4ccf89a2)) (q (w 0x33461908360946b 0x1292624c6711891 0x3a669c4f90d2a 0x198c3594cd59932) (w 0x19c41e883d508ae 0x25b6189896c99af 0x336615083210591 0x189266dc4431931))) (q (q (w 0xc4415d4cdd84da 0x10c404480c299bf 0x338e3478a3499c3 0x2fb2672c3ff0c79) (w 0x339e33b8bed8dc6 0x18f2674c1790ac5 0x3fc0924ceb8c16 0x33be1d6847499db)) (q (w 0x11e2678c31905c1 0x5bc4dd4cf38886 0x110c285847899eb 0x1aec2dc862699ef) (w 0x33ee1a882e099f3 0x239267ec6790cd6 0x19fc1704cff8dde 0x340e1728c269a03)))))) (q (q (q (q (q (w 0x1a3c2e886e30d65 0x19e44df4d058cde 0x341e19f82d6937f 0x3426267867108ad) (w 0x229e26786e5114d 0x342e013802f0251 0x14ca4edc67f13b5 0x129c35d4d0d89c2)) (q (w 0x34463a281ae9a1f 0x33ea689c2230329 0xc441b14cfb8cf2 0x11e41d48be69a2b) (w 0x3a5f3c67b08ee 0x91430b4d1781d6 0x237613c88dc9a33 0x161a68dc67d05b1))) (q (q (w 0x124c1da4d1d8cea 0x19f43874d1f879a 0xc9419388e88e1f 0x348e01881949a43) (w 0x15e42be82390351 0x349e2a187d09a4b 0x1ae2694c6ed1509 0x2ee41054d2b8de2)) (q (w 0x36c070870c9773 0x130c2218ccc9a5b 0x34be07e82d6999b 0xaf2698c0a905ca) (w 0x110c60347cb8f96 0x3ec0924c078cee 0x34d624481269a67 0x1c40c6828703ed)))) (q (q (q (w 0x41424284769a6f 0x349e2d58d269a73 0x34ee32986610d69 0x19841ba8a2b11b9) (w 0x2bac0c54d3d8cd2 0x1d543a8870b0e76 0x350624b87b29a7f 0x193415e84671a5a)) (q (w 0x85c3554d438aea 0xed43aa84b51a8b 0x38406d8d2d0e16 0xfbc6a182bd0576) (w 0x11a42ba864d092e 0xc441024d4388ce 0x193424b8d43061e 0x350e23384690aea))) (q (q (w 0x351e127840d0c29 0x351618a8d450575 0x11a26a4c2e5183d 0x119a6a5c2cb0082) (w 0x1e343464d4d89d2 0x288e33e8a229a9f 0xb5a6a8c5bb1521 0x119a6a9c1b1069a)) (q (w 0x28226aac6e109c2 0x343c2274a09837a 0x180433a89b29a1f 0x107c0b788e29aaf) (w 0x198c23f4d5984e2 0x198c23c4d5b8dc2 0x1a0c27486c69abb 0x358625884509abf))))) (q (q (q (q (w 0xeaa6b1c5cb0d49 0x48a6b2c589080a 0x1f426b3c10100da 0xaac16c4d659aca) (w 0x26b625389ac9ad3 0x17926b5c2e506e5 0x1ada6b6c3e3044e 0x198c22f4d6f89ba)) (q (w 0x278e06a89e29ae3 0x35ba6b9c2e906e5 0x9ec4f84d6f8ce2 0xff429d49f180ea) (w 0x35de344864c9aeb 0x25226bcc10d02cd 0x19f45044d7b87d2 0x35f61558a2a9413))) (q (q (w 0xd9a6bfc4110a4d 0x12c454b4d8182da 0x361607f81269b07 0x361e17480730259) (w 0xe4252ec59714b9 0x362e26f8d898062 0x19126c6c5d90d71 0x28fa6c7c5d7085a)) (q (w 0x12045344a3f89a6 0x1b6a534c43d0ce2 0xf741c94d918d02 0x11643398b0e9b27) (w 0x25826cac45b02a6 0xf8c6644d9785ca 0x187e30f8b549993 0x355a5aac6e7190d)))) (q (q (q (w 0x1bc44824c878dc6 0x36662cb8a009aaf 0x335a540c6751501 0x19bc5e04cd787a6) (w 0x314e33f8c529783 0x359a671c6e319c5 0x131c3d64d6785ce 0x16562ca89248f5b)) (q (w 0x2d12492c5971699 0x2dac45b4d9b896a 0x2f9633b8be4916f 0x2bf26cec6f31451) (w 0x19645464afd8b42 0x2e2e33a8b8a951b 0x1ee03d800900f9 0x1f614d82070539))) (q (q (w 0xa6e21d83b70871 0xa762c5865b0b1d 0x2e5a21cc5991569 0x169443a443b896a) (w 0x604469458b8b3e 0x12a425783b48b1f 0x14fc0c08558956b 0x367e26b88e4972f)) (q (w 0x1fca6d0ca331011 0x44440d4da393fa 0x2e5e2cb8b969b4b 0x1ae46d3cd6d02a5) (w 0x36ae0cf89b69b53 0xafa6d6c7930c99 0x1740ed4daf8312 0x1b9449d4db18342))))))) (q (q (q (q (q (q (w 0x36d60cf82ca9b67 0x36226dbc3db0d71 0x122c29a4d8987b2 0x2cde33c8b369b73) (w 0x36ee17982f5058d 0x8bc4cac9950af5 0x19e43364dbd8466 0x134c1de4dbf8d1e)) (q (w 0x6d40fc4dc18986 0x3e40074dc380da 0xe5c49e4dc58206 0x1d4c3d384f29b8f) (w 0x372e2de85549b93 0x373633b844308fd 0x30d41da84ad089d 0xaa41654dcf8e1a))) (q (q (w 0x12d44bf844e9ba3 0x374e11c85fe92ff 0x212a6eac4870259 0x183c3704dd794f6) (w 0x376e07d81229bb3 0x3a6eec9471431 0x27dc2c84ddf81ea 0x107c42549f78cea)) (q (w 0x35d66ba85349bc3 0x11fa6f1c4d70d75 0x14da6f2c67709fe 0xb5a6f3c42d09aa) (w 0x18926f4c33d05c6 0x34226f5c22d0472 0xd144ff4ded8902 0x37c606f87b49bdf)))) (q (q (q (w 0x18843128213157d 0x30160b48c049be7 0x2c280810917cd 0xf242df88e89beb) (w 0x1b1a6fbc5590aae 0x1b226fcc68909da 0x1e241d04dfb913e 0x13b427788e89bfb)) (q (w 0x1af615186bc9bff 0x10bc700c4290779 0x380e3728b36885f 0x381629383c30a49) (w 0x381e03681b503f5 0x382638587490359 0x382e40082e71055 0x383638587490351))) (q (q (w 0x99e597826711d1 0x1622707c89705b9 0x38462a181b70b56 0x1c42709cd2d0769) (w 0x385e0328e158dfe 0x38660c5870b0e79 0x386e3a887450351 0x353a70ec4ef0d99)) (q (w 0x353e3268451092a 0x137c70fc4cb0779 0xd9c18d8baa9c43 0x192c2bd4e2386c6) (w 0x312e2dc8c4a9c4b 0x389e0d28327129d 0x111433f810b08f1 0x36de1ec8db69c53))))) (q (q (q (q (w 0x14ea715c181057d 0x89c0a94e2d890a 0x41417282da9c5f 0x276a718c66b0cba) (w 0x1e7425b49db820a 0xeb423b4e338e9e 0x6470c4e3597ce 0xdd270cc2bb057a)) (q (w 0x8e44a74e378442 0x12b469088e911ae 0x38e618a830d096a 0x17c436383eb0c41) (w 0x38f60c382ba9c77 0x19ec0dc83a90b19 0x139c271878e9c7f 0x17ee11985fa9c83))) (q (q (w 0xb5c47c81b112b1 0x391648786e09c87 0xf7e1ef83d50a65 0x3842723c1970b21) (w 0x3b40934e498cfa 0x39362d485889c97 0x393e3c787850741 0x1642650c3a91941)) (q (w 0x41416e4e518756 0xa840cf82c69ca7 0x395e07281269cab 0x46a616c16b1859) (w 0x2c842114e5981be 0x396e2e188e89643 0x1b626eac0ef1ba9 0x1c346fe4e5d8cea)))) (q (q (q (w 0x16441ca846a9bfb 0x348c2af4e5f8cfa 0x1e443264d238ac2 0x398e08083aa9cc3) (w 0x3a732c1050255 0x13a449c40cb8196 0x399e26885369273 0x37b2734c9a9058d)) (q (w 0x10f46304ded887a 0x11e2735c4cf0ce2 0xc3c71e4e6d923a 0x39be1738d2e9c7b) (w 0xb5a738c0ff0245 0xc3c3ab4e738222 0x195c16c4e758612 0xa8c1528a989cef))) (q (q (w 0x39ee0bf81de9cf3 0x11a270ace1500c5 0x5b41b24e7d8736 0x3a0639d87509cff) (w 0x3a0e34284ad0d45 0x2ce60cf8b39058d 0x2572742c10505ad 0x78c0e24e87833e)) (q (w 0x14c1d64e89808e 0x3a362f788e89d17 0x1a92747c4b11325 0x1c2c3a44e918d06) (w 0x3a5619e8e729d27 0x23a274bc0df08a5 0x2f9a74cc5bf0b7a 0xeb274dc0ff143a)))))) (q (q (q (q (q (w 0x35c6004e9d809a 0x24f2750c0dd1d3f 0xa8c15d493d81ae 0x13ac2fa86c69d47) (w 0x140424085329d4b 0x41c4e64ea789a2 0x15624e6c441055a 0x29720c1c1830706)) (q (w 0xed2754c1a10736 0xc745cd4eab89de 0xfa61f484649d5b 0x38ca757c0610845) (w 0x8d40ee4eb18786 0x1d440ce87049d67 0x3ade1e685289d6b 0x1a8a75cc26d06c1))) (q (q (w 0x2a9a75dc6850926 0x3af629285270956 0x3afe343830d0d49 0x23a2760c3c50b9d) (w 0x56405d4ec38422 0x3b1e1bd84529d8b 0x12ea68ac16d1a29 0xf1c764c78b0f42)) (q (w 0x3b3617183789d97 0x4d2767c03b08d1 0xaa4768c0c705f6 0xed4395870d1586) (w 0x3b563a687429da7 0x188276bc3c30c4d 0xf0e2e086a30786 0x6b276cc111145d)))) (q (q (q (w 0x19fc76c4ed59daa 0x2a9c2e086209db3 0xc8c18e87549db7 0x17ac50588989dbb) (w 0x3b7e32a88d49417 0xd82770c02708b1 0xb941bc4ee384d6 0x1bcc26b86b89dcb)) (q (w 0x272e07889ca9dcf 0x1162774c1970afd 0xac0a94eeb89a2 0x3bbe323857a9ddb) (w 0xc5a778c5eb13e6 0x2f52779c7090ebe 0x8f42bd4bd58966 0x72c15d4ef5846a))) (q (q (w 0x3bde1508361129e 0x324a77cc21b0c4d 0xc646554c9382de 0x3bee2448d329957) (w 0x46a77ec0e10e09 0x1040ee4eff80ba 0x3c0623483a10076 0x3c0e1fa83eb0c49)) (q (w 0x1f5a782c1691375 0x141c7014f07812e 0x393e72784689c07 0x11a2784c01d03bd) (w 0x3c362338f0b87de 0x113a787c6e51535 0x39f43864f11986a 0x10ec2e086269e27))))) (q (q (q (q (w 0xe1c249844e9e2b 0x387278bc77f076a 0x12543264e1d9dba 0x3c6e1f888d09e33) (w 0xef278ec4ef08ca 0x19d449d4f1f8a0a 0xecc25d4f218c02 0x11a41f783a09e47)) (q (w 0x3c9e1a88c869e4b 0x1c343c48f2508cd 0x2ea62568ba88f13 0x20fa792c5c90d49) (w 0x3ca641a881b1c06 0x76c0ef822d035d 0x131426a83bc9e57 0x1e741f7874e9e5b))) (q (q (w 0xf1c62c84bb08d2 0x462797c45108a6 0x76a798c4510a3a 0x3c2c6e44f338082) (w 0xe0c7678ed29e6b 0x114c08d8c59078e 0x119c23483ef08a2 0x1bcc26b8db89da7)) (q (w 0x3ce63ce84ba9e6f 0x367a79dc6810d8d 0x1a1c6b14d9f8dde 0x1d3c4748d638f72) (w 0x1a1c3524f3d895a 0x3d062b9864c9e7f 0x3ce63a78f3d1e71 0x3cf640d8b37107d)))) (q (q (q (w 0x3c5a7a1c5750c99 0xf1c61a4f178762 0x3d1e00b8c349e8b 0x46c1f780171289) (w 0x5c08f4f4988d2 0x3d3609c815e9e97 0x119c7a4cc591e91 0x3d3e2288453078e)) (q (w 0x3d466fd85770599 0x6047a9c6a10581 0x1bcc1ba4df19be2 0x3cbc6f884509eab) (w 0xf1c7a44df188ce 0x119c6f8845108a6 0x1a0c4bf83b49be3 0x37c27a4c4ed09de))) (q (q (w 0x15e47954df181be 0x23a43a683f50e86 0x3d5e0ed81df045a 0x3cc27acc16d0a51) (w 0x3d762338f5b81be 0x61c1604df19be2 0x37c44044f5f861e 0x23ec38382e09be3)) (q (w 0x1bcc35b83750cb2 0x317c7974f618cde 0x1c341d082a50a7e 0x1e14234811b0076) (w 0xf1c27783b50f1e 0x114c1c18c5908a2 0xc4c7924c5f81be 0x3d8e70187ee9e4b))))))))) (q (q (q (q (q (q (q (q (w 0x19d430783531365 0x3d966f887f29367 0x3d9e40e8e03109d 0x3da62298ecb08a1) (w 0x19d430085071275 0x15c62b8864c9ed7 0x12b4474830b1e71 0x3cfe1858f3e9e73)) (q (w 0x108a7b6c6f111c9 0xb946834f6f84de 0x1cf43be83869a0f 0xe5c0cd88e88efb) (w 0x344668887509ee3 0xb6a784c0171e11 0x1dca7b9c2e5067e 0x29444914f75867a))) (q (q (w 0x7042c64a519de2 0x1a045c982da9eef 0x27d416d4b938cb2 0x4c00c81de9ef3) (w 0x25c03480549ef7 0x95e12b87509efb 0x3dfe0bd830f0581 0x77a7c0c08b001d)) (q (w 0xd345db4f838426 0x17327c2c773176f 0x6043da82c10436 0x3d843378b629f0f) (w 0x20946cb88769ec3 0x19941728f789f13 0x177c35b88290cb2 0x1ae47c4866f19fe)))) (q (q (q (w 0xb9460c4f898de6 0x113c56a87b69833 0x2094681887695ab 0x3e362f986cc9f17) (w 0x77c05bc0b71c29 0x86610882191f1f 0x1d4404a817b0576 0x37f472a8327064a)) (q (w 0x1dfc1c383af0782 0x384382871d1a5a 0x2d9a38ec2a101b6 0x5ec2b44b67864a) (w 0x1527c8c1810542 0x1d147954f93812e 0x3e560ed87511ee2 0x3e5e34582f30d95))) (q (q (w 0x16a430085431a39 0x21ac701887a9f33 0x10b41de4f9b904a 0x3dca7cfc4271f3b) (w 0x1dec1c34fa18cf2 0x1dee1e384bb0f42 0x15023d0c78d0f29 0xe1c4a28775072e)) (q (w 0xf1c3bd869f0c9a 0x3e9633c82e09f47 0x1d427d3c2e5024d 0x1e3a7d4c26504b2) (w 0x95a7d5c4b5095a 0x135c435425784c6 0x3eb626b884484c7 0x95c1168e1503b5))))) (q (q (q (q (w 0x3a8a7d7c7050ea2 0xebc7914ea3861a 0x9de05982769e47 0x3dbc3104fb18842) (w 0x2dc0ee4f6f9f62 0x2a647d781d8816f 0x19342ba81d89f63 0xc5418b87b30422)) (q (w 0x1d8638287611f62 0x114a563cac703b1 0x3c427a2c4511e8a 0x1eca788c3af1e46) (w 0x7627d9c49505f2 0x5fc4694fb58332 0x2eac5634fb781c2 0xa8415d830f0612))) (q (q (w 0x1c343d28f10958f 0x3dbe0418f6e9e23 0x3ebe1088dbb1f5d 0x18847c781d104ed) (w 0x9de17c864d0a92 0xd8417e831f0ea1 0x5cc3ca826b0c9a 0xc440bd8e231b6a)) (q (w 0x388e39882a1158e 0x113c7dcc3c90d55 0x373e3828fab1b9e 0x3eee16382fd0c99) (w 0x1fea7dec6490d45 0x22127c5c8371f16 0x3efe401882d1b2e 0x2a6a7e0c4df0779)))) (q (q (q (w 0x20a42ef8679121e 0x19bc3478c170d66 0x1b94371886e9f87 0x21dc3718b369f8b) (w 0x322c1de4fc7904a 0x59c370813b081a 0x20a433c835102c6 0x3f1c3378fc30dc6)) (q (w 0x12c0e24c8b8d1e 0x199430486011f4a 0x3f2633c86db0dba 0x3f2e0078011070d) (w 0x1b8c3ff80fd1051 0x322e7e38c8b1f86 0x1b8c7e1cb371039 0x10343704fc789c2))) (q (q (w 0x3f3e1de8fcd82ce 0x132c26f80fd06a2 0x3f1c3ff88290cf2 0x3f46270868f1916) (w 0x3f41a88fc902cd 0x119c7e8884c9f93 0x1a441de4fd19be2 0x213a7eac4271fa7)) (q (w 0x1e8c7914fd19fa2 0x173459387bd09ce 0x1ed462c8f7f16b6 0x208a2e6c18108a2) (w 0xec7994b27966e 0x3f0e2708fc29e67 0x3f0a7ebcb371051 0x3c844134fc39f8a)))))) (q (q (q (q (q (w 0x39043828ea9166e 0x13843718ad506fa 0x3aa6047815295ab 0x103410583bd09be) (w 0x4ec09c8d470c1e 0xd440b181670dc2 0x1ffc414867901fa 0x13843478fc315aa)) (q (w 0x2b5606d80e101aa 0x37c423385cd109a 0x3cce79984689e43 0x3c867e88f21109d) (w 0x5ca7e1c0e11289 0x3b741b0836304d6 0x14da0b9c17b0572 0x211c7d68c171faa))) (q (q (w 0xefc7e8c8450dde 0x3f427e1cfc31fb3 0x3b241df846709c2 0x3da42708fc3089e) (w 0x119c27484ed09de 0x3f0e426884b1e42 0x3f461da8b5b1689 0x3ccc07080db0e1a)) (q (w 0x13bc7e181810b9a 0x17362338f2109da 0x20fa790c8e51f15 0x3f1c7eb4fbf9f7e) (w 0x3f244414fc389c2 0x3f0c7e3c8011056 0x3f0e2708b6b1f7e 0x3f2637786f11069)))) (q (q (q (w 0x1bcc60c4f219e42 0x1ffc437883b1052 0x34c40b34f219e42 0xcf407e8433084e) (w 0x220c43886f50a6e 0x3c8441e88011056 0x3f52698c451094e 0x3e2c29b8c17085a)) (q (w 0x21ac7b688349e43 0x34ec2b34f219e42 0xed46968f3302f2 0x3c84131866f0ba2) (w 0x129c2278fd906f6 0x3e22131cfc91e42 0x20ec41480fd09ae 0x98e13187ff10de))) (q (q (w 0x21c469dc6f51b2d 0x20f4400882b1106 0x13b42778d3104c6 0x98e2708fc309d2) (w 0xa947c387050f75 0x114c15f8b5b0706 0x3f1a698c18108a2 0x13845b58fbf15aa)) (q (w 0x98c0c08f331a62 0x2b566f884670b9a 0x2b5427684ef1fa1 0x6047998d311a5a) (w 0x119c6f885cd04c6 0x189c28d8ec884c7 0x31647bf83c7157e 0x9b4781845108a6))))) (q (q (q (q (w 0x2b561e486268b9b 0xf3476b4d318782 0x3d8c4014ed79d92 0x2c9e59388729e43) (w 0xa46894f639ece 0x1984689c5670053 0x3db633786bb02a6 0x1b842f488e10c45)) (q (w 0x208c34783510cf2 0x3e6c3378f6710e6 0x3f426f8fce91c3 0x21cc41183510cf2) (w 0x238435784d70ff2 0x9b427084911ec6 0x1e9c69887528923 0x9b4781849109e6))) (q (q (w 0x3c0c2498ed68923 0x113c248884c8d5f 0xed2248c26d0d5e 0x2afa470caa715aa) (w 0xd9c28f86270792 0x34b4799817b0572 0x17341368f0311c2 0xae47994ad589c6)) (q (w 0x2ad428e8d2d06ce 0x9b47818ad5089e 0xc3c1b04ad58b9a 0x189c36283c9157e) (w 0x34c61368f0319ba 0x1cd469681731e65 0x34c41e083b50f1a 0x1abc248844f09da)))) (q (q (q (w 0x9b478185cd15aa 0x124613184671be2 0x173633c833f15d9 0x31fc39ac825106e) (w 0x19947b94ad58d1e 0x34c6379887298ff 0x20b276bc4d715a9 0x2b6476b88031ad6)) (q (w 0x21c26b5cf29164e 0x20f4400882b1a92 0x1b9441a4ed7910e 0x34c441f4f298dce) (w 0x138476b8d6b1e52 0xb9456c83729a63 0x2b54401883f105a 0x26fc40d4ad589c2))) (q (q (w 0x2afa6b5c68f0dce 0x94c0ec862702f6 0x3f416b836f032e 0x20fc41682e515b2) (w 0x138456a8d6b1006 0x1b8256acdf30bd2 0xcfc33c80fd18fe 0x221c41e88011056)) (q (w 0x146c6f985e915aa 0x2b5627084a7095e 0xdd263fcb371035 0x1b742f48b1f1896) (w 0x3db258fcc7f15b2 0x82c1de85df09be 0x4ec09c824f081a 0x1fc407e816302ce))))))) (q (q (q (q (q (q (w 0x35ac37386d11036 0x1cd639a866f163e 0x2c7e0cb805703b9 0xdbc16b812304a6) (w 0x20b456c82e501fa 0x138439a8803107e 0x312e07e8d348e6b 0x20f4400882b05ca)) (q (w 0x113c06a837b0e6a 0x139c2718ad508a2 0x118c2258d310a32 0x124413184671be2) (w 0x13b42778f688e6b 0x2b5639a846709d2 0x38427784ed1289 0x3b943798c4a98ff))) (q (q (w 0x3cdc3fc4d3185ca 0x94c698881c9a6b 0x31fc1e083c90c4e 0x31fe06a84630896) (w 0x14dc0a78429135d 0x34c441187d90de6 0x1abc1df825304de 0x31fc22784a71d92)) (q (w 0x2b5406a882f1a6a 0x13846f884630896 0x13bc27684e90922 0x1abe131873508ce) (w 0xdec2b3822106dd 0x29840ee473588a6 0x354091805700de 0xab400781930e6a)))) (q (q (q (w 0x19f43b982db0cae 0x12c12481c50a86 0xcf416b8167032e 0x21e441580fd05ca) (w 0x1244357883d1002 0x186423384e11be2 0xa94386449184c6 0x1ed415f83831a3e)) (q (w 0x3c2c0c0845108a6 0x1cd61518fb08d5f 0x249424b864d0b7e 0xfbc6fe83b50a7e) (w 0x36c070837d08d2 0x60479986af1a5a 0x124c72084ba935f 0x1e944d7844f16b6))) (q (q (w 0x38406d8d2d0e0a 0x12440c08f330d5e 0x98e2338df104c6 0xf1c3bd84e71289) (w 0x3edc228845318b2 0x1ebc78884f28923 0x19340b984970ef7 0x34b45638db50f26)) (q (w 0x1bfc39687050e16 0xa846a5849101b6 0x67c6fe41739f6e 0xecc78b49af8596) (w 0x36c696877b14c3 0xc9434582fe95ab 0xa840bd82b90ad2 0x3954362857e8ad3))))) (q (q (q (q (w 0x25410c4c7f833e 0x193417c831703fe 0x15a415d8c7f0f26 0x13bc09983b50782) (w 0x5d456a871d09da 0x1d7c3968d2d0542 0x1c6c00387270dfe 0x1dea17cc0db0e06)) (q (w 0x36b22b4c0db1a5a 0xb2c164819f0d86 0xbe422784930ad2 0x119c2488d2d02e6) (w 0x98c1508d4b1f6e 0x26bc23441739be2 0x124406d817309ce 0xa846a58fb708ce))) (q (q (w 0x7447b7417384c6 0x108410c80831f1e 0x74637f87590e2a 0x1884211826f0c45) (w 0x6646e9809503a2 0x1c0c38d81811b56 0x1bfc396817506fa 0x6047d78954812b)) (q (w 0x19342a4809483a3 0x1f1c3cd83b5092e 0x25615081d106fa 0x8640418277062d) (w 0x2541f583f707ea 0xdf40ba81d10332 0x1c5469681810542 0x1bfc3af87590e5a)))) (q (q (q (w 0x124c25d409581b6 0x13b475541d196b6 0x744227837d012a 0x25669687a50302) (w 0x139c7208ab51689 0x1c2c3828ac7012a 0x234c15d80db1a5a 0x3edc6a581730302)) (q (w 0x119c6f882630542 0xed478185ca812b 0x746785894482e7 0x74210ccfa308d1) (w 0x114c62c8451096a 0x8b47ca8f5683a3 0x77c32582a3062a 0x5c15f82c103b6))) (q (q (w 0x12d40e8800102fe 0x746228845318b2 0x113435483c91869 0xadc79982b50c92) (w 0x3eaa131c0db01c2 0x38479987051e16 0x98c227827781b6 0x5ca131c1d1056e)) (q (w 0x2ea46a286ab0792 0x1efc1888b471756 0x150c3008e4c82e7 0xcfc36d42f98cea) (w 0xae435544918cf2 0xc343b08dfc8ad3 0xec46e784690572 0x3d240b98387075e)))))) (q (q (q (q (q (w 0x384696870b0efe 0x744226826301b6 0x2ea47dc8f348d53 0x1aa479982b9115a) (w 0x119c04a81d1089a 0xf244a2471d9be2 0x1c7427384e30d56 0x11343548f330572)) (q (w 0x119c04a81d101c2 0x3c2c1da46a99be2 0xe6c533471d9a5a 0x1a943c885cb0342) (w 0x1e9c27986830c9a 0x3eac3c687530f7a 0x3c2c25a84930962 0x9dc0bd82b90e3a))) (q (q (w 0x1aa42278493096a 0x25423381d104c6 0x19342e487348343 0x11a46fe853f124a) (w 0x36c38e83b3092e 0x366c79986af01c2 0x119c6f881a10302 0x12c410c41a1812a)) (q (w 0x11442298c59057a 0x15fa0e8c2a11f6e 0x8bc05b4219833e 0x20c69f8199129e) (w 0x1bfc38a82a102f6 0x20c34f82ba8107 0x8643c9864d0d0e 0xfdc1fa8e2302ea)))) (q (q (q (w 0x12d47d583ef07d6 0x1c143858d2d0962 0x74406d86ff0e5a 0x20e7db82a11a96) (w 0x7446968fb714c1 0x1d5205bc2a11a96 0xae418682571f6a 0x14a46a286ab02e2)) (q (w 0xed427983c10792 0xe1a10cc7af0542 0x5cc05b8219075e 0x3d243968083089e) (w 0x1bfc38587050efe 0x37c40e880db1a5a 0x352c7db809508ce 0x253a041c1a10542))) (q (q (w 0x1d540cc8955045e 0x36c18683150e16 0x20c0c088d30576 0x6841508fb71a96) (w 0x36e43fc4083812a 0x2de00d8944812b 0x20a20b9c6610abd 0x36ca0d0c8230dde)) (q (w 0x157a0e8c6750c1e 0x6c6fe42198b52 0x98e136862684af 0x3eea10cc5430431) (w 0xb143264277854e 0xece2a0864c858b 0x28321fbc687160d 0x329400746a98dea))))) (q (q (q (q (w 0x1c56129836e8d5f 0x1d5239ac10d05ad 0x2dc227475f863e 0x124c6e440b788a2) (w 0x8d446b47619e16 0x1ba404a477b8472 0x372204ac8030ffe 0x192435247a79a42)) (q (w 0xa0c3028a20935f 0x7240414283837a 0x29861498ecc8107 0x299e37686eb10dd) (w 0x2b1e58185bb0ad1 0x358454286eb0ffe 0x3d6c04188010fda 0x2c1e6a58e1295ab))) (q (q (w 0x2f646b082a106fa 0x139c7ad8b459002 0x3d6c3f84c7f89c6 0x237256acc7f15aa) (w 0x1bb424883770d2e 0x31343fc87ed0fde 0xdde7b2808315b2 0x379c30384c50779)) (q (w 0x2563fc87ff012a 0x188475d83eb09e5 0x34b43d780950b76 0x1b746a585e908a2) (w 0x1fe41a286ed0542 0x1384231844b1002 0x2b542708377189a 0xdde62687f0812b)))) (q (q (q (w 0x254248cc4d1005 0xa846a5409586ee 0x2a14375884a86ef 0x2b54563884c95ab) (w 0xa846cd8b06958f 0x2b1c17487ed102e 0x139c04a81150106 0x2a12563c45109c6)) (q (w 0xfac57c4a6794ce 0x21342dd8ebb1b92 0x2b1c533844f06fa 0x2b1e174880894cf) (w 0x20bc04a8a670106 0x299e1bb8d2c812b 0x213a46fc6f511bd 0xa146184095812a))) (q (q (w 0xe542344ad586f2 0x2c1e549894495f3 0x35f2618c2931649 0x9e414288dd12d2) (w 0x2382580c3451602 0x2c0412987ef14ce 0x2f6428c8f6506de 0x2c063ff8801068a)) (q (w 0xc340b8825f0ea9 0x38644708c7f8e62 0x351469687050e16 0x2c043f682a106ee) (w 0x36c61887ff160e 0x20c4008bd901c2 0x139c27180df1eca 0x15943278a789603)))))))) (q (q (q (q (q (q (q (w 0x9e40f781e9050a 0xd1454283751a7a 0x113c1bd87f90dda 0x13847b284910ff6) (w 0x37c04a84911602 0x63c2ea85609603 0x2c042284ca58b5e 0x18ac317855e9603)) (q (w 0x1b74327865b164a 0x138437583451746 0x3c544a2462b86f6 0x31fc70c462f8036) (w 0xa841bb87050e16 0x94c5a1836f0fda 0x138c58383450c5e 0x36c227801b09ce))) (q (q (w 0x30d2317c08308a2 0xd141ba82531e2a 0x1bb46a4880506ee 0x18ac40a862f101e) (w 0x1144227801b01b6 0x20c40c88171022 0x2565808115012a 0x3ec32f86df1aa9)) (q (w 0x4e40b18165060e 0xa4414288dd12d2 0xd14174836f04f2 0x18ae6a28e18860f) (w 0x238212fc25f02e1 0xaec6968e19041e 0x36c04182a106ee 0x25427083068c5f)))) (q (q (q (w 0x17542b140959602 0x213a183c5af031e 0x390a04ac82f012a 0x199436d4b0186a2) (w 0x19e407e83511196 0x1cc412f8750960f 0x323c61b816684bf 0x359c07e83511196)) (q (w 0xec42794c378cf2 0x23741b74c7f875e 0x34d606f87f29a63 0x1b9c56a4d3d88a2) (w 0x20c4044d3f85d2 0x25604a8d3d1a7e 0xba4658818f03f9 0xdcc19a88dc9a93))) (q (q (w 0x254427433586f2 0x18a46d44095905e 0x1ae4327866f1b66 0x18a629b868f0d6e) (w 0x1ff26b5c0df0fdd 0x37c6968d9b9cfa 0x373e1ab8b8b1b6b 0x2cf26f8ca671ad5)) (q (w 0x315c3aa4e13863e 0x390e7ac87f29c47 0x139c1e08df10769 0xa843154df189c6) (w 0x2d14188837701b6 0x35ac6f88f591002 0x114427184e70106 0x2a046da462b889e))))) (q (q (q (q (w 0xf041da8dcf0cc2 0xd4472183570dfa 0x138c27384e10c56 0x14647b28451089e) (w 0x2d165a38e229503 0xdf44234db59c26 0xce04280329b9f 0x1cec6f8c5530315)) (q (w 0x192472082bb1a8a 0xc4435586a70792 0x8bc1b14e13902e 0x2d161888b4506ce) (w 0x30dc2288a671056 0xf0428f83b50f1a 0x35427184e709c2 0x113c228801b1c26))) (q (q (w 0x12240964e238106 0x35422587d900ea 0x146423183b514ce 0x390e0b784e309ce) (w 0x20ac726c3110d55 0x1aac1ad889e9d57 0x3934426489f92fe 0x384c7218ecd8792)) (q (w 0x14a461b844f0036 0x13840418e131c46 0x1144227801b01aa 0x172a76bc0951502) (w 0x19246a282bb0aa6 0x382c75583110d4e 0x1ef453382e7022a 0x138c27383b50f1a)))) (q (q (q (w 0x113c228801b1c26 0x3b34772c083012a 0x1bf430c8a811dae 0x254227851906ae) (w 0x474767870c9503 0x227a06cc16d01b2 0xaea44fc44f0792 0x1a9c0c58ed78c92)) (q (w 0x20a418885bb0b86 0x170e533882b1d56 0x113c00d8e431c25 0xc7c18d8d429c87) (w 0x11a445282cb04ae 0x3aac06d83770542 0x388c2948e430792 0x113c22884e70c56))) (q (q (w 0x200212bc083012a 0x350e06c897992f2 0xf044bf8f591001 0x1b6c3408d43076a) (w 0x1144227801b06a2 0x138412b8b070cf2 0x2a0404a84e309ce 0x1cec30c85c284af)) (q (w 0x20c72083b51dca 0x113c00d84e309ce 0x170e04a862b08a2 0x299c470835f0c5d) (w 0x113c76685c28c57 0xed22e1c257012a 0x6c7ac80d90782 0x393206cc451089e)))))) (q (q (q (q (q (w 0x221c4168a671712 0x138c22784510b86 0x1faa2e1c09509ce 0x3f45a28c8f02de) (w 0x35412b8803110e 0x170c27384e301b2 0x113c228801b1c26 0x3642317c083012a)) (q (w 0x25e41a88a810cf2 0x138c06c84e11006 0x23862e1809509ce 0x221c3c683c91c99) (w 0x238417382570c5e 0x113c00d85c31c26 0x20c27384e308a2 0x1eac6da4257812a))) (q (q (w 0xec41d784f3113e 0x18be2d58cca8b87 0x158c2bc85ab104d 0x372441283ef07ea) (w 0x191c15d81790aa6 0x16e43538ba90c92 0x20c4028eab0622 0x254227837b04ae)) (q (w 0xaec2a98e18913f 0xa8472683111a8a 0x113c22880db06ee 0x227e04a8083113e) (w 0x227c1e485c31d55 0x95e04a844f04ae 0xaec70c820f06c1 0x227e2ba81ac8b87)))) (q (q (q (w 0x2386184830f0ea9 0x1fe212bc2571099 0x3b5c3534a8181be 0xc445a2c553160f) (w 0x1df40c54b899c9a 0x1a9c3248d450576 0x2e2472683110792 0x20c228844f0036)) (q (w 0x382c61b477d812a 0x114406a80df1002 0xb0c3be8817110e 0x95e270808304ae) (w 0x36627384e301b1 0x1df62d785d10ac5 0x1ad25c4cd4702cd 0x37c3ff4c8f8bbe))) (q (q (w 0x350e1ea85369997 0x364633a83531bb1 0x4e409b8f810415 0x3a6dac153029e) (w 0x53c04281371df6 0x299c1da4dd982a6 0x373c709c4e309ce 0x373e40e8451089e)) (q (w 0x1a3c42586e31469 0x384c1e085290c56 0x138c2738451089e 0x151c04a8257103a) (w 0x9dc3a843c19b9e 0x9741348549035a 0xfd478186211166 0x188a315c3ef07d6))))) (q (q (q (q (w 0xc7c12e894f0472 0xaec184830f0ea2 0x125c32685490a9a 0x125e150862b1b92) (w 0x3f144228fad0c51 0x95c2708083092e 0x1ebc63f870501aa 0xddc385874914ce)) (q (w 0x114406d844f0036 0xe1c1e08095103a 0x299c3bf87af18fe 0xf04228844f0036) (w 0xef21e0c84f103a 0x4ec1058497811e 0x38840a9814f0272 0x18ae3478d910c1a))) (q (q (w 0x205463fc2e7186d 0x2f8a6e7cb370dc6 0x1b7c00783bd010a 0xefc38e46df881a) (w 0x4ec36f8035077a 0x1b8420680d5026e 0x3f41a8816302ce 0x138c33c868f09c2)) (q (w 0x36422887f30e3b 0x1b9426b862881b3 0x18a622880d51502 0x17644828e1f0d71) (w 0x3f14437890f0c0e 0x20c63f880e97c7 0x114470180d509c2 0x25427080d90c52)))) (q (q (q (w 0x312a04ac3c104ae 0x307206cc2e70a32 0x3f4091814f00e6 0x21cc26b8d670c53) (w 0xb9c22880d501b2 0xf0404a88190922 0x20c231844b04ae 0x25425a8760812b)) (q (w 0x12c425a8dc881b3 0x11a41f780950926 0xf063768ad484af 0x124607580e5115d) (w 0x4723b0c1b71a8d 0x404479405980b2 0x254258884491e7 0x35ac79887ee95ab))) (q (q (w 0x1c147688ac29897 0x299c15f8453003a 0x1cae39583770542 0x1a3c370862b1b35) (w 0x37c696880106a2 0x312c33c84e101aa 0x39042738ab50e56 0x18ae04a8493095e)) (q (w 0x97415f82a31bed 0x188431285530a92 0x17a43f887ff1be6 0xd4437086e70dc6) (w 0x3cc4400868f166e 0x19e427384e108a6 0x2ad43958c4b0c56 0x139c28d84af1c82))))))) (q (q (q (q (q (q (w 0x3d3a2a4c0950926 0x2a04797462b9da6 0x209a2a4cad50a92 0x1a3c6da8d911cfa) (w 0x205a625c0351056 0x30dc4034d9b986e 0x30de4668d9b1836 0x1894179823d0665)) (q (w 0x26ee13889bb06ce 0x45440b8e0b1b35 0x312c041871d1b37 0x1e3c39580d51a5a) (w 0x124c2738ab5095e 0x2542538ad50a92 0xc246a7471d89c2 0xa9441382bd0a7e))) (q (q (w 0xe0c371870518d6 0x1a3c2298c8b1052 0x112c6ec4c8b9056 0x1d404a84a708c6) (w 0x82a6a7c083100a 0x53c0438db58272 0x353c3ec4dd982a6 0x129c38e8c8b1376)) (q (w 0x201469f881b09c2 0x1dc456a882b0106 0x1e3c395851b0a3a 0x4542738ab5095e) (w 0x353e04a84930a92 0xd4c10582870175 0x5840b38139028e 0x3ac00780fb012e)))) (q (q (q (w 0x1f6403a8d4f01ca 0x129c2708c8b1376 0x1c743b8851d0a36 0x20c4028d3f1036) (w 0x1e3c3958ad51056 0x4542738ab5095e 0x58604a84930a92 0x58401a89311895)) (q (w 0x1cac56a84a709c2 0x139c55a84af0f1e 0x58604a84930a92 0x205c41e8305001d) (w 0x3c1a888f28e3b 0x3ac38e8c1b100e 0x1c764668c3701ca 0x366c47982ad1a2d))) (q (q (w 0x382c07e83511196 0x1b7a466c115102e 0x26ec09b813b1e0e 0x373c0a781670dc2) (w 0x1a3c33c80fd06a2 0x147428d84a718fe 0x584466871d0ee2 0x2ad4257878f0e56)) (q (w 0x152404a849309ce 0x1b7e04184e115aa 0x205404b89bb0fad 0x2cdc1a886e302ce) (w 0x1b824ddc00f1252 0x1b8c46481670ec2 0x2cdc3b0c0fd06a2 0x306e173868f0cf2))))) (q (q (q (q (w 0x1b7c07280eb1376 0x1dc428e851b119a 0x1cac04181610e3a 0x139c55a84af0f1e) (w 0x2b542a480950926 0x1d84593416189c2 0x208c17386790d1e 0x20c407854909c2)) (q (w 0x152656a816110e2 0xf1c3d78d2d08a5 0x13ce2498dc909e6 0x3c8c3d2872b0f3d) (w 0x13ce1bb849309e6 0x25456a81610a92 0x58428c80d882c3 0x152639b818a81b3))) (q (q (w 0x58428c80df1e5d 0x1b7c79088008dbf 0x233236fc16101b2 0x20c40e80d91c06) (w 0x3660b086df09c2 0x205c40285cd100d 0x20bc17483c08dbf 0x1cae44f864c8e3b)) (q (w 0x146404a825709e5 0x25642780d902c2 0x34c206cc2e30669 0x25423341618272) (w 0x3c2448e56812b 0xcd62868bb084af 0x25ba279ce2f0d75 0x19944ff476182de)))) (q (q (q (w 0x205e156800e8f3f 0xdd244fc01d1e89 0x22fa466c13911ba 0xc7c4a749bb8cde) (w 0x18f24ffc5ff1ba6 0x2b562d686010512 0x2c9e18f825d06c9 0x8ac518ca310415)) (q (w 0x30de11a81ac9763 0x1caa625cdd11586 0xb2416586c3064e 0x31fe37980d88e57) (w 0x3a22645c06d1bb5 0xdbc09181b1036e 0x345e19e80fd1cde 0xde4698c2850e8d))) (q (q (w 0x35ce3798d4f9ae6 0xd9a6cdc2390359 0x17dc79c4dc9841e 0x17cc3644dcf997a) (w 0x37ce5db8e6e9bb7 0x28147084e0b8362 0x18a2708c67d1a4e 0x354314cd6705ce)) (q (w 0x113c25384531acf 0x387e10b82ba9c27 0x3b74364861d06c1 0x1a0c18886a513ba) (w 0x390e76e88d69c47 0x17ee36485fb06c1 0x20747098d3508a5 0x384e21385369a6b)))))) (q (q (q (q (q (w 0x34d44044e578dde 0x1bd44b04d358106 0x2edc4b9820a9cdf 0xcf40b081629d13) (w 0xb042a98dce9d57 0x388c36485fb0d4a 0x20bc18c820d0622 0xc1447981b51be6)) (q (w 0x18a407580e5001e 0xf1c22684a70d06 0x1e342748ec905ce 0x13bc1e387530f82) (w 0xc1604a84ed1a6a 0x20ba2fdcb1b06c1 0x114418880d51a2e 0x18a61738095115a))) (q (q (w 0x21342288fad1acd 0xc1404a84e90c52 0x13bc2768eca860b 0x2072314c09509d2) (w 0x13a462f4305860a 0x41c7e587f3012a 0x25fc3a78775021a 0x25427684ef0d06)) (q (w 0x85c00e8df08eeb 0x345e18886a50582 0x188a6b3ceab0fe1 0x317c7a74dcf8be6) (w 0x13843ba8d6718bf 0x1cfc2268d1709d2 0x34d418286831e92 0x1ffa3bac083012a)))) (q (q (q (w 0x1fc40708e6f14e2 0x11444ad89790ff2 0x13b42748775189a 0x1a6c1828d3509de) (w 0x1fb23bac0950d06 0x13a40418d1718be 0x2543418f490e7e 0x1fc268bc7751a6a)) (q (w 0x345c06f844d12f2 0x1a6c341877505c6 0x1dd61828d35012a 0x34f43ba86291a69) (w 0x13cc5db4629860a 0x1984329866905c2 0x28141a68c6889e7 0x317a3bac7d10b12))) (q (q (w 0xc1431487ef1ad6 0x20c404809509d2 0x1bcc417430588ce 0x174433781728c53) (w 0x22824bccc170b5e 0x1da419448a1920a 0xafa634c74d18bf 0x1b40074d178316)) (q (w 0x6a43a2878e9a6b 0x35ae10a818a9acf 0x1e1c32685750741 0xb2c16487490d86) (w 0x20c23484ef0e56 0xc1404a83770542 0x253c6cd86cc8107 0x20e0418466812b))))) (q (q (q (q (w 0xdd2182c2e91ae5 0x3f409343a197ae 0x1d2650285888e57 0x23d252ac4e114a9) (w 0x18142c448f5831e 0x35ce2828e568c0b 0x305a57ac06b15e9 0x177c1054d9b8dde)) (q (w 0x26664cc89bc9be3 0x396a57ac28715e9 0x2f1c53c4e5b8b82 0x183433a8db2978f) (w 0xade15b85589cdf 0x373a2fdc3230bf5 0x17a414e4dcf84ba 0x3b2630683aa9d57))) (q (q (w 0x3b360b38d470dc1 0x3a768c01d08a5 0x65c1654ed39406 0x12d425688e89dcb) (w 0xa4428280a89df7 0x5841b7816302be 0x586171833d1bd2 0x2c326f4c54d08a5)) (q (w 0x22941658f07846a 0x23741b58d689e17 0x25ce1a589729ad3 0xb82499c1691265) (w 0x6dc7088f11869a 0x3c5e216853a9e2b 0x532466c8cd02c9 0xe6c6e34f218276)))) (q (q (q (w 0x3c8e0d3893e9b8f 0x1892755c3951d55 0x3b447a24f29883e 0xdac7034f2f857e) (w 0x1c9439b4e0791e6 0x62c2548135826a 0xc063830f0612 0x3cbc15e82bf08a2)) (q (w 0xc3c0c547258542 0x82a797c2bd057e 0x15dc04a4f3184f6 0x2564ae89490d9a) (w 0x3c522bbce810315 0x1e8c70e4e818cfa 0x387676584bb0be2 0x1d7a78ac2911355))) (q (q (w 0x135c45f475f8636 0x3ce613c88fa9e6b 0x19a415586050415 0x3d1633e8bb705c2) (w 0x227e229889f0581 0xbcc7a4c2151de5 0x30c46a388cc9eaf 0xd1457686750dba)) (q (w 0x30c607589a4919b 0x351e0bc837b0c5d 0x34c61bc8d3106e5 0x23ea7acc17f1f21) (w 0x1341d542438486 0x2d565aa83429eb7 0x1a3c36c84091535 0x3d8e3828fa89537)))))))))) (q (q (q (q (q (q (w 0x330a4bbc16b12ed 0x92c16b4cc382d6 0x3da648a87b49ecb 0x22921a1c5d90685) (w 0x36dc1c84a439486 0x16a42af85610062 0xc62a1866f0ba2 0x180464383430c79)) (q (w 0x26b447d434394be 0xdd40f482790c5e 0xc43e441e98cde 0x112c04189ad9012) (w 0x203c2d2886a9edb 0x29165228c229edf 0x3db4611ca731011 0xba46a74f6d8106))) (q (q (w 0x21243f98f6d1a9f 0x20642d388849edb 0x3e0630785889ee7 0x3e1e40985a710f9) (w 0x1bcc7c4cd4d1089 0x3db4373884f1f17 0x3e3e6a788089edb 0x1bc44254f918fe6)) (q (w 0x20c2cf859b1f22 0x3f452c4f6d9eda 0x129c330895294b3 0x19bc2e888e5146a) (w 0x4e434989b092a7 0x3e461228a089363 0x29ca3a4c7490b19 0x167c0e48849135a)))) (q (q (q (w 0xe824d6c0830896 0x3ce41ba4f958e8e 0x7a63a381e89e73 0x35ae4c58d6b1121) (w 0x20c469855108a5 0x1d1c63889268aa3 0x363c6dc83750986 0x112c40488450526)) (q (w 0x20c2c9811508c6 0x119c27484e1135a 0xdfc39b8d6a924f 0xc943d3870908a6) (w 0x262c4528215064e 0x20a466585511122 0x249c40a886f18fe 0x13bc27489ad022a))) (q (q (w 0x23ea1bfc46709da 0xcf41ba8f9115b6 0x20447c388050cde 0x23d40f447a78b26) (w 0x222c4f685431a62 0x18ac3d380d90b26 0x166c30c89ad01be 0x7a61bf80830b42)) (q (w 0x17341bfc2ef1485 0x45434d88190dbe 0x7a423384e1135a 0x2334427462b9eda) (w 0x18ac0f4846709c2 0x18ae7c581e99eda 0x1b7e43b859b10e9 0x7a63158abb03d1))))) (q (q (q (q (w 0xef2315cbc117ad 0x28d431e86910c06 0x348c2af821d1b6e 0x19bc2e885430ac2) (w 0x167c41b883b1072 0x164c0e485a50b4e 0x114c6a388d28f4f 0x23362ec8ad4900b)) (q (w 0x19d410589851f01 0x7a60f4882e924f 0x1ae44d6c5d90415 0x1adc3308693175e) (w 0x28d608683aa93db 0x129255dc67d1c1d 0x50632a86510282 0x2d3256acd7d0415))) (q (q (w 0x65c7554b4d8b32 0x23061a588c09783 0x4926a3cbb702cd 0x16a461f4e0f81fa) (w 0x3cee79d86b6987f 0x47a7b6c0fd0255 0x23827c0c06102d2 0x1a4c6f84f878e16)) (q (w 0x177c5db8ad49be3 0x137c3594ad58d76 0x19846914f8b8bba 0xf1455f46b38d66) (w 0x1adc6f886b89f23 0x3e6e2f186b89be3 0x6f47884fa38416 0x3ea62ef86b89e23)))) (q (q (q (w 0x23827d7c6c50c49 0x135c6f84fb184ba 0x28263078a089f6b 0x26fa746c5ed1d19) (w 0x2e261a880fd1712 0xaea7dcc08907c9 0x19f47884fbb82f6 0x39427dfc6651e23)) (q (w 0x28e05380a3049e 0x276a127c5091b99 0x120473549db8906 0x1a7e34f8fb29b9b) (w 0x2db2479c2e711e5 0xb9c6e14b6d878e 0x37be3768dee9b87 0x2eba6c7c6ef1b1d))) (q (q (w 0x19bc7c54baf8cfa 0x2cc61098b309ca3 0x39b2722c6791c89 0xb947034e6b8cfe) (w 0xd0e37583429c0f 0x3ed26f8c66f1be1 0x140474d4e6d8cde 0x35a61b68d689d37)) (q (w 0x36f2051c2490145 0x19945c94dbd834a 0x312e0028c4a9727 0x2b527c5c3eb07d1) (w 0x196c2794ad58cde 0x3d1e01d8f4689e7 0x270a74dc4851d35 0x1bcc6984fb381ca)))))) (q (q (q (q (w 0x3ed60378c289a63 0x18927e1c3fb0b0d 0x1a4c4d64fc59f22 0x82a7e3c6b70d72) (w 0x2b54330869311ea 0x6dc33e87749f97 0x196433282e08eeb 0xdec0b986ba9f9f)) (q (w 0x86c3114173894e 0x2edc5258e889fa3 0x2b9657288d89497 0x58a2ffc97b0bfd) (w 0x5fc15f497b8276 0x1be03781249fab 0xeaa7ebce0912b9 0x1f244044fd98c22))) (q (q (w 0x20442cb88129fb7 0x5cc22848118b16 0x5ce041859308a6 0x3f762cd859f1029) (w 0x3f7e40785a710dd 0x263a7f0cfdb0105 0x2f043664fe386b6 0x2f0627489491cd2)) (q (w 0x343e2e8866f1a1d 0x2f02734c3d10721 0x1b8c4274bc18642 0x20c2c989531fcb) (w 0xb6a7f3cf891fc2 0x343a7f4c65b0cd2 0x1bbc4a94d0f86f6 0x20c2c98fe11fce)))) (q (q (w 0x6f457c858c9fc3 0x150c04185930cfa 0x20c7f08c229fcf 0x321c466890e9fc3) (w 0x259449348cd8dc6 0xd2c68e850d17e2 0x1b8c643860118d6 0x164c4278feb8d1e)) (q (w 0x269a7f6cfe10106 0xd2c5f8820b0bb2 0x213c3718c8717da 0x269e7f6865b1fc2) (w 0x164c5f6caf90fa1 0x165c4404fed8106 0xfef90f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,990910675546194053),(20,11275640973),(24,9445872508951670333652),(25,7231862348606625349765),(44,17593863905287),(55,7969682573058819367045),(61,92369178460297),(62,1080969475564830864),(65,6980034645),(74,48851704951304102679509704772044521478),(81,9076838540038198648975),(84,113260906021007),(91,3689763195391356551244),(101,85222151471236),(104,12215279771),(108,140750441865385),(154,161084493742107),(159,1126021967399051411),(160,1103503969262198971),(176,1013416031312748694),(185,76473561164708677541339156),(193,3837377684775725506565),(208,9482765964655509372982),(232,9408979015306290380975),(240,833265998501306502),(244,139094060081216),(258,38085738664383335054557228),(268,9003096605238333579460),(283,30239925592079),(289,9445872510600199266481),(295,1148538315932745878),(299,554661822953447979522647441540),(303,980482665629869768148489871384),(305,4169450606598088564777),(307,2271852729299684337512623165022254),(315,53880029634598),(321,1085494516071653521),(325,869299194036592785),(332,5192923328738372644515672801738896),(333,131956429430928),(334,1071984270166769830),(347,3837377684774584737813),(354,549493034837270567),(360,1035932930072174726),(363,855785096552431766),(367,5704515609),(380,1148550411634647206),(385,4949479939901214698630587385962646),(386,1139534413736255641),(387,1085493417432424617),(406,1432213955031851062),(408,414377897445457925),(410,17114587340),(417,9408979020804318355649),(426,9371810785588281720979),(443,5838921735),(447,9445602260534206595127),(464,1153054008711561402),(473,1751967332102340658),(474,224306412503116),(480,1148541612991119529),(481,4612235519711716900941),(495,1067476821644869837),(500,51682885640271),(505,38387453479846891496267846),(507,68726053888055),(519,1085494518219399313),(535,123709689569425),(540,495452590638030889),(541,68725181653069),(556,990910679573102740),(560,9261364524272049627284),(571,999917878962077846),(574,3285287),(584,10268893333),(587,119860593270925),(606,4575211414528975290444),(633,76472933903327293913350292),(634,4649007398023202455628),(651,76775054650753708889129102),(672,213861857525859),(676,14315123785353289572356),(680,454911396824932372),(689,1062977070777794724),(692,563009333223530517),(696,549500184347336754),(699,30225285519868054475153412),(709,126459138875433),(711,55529028526100),(714,572019281996062790),(737,247607655189311301312015646726),(742,1148557008100139191),(765,572024227247915055),(767,38085258954455229361668140),(770,74357830281905344559308966),(783,1639378441399312433),(788,141304224555072),(789,9445872508951535820977),(791,9003051565391419875492),(797,77380144857964065217847501),(838,14905536733288342437946),(844,74357940935341590908985522),(847,1837537925454864445),(852,132506252222648),(855,8191210136778679894148),(857,5192923329947888935605788248211624),(860,140754468831452),(862,46733271195673),(878,1153061708313116862),(879,1080990369707794532),(895,213856219611140),(896,122058542596243),(897,216055242866692),(898,218254266122244),(899,140750441799847),(900,213858904293420),(901,222652312633348),(902,224851335888900),(903,75566866777478066511241399),(906,106115624271921),(907,3219725),(908,3186959),(910,1148541611380252736),(912,3252501),(913,3318037),(914,247617327444440966482968608774),(916,3318043),(917,972878686863958164),(921,3318049),(922,855785096552431751),(924,3219749),(925,3252517),(927,3350821),(928,3186983),(930,3252519),(931,12953575596),(932,628947897750361596845895303334),(933,3350823),(934,216057927548972),(935,213861052039244),(936,217707194990636),(937,216060075294796),(938,222105241501740),(939,224854020571180),(943,1819489987813892140),(944,508960090515578897),(947,3350845),(952,3350847),(953,8523251547150365327510),(954,5152326320672602221560673210802326),(955,3219781),(956,3252549),(957,69827377356839),(958,9335137994714465509540),(960,3187015),(962,3252551),(963,3318087),(964,459414991955607556),(965,220458121805900),(966,222657145061452),(967,217709342736460),(968,218259904036963),(969,224307217989731),(970,222108194734179),(972,3318097),(975,9445881518899301171379),(976,3763586205431351590988),(977,3318109),(979,9445872482005178384425),(981,3318111),(982,9445872508950864920789),(984,35737349496864),(985,15053110685878018850874),(986,486445941138989076),(987,486445941139210281),(993,468429891147628585),(996,15301681193),(997,2213816478618603274244),(998,2213816478620012675078),(999,8560329705973257527462),(1000,8560329705973257527465),(1001,9445872497405791477908),(1014,833201119059836952),(1026,73752998423671662575018004),(1032,126459139391593),(1035,100617327526020),(1092,56631359103055),(1093,1080990366620786742),(1094,69827377741886),(1095,108313439240333),(1096,46733271162905),(1097,9408812373322977894598),(1098,9335097462319832735908),(1099,1071984270166614182),(1100,572024230469492798),(1101,1153061708313116883),(1102,4026982420),(1103,3689731653696927973382),(1104,1153060609002840287),(1105,77380587570808037050065044),(1106,507959),(1107,1148557009039925461),(1108,9408839395470833500310),(1109,1148536666665402521),(1110,69827377725500),(1111,84122774159492),(1112,10268893316),(1113,495453140528439366),(1114,1148557009576755393),(1115,544751650374046837663964233792),(1116,192970331111500),(1117,1153061709319930076),(1118,9408852909568586088641),(1119,1148557009576796380),(1120,17114325164),(1121,119307280056404),(1122,508967237945262128),(1123,119307280056406),(1124,1148519072331514006),(1125,1148519072331612310),(1126,9408979020804250853545),(1127,7932955736791659724950),(1128,69827377872990),(1129,3691282452),(1130,1108009217821393049),(1131,69827377872958),(1132,1153061709319930092),(1133,572024229194113079),(1134,106115355779241),(1135,1085491218207932585),(1136,222105711386670),(1137,5132068673492159736476835082797088),(1138,1153060609002873052),(1139,140754468831411),(1140,3320765255823988736044),(1141,9445818439365110988969),(1142,1153061705292906672),(1143,1153060609606975581),(1144,9408695262688423854230),(1145,855784545856987271),(1146,9335097462319832473769),(1147,9076653869361651695763),(1148,9408668240540568223894),(1149,9445872510600199151790),(1150,1139529467276443796),(1151,105015844151461),(1152,1153060609606779091),(1153,1153060609002799309),(1154,140754468872397),(1155,945853788350218387),(1156,945856537129287827),(1157,117110270509203),(1158,7010591510958125162646),(1159,140200551833772),(1160,9076770979995400429718),(1161,468430992873914404),(1162,140754468700269),(1163,1139543209829400745),(1164,1013428677844189334),(1165,69825498669118),(1166,950360688727212182),(1167,9335052421375286984858),(1168,9076626847212990808115),(1169,572019281996005438),(1170,59380540940324),(1171,77077581330138582339649705),(1172,100615582834820),(1173,127007486173270),(1174,571992890495352870),(1175,84122639843460),(1176,10268876934),(1177,508942496047505425),(1178,972878684850552965),(1179,33854018585810625662386222),(1180,572010484829003831),(1181,9445881522749001547998),(1182,27203708975691972105781252),(1183,2140029502323630850052),(1184,623995533130310267332200071364),(1185,4026982436),(1186,3689754181594427990020),(1187,554002134774620196),(1188,69825498636358),(1189,16980336855),(1190,8560320698775009263749),(1191,4161200166),(1192,936861432166858888),(1193,9445872508951737442389),(1194,468429889805295654),(1195,508962287592480806),(1196,100617327853740),(1197,69827377856604),(1198,69823350890534),(1199,76473634987712128990462130),(1200,1153054008711512247),(1201,8855464076159572877366),(1202,633898146676441616215547707565),(1203,9445818464106941382829),(1204,140204578291884),(1205,68723839205408),(1206,563017031214440493),(1207,508960090515308561),(1208,130300517498972),(1209,140202632241302),(1210,131956697178221),(1211,53329065615377),(1212,77380587593330983257538729),(1213,122060489080982),(1214,8892402627796626964589),(1215,68727664713805),(1216,74355948497810652302508182),(1217,32946549349750620708782124),(1218,1040433780048076967),(1219,131404458352762),(1220,14765482124),(1221,46732935462937),(1222,869299194036560017),(1223,8254881812),(1224,68725651283988),(1225,563000536660975641),(1226,4058752127206357917734),(1227,127004800630824),(1228,37783101313563761207640132),(1229,1126021967399051474),(1230,140202498285778),(1231,73753035317191154129543332),(1232,46732599918617),(1233,79172421296209),(1234,120956212355205),(1235,9335137995809278845013),(1236,69825297104947),(1237,106115221610672),(1238,1139543212782207150),(1239,68726724984883),(1240,139100973129911),(1241,1153061709319823535),(1242,314473646348514927369418973228),(1243,450598),(1244,9002984002601855197205),(1245,1148557008570163420),(1246,563017031214735452),(1247,1148555359906676919),(1248,17593863831557),(1249,14765162643),(1250,936845491127328910),(1251,68725651243059),(1252,8892267487367984693388),(1253,1031445275444158597),(1254,14295687315),(1255,1148553160883421371),(1256,8523260544995784310824),(1257,72543814246061062355009672),(1258,936832844864536709),(1259,1139529467276443801),(1260,14765744276),(1261,999917329071923353),(1262,68727664943149),(1263,292766963879641105),(1264,1013422079700615318),(1265,990910679572062229),(1266,8302025743849005637831),(1267,1067415241476603952),(1268,9002984003701568995476),(1269,486445941139071012),(1270,5192923330552647033852328840757431),(1271,9445818464106941358256),(1272,936844941103145105),(1273,572024230469492830),(1274,106115691372716),(1275,77077544414117043620905126),(1276,74357239914028594649227462),(1277,9408965501208202059959),(1278,79167588868105),(1279,110621361574200783258787895),(1280,495453140528439334),(1281,9076694401758298259591),(1282,1144046262788087982),(1283,38387490413869084560539692),(1284,9408884439714383716527),(1285,4685981958661636407358),(1286,140753663172792),(1287,9445818456959444779215),(1288,1153045214162247888),(1289,9445818456959042117839),(1290,1153045214363582679),(1291,4990042272347147856988088550359193),(1292,563017031214735420),(1293,4612194982366663966756),(1294,972878684850667653),(1295,140750441873553),(1296,8781474434586324025489),(1297,1040432681274720431),(1298,131400163344478),(1299,1153060609606975713),(1300,1153027619828457617),(1301,137451705688242),(1302,9408708773487305965734),(1303,9076811516241478590614),(1304,120957957406868),(1305,15435898921),(1306,963883583311110295),(1307,8855473099851636269140),(1308,9076843046387410083975),(1309,104463672131679),(1310,572025879736934494),(1311,1153060607929024717),(1312,73752924623199418436657316),(1313,140750441873463),(1314,131956697530473),(1315,8523224525002509566087),(1316,9372026932528314458153),(1317,999899734134145169),(1318,77380144857964064949264560),(1319,9408852906269715611798),(1320,455617248347862551842549194846),(1321,4685981960860727042096),(1322,9408965512751395758175),(1323,999900284628361366),(1324,9445602261634725044377),(1325,120957353230469),(1326,56631627399206),(1327,1148550411634352305),(1328,1153054008711504041),(1329,792725353370058887),(1330,131951059410985),(1331,1842020082055045141),(1332,1139534415213011092),(1333,9076870068535266418886),(1334,869295895434543254),(1335,77380661402831873436532908),(1336,37783101318059662709923844),(1337,16106987561),(1338,9445881516150925017260),(1339,9261364533069014925476),(1340,9445881518899099713708),(1341,15301746793),(1342,131956831232101),(1343,117112149426308),(1344,1008889885857849365),(1345,4169432557562009690129),(1346,140754602696888),(1347,55529364144169),(1348,9003002017000365129797),(1349,563012082606768169),(1350,9261305965378909757502),(1351,1747442840008957956),(1352,4612172464368527310884),(1353,508960089911697440),(1354,9076766473646993752159),(1355,68725651243028),(1356,31131979875570177766735876),(1357,9445881522749001294014),(1358,106115355779217),(1359,106115221553215),(1360,102266259513485),(1361,4058752127208773836841),(1362,5152341178370925285344435263357094),(1363,1837530776884428881),(1364,572008835897319450),(1365,69826371133531),(1366,123315119582654135588864081),(1367,4169459613798752714829),(1368,9261373529272213880982),(1369,119860458823823),(1370,1837521980522930254),(1371,4648863265240792809516),(1372,508942496047636512),(1373,71939646596753318401589398),(1374,981896878684758151),(1375,37480722248671019093557292),(1376,123315119582646988293447712),(1377,4161200147),(1378,9999917124),(1379,106115288473640),(1380,53332421550148),(1381,97926681174498902400401412),(1382,572010485097603104),(1383,1148557009375387838),(1384,1153061709319692478),(1385,9445881522747390746814),(1386,9335178527112722571438),(1387,549494684507324453),(1388,106115690905654),(1389,14831755284),(1390,4685972947613352853567),(1391,140204712845505),(1392,4575220423377497473100),(1393,139105000063189),(1394,9445881522749270032589),(1395,34155991781788153232621605),(1396,69822679752751),(1397,30239925542919),(1398,9408979023552426025150),(1399,1067415241476603984),(1400,140754602696880),(1401,792728651904958600),(1402,95119098388615),(1403,67708037221178442230464662),(1404,1630295),(1405,4685981960860727042128),(1406,563012082607079492),(1407,572025879736918076),(1408,9408668240540165546134),(1409,37783101295547713162223652),(1410,563009333223677990),(1411,68725651243044),(1412,175375997321260),(1413,4648867771589467684908),(1414,4648867771589669011500),(1415,15302434957),(1416,73752887702699021316554893),(1417,972895730905170070),(1418,68725651243067),(1419,9408965508355497582782),(1420,4169432591651031081001),(1421,69827176046639),(1422,69825296998447),(1423,752176461297090601),(1424,3542180230654153293840),(1425,22542136057863),(1426,140203907358896),(1427,508942495712141344),(1428,140750441808044),(1429,167679415926828),(1430,33852284393686771224117264),(1431,4132476041012858945552),(1432,37480832969660160073408558),(1433,3099395315889445421062),(1434,9408979023553701462238),(1435,1153061709319749815),(1436,3837386676580274069545),(1437,118209782145156),(1438,292768064330915872),(1439,247725470584791078),(1440,67077122334770),(1441,68725651152941),(1442,4612176966318283071548),(1443,68725651284027),(1444,1004420927289540672),(1445,468430992873758767),(1446,486445391383175204),(1447,3837386691975785865248),(1448,1153061709319692471),(1449,77379185420048368298098742),(1450,1148557008569901247),(1451,1135029716073300092),(1452,77380661380308928101482672),(1453,468429892825489444),(1454,787368252881775604444546121774),(1455,9076766462650871070886),(1456,968378385771675814),(1457,1153060609204125875),(1458,200664764760108),(1459,69825297080375),(1460,69825297129531),(1461,1157494381789184064),(1462,418872699906048006),(1463,9445881516150925017278),(1464,9003002018100078477460),(1465,141304359002224),(1466,1153060609204125822),(1467,14967038078),(1468,14610114074992051601452),(1469,9445872513900345000045),(1470,549499084701319205),(1471,572024229395554336),(1472,572025876515348512),(1473,4612172464368527114300),(1474,1004420926618452022),(1475,108312969494662),(1476,77078245453459833969107097),(1477,631425591586592153365460287678),(1478,247725470047838217),(1479,1148550409084190896),(1480,105559626096665),(1481,9261094287949012394078),(1482,972895727079120967),(1483,56631627382825),(1484,572024229395554366),(1485,69826370846779),(1486,1085481321462112396),(1487,118207634620548),(1488,1148557009576927452),(1489,1148553161084747969),(1490,33853944789827131569438764),(1491,15053047628335000698926),(1492,68725584339004),(1493,1819489987478298665),(1494,571992890025566240),(1495,8892375605650314944687),(1496,120957822992431),(1497,9076798001594171441302),(1498,314465183056012789434441646124),(1499,12819292332),(1500,9335151509363248971948),(1501,1153054008711561361),(1502,463926292258414633),(1503,936845489248256133),(1504,70126220505421030774808631),(1505,4686036002406786629717),(1506,633902378211985201893505482950),(1507,9445881518900375175340),(1508,1824027674583752780),(1509,1783495277937418316),(1510,122610177990860),(1511,1148536114828992690),(1512,4612194982366664065072),(1513,77078245480477032680317118),(1514,563003284902903825),(1515,132504104681649),(1516,68725986992196),(1517,1427703210793713745),(1518,3984965149814424215629),(1519,562985690770808864),(1520,609136625549358428175966994566),(1521,631425893412187144059192475744),(1522,633902378470248625024578281678),(1523,8523395679932774531204),(1524,120960037585041),(1525,9445881522748665798861),(1526,8560329705972250779735),(1527,792713258406576263),(1528,132503634845865),(1529,130307430326404),(1530,1468220762757849127),(1531,1643868844672458756),(1532,33853944789819434383802372),(1533,277331515718272872864387997757),(1534,463906499438460975),(1535,56628540227591),(1536,255033179546539802133392408580),(1537,761188611106349190),(1538,292766964148019217),(1539,1148538315999994054),(1540,68727664902209),(1541,131407076188294),(1542,123709890928846),(1543,14966907031),(1544,33853944789819433645621292),(1545,571992890830938144),(1546,9335065929974743072916),(1547,9445872513900143747292),(1548,140750441865369),(1549,9408979010355669049497),(1550,10402971780),(1551,1148541612991119543),(1552,74357129233564152391721113),(1553,16107503721),(1554,7010591510958125006983),(1555,1139543209829400759),(1556,689131017068421252),(1557,4169450606599229276177),(1558,508960090381033489),(1559,609136020532996765652402487430),(1560,120956547899525),(1561,972878684850651271),(1562,3689691126247949647876),(1563,10847144917140509089798),(1564,9335178535359664062637),(1565,572019282331623472),(1566,572025878663045180),(1567,9003096605238333579428),(1568,828746454143213701),(1569,100615448576132),(1570,12282159236),(1571,9076770979996407218326),(1572,140204712829121),(1573,1324114369231257619),(1574,6174711833),(1575,869299194170900625),(1576,1153060608667295957),(1577,7969961830873688367239),(1578,508966138433806372),(1579,563000535318634528),(1580,52232909922324),(1581,75566940623003906559590578),(1582,563012082606809129),(1583,14462535618802949210158),(1584,9003002018649834406021),(1585,972878685924434053),(1586,53330676228116),(1587,8188084279),(1588,2361467000100808409132),(1589,9445881521099398504670),(1590,140202162692249),(1591,1013431976714764369),(1592,1085491219885859020),(1593,9445881514501254799550),(1594,9445881516150522241214),(1595,999914030134444182),(1596,8523368657784919343254),(1597,7969862727489610236052),(1598,77078097838972647616594086),(1599,1139534413736370345),(1600,1153061708313141438),(1601,1153061708312993982),(1602,1153061708514320574),(1603,1148557009375518910),(1604,9335065929974743187604),(1605,828755250437587079),(1606,9076770979996205965462),(1607,9445872513900345073837),(1608,9408879927867479834831),(1609,436884902143926289),(1610,4686035998007800373303),(1611,8302007727800557535380),(1612,9076798002144061571207),(1613,8191327264457945718919),(1614,562996687028019225),(1615,5152341178370962201361577613508743),(1616,9076838537839242788999),(1617,1139543212782297220),(1618,9003096601389706879145),(1619,972894627769270408),(1620,508960090515251217),(1621,12819161143),(1622,74357129229057803783684231),(1623,139102651064473),(1624,106115221553324),(1625,972894627769155719),(1626,114905475432540),(1627,139104999874669),(1628,1130525566757953671),(1629,9335065933273747882177),(1630,572025879736934462),(1631,77380144848956864553558185),(1632,990900230252822661),(1633,436871705521192977),(1634,9003002018649833898131),(1635,8302007728900203028615),(1636,138554573168781),(1637,1080947480969519125),(1638,1139534415481462938),(1639,9003024536647971258516),(1640,571992890830938160),(1641,9408852908469007302810),(1642,74357129233564152391417988),(1643,9445872495206566863053),(1644,8523358263),(1645,9076798003793396162695),(1646,4169459613797343305769),(1647,68723839221796),(1648,1085480221950484616),(1649,140204713058533),(1650,77380144848956864620781744),(1651,1148557009375387823),(1652,1062977070777794597),(1653,77380144848956864486310063),(1654,972895727280881800),(1655,609136020754362200886062203014),(1656,9076622340864584368191),(1657,9076798003793396162710),(1658,508960088569397265),(1659,1108005919353659542),(1660,626473226745130295440045637680),(1661,1148518522240155798),(1662,1148533915738488982),(1663,1139543212245655772),(1664,7932955736241568268438),(1665,1139543209829392537),(1666,1148557009375502556),(1667,9408708772936409096342),(1668,9335065929974743187652),(1669,7969880750134456926341),(1670,1013430876934635615),(1671,9335178533710396432469),(1672,30829748465705265861550086),(1673,73753182891143743201935501),(1674,563003284097843225),(1675,88255274405886844972728324),(1676,1144046262788145329),(1677,8523251547150365376678),(1678,9408911461862038323398),(1679,1837528577726980174),(1680,38386715538020300621275180),(1681,73753182904656193364787368),(1682,727940178971584252433408524294),(1683,1040457421293019305),(1684,140202833617080),(1685,1139543212715376833),(1686,224855832305670),(1687,855785096552431769),(1688,1139534413736378537),(1689,972861642084778119),(1690,761192459464155268),(1691,8560068465856640852101),(1692,8302034750497363517593),(1693,1085491218207924377),(1694,10201301077),(1695,1148557006153785497),(1696,15053110685878018891834),(1697,9445800442560935329997),(1698,68725651161133),(1699,999899734134145166),(1700,70126147015725747555999880),(1701,47832447205383),(1702,8523620439),(1703,140750441750681),(1704,4612194982366664163364),(1705,828762948495548566),(1706,9408965512754617630807),(1707,139104395829441),(1708,626473226744648405331644784657),(1709,631423777755100336306609701014),(1710,9261373532570816012438),(1711,572025879535558743),(1712,68725986992148),(1713,960679253549839124742575448108),(1714,4990047236500344315675665480597638),(1715,222852783928999253625931096070),(1716,77682560577619534850367654),(1717,88255274563518879244689412),(1718,131957302001805),(1719,140754468946133),(1720,9261364524271848161428),(1721,1139543211977179343),(1722,1153045214430691535),(1723,69825565777970),(1724,999903583162974343),(1725,572010484829134927),(1726,137451705688247),(1727,114905475432480),(1728,436884902009765913),(1729,563003285440004116),(1730,972895729361297556),(1731,7969862727489610219653),(1732,121510263562405),(1733,1139532215988297893),(1734,1153060609002799277),(1735,9335137996365679403184),(1736,1148555359436914863),(1737,125357547167876),(1738,990910679573217428),(1739,1153054008711504025),(1740,60480052568102),(1741,9335178533710396661980),(1742,9335065917328413089937),(1743,139104396026081),(1744,15436415081),(1745,83572547723273),(1746,968379483134885942),(1747,1080994217999433876),(1748,9445872508401713119380),(1749,6912663593),(1750,1837535725022380082),(1751,55528692809733),(1752,3837386660635610390535),(1753,9408979023553500029150),(1754,11678351515),(1755,140754468577477),(1756,77379554490089514397761688),(1757,33539064520742),(1758,468430989786751023),(1759,77078356151936474907336882),(1760,139103322218702),(1761,8560113501852780404871),(1762,118207768879236),(1763,31133160660864922755940356),(1764,292766964148117536),(1765,4169432590551519699012),(1766,1139534415213011077),(1767,4685981960860726730799),(1768,3691298835),(1769,13503584176538181550119),(1770,8301994201055266668677),(1771,16107995241),(1772,120957957210257),(1773,572024230469156911),(1774,37783101313563761207377956),(1775,84122774061188),(1776,131947905556497),(1777,1139548161054703841),(1778,9408852905719624155286),(1779,1153054010859307213),(1780,454917993894551572),(1781,508963937866604583),(1782,1139534415213011140),(1783,1148555360443572417),(1784,1153060608197492910),(1785,824253301151547545),(1786,1040455223477985427),(1787,2292169807269803029477903456124964),(1788,69826371084375),(1789,69826370846775),(1790,3763487110841554223108),(1791,38386900045993434027507756),(1792,1013429776953213073),(1793,140204712927415),(1794,53332622811168),(1795,77682044068785470445920391),(1796,30829305680793252013326340),(1797,824254950620340377),(1798,16322195845417701916852228),(1799,972878135094837384),(1800,76775645023141753464930473),(1801,9445818456959444811983),(1802,885524789128048197636),(1803,1475820599486753849348),(1804,30225359324858747822686214),(1805,17531416839961858464342022),(1806,172884047721921403446451972331942309273644),(1807,59927410655277),(1808,16980353230),(1809,1819524076835577921),(1810,495453140528029734),(1811,69825901027375),(1812,999917878961954963),(1813,55528692981780),(1814,9445746396616157954201),(1815,130306893258900),(1816,7933050317332106633369),(1817,3542193746401240399948),(1818,67103352950438941372235908),(1819,1153051809688305837),(1820,38388006877664403509452855),(1821,4686022496006420889679),(1822,55529699688493),(1823,8560329705974398263431),(1824,1783478785128718412),(1825,14905541237436853002284),(1826,9408965508355497320620),(1827,9076870067985174806567),(1828,1071983720276615337),(1829,972894629849669782),(1830,68726725247041),(1831,3763541162837202796550),(1832,1153060609606852813),(1833,74356870835014338048475289),(1834,56629010030633),(1835,9335137992517187502287),(1836,5704458248),(1837,37783101318059662709833774),(1838,9445881521099197178046),(1839,71939609680746621948379223),(1840,1787996129121304626),(1841,7896134314484615553175),(1842,7969961814929762885768),(1843,1153045214564884688),(1844,116562259910788),(1845,67103352950426848959185046),(1846,1153060608197533870),(1847,9408979015306290381007),(1848,968375085223280776),(1849,968378385838825638),(1850,224854490456110),(1851,9076901570639759335590),(1852,3800258986957171122180),(1853,468400752277127173),(1854,6912925703),(1855,436884902143983641),(1856,628946084029577244384978870422),(1857,68726725238869),(1858,7932955736791659626649),(1859,572013781887410217),(1860,999899734268543126),(1861,126457663250599),(1862,34156250045217882449068076),(1863,563003285440045081),(1864,69827377856572),(1865,162179173105668),(1866,968380035106267302),(1867,5704810521),(1868,34156176249234388490338350),(1869,1040455223410622617),(1870,126457663250575),(1871,2089231806845254059076751080988676),(1872,255033179546539802133392465941),(1873,8389091364),(1874,572024229798355023),(1875,123709488275664),(1876,120960037789844),(1877,1044962118283944007),(1878,69826370871355),(1879,831924723608170158328480210953),(1880,3542193746401240424526),(1881,3837206520499544596488),(1882,143617668984422448746939432964),(1883,490945691066671136),(1884,508942496182009897),(1885,68726725271643),(1886,15053106176229332729888),(1887,8389492795),(1888,13429788191944442781740),(1889,27203708975711765798461486),(1890,7047448954913349009544),(1891,13221142548),(1892,9408915964910768808070),(1893,4575224926977527496773),(1894,631424986976148929156377723030),(1895,5838544903),(1896,46731727372293),(1897,74356280539203979342659716),(1898,30829748429675369062522886),(1899,8254881828),(1900,1013431976379195575),(1901,1010196855158192875277879296077),(1902,1819524072808636460),(1903,1108020213608800409),(1904,8117540287059636330629),(1905,292768064666411025),(1906,11207630898),(1907,139104060448961),(1908,752161617890566214),(1909,1013428677709955220),(1910,120959500714117),(1911,554003234286264358),(1912,4685981958661636603942),(1913,4575080794195117850668),(1914,468430992672546863),(1915,292768064666525737),(1916,4169432579004164341805),(1917,37782363340203724858834988),(1918,1787975782719700998),(1919,22541666254855),(1920,98531291680774605307772969),(1921,508963938873499696),(1922,508942496181723153),(1923,4648867771589668995111),(1924,468412297619251205),(1925,4648867770489754763308),(1926,712783),(1927,9408979023552627589310),(1928,1040432131183337622),(1929,1842028878281981956),(1930,869295895434567825),(1931,9445818456959310561485),(1932,53882311630898),(1933,572025878461669447),(1934,69827377684559),(1935,123710025187532),(1936,120960977109132),(1937,255033179546521786635035754500),(1938,563017030409134125),(1939,1148557009375518903),(1940,4169459613798484017169),(1941,727940178934492589958258294790),(1942,15101305038),(1943,88255274473444137918169092),(1944,837766849014079633),(1945,468422192754098183),(1946,140204713083105),(1947,76472860125375243847475352),(1948,77380587606836832525336745),(1949,77380587606836828095496286),(1950,77380587507742243063070774),(1951,68726725025851),(1952,549500184347164711),(1953,549495784153169959),(1954,72846340961463739788607638),(1955,3689691127350883926025),(1956,4575080794195117850661),(1957,310765968152494085),(1958,104466155225230),(1959,450407797197316116),(1960,572013782290120759),(1961,563009883046445076),(1962,1139534413736427696),(1963,4575080795294830805029),(1964,38385534842797548581830662),(1965,117661570228367),(1966,53332153114649),(1967,55529699647508),(1968,5192923325414011229618318482006166),(1969,34154294447124747430969348),(1970,8818399452329718177942),(1971,139103321440310),(1972,77380587498686663618797588),(1973,9445881522748665946337),(1974,972878686863958152),(1975,1026943871617933408),(1976,2089311044680134223620899460161575),(1977,1144046258022760553),(1978,8523265057949247438998),(1979,74357498236005667501957255),(1980,74356059178275094828253334),(1981,468400752277233669),(1982,7305658334849832984711),(1983,35737148137492),(1984,292756517445337105),(1985,4021858607171692167176),(1986,1040432681274671254),(1987,2398351474449486757892),(1988,15033426007),(1989,5839134799),(1990,572019281391763503),(1991,140750441619496),(1992,37480722248671019294900268),(1993,7305658333200229924999),(1994,1153054008711528620),(1995,69825297096763),(1996,1148550411634647238),(1997,1153060607593390253),(1998,1085491219885859022),(1999,132506252427473),(2000,9408708772937214402710),(2001,9445872497405053059246),(2002,9408695262138332397718),(2003,7969862735186191630484),(2004,1153060608197492909),(2005,1783494178157273166),(2006,16980353120),(2007,38387564205351728073662512),(2008,1819516376227225649),(2009,14765203603),(2010,84122438606985),(2011,46732935503877),(2012,8707854109071898083473),(2013,32988704645161),(2014,68726725247027),(2015,1130530512345358486),(2016,139103053758670),(2017,74357719601440902302277839),(2018,20605326119331164377508251374140653612),(2019,9445872510601608790190),(2020,1157564208629153856),(2021,76473118411320769761362089),(2022,77078245480477032680243350),(2023,1130507972356915350),(2024,4169459613796068098093),(2025,139105066926284),(2026,27490542321669),(2027,2576118579078850279190786773925892),(2028,8818584116408188526726),(2029,15302197353),(2030,131952670482535),(2031,1080987067146379360),(2032,139099495915605),(2033,553978492522602516),(2034,141304224686206),(2035,8523427186985539395669),(2036,1022421581367271574),(2037,77078356138428975969747113),(2038,8523413676186254630997),(2039,1144040764491153513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505799,get4 s2505799 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505799 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c7f8c5971091 0x269e4d388471fe7 0x269a580c2e71601 0x194c7f64ff59f12) (w 0x164c22884a713da 0x27b633e8fe10106 0x1fcc35c85d91be5 0x14644f680df1f5a)) (q (w 0x3fd47f081b70dde 0x8ac2ec8a3093db 0x3847048fad0d72 0x15441bb8ac301aa) (w 0x72440e832112ba 0x1bbc28c856b1fc2 0x7a44d389ed1fea 0x269e4238ff3108e))) (q (q (w 0xaec3c9869f18cd 0x20b41508a67089e 0x1a7e2b584531fda 0x2ee41bb822b1fad) (w 0x113c2538d4d1046 0x114c7f680db01c2 0x151c0e481e90d3e 0x30fc0bc88f50ad6)) (q (w 0x19bc2e8855f06f6 0x164c7f085431fd6 0x269c6cf89a70106 0x200c7058fca8d3f) (w 0x113c06f84a71a0a 0x23d42af837b08a6 0x174433780830b26 0x37c0b949ed9fc2)))) (q (q (q (w 0xb9c7f441738cde 0x338c4014df381fa 0x2edc68783069c17 0x19840b98e0b1be6) (w 0x5ce7f085d113da 0x21cc4f6c6e311b1 0x5ce0b989a69a1f 0x20b44448a671569)) (q (w 0x113c2538d051102 0x37ce34f89a708a6 0xaec06d80e11f0d 0xa84469837717fa) (w 0x5e44f68881105a 0x3f846f9837b0efa 0x1a7c4d385d10cde 0x19bc0b98d0f03d2))) (q (q (w 0x11920b9c9a70ba2 0x3e240b9456d8ada 0xa841bb85c282e7 0x164c4a945c38642) (w 0x5cc37789a70106 0x139c7678dfc82e7 0x5b42338469023a 0x1fec2cb87fc8d3f)) (q (w 0x254e02b811a8efb 0x1b7a4d3cff1108d 0x194c35b46df94fa 0xddc39249ed8cc2) (w 0xaac49345518aa2 0x6dc4878d1b0cd2 0x5cc6eb80828e4b 0x343e1268e1094fb))))) (q (q (q (q (w 0x29f47f08af91a4d 0x37f67a787fc9be7 0x1ffc4a2816d1e95 0x12a46fe859b1112) (w 0x151c0b980831be6 0x114c22883c714fa 0x3d3c3fc4dfd83d2 0x37f653e85471bfa)) (q (w 0x166c6f980df0ff9 0x5cc0418dfd1996 0x3f9c3928e109997 0x150c47a80830b26) (w 0x29f40b980830b26 0x212a392cfe105ce 0x166c4244dfd82e6 0x1c946fecdfd1c17))) (q (q (w 0x21ba392c0831996 0x2072665c86d0b36 0x3f84317817911a6 0x29f4337845306f6) (w 0xc2470c4e118e4a 0xec45654f4b8402 0x319c7a58acb8f66 0xddc533877f0f26)) (q (w 0x38440e8bc10542 0x20c2c9869b01b6 0x29f42a38fe10392 0x38442b581e90e4a) (w 0x14f46334bc1908a 0x5e41d885650f66 0x170c15d837b186a 0x2ff455a88e1089e)))) (q (q (q (w 0x3d2c04185931112 0x38438585470542 0x2522e1c55101b6 0x319c565832109d2) (w 0x1dfc3a185c30f26 0x3845338f4b0e06 0xddc2a3855101b6 0x2f044458ccb0542)) (q (w 0x7a4041869b0e4a 0x19bc0b98fe10392 0x37cc6fe409594fa 0x382c42545518106) (w 0x1c9627684668b87 0xc3c45f882d1c3a 0xf1c31781790582 0x11441bd8829094e))) (q (q (w 0x3f8434d8453100a 0x154404a851902e6 0x1ece0f48a7d0cde 0x3eb44278bb11fad) (w 0x14640e4881d06ee 0x3f8447a856b012a 0x29f42a185510b26 0x38406d80d503d2)) (q (w 0x19bc79a80830f66 0x212a04aca7d012a 0x2542e141e98b36 0x3f1a04ac1730106) (w 0x5ce3f184dd0506 0x1f2a141c2a5057d 0x15467af82c10312 0x6ba3d9cedd06c5)))))) (q (q (q (q (q (w 0x1a4435b41af8072 0x29f62148532900b 0x2b2e26384d90779 0x23ea5d8c4dd0d71) (w 0x217213fc37504fe 0x22ea5e0c8591e4e 0x287c3ec4ccb8ce2 0x26cc6a6883e9be7)) (q (w 0x13747b488371be2 0x5b404a88310f4e 0xdd44d88a9c9367 0x13746fec33d0fbe) (w 0xa041ba4e0b812a 0x13a472f42819f8e 0x23ec3f58245037a 0x22d44f6827f06ea))) (q (q (w 0x25419e8dfd0ce2 0x9160b589b31c16 0x19c419e84dd04fd 0x91440588070fae) (w 0x9160b5816d012a 0x91440d82ef1be5 0x91608c816d02d6 0x704007848d18c1)) (q (w 0xb6c16b866b055a 0x26ce33882f10cfa 0x37ce7c285d90d75 0x2102705c7b510ed) (w 0x35344274e11812a 0x2e44793c6e71c3b 0x9163f982450232 0x399a5c8c2551759)))) (q (q (q (w 0xc6478287d70852 0x20541de82db09c2 0x178c33286911726 0x19c462886b70bb2) (w 0x3d3e7018819099e 0x3e1e37786e310e5 0x3b741b18fb106c9 0x3f2e2d287b49f63)) (q (w 0x1ae442a8fd78b72 0x3e1410384d71be2 0x13746654fe190a6 0x213a7f5c8731fcf) (w 0x3fb62678671117e 0x3faa7f9c1bd1be1 0x37c44354ff59fda 0x3e1426e82071ed2))) (q (q (w 0x5ce33881731fbe 0x104452282631c15 0xc0c29b85d90bbe 0x19945c982dd09c2) (w 0x27b435b85b90cc6 0x133c338867d18a2 0x5ce0b48ff502e6 0x3da441b85df18a1)) (q (w 0x20d43d384cf1f0a 0x5ce1788fe102e6 0x2fc33086371471 0x37cc147800f0176) (w 0x54437d80f102b2 0x242c043835102a6 0x1f8c7c284dd1366 0xa3e338867d05e2))))) (q (q (q (q (w 0xafc56a818110ed 0x70416e829f0cca 0x21c0a980f1001e 0x19f47c282070fce) (w 0x5fc79543039216 0x16dc51c80ba8c6f 0x19a435d8ad50442 0x3c471747a78cca)) (q (w 0x1a4c511820b001e 0x19c462886b70cca 0x21140868107099e 0xbc41228e1102e6) (w 0x24820b9c0950232 0x6044ab82bf032e 0xb740e0800e90ef 0x2b540a9866501e2))) (q (q (w 0x21dc4fe8847010e 0x19f4030890b0606 0x1bbc7c28207099e 0xa3e03082f1051e) (w 0xc0e04280f102a5 0x133c4fe8877801e 0x1e2615287889243 0x211408681071241)) (q (w 0x5cc708882f051e 0x5ce08d824508c6 0x3d3c16e86ef0f4d 0x3c400781c1012e) (w 0x242c103808702a6 0x133c338867d1f0a 0x55421780bc851f 0x3c402b814d0276)))) (q (q (q (w 0xa3c622811b010a 0x203c0b484cf0fae 0x9140b9880b100e 0x207408c82f1012a) (w 0x5ce04f816682ab 0x159a147c90b10ed 0x1e9e33885dd0712 0x9fa3ebc2451089)) (q (w 0x21de37984cf0ce2 0x21dc42385df13e9 0xafc0c08c511b46 0x15ac08d805f0f12) (w 0x189a3c4ceff0de6 0x202243bc217041e 0x55470887d70f12 0xdcc12183788f13))) (q (q (w 0x133c3ebc6f30487 0x207c17788230ce2 0x91404a81550f12 0x34640fb41558fe6) (w 0x6dc33e8d64848b 0x22c5db8fce8f13 0x3c46d381530d76 0x1aec0158d709243)) (q (w 0x133c0788da702a6 0x138447785249367 0x353442e868f166e 0x254429883102da) (w 0x13744f68bec91df 0x9a476e48ef91de 0x214c6a68bc097db 0x2cc42ab4bc1812a))))))) (q (q (q (q (q (q (w 0x3f3c4c385889663 0x176435d86610d02 0x1f8a4c3c67d1e8a 0x4640788169134a) (w 0x2f0426e8987188a 0x3e1c70e81b70c32 0x2b8a5e0c6e31c3a 0x249c0bc81f70442)) (q (w 0xa7c33482ab057e 0x6dc67d868f036e 0xa3c3348a389acb 0x6dc33e8cfb1aca) (w 0xc0c622428f89ba 0x1f8c147c28f1acb 0x214c26e811902d2 0x25326f9c09518ca))) (q (q (w 0x3a705c5430322 0x37cc37d4f2b95ea 0x23be0aa88ef1782 0x5ac3ed84dd051d) (w 0x20fc04a88310232 0x55447788351a9a 0x214c6328830851f 0xa3e04a828f0ce2)) (q (w 0x23be35b8d731fa5 0x93450284d7120a 0x27b47e785890fa2 0x135c0db867d0d6e) (w 0x57433087749783 0x9120aec1510d76 0xafc3e88179080a 0x6dc14f8669112e)))) (q (q (q (w 0x1f440288788848b 0x135c2318bc113da 0xef427d8db89783 0x155c1e48dfe9ae7) (w 0xacc4d48ddb0ab2 0x5426f9c6490c96 0x34dc57a81530196 0x6dc1708bb7010e)) (q (w 0x28e460140cb8cfa 0x32c33482ad048a 0x3caa065c67d0fbe 0x1fac4908bb71216) (w 0x375c2ab87e49243 0x3c6f18af50b72 0x26a427087750cc2 0x5722abc64b0566))) (q (q (w 0xafa0aec221043e 0x7dc0bc82c10aae 0xc6448589b302ba 0x15c5db81b71242) (w 0x32c1708e810236 0x25433e81b709ae 0x91451c87888197 0x118c065867d0cd2)) (q (w 0x7dc09c8f308197 0x2694042802d02a2 0x5763ef800f1a6e 0x4340078e0b1365) (w 0x135c0db815d020e 0x46c02b8107021a 0x3922065c0950196 0x1bbc065415d9a1e))))) (q (q (q (q (w 0x380c08c81691782 0xafc1518df28197 0x32c417421f8582 0x35ca065c28f02aa) (w 0x370437786b90bae 0x281451a8f10848b 0x1f442028e03048a 0x194c32b86710b12)) (q (w 0x19f4231828f0196 0xe4a065c155036e 0x198c22b8c611f46 0xb8478883470d6e) (w 0x137437d8b630cfa 0x31845f986ba848b 0x33ec33584dd08ae 0xc0a122c2450d1e))) (q (q (w 0x5a400787e309ba 0x434083811902da 0x210433881b7048a 0x91604a8463091a) (w 0x7c40438ec502a1 0xb8416e8bb703de 0x212a147c1b70cfa 0xe9c1de45579e0a)) (q (w 0x1adc7d18691151a 0x8a41d384968ca7 0x125e34886ad151a 0x4bc15980c70e15) (w 0x373c0a8855111c2 0x125c6f185b9044e 0x87c08d80150ca6 0x1f9400787eb006a)))) (q (q (q (w 0x242c14789b30fce 0x3c4470184d70b56 0xb740f781ed068e 0xc642ab8bb7041a) (w 0x16b433e81b705c2 0x23842a8412f8b26 0x8844a981f2843f 0x2a92113c2cf176e)) (q (w 0x3c052804d0146 0x19f4231822702ce 0x19a470185ad036e 0x2fcc684852b055a) (w 0x1adc4d9866b0b56 0x199415f81790d76 0x16ac2d6812f053e 0xd6c2a840a389ae))) (q (q (w 0x3c44d287dc825f 0x5a4083810d001e 0x135c42080a30232 0x462051c09502aa) (w 0xd9a113c2bd06b6 0x2102147c36317da 0x25412280a30ce2 0x32c0aa85ab0b5a)) (q (w 0x32e2768aa88147 0x26aa051c0a3105d 0x19f417180d91ad2 0x28e0aa80a3036e) (w 0x238200bc0170ab1 0x5567d8828f03fe 0x28e3f980a31039 0x91648782ab05c1)))))) (q (q (q (q (q (w 0xaf2147c35f19f1 0xbcc76a42b38546 0x227411a8ecf042a 0x234c45282cb0236) (w 0x3a400742cf8542 0x234c5c682ce868f 0x28c2b5811b0542 0x125e07489c28147)) (q (w 0x155e1878dc90581 0xff41288db502c9 0x28c3f9416587fe 0xff60d98fc68147) (w 0x180c1de8bf11b1d 0x198434986910b12 0x1642329c5ad0cb2 0x133c6d446ad87fe))) (q (q (w 0x194c35b47d181aa 0x1dd23f2c3fd0ca7 0x150c693878900a2 0x10141de47758b56) (w 0x26141c4858d0b12 0x198c349869108be 0x16ac2a186710cb2 0x123426e87d29243)) (q (w 0x289472f47d388c6 0x24824a9c6610d02 0x3ea435b8985899e 0x35426787d10ce2) (w 0x133c32949a98146 0x133c4d483fd0ce2 0x28c06a87d30ce2 0x54c700809087fb)))) (q (q (q (w 0x133c62885df0a6e 0x20745118e6c8ca7 0x379c47749a98cca 0x270e26788ef8ce2) (w 0x133c33889a90d6d 0x28961c483bc9353 0x28d63318e510779 0xef23e8c9a90fa1)) (q (w 0x22844e149a9920a 0x270e0de8fc69143 0x28c17888a10fa1 0x36e21fec3fd108a) (w 0x135c231846709c2 0xff604a83fd10a6 0x1f4606a85190fa5 0xff23e9c16d06c5))) (q (q (w 0xe4c6b843fd9a9a 0x369c0a9808f1bc6 0x22863388a311366 0x43408389a5001d) (w 0x1f7445082071496 0x135c06a8169134b 0x118c35f84e10eea 0x55402c870a9367)) (q (w 0x35c06e80d5134a 0x26cc42584e109ae 0x118c35f84e10eea 0x1bec40e8467105e) (w 0x1dd605183fd0d7e 0x225c0868fd90b19 0x6f45118a570cd2 0x43402a49a58cfa))))) (q (q (q (q (w 0x1ec1d380a50382 0x22c0438a25001e 0x1a440a9849708be 0x19c456a8a310cc6) (w 0x117c1c7800e9367 0x295c33582ad021a 0x26ce33889b31446 0x26cc2db89a51141)) (q (w 0x289451188a0934b 0x13ec47e84590cd6 0x118c4d2852b0a0a 0x1afc37d84d701aa) (w 0xff440e82f10146 0x21123bace110eea 0x35341fe87750dde 0x36a42ef898487fb))) (q (q (w 0x208c26e8ee70d6e 0x161a3bac67101b2 0x157432984030812 0x12346d48a25071e) (w 0x1a4422f88fd1b6e 0x2ec435b89ed0cc6 0x19f4338846309ba 0xbbc26e82428ca7)) (q (w 0x3543ba86531143 0x194e33883fd0146 0x36441184dd0fc9 0x395c24647758ce2) (w 0x198c4a988fd09c2 0x270c6ab86b71fa6 0x194c338846309ba 0x228405180d507fa)))) (q (q (q (w 0x19c41fe86530eea 0x35d2329c0a30fa2 0x128c1f183bd0916 0x3b9c79b814f02a6) (w 0x25dc6fe477589ae 0x214c06c880b012a 0x118c329881f0eea 0xff405180d5012a)) (q (w 0x223c4fa827e8ca7 0x21123bac1531c5e 0x35341fe86530de6 0x194e3358f1087fb) (w 0x3b9c35b87751ae1 0x1dd606a84dd0de6 0x266a3e8ccd9105d 0x1f9626e8691087e))) (q (q (w 0x38223e8c7d107f9 0xb2c0e4888f86ee 0x228645283270542 0x1f8a47ec6f306e5) (w 0x77c09c8061189e 0x3d6426e8253029e 0x3f7c429836f033a 0xbbc6a688fd101e)) (q (w 0xb2c18c83251142 0xb0c06a8095114a 0x15ac06b80dd0542 0x67605183fd0fa2) (w 0xb0c2b588a106fd 0x28c06b80dd07fa 0x6763e8819d0de2 0xd9c1b1831d1755)))))))) (q (q (q (q (q (q (q (w 0xff626e88be86ff 0x3cd43e8c19d109d 0x4fc1de48fd8ce2 0x23f647e8844930b) (w 0x135c45f866f1b51 0x23f442e88530dca 0x28c0ce80d5012a 0x21747b58852917f)) (q (w 0x25445f8f8711fa 0x3b3c704419d833a 0x22fe08e82cb063e 0x9ec04e835304a1) (w 0x23f66ec860f0366 0x20bc06b80dd0d3d 0x28c0ce8c490ad6 0x3f9a051ce110fa2))) (q (q (w 0x59421a419d8dc6 0x1f462f489be8d3f 0xe4c01580270179 0x16440f38586934b) (w 0x26ce05187f283cf 0x1b340cb8eab1291 0x24b619084e9125a 0x25261938199129d)) (q (w 0x23f24e1c67107f9 0x3b44d948fd89ba 0x288e173872a93db 0x288a546c0271c1d) (w 0x378a511c0951186 0x19c451c85b70aba 0x3054092800f0cfa 0x322422086670cc6)))) (q (q (q (w 0x2a940138124954b 0x230c51180fd182a 0x21144f689b3012a 0x39c077800e9447) (w 0x2aa604b80bc954b 0x30540928027001d 0x2d8e2438c890882 0x228c09386f305d5)) (q (w 0x1b451c85b70aba 0x3054267812516c6 0x121c64486670cba 0x157651189b313da) (w 0x4b41ff81e705d5 0xf440078027077a 0x11a427083950a66 0x3054267835708ce))) (q (q (w 0x10fc22086670cba 0x26cc24380ed1912 0xf441ff83bc83cf 0x228c68684669147) (w 0x79c028804f0b22 0x305432e8667087e 0x133c51180ed1912 0x13e2ae89b3090e)) (q (w 0x79e07380ef115d 0xb2c1de81970d59 0x14cc40d83d10542 0x11a427083951976) (w 0x197460a84cf08ce 0x121c644843f0cce 0x26cc511804f03ce 0xba4645404f8aba))))) (q (q (q (q (w 0x13e027884483cf 0x14ec6ba87ad1f39 0x15763778487099e 0x3f1a356c9b3009e) (w 0x82a451c6b71f7e 0xac045845f0ca6 0xef41ee845e8ca7 0x164457183a70cc6)) (q (w 0x261c27986310c5a 0x228c329800f0382 0x54c0a781390276 0x19f433880ed1216) (w 0x6044f58a8689e7 0x18c606a8a888c5b 0x194e3388f690f86 0x6043e189e30581))) (q (q (w 0x3f426e84f29147 0x1d5c5d344f39366 0x13cc66c8822915f 0x1a4c2ec8f9489e7) (w 0x19c426e86b70d72 0x13cc7e488351217 0x13e02786ad10e6 0x3842279c3931a11)) (q (w 0x19bc61f4987809e 0x27ae6ba83bc93c7 0x137435b8ff312a5 0x2a1a4a9c4e90ce2) (w 0xa9459949ed8542 0x3f44644a238582 0x182e30582509513 0x2cce32e866b05b1)))) (q (q (q (w 0x1f72318c6310f6d 0x1a44512497792ee 0xef24bccc1712f2 0xdec3db4b63898e) (w 0x198c2dc845f171b 0x35435b86b9174f 0x1ada5e0c6711ed2 0x3da406a8c51174e)) (q (w 0x31aa5d3c4cf0ce2 0x34144274bed89f2 0x305e1a28c84982b 0x82a627cacb12f1) (w 0x1a4c47a8bf119d6 0x2fc62d785d10cc2 0x35c06e8ecf0e15 0x47418f831b0eaa))) (q (q (w 0xa844528e3d0232 0x19c463084f2990b 0x2fc44bc44f3899e 0x320e2f48c8292f3) (w 0x18440df83a70b21 0x322e32e845e837f 0x14ea65dc3ff0b0d 0x1adc33184f319ae)) (q (w 0x3422279c4cf0ce2 0x39ba29dca25146a 0x3546d44a358a06 0x33ae192875499af) (w 0x387267ccc49105d 0x13745e04d099fce 0x211c684880f1ede 0x2d340e58d989783)))))) (q (q (q (q (q (w 0x305626e8c149a13 0x2f065e085d11761 0x34360ef81af03b1 0x342252cc2e514b1) (w 0x3da2684cc3b0bd6 0x1792318c6710c62 0x353440c4d0f9c6e 0x18c443d4d379fce)) (q (w 0x1adc2dc86630d1e 0x188a6b4c6710d72 0x35ce55f88e9047a 0x34dc52284dd1ad1) (w 0x188a69bcbc11a9a 0x3f7457882531906 0x2b2c54d86751026 0x2d5446c88b50b72))) (q (q (w 0x19c440a88071032 0x292461587ea900f 0x177c3a3827f110a 0x19c426e86b90b72) (w 0x201c7f38f73107e 0xca2403cd371782 0x204e49189f305fa 0x2dea40ac0fd14d9)) (q (w 0x37843f348198d02 0x29265e0884a91b3 0x1892403cd4d100d 0x29b62f58c3b1d82) (w 0x2dd626e867116e9 0x236c40e89531091 0x1adc79d86810bd6 0x2dd426e867109d2)))) (q (q (q (w 0x201e69b88071492 0x20664f988191875 0x30ec2dc85b50d65 0x2dea359c6710ad6) (w 0x19c4329862d0cc6 0x194e027886c8c5b 0x37da46dc8071fd5 0x17ac29f819b1bf2)) (q (w 0x94c18c837492a7 0x21b42f586b30d92 0x1adc2ef8681009e 0x201c43786710d72) (w 0x21ac46d86bf1782 0x35bc2dc86630c62 0x203c41a84dd1762 0x13e5e088071fbe))) (q (q (w 0x1afc2dc8c3b0ca5 0x21bc027826d11b6 0x1ae45e08807101e 0x198c588404f89ba) (w 0x3b46d3815315c6 0x1d7a318c4dd0ce2 0x194e1b3836304d2 0x146402786f1105d)) (q (w 0x203e5ad84bc900f 0x6045438a230f85 0x288e1518a8691b7 0x21ea524c0690245) (w 0x2b8a588c8370dce 0x201c3184b759b4e 0x2dd626e8b7496f7 0x22ca5e0c05f1381))))) (q (q (q (q (w 0x149a641c5ed072e 0x25c6bc4d379af6 0x1fac181800f1ad3 0x203c4168ad9185a) (w 0x26cc44081811b56 0x1b9c40184dd092e 0x13a427080950d36 0x31526bcc4e309ce)) (q (w 0x26cc0c08839196e 0x2dac6bc86fb0d1e 0x2dec233869b09d2 0x13c4038809148a) (w 0x119c2748b110a32 0xef2403c519009e 0x3543da4a458856 0x2dee2748fe49623))) (q (q (w 0x37ac74c88e11445 0x1e34425826312ae 0x119c5bd84e309ce 0x201c28c804f0b4a) (w 0x16f41314a239012 0x119c5bd8a231096 0x13c40388090b4a 0x8d447042638a32)) (q (w 0x9b455c836512ae 0x138c273878d1096 0x13c403880916f6 0x119c131851f0a32) (w 0x201c20c884a900f 0x13c2338b7b04c6 0xfa429342638a32 0x98e131884687d3)))) (q (q (q (w 0x3bc449182351025 0xa2e1458772900f 0x13a409c2e5067a 0x288e41785191e4e) (w 0x387428c8b73009d 0x35e6274884e96e7 0x35ee1de833502e5 0xd4c04e83030d5d)) (q (w 0x13740768fb31bb2 0x356423384e10fba 0x2dcc30c86fb0d1e 0xd5c28c804f0ce2) (w 0x1b8c70e46af9446 0x2dee5bd884a96e7 0x764311819f1ba5 0x86c3b887c50666))) (q (q (w 0x2a9c3c681ff042a 0x238c20c82f31ae6 0x2ae437d83650d1e 0x20245bd861904da) (w 0x119c27484e709c6 0x146402786710d36 0x288c1ab82630a8e 0x14645b9804e84c7)) (q (w 0xcce0b687f2809f 0x98c0b686af0fe5 0x13c61142639446 0x1bc46a7404f84c6) (w 0x1abe2f58df884c7 0x37623b8c263009d 0x332a3e2c0ed13e2 0x67442748e38dc6))))))) (q (q (q (q (q (q (w 0x1f163e287dc93e3 0x32fa511c84b083e 0x341470e4b738de2 0x10442538a2316f7) (w 0x288e02785270a4a 0x352260acd4d1829 0x16ac65fc0750522 0xc7c18d8ed49a93)) (q (w 0x22da6a7c8a50596 0x13a404a869b09ba 0x94245bc6190a8e 0x19842c84d739dca) (w 0x13c69f882e9b1f 0x1c0c3a58c4a9a7f 0xddc4ff87c10f8e 0x203c2aa81890a7e))) (q (q (w 0x211c25e83c7079a 0x212c25e83cd0c42 0x72404a869b11c6 0x138c27384e9009e) (w 0x14a42538d3f08ce 0x27c1a98d7286ef 0x94c3ee83bd1bb2 0x189c07687e50bd2)) (q (w 0x35641df83cd0c42 0xddc671884b097a 0x25434d8529094e 0x138c27384e10ce2) (w 0xa8469f868f08ce 0x1e34470865286ef 0x6744258419164e 0x119c27184e706ee)))) (q (q (q (w 0x3b940b243779a7e 0xd4c04e827b13a6 0x1f146ec8075040e 0x67426e80ed0fba) (w 0x1464150837702de 0x13a44278d3f009e 0x306c40e437788ce 0x13c23384e106ee)) (q (w 0xdde23384e9109e 0x194e31083cd0979 0x1d2e06e80d70e19 0x11a23e2c3770fe5) (w 0x119c271868d1e86 0xc6c7678e090e16 0xb2c06e80d7063e 0x1f1463288a5023a))) (q (q (w 0x1afc02781c90d36 0x33e41998cf90542 0x194c294433386ee 0x37e42b884648ca7) (w 0x26cc3fe84bd092a 0x34dc04a869b0542 0x200c2748e050a4a 0x15522b8c3770666)) (q (w 0x38641e38d1f0ae6 0x80417985290ca6 0x1e3c5b5832f0832 0x1c341ba82350ed2) (w 0xb2c18c87030e0a 0xa8445280d711ba 0x53c4d981391102 0x139c271883f09ba))))) (q (q (q (q (w 0x3b3c009846709d2 0x15c408c811d01aa 0x13c0e480950d36 0x242a2b8c33306ee) (w 0x353440145738de2 0x242a346c3770666 0x1f1e34d883f16d6 0x2ec37883d70d3d)) (q (w 0x25c0cb827f0182 0xb2c18c806b15ea 0xc0c15088a5001e 0x1fac26e84970522) (w 0x5ac23384e9107e 0x146433885710d1a 0x213a2b8c333009e 0xcce19985711272))) (q (q (w 0x2b643f582e31319 0x1a36199881c8ae3 0x5e4e08189002d 0x194e27184e70ca5) (w 0x46406e80d71e25 0x138c55386528d3f 0x1f1c44246538d3e 0x38740ce884a8d3f)) (q (w 0x13844df881c833b 0x67432985e90d1e 0x25419987c508ce 0x21242338d790d36) (w 0x15fa0cec3771366 0x3c543f34653872a 0x1f1e171891705c6 0x1a6c3e38b6b1e79)))) (q (q (q (w 0x1f6c6b28ecc8f8f 0x19e42e6835109ba 0x15c441f47db8d1e 0x13a43e386190fb6) (w 0x13c4d9846709c2 0x5ac0b6833306ee 0x67634687c5033a 0xcce41787710fe5)) (q (w 0x1ff21bbc19d03d2 0x13c13185719366 0x1a361bb884b04c7 0x375c6a4896f0fb9) (w 0x1a342e1819d009e 0xddc1318571033a 0x98e4178c491af2 0xdde0ce859b0d3d))) (q (q (w 0x12f432185e91bf1 0x149c2928e050822 0x1bc41bb84e91a6e 0x13c04a869b0526) (w 0x22121bbc19d0b26 0x6742cd83771a9a 0x35c45043779892 0x209c167888101ba)) (q (w 0x13c0e48c4906ee 0xdde13181150146 0x20ec41b88b708cd 0xddc41c859b0b2e) (w 0x67413181150146 0x338c2b589a684c7 0x15ac2e18377833a 0x338c4d3468d833a)))))) (q (q (q (q (q (w 0x190a3b8c19d0d3f 0x13841b282531afe 0x18046438c6b0632 0x6742c986e30ee2) (w 0x6723b8c68f04c6 0x288c6eb47c58b86 0x375c0ce47c7833a 0xf541e8855e8fb7)) (q (w 0x28c2401c4350fcf 0x1a3c6c880ed09ba 0x13843ed854311ea 0x6742c9804f0f8e) (w 0x1a342b887710f8a 0x15ac6a68fee8ae3 0x14942538b7a8d1b 0x7a40ce868d1af2))) (q (q (w 0x1a362b881e9833a 0x164c150892d109d 0x269c3b8c81d033a 0x1f1e1318571033a) (w 0x2b8a407cd4d1101 0x234c06a84dd1242 0x6742c9854311ea 0x30fc0bc881d009e)) (q (w 0x19c43e385d1101e 0x98a346c68d0ae2 0x1a343e285710ee2 0x7a61bb81e88ae3) (w 0x229406e80d7117d 0xdde41382a1059e 0xddc2cd81e91095 0x98c2b881150146)))) (q (q (q (w 0x7a60ce804f0392 0x2ec2131c9a70339 0x98c2e8882f0de2 0xccc08a80a284c7) (w 0x30544d340a384c6 0x24b44f84263833a 0x20740ce85930542 0x1f14051c2630146)) (q (w 0x26cc05186308667 0x32fc04843778666 0x24840a98ae30bba 0x23d441784dd01da) (w 0xddc2a18e0b1366 0x6742c9804f0666 0xcce47e87dc8123 0x248419986fb0d6d))) (q (q (w 0x150c47a84dd01da 0x164c28c86711bae 0x2442e1816f06ae 0x13c0ce80a303d2) (w 0x67405185c31366 0x149470284bc8123 0x98c4668e1c8147 0x1f140f4c04f0122)) (q (w 0x20ec2d0883684c7 0xdde0f487da8667 0x26cc479890f02b9 0x150c20288f50756) (w 0x98c1bb8e491a4e 0x6742c9809103d2 0x211a027c463009e 0x2463778809174e))))) (q (q (q (q (w 0x2420aec04f1089 0x133c67f815d1b42 0x994584409182ba 0x2064403819b0d16) (w 0x31420cecef113e6 0x14dc20886210b72 0x17ac6d5819d09c2 0x19c4624884f1096)) (q (w 0x212441784cf1846 0x18a4404815d0122 0x254c427419d82ba 0x18b46658c830612) (w 0x212c42389570302 0x2446118809099e 0x3e420f4c19d02ba 0x33746fc84ef041a))) (q (q (w 0x17ac23386b31876 0x212c1368dab1ece 0x244611869b1012 0x151c0ce815d099e) (w 0x3ab47b841e983d2 0x16f42ca857b1bf2 0x14fc2f58d090b7e 0x20244258847109e)) (q (w 0x1b940ce80911846 0x77a131c15d03d2 0x85c2118367015e 0x1d4c55f87970436) (w 0x30ec66e83c51f16 0x213c2f5826d1bf2 0x98c2a388091096 0x13c34d81e90dca)))) (q (q (q (w 0x6740ae80911846 0x3c1421140919092 0x1e343a98edd0f2e 0x188c31285bf0b7a) (w 0x1e5c75781de815f 0x3e2c55f8753042e 0x37e461d8625078a 0x10fc4ce419d8bd6)) (q (w 0x98e08682e083d3 0x3ce21bbc41d0c41 0x133c33888a50632 0x31fc40e45718de6) (w 0x15c60ae85710c53 0xb166fd86c30589 0x19343a182a50e05 0x18b677a86c30352))) (q (q (w 0x359a2b8c5710121 0x18c63108deb0b7a 0x213a2b8c571105d 0x17ac6fd468d8642) (w 0x270c346884f1096 0x1fcc0ae85710aba 0x5742ae87f28d1b 0x4ac0738d348d67)) (q (w 0x1dc607e872b143a 0x20b43e2c2e7090e 0x1a340ae80911386 0x39c00747c78fe6) (w 0x201e50e81270fb7 0x207407e82e711e6 0x83c61d480f890e 0x203e18c880e9033))))))))) (q (q (q (q (q (q (q (q (w 0xe6c2708c6f0c61 0x248c6418a011bf2 0x1f1441485eb0b2a 0x133c24381c9101e) (w 0x1dc617387708c63 0x1fcc2438631104a 0x24434686b30f8e 0x15743be463182ba)) (q (w 0x15760ae86310dbe 0x18c61908f5108d1 0x3d7a346c0f108bd 0xe6c3168e1b01ba) (w 0x14fc3628a011166 0x572316c323063a 0x18b423346b39fda 0x1384477462d8c62))) (q (q (w 0x57437784cf08ce 0x35c06e870a8efb 0xd6c71e82bd0ebe 0x1f1673e8c850542) (w 0x2804459839b1c19 0x203e1cd846a8f8f 0x4ba450c7d10f8d 0x89a097c01701ba)) (q (w 0x1f1a113c2a501ae 0x22cc1cd8227025e 0x3552097c53f1dea 0x208c33c812f0bd2) (w 0xc64439868f0f8a 0x208a097c04f0392 0x126410242279142 0x38f432682bd05ee)))) (q (q (q (w 0x89c15280d7018e 0x72434d846709c2 0x816439868f0a7e 0xe043cc8423051d) (w 0x3742ac821f0aa2 0x14fc1028189002e 0x3c14439868f1906 0x13843e8401790de)) (q (w 0x14000880f0f8e 0x21cc34781c9002e 0x32dc31140179046 0x137400b825d0bde) (w 0x21cc34788a50ce2 0x3fb4097804f10de 0x2442b8877d0dbe 0xff443d40178aba))) (q (q (w 0x13c338801710d6 0x2bc5a58e1a802f 0x2e6c1cd86491c7a 0x17ac2ca88991402) (w 0x119c27784ed1096 0x18c40e4804f0c5a 0x1df436f8017108e 0x5e04885710aba)) (q (w 0x2be26789791b35 0x1fcc0488305105d 0x1bbc057412f82ba 0x33643b8881c815f) (w 0x57409786b3090e 0x171461d412f8122 0x386c3a182690ea6 0x4bc3f941a98352))))) (q (q (q (q (w 0x8166728c4e825f 0x212a10fccf9109d 0x15d41624227815e 0x89c2f5846908ce) (w 0x57410f82a10596 0x87c314882e843f 0x87e048801702ba 0x29b2113c2a31e95)) (q (w 0x1c2470c87b906b2 0x387c61d428f844e 0x22641478269061e 0x6a42bd864b0c8e) (w 0x4d20d4c5eb044e 0x31c15e8f2f05ee 0x31e00182a501ae 0x7fc12e8fc51b9d))) (q (q (w 0x11a41cb80c70352 0x39f466c81c90a8e 0x1acc42585eb1bf2 0x5c0ae80af0d36) (w 0x170c097821f0122 0x24400b815d015e 0x141473340179092 0x5c02786ac8123)) (q (w 0x704131401782ba 0x2be2028614809f 0x3f3c23f824b0b0a 0x19e436d86dd0cc6) (w 0x161c4b2820a818f 0x198434a8697175e 0x1bac3008a5f1cba 0x167c2bc412f867e)))) (q (q (q (w 0x576236891c826b 0x11d20d4c4b10d4d 0x277a10fc43d0902 0x180c535422782de) (w 0xa3e37a853684c7 0x3ad2162c65508e9 0x16e460442f78332 0xe6e2828a7c8703)) (q (w 0xff62828c770a65 0x172a236c10505c1 0x1bd453044998792 0x11ec28883ac8a0b) (w 0x16ec2d186228aa3 0x37417b82ca8ab3 0x28aa2aec2a101ae 0x2f922b8c6590cbe))) (q (q (w 0x130c29a45958dca 0x171664c83ac8b47 0x36e22f2c66f0bc9 0x18563f284c31296) (w 0x1852314c2e31219 0x18b62d185191186 0x4ec34889010949 0xa9444f46318986)) (q (w 0x1ace02982e08d5b 0x18c637984f70c61 0x18b236fc64f1ced 0x8844fa462d89f6) (w 0x1dc6172837906e6 0x36406f8fcb1019 0x16e404a88610fee 0x130c35b866f0ee2)))))) (q (q (q (q (q (w 0x1bcc3188ee70d22 0x2044588880a8efb 0x128c4d980d9029e 0x1df430a885110aa) (w 0x1adc2dc866f0ee2 0x130c3188ee71ade 0x3b9a251c6f30d22 0x215c0c089250b72)) (q (w 0x215400b89b30c2b 0x1bcc06c80171016 0x18c43378a268c63 0x167c0ce46318de6) (w 0xdd4129862b10b2 0x36440585470d36 0x215c51b86c90632 0x6742e88ee6833b))) (q (q (w 0x26cc00b87f510ba 0x1a3c34086f30a32 0x185442a419d8c62 0x6744d980d91016) (w 0x13ca0cec0170de6 0x1dd2279c6f30902 0x21842d28f690ce2 0x1bcc26784f3101a)) (q (w 0xef427e8e5689e7 0x54c6d3861587c6 0x1bcc7b480d51dce 0x202c26b88550b4a) (w 0x128c0ce84f310a2 0x13f47148cd489e7 0x10f42408dcd0a76 0x1bcc25188430cfe)))) (q (q (q (w 0x31fc0ce84f31082 0x13ce77786c8833b 0x88e2b082231a45 0x67429dc0951085) (w 0x18ae54c81dc833b 0x1bcc4048f69108d 0x18c663f84d71fb6 0x3540a986151b51)) (q (w 0x1bcc26b8ee70c62 0x3d82251c19d0946 0x177c0ce89f50222 0x20220cec6f31dce) (w 0x67425146159b46 0x296414c419d89ae 0x1bcc68180d91b3a 0x67626b819d05ca))) (q (q (w 0xef214cc6771b65 0x140429a44a387f6 0x18c6379848509ae 0xb122d1c4f70b45) (w 0x196455842c58c9e 0x13ac2f886cc8ee3 0x7a626481e88eeb 0x1df630683a31a39)) (q (w 0x210c46380ff18f5 0x361c6ef8c7a8f8b 0x1e4c63347c783ce 0x1a0c2cd85a114ce) (w 0x213c425881d0fa3 0xd5c38e88df02c2 0x20c182884d05d2 0x1f44427416181ea))))) (q (q (q (q (w 0x207446f83c11096 0x3c039812301fa 0x1f1c461808302c2 0xba40f387c5109a) (w 0x1fcc42280d5060a 0x2344755846482c3 0x474009811883cf 0xc4c1858dfe8027)) (q (w 0x315c5a3875085d3 0x19dc27f8f0e860b 0x1aec34786fa8783 0xcf446747c58d72) (w 0x3e6402982f88f8f 0x1f9618a8fba8fa3 0x15f23fac4ab0769 0x202e08e80390076))) (q (q (w 0x96e12d825d165d 0x4741538039127d 0x2cf416482cd0026 0x13bc71940139586) (w 0x25440f480f89da 0x20c41948119042 0x1d5c3df85ce90ab 0x226620c8aae90f7)) (q (w 0x6f43b9824d1575 0xaac5eb489f840e 0x22ce74686209143 0x5e432483810ac5) (w 0xe0618882c1057a 0x22de04a801710a5 0x76213bc2770e99 0x5f60be8b4d0426)))) (q (q (q (w 0x1f0416582a70e99 0xc441b048bf8bfa 0x233e2e889e2919b 0x38ca46fc4850a71) (w 0x22e427848ef879a 0xa6627f82989173 0x23ce22c84a70d55 0x19fc082855113b5)) (q (w 0x23ca2a8c483087a 0x30f2479c37b0aa6 0x10346ad48fd8622 0x10360b38677080e) (w 0xc5a480c0db1df9 0x242e55a87678ece 0x237a486c3fb0759 0x9ca46fc6ed09fe))) (q (q (w 0xc945cd49179656 0x15ec5fa85789243 0x24b637e86d8924b 0x14d249cc4ff145d) (w 0x130429a493f87a6 0x25e60888cfa92a7 0x37c4c6c725096d 0xe408d499d8f46)) (q (w 0x278e664815293bf 0x19fc088833d05c1 0x27d60888a4a93e3 0x246624280ff1231) (w 0x1a9a4ffc51308fd 0x19cc22e4a23894e 0x92c30b4a278902 0x26f2125c58d0b0e))))))) (q (q (q (q (q (q (w 0x1e144924a2b8d06 0x16ec7e54a2f8f1e 0xc540c38ed694b3 0x8745204a5f93ba) (w 0x161c0db85b69483 0x121c7754a618b22 0x3c0c2f888d094d7 0x1c0e06b870294db)) (q (w 0x14a24e3c9c7150d 0xe8c1314a7d8966 0x30c20080ba84c7 0x2ac613688cc955f) (w 0xe1257ac6491431 0x4245cf43858ef2 0x2c461508cde8ef3 0x221a4acc9591ef1))) (q (q (w 0x100c51249d793ae 0x10f45f3847b093a 0x2abc1de447b8cf6 0xef224ec4db0992) (w 0x27e2595c4db0992 0xef24fcc67b0746 0x133478b4b2f89b6 0x86c1098366967b)) (q (w 0x2dee18c88a49697 0xbda3e7c5430f9d 0x16413a4b9f861a 0x1d543a6870b0eb6) (w 0x9d61b38363045e 0x14a429283eb0849 0x2e9e27b8cf2884b 0x116a5fac50b1449)))) (q (q (q (w 0xdec5cb4c158992 0x275e18889d69837 0x29aa019c38f0065 0x83c1604a6b81da) (w 0x140471a4c3d8422 0x116c0138a7e989f 0x13445358c33025a 0x30ce3748b5894ff)) (q (w 0x31be258843b0a51 0x49263bc389192d 0x24441704c7b81d6 0x15ec2bc8197072a) (w 0x2a4c5a78a2e9223 0x1de63bc8be6945f 0x31525a7c4071d39 0x31562df8c3b041e))) (q (q (w 0xbda629c3a918a5 0x144c5d14c7f854e 0xabc0694c838cee 0x11e4250866c990b) (w 0x19b2066c0c9019a 0x117424f847b019e 0x19cc21e80cd08b6 0x98a066c5430cf6)) (q (w 0x174c10c42638cf6 0x33224fca2508f7 0x136c22b400b8016 0x301c66d83ac819b) (w 0x44433f847e8943 0x308633f8c20980f 0x325e7cc87d10755 0x224a65bc6eb18d5))))) (q (q (q (q (w 0x224e1ff83fb1136 0x2a6a44dc53f15f9 0x2a6e373867716aa 0xb5633582d508fd) (w 0x28ba2cac4ff0b29 0x19dc59a4a2f959a 0x1ae40a089ac95fb 0x24141de84cb1f8e)) (q (w 0x181c2878afc8283 0x98e2d48262935b 0x38fa034c0691551 0x31e2554c5430b56) (w 0x5b46094b358752 0xab408582dc96ab 0x3bc7704c138cfe 0xd1e078834698f3))) (q (q (w 0x3e5c47483130651 0x1a0c36588d1047a 0x266a65fc78d0ede 0x1324790499b8992) (w 0x3b7458e83649993 0x2d541088364963b 0x4e0b683210026 0x2a725aac097017d)) (q (w 0xe3c5b849899312 0x1bac5b74ccb8ce6 0x336e14d83e496df 0x32b25f5c6e317d5) (w 0xc846494cad821e 0x11bc23886e099cb 0x936126861688df 0x11c62a185ab11e9)))) (q (q (q (w 0x185e01583dd0721 0x1f92381c0dd0e05 0x234a47ac96d0c92 0x27064e080dd002a) (w 0xcde54e83371e99 0xb8467cc0a902bd 0xf9267fc2ab0272 0x185408d4d039a26)) (q (w 0xe547748b5e8c2b 0x44423c84770cd6 0xeac2018bd296bf 0x12fc1d884b897a7) (w 0x111e22386988973 0x12fe33e83a91eed 0x3a34cc44312bd 0x20c421495f9826))) (q (q (w 0x2102689c5931a13 0x136435d4d1d9a12 0x13e33e804e9a6b 0x291a69bc0171085) (w 0x14ec4204a478226 0x1ad429786ba9a7f 0x19bc36886b48a5f 0x11226a4c5dd0d1e)) (q (w 0x35242c883a91a6a 0x150c33e8dbf05c2 0x1774347866f0382 0x14bc69a84889a93) (w 0x19bc1d4868f0a5f 0x1b3c23f4d358bba 0x164434786b50a5e 0x19f46a4866b1a6a)))))) (q (q (q (q (q (w 0x177433781c10a86 0x229c246452f877a 0x14bc08081130916 0x1e7a297c3bd0bba) (w 0xf942988cfb06a2 0xdd41784531899a 0x11fc36a86cf05ae 0x1644298848d087a)) (q (w 0x159c01481c10cfa 0x14c669386730a86 0x1e7e172833f06dd 0x1b4e33686d305c1) (w 0x2cbc1f28f7d0535 0x6545208531090e 0x19cc51285670052 0x7042a18d27077a))) (q (q (w 0x123a14dc00f021a 0x19ac172848b1bca 0x14c619f82e105ae 0x123c178891d1bc9) (w 0x2ac441948a78916 0x2036432880d10ce 0x114400d80db1869 0x20c46384b117b2)) (q (w 0x151c42683bf006a 0x163429888a70b26 0x70469385430cfa 0x43414d8841001e) (w 0xa6e007852f077a 0x82c48782ab009d 0x1644307829b0bc2 0xef40e085430cfa)))) (q (q (q (w 0x28942af429b801e 0x82c24585e10a63 0x195c15585810c1e 0x1bb47e782e10db2) (w 0x229e2a1867d067e 0x63c122c2450415 0x19f42d5862f1412 0x290617888c88c5f)) (q (w 0x122c3398a250c5e 0xef41d48051114e 0x1234007829b0382 0x229e007829b0752) (w 0x178426d89d319b5 0xef40148195043a 0x3c14d804d0092 0xa64538487144a))) (q (q (w 0x1dcc7e782e51259 0x15942f08581121e 0x289424380290ace 0x7042a1867d0ce6) (w 0xa6c028852f077a 0x14da014c8a7001e 0x17842af8e6907b2 0x195c48786d50da2)) (q (w 0x12240288a0305ae 0x150c0e085890752 0xf640a9421d8cfa 0x82c2f0855f0446) (w 0x88e2a186570556 0x203436ac0831081 0x203617083190ee7 0x87417281210446))))) (q (q (q (q (w 0xef40e0867d1412 0xea401480510a5e 0x3c14d88a71846 0x1b8429586d8843b) (w 0x308c3b942239f9e 0x16041118319067e 0x19f40148489043a 0x1441d4852f0382)) (q (w 0x370a014c00f0536 0x8762d58b01031e 0xa6c02888a70052 0x141c0b34029801e) (w 0x19cc298422386a2 0x34cc06a82be8537 0x7040248cfb053e 0x3c014805102f2))) (q (q (w 0x158432b880c8a57 0x178414d852b112a 0x87461183a9077a 0x3c0e080511a0e) (w 0x2824122867d0a86 0x3c02881c10cfa 0x14ae2968950848b 0x159c30b8e690179)) (q (w 0x14ac37e85dd0f4e 0xaac105825100fa 0xb8437086d90cae 0x19f40ca890f1f9e) (w 0x13402483bd0a86 0x7040288d07043a 0x1f61228581001e 0x1f42f084df0d75)))) (q (q (q (w 0x3f3c1708657077a 0x19f400780510382 0x1f411186fc80fb 0x13433e8fcf0db2) (w 0x16040e080511a0e 0x1f61a8800f048a 0x3c02881c11481 0xf5c68140bd80fa)) (q (w 0x88e1f083e307ba 0x183c36c836d04a1 0x88c0798152848b 0xcfc17085430cae) (w 0x3c028867d0382 0x88e06f884081e7 0x159c0bc82bf0fe6 0x1784079854307b2))) (q (q (w 0x195c15582450416 0x3f3c17082d7053e 0x70433e80bd067e 0x3c0268051077a) (w 0x19ac066404d80fa 0x3b4c19f82f0817b 0x19cc51280bd05c2 0xef40e0867d009a)) (q (w 0x1f400780510052 0x19cc512862e8053 0x15840c78926809b 0x18bc36983db0556) (w 0x39242d585430cfa 0x1f432b8cfa80fb 0x144014804d0892 0x3c1de81c10752)))))))) (q (q (q (q (q (q (q (w 0x19f41d38c7c8053 0x124c49b404d8382 0x1b24119861d07ea 0x30241e683610d96) (w 0x1f618888ad0d06 0x23a205ec2ab11fd 0xd8c355822f078a 0x33662b8b4706ce)) (q (w 0x174410c8d89119d 0x3ee07d8a4881e7 0x24e2122c67318b5 0x30dc16543a78cee) (w 0x135c4dd43d78592 0xf861d1891887b7 0xf8e446823d11a1 0x382a224c6eb182d))) (q (q (w 0x140476c452b8b56 0x14be19d86288a5b 0x11b2298c1110f8d 0x10f4513446d8cfe) (w 0x18be28788928c53 0x266a369c487194d 0x137c7d146d9887e 0x1e9e3788fc68ee7)) (q (w 0x4ba3e3c4d70fad 0x1454206412f8cf2 0xce0788032881b 0x5f23ebc0fd1025) (w 0x35c141417d8b32 0xa0637882808507 0x18522ccc67d14c1 0xbc5464615822a)))) (q (q (q (w 0x5962008164805f 0x244212dc25b04cd 0x165c40542678cfe 0x46c7a384688803) (w 0x202e2298451078e 0xb3a406c0df1001 0xa8416588d3039e 0xe02409c08301be)) (q (w 0x164c06f83819d8e 0x164c1c048938106 0x16e467448a78106 0xdec2268e4d160e) (w 0x2fec22748ff8622 0xec42568ba91d06 0x1ba434a8bec9223 0xa3e262828e924f))) (q (q (w 0x1d3c50382e91ac5 0xba63c68e430bee 0x29ba2b6c56d11a1 0xc4c602492d921e) (w 0x24b633c892c926f 0x3a0c488854f089d 0x3b7249cc083095a 0x1a0c03e8c090b92)) (q (w 0x266e5e180b692a3 0x16221c1c38308a5 0x19d433089690482 0x249c7cf89668483) (w 0x26ee37485930c02 0x71c16882d30db5 0x1a5427c81f703fa 0xe4400483bd004e))))) (q (q (q (q (w 0x63c3228427085a 0x269c14485d5060e 0x164c10389bb1b42 0x230436e41c78dd2) (w 0x112c0e385070dd2 0x71c46042d18106 0x334a169c0830896 0x18241058145098a)) (q (w 0x19741688607077a 0x112c0e382d314de 0x71e37480830a0e 0x71c374842d0a6d) (w 0x71e0e384d50a0e 0x1e2400680090051 0xee41db85431a4e 0x278c06a88a6801b))) (q (q (w 0xf5429b86ed105e 0x71c6eb884d09aa 0x1c72014c083012a 0xa42b1817919be) (w 0x15ac15088130fe6 0x3440e8095109a 0x164c6118dd70b86 0x3604181c708c6)) (q (w 0x54a014c6ed0a6d 0x185c1ec845301aa 0x141c225800d06f6 0x3e943688534801b) (w 0x122c26289410cae 0x2410e83bd0722 0x39243c48051080a 0x8762a18d27036e)))) (q (q (q (w 0x1634168c197136d 0x138410e881d15f2 0x150c33a800d08ce 0x71c6118dd70b86) (w 0x164c04a844b08c6 0x4c4065400d8106 0x1e44394878d1f56 0xb1c32683250f2a)) (q (w 0x151c0cb8dd10542 0x1e2440e86830ad6 0x150c2c98c2308c6 0x25442685c31bae) (w 0x1e8432640cb8106 0x79c27682a1038f 0x118c3c4881d0196 0x150c2a38c230b26))) (q (q (w 0x25fc2e1856b1bae 0x2544268f1d0d06 0x43474040cb8106 0x71c14f82a1103a) (w 0x32c0dc81e709da 0x15ac341897f1e3a 0x170c426884f0a8e 0x164c04a8c231bae)) (q (w 0x25442640cb8106 0x244401a8e4e843b 0x25fc00680cb0c32 0x2544268f1d0d06) (w 0x3442785470ad6 0x3c742768e4e85a7 0x6e4341897f03ce 0xb4c7ed884d109e)))))) (q (q (q (q (q (w 0x20c2c98095006a 0x5d20f3c56b001a 0x1fc05a80b306be 0x3ac61881530fba) (w 0x46c3f98fb3001e 0x393c234803f0076 0x15ac229854f1d22 0x266c39784a7108e)) (q (w 0x24e43a987970842 0x3c7430c868312fe 0xfe04a8083109a 0x37c0b08951105d) (w 0xfc3c688471fb6 0x24e4341897f0ad6 0x2544268f1d0c32 0x32c0f38083109e))) (q (q (w 0x3a2201fc519001a 0x3f45d780b3841a 0x319c748881d0b96 0x114c32587b9056a) (w 0x25140e3874f09c2 0x1a0c78e897f08ce 0x164c42789110fe6 0x3406586190106)) (q (w 0xfc2a185470ad6 0x37c40541618002 0xfc2a3800502c2 0x3c744bf8e4e82c3) (w 0x186442789110d06 0x151c2b5800d0196 0x2544268161007e 0x1bd4449882e807f)))) (q (q (q (w 0x112c23181151b72 0x15b427084a7134e 0x1a0c4bf899b1092 0x18647f889111e3a) (w 0x2134006884f0196 0x586041803f012a 0x20bc6a980b305d1 0x368428282e701fa)) (q (w 0x25fc424856d09c2 0x3fc44888f1d0d06 0x3442780cb0c32 0x20c01f8095109a) (w 0xaf2059c1610fe6 0x3c741508a671c72 0x266c1da80b3103a 0x1a0c4bf8f1d1222))) (q (q (w 0xfc4278ff1109a 0x25400680cb0c32 0x85c4a1400d8106 0x256a01fc3151d22) (w 0x1d3c3ce8e5b096e 0x375c1498fda8167 0x21ac5cb886c8197 0x1a1424986a682c3)) (q (w 0x20c4006883282eb 0xb4e59f81d883cf 0xb22174c103001d 0x326217ac2f505e6) (w 0x3142183c67709fe 0x3a466243b98dde 0x140449f8a1087b3 0x4ac0248c4e8843))))) (q (q (q (q (w 0x3fc48c8485143a 0x25400b88568917 0x15b643d86208927 0x218a322cc591171) (w 0xfbc78d44938926 0xfb41f588d08d0b 0x1b46652820a87db 0x1b4238ec1131a01)) (q (w 0x812368c6690556 0x164c2e88b730de2 0x170c6d08293134e 0x8d411e857e840b) (w 0x1e26286897a8e5f 0x14e23cbc4fb12a5 0xb123cec53507a6 0x167452942c58b8a))) (q (q (w 0x18a61c786288b8b 0x129609d84c50949 0x27da262c2fd1a81 0x1e86332866917a6) (w 0x1b6a405c3ab17c1 0x1c32286c6950a1a 0x1bac5ac481382fe 0x3e42228a4e9127)) (q (w 0xbe443f48a7890a 0xef2488c197033e 0x9845ef493f9256 0xed45538a7c9283) (w 0x251675e84e709c6 0x2dba4a8c4e907c5 0x29543124953868a 0x1d3c547499b8a46)))) (q (q (q (w 0x27de28986d69377 0xb12503c38b08b1 0x2d2c74842c58caa 0x29063398c3e944f) (w 0x37624e4c0871391 0x195c3684a4981aa 0x294e027800e8da3 0x1c3a52ac66f1871)) (q (w 0x31a387c20b12d2 0x161437040c78222 0x1a3c37e4a6188fe 0x1be075806e94cf) (w 0x14a253ec6570d75 0x8cc2bf40cd819a 0xf14351457f845a 0xe82546c4b30a46))) (q (q (w 0x25a44df4a8f8de2 0x14bc36882da95f3 0x1b4618f87088a5f 0x26b467385130281) (w 0x112464b41418dc6 0x2cbe26885329603 0x1de4175807318f5 0x245a59fce9b01fe)) (q (w 0x245e31086250426 0x283a169c19905a5 0x140c7094b598a06 0x19c46b88d6e96e7) (w 0x2f0e6438862975f 0x26ea260c4c118e1 0x1a5436d4bd38036 0x1d5c2624bdf8cea))))))) (q (q (w 0xbaa262c2fd0d86 0x2f86092812700ea 0x38c561831f16f1 0x62c39e873b0e46) (w 0x13244ec47238032 0x2fe65a80be8993 0xf9621885d707c9 0x2cd22ebc4cd140d)) (w 0xaa463f473d8206 0x276606f8d828553 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,69823915677937673894011027),(6,15100207189),(9,572010483352526873),(11,16980287575),(16,990910675546194053),(20,9408852909568586023105),(23,972885833689538693),(24,9445872508951670333652),(25,8449568142649289932933),(31,69827377422381),(38,9408879933364500881543),(39,1040435979809603719),(44,17593863905287),(52,936832844864520327),(55,972861642219069573),(61,92369178460297),(62,572025878998425662),(65,6980034645),(72,1153045213960863951),(74,16979255381),(81,37480279499791652702765088),(84,113260906021007),(87,1080995317645107374),(89,21104030014089462360109902238228889646),(91,3689763195391356551244),(94,860288146155643045),(95,53198086258413178867925084),(99,77380661375799829842084023),(101,125357279027305),(102,309514329667076999896604573728),(104,12215279771),(108,140750441865385),(121,76473561187227784720392404),(125,828746454008995975),(151,9408924972660920164535),(154,495452590436827177),(159,1126021967399051411),(160,140204713058519),(170,1819524076029878304),(174,8006855317920656318630),(176,8486529217773179535401),(178,7711671372398875476134),(185,999912929481638033),(186,68725852823612),(190,463926289976598566),(193,3837377684775725506565),(206,139103321989303),(208,9482765964655509372982),(212,563017030140862524),(215,10847144912193109417993),(223,9076838540037728886919),(227,36876001084446672572481586),(232,9408979015306290380975),(240,833265998501306502),(243,1013427578131185728),(244,17114554581),(258,1139537163857698921),(268,9003096605238333579460),(270,8322211925),(271,9076811516241478590662),(273,14227283989),(275,436884902009708561),(283,30239925592079),(288,77078282337941882249027756),(289,9445872510600199282872),(290,75566940564456010818404530),(293,628947897750361596845895565510),(294,1144046262788145343),(295,1148538315932745878),(299,554661822953447979522647441540),(301,277325772619590373231521382449),(303,980482665629869768148489871384),(305,1085494519158989007),(307,4381532846036382140717100620898402),(314,18610510446183395341354540591585837060),(315,14499582224938847010854),(319,77380587606836832525336721),(320,9335151512112028197054),(321,2416123923),(325,69822587381742383278506129),(327,8892344075504651468993),(332,1148557009174143191),(333,71335183677961896652873934),(334,1071984270166769830),(340,2029371555881054167044),(345,4027015188),(347,3837377684774584737813),(354,74357977846845786507894990),(359,3763527634443584086036),(360,1368119),(361,3837170492802037260324),(362,74357129229051205103542439),(363,855785096552431766),(367,5704515609),(372,968358042658816132),(378,4094124087),(379,17531453724441157293981700),(380,1148550411634647206),(385,120960574431365),(386,14610384306913283522592),(387,9408852906269715611783),(406,1432213955031851062),(408,414377897445457925),(409,1080989267780247616),(410,17114587340),(411,869292044929081486),(417,9408979020804318355649),(419,14295408774),(426,9371810785588281720979),(443,4169459615997977272337),(447,14905541204448148529184),(448,8560320643241081315348),(449,55531041619973),(450,1787975236655292420),(461,1013430876934627473),(464,1153054008711561402),(467,1148541614467752086),(473,1751967332102340658),(474,224306412503116),(476,1139543212715417813),(480,1148557008301646014),(481,4612235519711716900941),(491,10847144912743133675526),(492,1098999269854716051),(493,140204712960225),(495,1067476821644869837),(496,1040455223410811033),(497,69827377741871),(498,76473450412173454421926028),(500,436900846740561952),(502,69827377635407),(505,38387453479846891496267846),(507,68726053888055),(510,8302025743848468627606),(512,3800484196624749502471),(518,1148536116372553878),(519,1085494518219399313),(528,1153045214162247885),(530,101553901355201108105232400),(535,123709689569425),(540,495452590638030889),(541,68725181653069),(547,74357940935341589365407891),(548,140203907473601),(556,990910679573102740),(560,9261364524272049627284),(566,7932955736241568268441),(567,77078245444445487419154622),(568,1139537714687090857),(571,999917878962077846),(573,9003096602489420095684),(574,3285287),(581,1013428127484280985),(584,10268893333),(585,139103657705574),(587,14765695123),(588,13429734148748914237484),(590,8154420244067006906504),(591,604187585475324561788092661965),(592,631423777459952433327488295118),(593,119860794851527),(594,1126023616800710866),(604,1567320846489067604),(606,4575211414528975290444),(607,8560329705974398378119),(608,8892344074954493010124),(610,4575346525265165926444),(612,14698586260),(633,4685968447862754230310),(634,4649007398023202455628),(642,1085491218207924393),(646,1153061708849963198),(651,76775054650753708889129102),(661,1040457422299537541),(662,123709488275639),(663,4990069518815370949518593885544598),(664,968380035106267314),(669,16980295765),(672,213861857525859),(676,14315123785353289572356),(680,8486470664936548933766),(683,35737148063764),(684,4612194985665198686249),(686,2140070034721820844053),(689,1062977070777794724),(692,563009333223530517),(694,20605326119329653072569700807524859948),(696,16577446075),(697,139104395894977),(699,30225285519868054475153412),(703,468430990793383983),(709,126459138875433),(711,55529028526100),(714,77078356133924276428005582),(716,72544330867513709645316279),(721,9445872500154771898583),(737,16108011625),(738,4685981960860659482665),(742,1148557008100139191),(747,8302007727800557142149),(754,9335156015163040694444),(765,572024227247915055),(767,38085258954455229361668140),(770,74357830281905344559308966),(773,72845418439608621499465870),(778,92368640614420),(779,14228693133),(783,1639378441399312433),(788,8449622213886928388229),(789,2109625631959061982451267304226820),(790,1153060607929049172),(791,9445881502405955821775),(792,1139534415212847257),(795,727940178934492589956379230213),(797,77380144857964065217847501),(802,29017724939481407440912404),(809,896276805966422054),(834,69827377619015),(838,9003002017000365523077),(844,76473634987712128990503090),(847,1148557009375510633),(852,132506252222648),(854,3689731653699008364550),(855,572019281995980887),(857,74356280566225577106915463),(860,140754468831452),(862,46733271195673),(872,14351859657960319279148),(873,1013427024415604872),(874,14227931223),(876,137453853434069),(878,1153061708313116862),(879,1103486374659940518),(895,213856219611140),(896,122058542596243),(897,216055712751622),(898,218254266122244),(899,140750441799847),(900,213858904293420),(901,222652312633348),(902,224851335888900),(903,631423173033954123608812273836),(906,106115624271921),(907,3219725),(908,3186959),(910,7932955736241568268423),(912,3252501),(913,2028448953938840895047116641206293),(914,8523571287),(916,3318043),(917,972878686863958164),(919,468430990793498671),(921,3318049),(922,855785096552431751),(924,3219749),(925,3252517),(926,8523368657784918974599),(927,3350821),(928,3186983),(930,3252519),(931,12953575596),(932,628947897750361596845895303334),(933,224851805773830),(934,216057927548972),(935,213861052039244),(936,217707194990636),(937,216060075294796),(938,222105241501740),(939,224854020571180),(943,1819489987813892140),(944,508960090515578897),(947,15089995133836673368108),(952,1130522268155822230),(953,1153060606586601646),(954,572019281593229374),(955,3219781),(956,1040453574210543748),(957,69827377356839),(958,9408884439714182652111),(960,3187015),(962,3252551),(963,3318087),(964,140202430939286),(965,220458121805900),(966,222657145061452),(967,217709342736460),(968,218259904036963),(969,224307217989731),(970,222108194734179),(971,1153045214363582677),(972,3318097),(974,1153045214564909261),(975,1148524020133920921),(976,42374132410399674451528726692649812102),(977,3318109),(979,9335151512112028197038),(981,3318111),(982,9445872508950864920789),(984,35737349496864),(985,14905541204448148553760),(986,486445941138989076),(987,486445941139210281),(993,468429891147628585),(994,76473561182726933536538816),(995,1139544861244399800),(996,15301681193),(997,2213816478618603274244),(998,2213816478620012675078),(999,8560329707622524969126),(1000,1148550411634647175),(1001,436884902144081945),(1003,1040437629076840593),(1005,959350843269759108),(1010,68722832547881),(1011,9003056068993060839629),(1014,833201119059836952),(1018,15053106167432971141196),(1025,604187283280763150677002821838),(1026,1153060609204125915),(1027,7969952807728494854278),(1029,4990047236500344315688310736748678),(1030,1134990677303271445),(1031,38386936975519726260879436),(1032,1139528367697477686),(1033,1841994790066077702),(1034,869295895434543257),(1035,100617327526020),(1036,4685981960860659458085),(1066,963875880353570880),(1083,508963937866588197),(1085,37480722248663321169739820),(1092,56631359103055),(1093,1080990366620786742),(1094,69827377741886),(1095,252566064180143229947730870276),(1096,46733271162905),(1097,77077913376038258994585776),(1098,9335097462319832735908),(1099,1071984270166614182),(1100,4169459613798752854093),(1101,563012082741321796),(1102,4026982420),(1103,8560329682882506645654),(1104,1085473625350758577),(1105,66498890031568349148184617),(1106,507959),(1107,1148541614467260563),(1108,9408839395470833500310),(1109,1148536666665402521),(1110,69827377725500),(1111,33854018585804027250196524),(1112,10268893316),(1113,2292179711696996144672912345350188),(1114,1148557009576755393),(1115,139103254085719),(1116,3542202753600629358668),(1117,1153061709319930076),(1118,9408852909568586088641),(1119,311994743918393534265583566886),(1120,17114325164),(1121,119307280056404),(1122,508967237945262128),(1123,119307280056406),(1124,1148519072331514006),(1125,1148519072331612310),(1126,68723839320112),(1127,1139543212379906212),(1128,69827377872990),(1129,3691282452),(1130,1108009217821393049),(1131,69827377872958),(1132,1080943082923106385),(1133,31435797930627402039631878),(1134,106115355779241),(1135,9408852905719489896601),(1136,222105711386670),(1137,1148557009375428821),(1138,1153060609002873052),(1139,140754468831411),(1140,3320765255823988736044),(1141,9445818439365110988969),(1142,1153061705292906672),(1143,4021822604766240997454),(1144,9408695262688423854230),(1145,534854477731978009061391564837),(1146,563012080190726185),(1147,9076653869361651695763),(1148,9408668240540568223894),(1149,9445872510600199151790),(1150,572025878663045185),(1151,70126146709430938404134933),(1152,218258762539014),(1153,1153060609002799309),(1154,140754468872397),(1155,945853788350218387),(1156,945856537129287827),(1157,2515258979331090100191407926362156),(1158,126457864577158),(1159,140200551833772),(1160,631425591254541697852643811367),(1161,468430992873914404),(1162,140754468700269),(1163,2292184663456304618860934349520912),(1164,123709488152729),(1165,69825498669118),(1166,950360688727212182),(1167,9335052421375286984858),(1168,69826370822199),(1169,572019281996005438),(1170,98531513050719486512644174),(1171,1148550411634614491),(1172,100615582834820),(1173,127007486173270),(1174,9445881516150320717996),(1175,84122639843460),(1176,10268876934),(1177,508942496047505425),(1178,972878684850552965),(1179,562985690569318417),(1180,563011532180086869),(1181,9445881522749001547998),(1182,27203708975691972105781252),(1183,1040451374381850710),(1184,562985690569449504),(1185,4026982436),(1186,15053106176229332672544),(1187,554002134774620196),(1188,69822679736361),(1189,16980336855),(1190,8560320698775009263749),(1191,4161200166),(1192,572025878663061551),(1193,1148550411634589889),(1194,468429889805295654),(1195,508962287592480806),(1196,74356059178275094559817878),(1197,69827377856604),(1198,69823350890534),(1199,7932928714642998476932),(1200,1153054008711512247),(1201,8855464076159572877366),(1202,633898146676441616215547707565),(1203,9445818464106941382829),(1204,140204578291884),(1205,68723839205408),(1206,563017031214440493),(1207,508960090515308561),(1208,130300517498972),(1209,140202632241302),(1210,131956697178221),(1211,79171347095577),(1212,1148536114761842854),(1213,122060489080982),(1214,8892402627796626964589),(1215,68727664713805),(1216,74355948497810652302508182),(1217,32946549349750620708782124),(1218,9224371956932157210771),(1219,1144053409075953751),(1220,990898032773046412),(1221,46732935462937),(1222,105181232211864157782966348),(1223,8254881812),(1224,68725651283988),(1225,563000536660975641),(1226,4058752127206357917734),(1227,127004800630824),(1228,37783101313563761207640132),(1229,42374213577169033840686215347518963760),(1230,1002769818758124531896023195669),(1231,73753035317191154129543332),(1232,46732599918617),(1233,79172421296209),(1234,8412652158497456267406),(1235,15436906601),(1236,1153060609002782926),(1237,106115221610672),(1238,1148557009375387855),(1239,68726724984883),(1240,139100973129911),(1241,139103724306519),(1242,314473646348514927369418973228),(1243,450598),(1244,9002984002601855197205),(1245,3320792278522472734724),(1246,563017031214735452),(1247,1148555359906676919),(1248,30238717452293),(1249,140204712927445),(1250,936845491127328910),(1251,563005484933021737),(1252,1085481871016599694),(1253,1031445275444158597),(1254,14295687315),(1255,1148553160883421371),(1256,8523260544995784310824),(1257,72543814246061062355009672),(1258,936832844864536709),(1259,628938829810491185067301806141),(1260,563003285440004121),(1261,999917329071923353),(1262,68727664943149),(1263,21442154627079),(1264,1013422079700615318),(1265,1135039063399301268),(1266,8302025743849005637831),(1267,1067415241476603952),(1268,9002984003701568995476),(1269,9445746396616359346380),(1270,55529364185129),(1271,9445818464106941358256),(1272,968380035039117478),(1273,572024230469492830),(1274,999917327058567313),(1275,9445881521099734106327),(1276,8523409190731657134287),(1277,9408965501208202059959),(1278,79167588868105),(1279,9408947481311798935702),(1280,495453140528439334),(1281,9076694401758298259591),(1282,1144046262788087982),(1283,8117540287063461625989),(1284,9408884439714383716527),(1285,4685981958661636407358),(1286,140753663172792),(1287,9445818456959444779215),(1288,1153045214162247888),(1289,9445818456959042117839),(1290,1153045214363582679),(1291,4990042272347147856988088550359193),(1292,563017031214735420),(1293,4612194982366663966756),(1294,972878684850667653),(1295,140750441873553),(1296,8781474434586324025489),(1297,121504424476732),(1298,1031444175731146949),(1299,4686035980413802225696),(1300,1153027619828457617),(1301,572025879736918108),(1302,9408708773487305965734),(1303,21103786617748996635670169237431427104),(1304,120957957406868),(1305,15435898921),(1306,1148557008704381135),(1307,8855473099851636269140),(1308,9076843046387410083975),(1309,104463672131679),(1310,572025879736934494),(1311,1153060607929024717),(1312,8892393620049025999012),(1313,140750441873463),(1314,1085487370991141009),(1315,8523364137141049639047),(1316,120957957185557),(1317,999899734134145169),(1318,77380144857964064949264560),(1319,9408852906269715611798),(1320,455617248347862551842549194846),(1321,8523251546600273756292),(1322,1139548160047939757),(1323,999900284628361366),(1324,563012082606612500),(1325,120957353230469),(1326,56631627399206),(1327,68727060865069),(1328,42374213577181429352227435052864430230),(1329,792725353370058887),(1330,131951059410985),(1331,9482775009796506255552),(1332,1139534415213011092),(1333,123709353918617),(1334,4686036006805034360880),(1335,77380661402831873436532908),(1336,37783101318059662709923844),(1337,16106987561),(1338,9445881516150925017260),(1339,9261364533069014925476),(1340,9445881518899099713708),(1341,15301746793),(1342,1139548160517701811),(1343,73752777004220178804973716),(1344,1008889885857849365),(1345,4169432557562009690129),(1346,140754602696888),(1347,55529364144169),(1348,1148519072331514009),(1349,563012082606768169),(1350,563017030140936269),(1351,1139543209829449914),(1352,4612172464368527310884),(1353,508960089911697440),(1354,9076766473646993752159),(1355,68725651243028),(1356,31131979875570177766735876),(1357,9408979014206107541697),(1358,106115355779217),(1359,106115221553215),(1360,102266259513485),(1361,4058752127208773836841),(1362,117108257235078),(1363,1837530776884428881),(1364,1040457422433755271),(1365,69826371133531),(1366,123315119582654135588864081),(1367,932341889620869256),(1368,563012080190865449),(1369,119860458823823),(1370,1837521980522930254),(1371,4648863265240792809516),(1372,508942496047636512),(1373,71939646596753318401589398),(1374,981896878684758151),(1375,37480722248671019093557292),(1376,123315119582646988293447712),(1377,4161200147),(1378,9999917124),(1379,106115288473640),(1380,53332421550148),(1381,139103053717710),(1382,572010485097603104),(1383,1148557009375387838),(1384,1153061709319692478),(1385,9445881522747390746814),(1386,9335178527112722571438),(1387,549494684507324453),(1388,106115690905654),(1389,14831755284),(1390,4685972947613352853567),(1391,140204712845505),(1392,4575220423377497473100),(1393,139105000063189),(1394,9445881522749270032589),(1395,34155991781788153232621605),(1396,69822679752751),(1397,30239925542919),(1398,9408979023552426025150),(1399,1067415241476603984),(1400,140754602696880),(1401,792728651904958600),(1402,563012082606768179),(1403,67708037221178442230464662),(1404,9408911456361258533036),(1405,4685981960860727042128),(1406,9408979020804720935127),(1407,572025879736918076),(1408,9408924972111030304961),(1409,37783101295547713162223652),(1410,563009333223677990),(1411,68725651243044),(1412,175375997321260),(1413,4648867771589467684908),(1414,4648867771589669011500),(1415,15302434957),(1416,68723839262756),(1417,972895730905170070),(1418,68725651243067),(1419,9408965508355497582782),(1420,4169432591651031081001),(1421,69827176046639),(1422,122106193677446371126640672),(1423,752176461297090601),(1424,3542180230654153293840),(1425,22542136057863),(1426,140203907358896),(1427,508942495712141344),(1428,140750441808044),(1429,14832804046),(1430,33852284393686771224117264),(1431,1013431976446304464),(1432,20605305822063862181305002000046735396),(1433,950363987329343654),(1434,8523368657784918950023),(1435,1153061709319749815),(1436,3837386676580274069545),(1437,118209782145156),(1438,9445818456959042101453),(1439,571996308418526274351411937433),(1440,67077122334770),(1441,68725651152941),(1442,4612176966318283071548),(1443,68725651284027),(1444,1004420927289540672),(1445,59927746158624),(1446,486445391383175204),(1447,15436669071),(1448,1153061709319692471),(1449,77379185420048368298098742),(1450,936845489248239751),(1451,1135029716073300092),(1452,9445881516150522314959),(1453,468429892825489444),(1454,787368252881775604444546121774),(1455,4990022473165680848059291466006631),(1456,968378385771675814),(1457,1139532216055480524),(1458,200664764760108),(1459,69825297080375),(1460,69825297129531),(1461,1157494381789184064),(1462,418872699906048006),(1463,9408924972110560370878),(1464,9003002018100078477460),(1465,9445881516150522347727),(1466,9335178533160573640852),(1467,14967038078),(1469,1564727),(1470,549499084701319205),(1471,572024229395554336),(1472,572025876515348512),(1473,4612172464368527114300),(1474,1004420926618452022),(1475,108312969494662),(1476,77078245453459833969107097),(1477,631425591586592153365460287678),(1478,887268507200036905),(1479,1148550409084190896),(1480,571992889958408224),(1481,9261094287949012394078),(1482,972895727079120967),(1483,56631627382825),(1484,572024229395554366),(1485,69826370846779),(1486,1085481321462112396),(1487,309503447969434220853956067332),(1488,1148557009576927452),(1489,1148553161084747969),(1490,33853944789827131569438764),(1491,9076811514592278274198),(1492,68725584339004),(1493,1819489987478298665),(1494,571992890025566240),(1495,9445872497405590012052),(1496,140754468831445),(1497,9076798001594171441302),(1498,314465183056012789434441646124),(1499,12819292332),(1500,9335151509363248971948),(1501,1153054008711561361),(1502,463926292258414633),(1503,936845489248256133),(1504,22542136057861),(1505,77078356138419077612617814),(1506,633902378211985201893505482950),(1507,9445881518900375175340),(1508,1824027674583752780),(1509,1783495277937418316),(1510,122610177990860),(1511,1148536114828992690),(1512,4612194982366664065072),(1513,3320792278522472734741),(1514,563003284902903825),(1515,132504104681649),(1516,68725986992196),(1517,1427703210793713745),(1518,3984965149814424215629),(1519,9445881510652762874046),(1520,65289078628653534790451345),(1521,631425893412187144059192475744),(1522,633902378470248625024578281678),(1523,8523395679932774531204),(1524,120960037585041),(1525,1148557009375371469),(1527,792713258406576263),(1528,77380587638373577205080233),(1529,130307430326404),(1530,8449613206687674122437),(1531,1643868844672458756),(1532,33853944789819434383802372),(1534,463906499438460975),(1535,56628540227591),(1536,255033179546539802133392408580),(1537,761188611106349190),(1538,292766964148019217),(1539,999917328870719671),(1540,68727664902209),(1541,131407076188294),(1542,123709890928846),(1543,14966907031),(1544,33853944789819433645621292),(1545,968375087236694163),(1546,9002997515050207035540),(1548,140750441865369),(1549,108308808376361),(1550,10402971780),(1551,1148541612991119543),(1552,8191327264458147291289),(1553,16107503721),(1554,7010591510958125006983),(1555,1139543209829400759),(1556,689131017068421252),(1557,4169450606599229276177),(1558,508960090381033489),(1559,609136020532996765652402487430),(1560,120956547899525),(1561,77077913376038260135559344),(1562,3689691126247949647876),(1565,572019282331623472),(1566,3288702996),(1568,828746454143213701),(1569,100615448576132),(1570,12282159236),(1571,9076770979996407218326),(1572,140204712829121),(1573,1324114369231257619),(1574,6174711833),(1577,8523368657785120546951),(1578,572019281996062765),(1580,52232909922324),(1582,563012082606809129),(1583,14462535618802949210158),(1584,9003002018649834406021),(1585,972878685924434053),(1586,53330676228116),(1587,8188084279),(1588,2361467000100808409132),(1589,9445881521099398504670),(1590,140202162692249),(1591,563003285440143392),(1593,9445881514501254799550),(1594,9445881516150522241214),(1595,8449622214436684669076),(1596,8117540287059971874949),(1600,1153061708313141438),(1601,140203907539137),(1602,7748474768760792842387),(1603,1148557009375518910),(1604,9335065929974743187604),(1605,9113790571682171748500),(1606,9076770979996205965462),(1607,9445872513900345073837),(1608,9408879927867479834831),(1609,436884902143926289),(1610,4686035998007800373303),(1611,9408924972111030304974),(1612,9076798002144061571207),(1613,8191327264457945718919),(1614,562996687028019225),(1615,5152341178370962201361577613508743),(1616,9076838537839242788999),(1617,1139543212782297220),(1620,508960090515251217),(1621,12819161143),(1622,9076798001593970188423),(1623,139102651064473),(1624,106115221553324),(1625,972894627769155719),(1627,9408965510005369061569),(1628,1130525566757953671),(1629,74357498236005668240351430),(1630,572025879736934462),(1631,314474552378742799696000426038),(1632,990900230252822661),(1633,436871705521192977),(1635,8302007728900203028615),(1636,120410818642060),(1637,8449599695888791535749),(1638,1139534415481462938),(1639,9003024536647971258516),(1640,571992890830938160),(1642,74357129233564152391417988),(1643,9445872508401713119253),(1644,8523358263),(1646,4169459613797343305769),(1647,68723839221796),(1648,1085480221950484616),(1649,140204713058533),(1650,4685909879623900274705),(1653,14905541203348301398060),(1654,972895727280881800),(1655,609136020754362200886062203014),(1656,9076622340864584368191),(1657,9076798003793396162710),(1658,508960088569397265),(1659,1108005919353659542),(1660,7600914334117092573328),(1662,1148533915738488982),(1663,74356538820644808399437968),(1664,7932955736241568268438),(1666,1148557009375502556),(1667,9408708772936409096342),(1668,14362148949),(1669,7969880750134456926341),(1670,727940178934492593807220351012),(1671,77380107959970117470134462),(1672,30829748465705265861550086),(1673,15638118485),(1674,563003284097843225),(1675,88255274405886844972728324),(1676,1144046262788145329),(1677,8523251547150365376678),(1678,14363033704),(1679,1837528577726980174),(1680,38386715538020300621275180),(1681,73753182904656193364787368),(1682,727940178971584252433408524294),(1684,140202833617080),(1685,1139543212715376833),(1686,224855832305670),(1687,855785096552431769),(1688,1139534413736378537),(1691,16980295893),(1692,8302034750497363517593),(1693,1085491218207924377),(1694,10201301077),(1695,16980295892),(1697,9445800442560935329997),(1698,68725651161133),(1699,999899734134145166),(1701,47832447205383),(1702,8523620439),(1703,30830006724628096445906950),(1704,4612194982366664163364),(1707,139104395829441),(1708,626473226744648405331644784657),(1710,9261373532570816012438),(1711,572025879535558743),(1712,68725986992148),(1716,999903583162998919),(1717,88255274563518879244689412),(1718,131957302001805),(1720,9261364524271848161428),(1722,1153045214430691535),(1723,69825565777970),(1725,9408821374473576038545),(1726,137451705688247),(1728,436884902009765913),(1730,972895729361297556),(1733,1139532215988297893),(1734,1153060609002799277),(1735,9261373541367915528358),(1736,1148555359436914863),(1737,125357547167876),(1738,990910679573217428),(1739,1153054008711504025),(1743,139104396026081),(1744,15436415081),(1746,968379483134885942),(1749,6912663593),(1750,1837535725022380082),(1751,55528692809733),(1752,3837386660635610390535),(1753,9408979023553500029150),(1757,33539064520742),(1758,468430989786751023),(1760,139103322218702),(1762,118207768879236),(1763,31133160660864922755940356),(1765,4169432590551519699012),(1766,1139534415213011077),(1767,4685981960860726730799),(1768,3691298835),(1770,8301994201055266668677),(1771,16107995241),(1772,120957957210257),(1773,572024230469156911),(1774,37783101313563761207377956),(1777,1139548161054703841),(1779,1153054010859307213),(1780,454917993894551572),(1781,508963937866604583),(1782,1139534415213011140),(1783,1148555360443572417),(1784,1153060608197492910),(1786,1040455223477985427),(1788,69826371084375),(1791,38386900045993434027507756),(1793,140204712927415),(1794,53332622811168),(1795,77682044068785470445920391),(1796,30829305680793252013326340),(1802,885524789128048197636),(1803,1475820599486753849348),(1804,30225359324858747822686214),(1805,17531416839961858464342022),(1808,16980353230),(1809,1819524076835577921),(1810,495453140528029734),(1811,69825901027375),(1812,999917878961954963),(1813,55528692981780),(1814,9445746396616157954201),(1816,7933050317332106633369),(1817,3542193746401240399948),(1821,4686022496006420889679),(1822,55529699688493),(1824,1783478785128718412),(1826,9408965508355497320620),(1827,9076870067985174806567),(1829,972894629849669782),(1830,68726725247041),(1832,1153060609606852813),(1833,74356870835014338048475289),(1834,56629010030633),(1835,9335137992517187502287),(1836,5704458248),(1837,37783101318059662709833774),(1840,1787996129121304626),(1841,7896134314484615553175),(1842,7969961814929762885768),(1845,67103352950426848959185046),(1846,1153060608197533870),(1848,968375085223280776),(1849,968378385838825638),(1850,224854490456110),(1852,3800258986957171122180),(1853,468400752277127173),(1854,6912925703),(1855,436884902143983641),(1857,68726725238869),(1858,7932955736791659626649),(1859,572013781887410217),(1860,999899734268543126),(1861,126457663250599),(1862,34156250045217882449068076),(1863,563003285440045081),(1864,69827377856572),(1865,162179173105668),(1866,968380035106267302),(1867,5704810521),(1868,34156176249234388490338350),(1869,1040455223410622617),(1871,2089231806845254059076751080988676),(1872,255033179546539802133392465941),(1873,8389091364),(1874,572024229798355023),(1875,123709488275664),(1876,120960037789844),(1878,69826370871355),(1880,3542193746401240424526),(1881,3837206520499544596488),(1883,490945691066671136),(1884,508942496182009897),(1885,68726725271643),(1887,8389492795),(1889,27203708975711765798461486),(1891,13221142548),(1892,9408915964910768808070),(1893,4575224926977527496773),(1894,631424986976148929156377723030),(1896,46731727372293),(1898,30829748429675369062522886),(1899,8254881828),(1901,1010196855158192875277879296077),(1902,1819524072808636460),(1903,1108020213608800409),(1905,292768064666411025),(1907,139104060448961),(1910,120959500714117),(1911,554003234286264358),(1912,4685981958661636603942),(1913,4575080794195117850668),(1914,468430992672546863),(1915,292768064666525737),(1916,4169432579004164341805),(1917,37782363340203724858834988),(1919,22541666254855),(1920,98531291680774605307772969),(1921,508963938873499696),(1923,4648867771589668995111),(1924,468412297619251205),(1925,4648867770489754763308),(1926,712783),(1928,1040432131183337622),(1929,1842028878281981956),(1931,9445818456959310561485),(1932,53882311630898),(1934,69827377684559),(1935,123710025187532),(1937,255033179546521786635035754500),(1938,563017030409134125),(1940,4169459613798484017169),(1942,15101305038),(1943,88255274473444137918169092),(1945,468422192754098183),(1951,68726725025851),(1952,549500184347164711),(1954,72846340961463739788607638),(1955,3689691127350883926025),(1956,4575080794195117850661),(1961,563009883046445076),(1962,1139534413736427696),(1963,4575080795294830805029),(1964,38385534842797548581830662),(1965,117661570228367),(1966,53332153114649),(1967,55529699647508),(1969,34154294447124747430969348),(1970,8818399452329718177942),(1971,139103321440310),(1974,972878686863958152),(1978,8523265057949247438998),(1980,74356059178275094828253334),(1981,468400752277233669),(1983,35737148137492),(1984,292756517445337105),(1985,4021858607171692167176),(1986,1040432681274671254),(1988,15033426007),(1990,572019281391763503),(1991,140750441619496),(1993,7305658333200229924999),(1995,69825297096763),(1996,1148550411634647238),(1997,1153060607593390253),(1998,1085491219885859022),(2000,9408708772937214402710),(2002,9408695262138332397718),(2003,7969862735186191630484),(2004,1153060608197492909),(2006,16980353120),(2007,38387564205351728073662512),(2009,14765203603),(2010,84122438606985),(2011,46732935503877),(2012,8707854109071898083473),(2014,68726725247027),(2016,139103053758670),(2017,74357719601440902302277839),(2021,59380406231060),(2022,77078245480477032680243350),(2023,1130507972356915350),(2024,4169459613796068098093),(2026,27490542321669),(2027,130298906222612),(2033,553978492522602516),(2036,1022421581367271574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505799 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12925bcc0df1ac1 0x2a3469044a589f6 0x2fb6341803f111a 0x17dc0d28dbd047d) (w 0x8fa5fdc327046e 0x17dc0d28c1795d2 0x2c5261bc327046e 0x134429a4b15861a)) (q (w 0xbd411a8f489873 0x271a17ac2cb0592 0xf245fc4c3f894e 0x2c1c355855317f3) (w 0x2a5c070844f1a8a 0x1162627c2a10962 0x2e3625386a1171a 0x3c8a628cd8f0dc1))) (q (q (w 0xa8445282cb046a 0x19dc2848cf298af 0x58c205815e98b7 0x31ee152864c98e3) (w 0xb5a63ec4ff1259 0x33fa63fc047008a 0x33fc1d045718ae2 0xcf44e6800f021a)) (q (w 0x1bd45dd43a18cfa 0x19042e985b2994b 0x15c45eb45b38c86 0x2734007810d0b66) (w 0x23442f48ca50742 0x14dc2708507109e 0x213437a8505067a 0x133421683b7033a)))) (q (q (q (w 0x15c604681528743 0xe8426685b381e2 0x330422f43a19096 0x43430a800f01aa) (w 0x1b6409d865102c6 0x13ec29b8433139a 0x10fc3f986f50a0a 0xef42138090899b)) (q (w 0xcf437a84d1099a 0x212c69d884b0742 0x13f456d85368123 0x21040068843084e) (w 0xe8642586f50122 0xef414784330c29 0x14043f986f51bce 0x1bd406c80df0742))) (q (q (w 0x1fcc00688431096 0x212c69d80911082 0x318c49482568123 0x20c2c98da11c0e) (w 0x112c17288430912 0x14c4450836e84af 0x258412b828f867a 0xa341b7425785ca)) (q (w 0xb9419e80fd1f0a 0x212c04882570743 0x10ce1d0884a84af 0x76c10781811749) (w 0xb5c02b819703ba 0x12cc25580fd0246 0x3a947488809115a 0x213c4248da10d06))))) (q (q (q (q (w 0x212c2198c27109a 0x1336048884505ca 0x255463d8f091531 0x348c423853f172e) (w 0x18e4319864f0cb6 0xc54129828d142e 0x2024266836f061a 0x1bac42780ed0d06)) (q (w 0x21344248da112c2 0xb944258433184e 0x95e19e82571082 0xaac5eb82e51355) (w 0xdba12bc84b04ae 0xcf417284338526 0x210212bc84b04ae 0x13363f98573189a))) (q (q (w 0x239435c8fd7108d 0x1bc406c86f11012 0x2104338828081b3 0x133425380d901be) (w 0x23aa06cc7f3067a 0x19cc5b844cd85c6 0x53c09c8bd689f7 0x129c06a83750a0b)) (q (w 0x330c3ee4615867a 0x133440486151776 0x133642287f3067a 0x182e0dd809b0c15) (w 0x2660dd809904a1 0x24442582570999 0x172c1518b648377 0x2e62266ce91057a)))) (q (q (q (w 0xc34474874d18be 0x2342266c683099a 0x28ea2fcc4eb0bf2 0x18563ee8cbf012e) (w 0x330c40482e30a5d 0x17e45d286a50c2a 0x2544421867f0226 0xcf41618357099a)) (q (w 0x213c34184ab0966 0x36442681bb0dd6 0x1fcc04888451096 0xb02266c54704ae) (w 0xc54748852f842e 0x1c142fc878e8c2b 0xb0415281890f96 0xb8c2194189857a))) (q (q (w 0x1a847e588090867 0xd426688470312 0x185425584b3067a 0x6ec375884f108a) (w 0x24412b80d9109a 0x330c40441899096 0x133614b82930fba 0x1f7418189cd001d)) (q (w 0xdbc17188091986 0x12c442084a7067a 0x36442684cd0312 0x24442282570fe6) (w 0xcf421941899096 0x2c8c38645f99096 0x18ce4048b7f076a 0x57c09c8aa102a5)))))) (q (q (q (q (q (w 0x3c08680970132 0x273414b85e90606 0x5ac28e87dd11a2 0x37406b85f90c66) (w 0x213c341818901aa 0x12ac42081bb0dd6 0xcf425384b30962 0x211442580d9109a)) (q (w 0x26612b87f30122 0x8ac105808712ed 0x1a9c18683150eaa 0x2c9409c884f0d06) (w 0x20243858153029e 0x4440b34189806a 0xef42468511014e 0x23409c820b08b2))) (q (q (w 0x53c264808b0056 0x624007808b82a6 0x37c06b8841139a 0x213442287f3067a) (w 0xef2046c50501b2 0x21c044820b0c16 0x330c04587dd001e 0x4ec09b8d611082)) (q (w 0x2340a9814f0272 0x364426833d0a0a 0x1fcc04888451096 0x22e404809904ae) (w 0x2245258bcd0919 0xdec3ee8459010e 0x358400f88411986 0x4ec09b800f021a)))) (q (q (q (w 0x5fc0a9814f00fe 0x22c00880dd00be 0x211442580d9109a 0x202412b87f30122) (w 0x51c27080be803f 0x25c086815f02ce 0x273407887dd001e 0x358442084cd1986)) (q (w 0x364426833d01aa 0x1fcc04888451096 0x1fe404809904ae 0x52c03c810d18e1) (w 0x27c5ce80c1177e 0x136c1de808b8856 0x330c42087dd0992 0x1fcc4258d61099a))) (q (q (w 0x25dc3f9408d9012 0x26414b808a8133 0x210426484db077a 0x213419e808d01be) (w 0x244422884b01b2 0x7c40482570fe6 0x2de4420401f80fe 0xcf4219801e80ff)) (q (w 0x3534421401f9096 0x23654f888c8117 0x2a3a04cc8b710bd 0x29e19e884b1362) (w 0x24f205fc05102cd 0xc2435e40d981ba 0x2e44470837e8277 0x62622383bc8297))))) (q (q (q (q (w 0x6ee15e80d71c31 0x302214bc38d0779 0x13e45ef437f8c92 0x111e24b800e8867) (w 0x2f240aa44cd8606 0x1ed406a8b8c89f3 0x1d5a2fcc1811522 0xdfc15e460b8626)) (q (w 0x18ce61f88a286ff 0x377231cc33d0e69 0x26cc42146438b76 0xe8c14e465b909a) (w 0x3584426429d8c06 0x1bc61446d9812a 0x138c233406f824a 0x1ed62dd89988e6b))) (q (q (w 0x1f2e1de8b2b140d 0x38a450c4db1d51 0x144c3bc48a39896 0xc8418f85fe916f) (w 0xb2415482cc8bff 0xb263068c728553 0x2f9a166c3111ded 0xc545cf42e985d2)) (q (w 0x2f9a475c2bb11cb 0x2c4a174c2e901f2 0x384472493d81fe 0x10fc60a48e581b6) (w 0x2e0c479864292c3 0xc8416646438b76 0x251e4a38c0891e7 0x22e24bbcae10a4d)))) (q (q (q (w 0x143c49d49998d12 0x17c472d49b18c1a 0x24295880a9367 0x2b2c45a40098a86) (w 0x62615781888a57 0xabe15088eb0595 0x2272165c3111139 0x202e15087e50aba)) (q (w 0x1aaa475c50110c1 0x281e5c182bd089a 0x281a1ecc4d107b1 0x1b42503c5bb15ea) (w 0x179435b46d18636 0x289422b45e58d72 0x19043408970942f 0x42438046418dae))) (q (q (w 0x31c2380c3450a26 0x153c05b4971826e 0xfda05bc97f0d46 0x120c093454f8aea) (w 0x14547e64a3b81da 0x2a865eb8b249497 0x1172570c51502e5 0x35c222ec6510cc6)) (q (w 0xc9c0594af58ca2 0x235c49083c309de 0x2ce3418df911a2 0x37c3258de91341) (w 0x2ec024890c9627 0x24365a78087138a 0xef24e2ca271db9 0x2145b8838b1992))))))) (q (q (q (q (q (q (w 0x144c5e34a279656 0x2e0e28683bc96cb 0x12861dd85090941 0x14920adc15b00a9) (w 0x194453b4b8d8956 0x127e339849e94ef 0xed2286c3510a19 0x2c6c3124b998786)) (q (w 0x2bfc0dd4b9d8be6 0x1a0c4ee830d0546 0x2e7e7d783648377 0x30ea5d2c6f11b19) (w 0x83c76b4bbb842e 0xc3c5a583671812 0x2efe6f383bc9697 0x18be46f86ed0c5d))) (q (q (w 0x22e2250c4850941 0x1a0c364888d07ea 0x2a0e5418176978f 0x2f360708ed10581) (w 0x3f525ebc3251eb1 0x24846004c1581ba 0xbcc58d8ec2984f 0x3a4471d86231d76)) (q (w 0x1a0c1e188d111ae 0x1bcc51f89ea9853 0x1b8453386dc93d7 0xdf43da4a3f8cea) (w 0x16ec7418efb11d2 0x10f43398a168f6b 0x121c53f4a178902 0x29fe33b8bb294cf)))) (q (q (q (w 0x373464480c919a9 0xe9c27f8677087a 0xc2c30540c98902 0x2ce6af80b28617) (w 0x19dc34a85090dad 0x37346518dec874f 0x14b441543b98772 0x182e42d887110ce)) (q (w 0x211436bc19d1039 0xc9c4178bb3909a 0x2e9c5124c3b8646 0x10f42408ded191a) (w 0x312e22184a4987f 0x2cfe2428501167d 0x49c09580e51f69 0x318e0bd8f8298bf))) (q (q (w 0x13fc46f83d31179 0x22f607f847e87a7 0x23a22e5c3cd0b95 0x1740ef48df96fe) (w 0x32263788a0c98e7 0x250c2a4c6d10a91 0x2f62651c0e1114a 0x23fe258899111fe)) (q (w 0x329611c823d129d 0x1aac34385bb0aed 0x1892653c6a71a8a 0x32d62d38259194a) (w 0x3a8c75f81810b95 0x234c41542018402 0x10fe21f83bc8b97 0x1d2a359c0510d65))))) (q (q (q (q (w 0xd8a65fc1191646 0x193c16249c5938a 0x31d63748c74858b 0x12ac1098b8111bd) (w 0x5b42fd83670966 0x1a0c18888ad1812 0x237e2728b8c8427 0x188a5c0cca50d91)) (q (w 0xc3c13482bb042e 0x33060208e1a971b 0x3e3234ac6951895 0x18ec1de4c4b8646) (w 0x16a430089270dd2 0x3fc01082e88c77 0x83c4a14cc58a02 0x30862428c209993))) (q (q (w 0x334e06f8f531899 0x335606f8ec70abd 0x17ac5ce8deb1ddd 0x2d7e33f8b5e99b7) (w 0x339e58d822d1ddd 0x19fc222810b08fd 0xc9c0d1894e8217 0xa846a28ca28347)) (q (w 0x2f62651c3111322 0x12c41888e4d168a 0x28be2f58a2e968b 0x240a1c1c0e10705) (w 0x133c6ba490389a6 0x120469b4ce98de6 0x18c469f4ce999d2 0x1ad2679c7f319d2)))) (q (q (q (w 0x23740b24bf197e2 0x8241a0870705de 0x39b43e385370bbe 0x19bc37984d71dce) (w 0x17445f882ee82cb 0xd0633786f31912 0x375c06586031499 0x319a065c593134e)) (q (w 0x11442aa8ecb092a 0x5942dc88471626 0xf9c28c82c31dce 0x37c29d84fd022a) (w 0x1a6c6798ce91082 0x1d1c0f08f5482cb 0x2aa42388d310b1a 0x308c33d892b0a86))) (q (q (w 0x32c2c983410b86 0x25429d81650de6 0x33a467981151082 0x34434c40cb8586) (w 0x18b41de4165999a 0xd0626183bc83c3 0x1ae429b86351651 0x1bcc2808341174a)) (q (w 0x355c0f0853b0196 0x2ca21a0c0cb0de6 0xbbc1de88dd1f36 0x1adc121862d0d26) (w 0x112c06586f30586 0x300a121c671099e 0x56423f80bb0092 0x110c6b68d0f02ae)))))) (q (q (q (q (q (w 0x2ee0a18145153a 0x14dc1bc843705de 0x1adc2ef82210c9e 0x333434886b90bca) (w 0xb0c1de84c309ee 0x50e1a080cb0de6 0x17741ea88eb0a6d 0x1bcc0a184d30d72)) (q (w 0x350c35c414388c6 0x2ec21b414589a6 0x201435c85370c9e 0x5141de84c3199a) (w 0x38ac40486f30a02 0xa8406f81430a8e 0x2ee3f983410196 0x2ec0f085010289))) (q (q (w 0x210429d80cb0de6 0x1a444f540bb8486 0x1bcc33884870d6e 0x18c429d8dc11082) (w 0x3f0a05dc0cb0176 0x17741de40cb87fe 0xa840028d4e8287 0x5161938b80800b)) (q (w 0x52e5e0870b0295 0x37fa0abc0f1144d 0x28f41e18ead0646 0x1a0c4b685eb197a) (w 0x17d427783f282b3 0xc4450341e187da 0xd064dc86a68487 0x266a1f6c4a70c81)))) (q (q (q (w 0xc8403e43f392d2 0x396401c83d6886f 0x35ac39b8741136e 0xc9c01f8cea87af) (w 0x217404a886888e3 0x1624764858c892b 0x133e5db8b608987 0x208c40f800d1041)) (q (w 0xf5e15083d689a7 0x52a29dcc7119f1 0x67441045e59b62 0x2c6c5d6462d8176) (w 0x1e341da89c50616 0x1a0c0b78bd511be 0x7f60fe88088617 0x87231ac9a311b1))) (q (q (w 0x169c041464197b2 0x1bce2cf80828d6f 0x2022383c59b0105 0x10b4716406d80da) (w 0xd0444e47c789aa 0x20160768a668683 0x32da0fcc1f91011 0x143e287877d0cc2)) (q (w 0xef246cc51312a5 0x6044a348dd99c2 0x23ae1728e8491bf 0x27da179c2f31735) (w 0x1d5a4a3c68f0cee 0xd8c1b3831d04c2 0x18ba4b6cb911cea 0xfd4457462f890a))))) (q (q (q (q (w 0x26e661d8dda9347 0x266673f83c51331 0x21224e2c5c115f5 0x2e0a4f5c8430e0e) (w 0x5b43f149f79bce 0x5bc3fc47e38faa 0x344214a2782d2 0x240a533c841149b)) (q (w 0x1a3c57249038dde 0x208400b88109553 0x2b9633f8cf09023 0x27fa57dc4dd175d) (w 0x14324ffc67701fe 0x289c3f1450d8cf2 0xb5632f82d48fc7 0x2422513c6e916e5))) (q (q (w 0x3c43e54107820e 0x127e1db849e8f97 0xf4a484c6751361 0x25fc10e43d3890a) (w 0x3ce33780f29363 0x31f258cc59d1631 0x19dc2504b298dd2 0x2d8633b8b648943)) (q (w 0x127249cc9390439 0x8cc6734085810a 0x26ce2f989b2893b 0x130a1bfc31106fd) (w 0x19d453044c38cea 0x17ee34185fa94c3 0x7821aac355120d 0x16846a841e1872e)))) (q (q (q (w 0x100629f8400872f 0x20222fcc5f90c65 0xa1c4044285850a 0xa261448808850f) (w 0x20220c6c18d1011 0xa44404427984f2 0xa4e14988088523 0x20222d7c5af1011)) (q (w 0x16b440445ab8b56 0xb8e17188088b5b 0x202214ac2951011 0x9ec404427d84fa) (w 0x7be0f7880884f7 0x20220f1c1e31011 0x1cc404407580ea 0x1c6038880880e7))) (q (q (w 0x2022035c06b1011 0x7c440442e785ce 0x7b60f6880883e3 0x20220d8c1b11011) (w 0x6e440441b38366 0x6de0db88088373 0x20220c7c18f1011 0x79440441918322)) (q (w 0x7ae0f5880883cb 0x20220dac1b51011 0x7cc40441f583ea 0x7ee0fd880883e7) (w 0x70a0fbc1f71011 0x7240e241c38392 0x6560e48194838b 0x16da03dc1c900f5)))))))) (q (q (q (q (q (q (q (w 0x7242da45b78392 0x1de0e480768b6b 0xbc203cc1c900f1 0x72417742f18392) (w 0x7260e482ea85df 0x872059c0830165 0x318c74840b7816e 0x8940ca42eb862a)) (q (w 0x7ea404c5650abe 0x6dc2c649078526 0xa4c56388ec8b1b 0x91c0e148ed8dd6) (w 0x91e33e858c8387 0x163666985531d2d 0x2d960db82e305ad 0x1eca4d5c2e31355))) (q (q (w 0x159a3d9c169126e 0xa4c59245678ce6 0x236e79988da926f 0xc125b9c61518d1) (w 0x1c2c3828bab0402 0x2f043df87cd01ae 0x8061888cbf1646 0x14a41f581750199)) (q (w 0x5415f40cd8a4a 0x7da00ac0dd0236 0x5d614a81b70b5a 0xc16144818f03ed) (w 0x9601281eb12bd 0x1efe173807312bd 0x3962483c2e3120d 0xb9c729495f8072)))) (q (q (q (w 0x26c02a4b818cfe 0x11fc0078443077a 0x26e59d867f0216 0x2982085c1b703e5) (w 0x38c46838fa10cca 0x1b842c28d389707 0x28fa5c8c67d1716 0x2ad25cdc3530c1e)) (q (w 0x2eae294852709d6 0x13ac28d8b9d11d1 0x82a5d6c6830966 0x22f213ec28904fa) (w 0x3b340b38663169e 0x22f607f86770a26 0x24125d7c4b11c99 0xe2c34649058dc6))) (q (q (w 0xb8c516468d887a 0xa440614a2d836e 0x2f5604b81c49783 0x26da5f8c98916a9) (w 0x1e22bac4690aea 0x3442040798046 0x19342a387909807 0x1d441ee802b0726)) (q (w 0x3e9a611c30d02a6 0x1cc6ea40e781ce 0x39e07b80e698c7 0x31f67b68c7f001d) (w 0x392c09680271251 0x121c1728a6b01da 0x3db4036800e98ff 0x334e00b88409913))))) (q (q (q (q (w 0x7d2673c0190315 0x6340f94ce98322 0x17e62dd85f899d7 0x44e0da811305ad) (w 0x177444a818f1771 0x32ec2994bb98cde 0x31843ed845a9977 0xee01d811a8fb7)) (q (w 0x18ce2d283110c65 0x3212678c5a50bf1 0xe2422c413d827a 0x3544c74c8589b6) (w 0x341a4c7c6431432 0x190a679c101036a 0x311a321c89d01aa 0x6444a64c2f985e))) (q (q (w 0x27a24a6c5ab0a86 0x2b1c09549e9871e 0x14440b94cf980da 0x33fe5a7816699f7) (w 0xaac13e4d0388ee 0x341e1738b8103f6 0x248e4918b951415 0x311a505c43d185d)) (q (w 0x1efa022c0450092 0x1b455247bf836e 0x30be093812b172b 0xb5c16e80bd03f5) (w 0xb5c0d8820a817b 0x23e647c890f0556 0x7ea623c2790415 0x48a687c1b70b5a)))) (q (q (q (w 0x3486498800f00e6 0x2552691c5a512a9 0x8e612c85590472 0x3c142807319d5) (w 0x19a433582ad0e1e 0x28b467981b70cae 0x6c4694559958e 0x3afc585401d803a)) (q (w 0xaca387c5bb14be 0x204c1da4a5f861a 0x204e72d85c11d46 0x6dc10382090f41) (w 0x19d42ac8a2d19e6 0x16ac3e74209867e 0x1ac5f747a1836e 0x2f605e81f897df))) (q (q (w 0x21b20fcc05f1cf5 0x21bc439883511b2 0x33ae56f809891b3 0x33ce1498ac706f1) (w 0x21b472a8be31045 0xe9c5698c6b0632 0x1a3c04c86190a12 0x21c404c89ad1352)) (q (w 0x26b47108d049353 0xeb453f8af695a7 0x2bde1618b5294ff 0x254a5f1c601128d) (w 0x3714454495396ae 0x3bb45f94d278906 0x16b40d9860497e7 0x19c4484852a8c0b)))))) (q (q (q (q (q (w 0x26560cf89948a57 0xf0418c88a51ecd 0x1b5e05d86d69a63 0x20c405d819d103d) (w 0x370476f88ba9a67 0x24b245dc6771212 0xc1c677492d9b1a 0x902677c67709fe)) (q (w 0x9063008c3312ce 0x183c105818f133d 0x1b743288697077a 0x267e2a186db17be) (w 0xf4c1de83450865 0xe3453b43d38c5e 0x37ba0c9c5e10326 0xe3633a8a2d0cca))) (q (q (w 0x14d2219c4870a71 0x121c2198b3d0982 0x1e5c50983bc8867 0x2f52260c4810842) (w 0x318c6444539813a 0x39e24380e705ca 0xef22f0c7971e3d 0x18be5098a150f8e)) (q (w 0x10ce2198b3d0bc1 0x175452045e1890e 0x144c5c445d5831e 0x177c0c785608f8f) (w 0x1cc007418f8cde 0x8940fe4a1380da 0x1a3c3e341fd8442 0x284a110c81d0dfa)))) (q (q (q (w 0x232c0958225855a 0x122440882e701fa 0x3b32110c6fd0442 0x232e33c851306a2) (w 0x19ac20286b314fd 0xd4423c89bf08ee 0x1a3c359c6790a26 0x207437e8111091e)) (q (w 0x88637e8d3f0442 0x20c24dfc5c31a39 0x20c410485590aa 0xd440634a15903e) (w 0x207411080c78a26 0x2dec45e4221937e 0x29de1088ef89483 0x328a110ca410441))) (q (q (w 0x2134520cb450962 0x2cf62e18d0894ff 0xb7a110c221137d 0x2e263f989bf82da) (w 0x2114110882f1082 0x1b6c34081a88443 0x11d25eac31906b6 0x1b743318cb91816)) (q (w 0x2a5223ac6770db6 0x129c5c085251d16 0x1ad435c88e70caa 0xb9c08288f90bb2) (w 0x26b433b86e30d1e 0x239e0418843103a 0x33618884b10199 0x8844738a95909a))))) (q (q (q (q (w 0x1b8c5a8881c91cf 0xb9c03a8f6c96a3 0x2d4424488110fc2 0xb545e74b5182de) (w 0x1d46708c410136 0x1afc3f48b57121a 0xb9c08288f90512 0x62c39d87ba8137)) (q (w 0x2f345838bd90932 0xc445d78b450962 0x41447c820d0136 0x207468482e70c32) (w 0x20c473816f16a2 0x23fc426409b8442 0x1a7e4d385930d3e 0x210a04dc2210136))) (q (q (w 0x23723ddc0830282 0x2a5246ec29500ea 0x23723ddc2210f76 0x210c3ee89ad1296) (w 0x1eec0b780830442 0x10343c483bc8f77 0x1eec53f809a91bb 0x26e5c482210d3e)) (q (w 0x4442898d5d0d65 0x26c42042218cee 0xc6c62b409b905e 0x1a7e1888b4b06c6) (w 0x399204dc09b1089 0x35467647bb85ce 0x239e5098485113a 0xa6426b83ff0a6d)))) (q (q (q (w 0xffe27f86e50b2a 0x2132195cb090655 0xffe006884307fe 0x284c3dd88e71039) (w 0x210c28c88c7114e 0x15e229bc311001a 0x192c3568e8d0732 0xb0425a821714e2)) (q (w 0x264c74b837f057a 0x14dc3f980df0276 0x2ea44258243179a 0xffc42485c30622) (w 0x2af21ccc09b105e 0xffe5aa80c10112 0x21321ccc3991081 0x210c04d86bf1a62))) (q (q (w 0x1ae229bc09b001a 0x1ba44d685d91b82 0x82c1808ccc8b2b 0x240c2ca8609077a) (w 0x21341e08299135a 0x283c3ce83bc8603 0x13fc37484850942 0x19ac50183ac8943)) (q (w 0xb9c6108d39141e 0x12843f94595890a 0x16345fc44a19122 0x37c74b8bcd06fe) (w 0x2ca42ca820d0fe6 0x13fc33b84a1103a 0x26c1cc86e90c32 0x3442185370622))))))) (q (q (q (q (q (q (w 0xfb4513409b8136 0x1a541de84270c0e 0x19dc27f86e91bce 0x20bc04d88408733) (w 0x1b9c5638a848137 0xa1413c83f287db 0x22f21f9c36f04a6 0x14de04d84a1868a)) (q (w 0x26c2c6cadf1099 0x18265bc87f28b2b 0x14de29b8595108a 0x11d22cac09b11da) (w 0x165424783450a26 0x14de04d85370dd6 0x311a2cac2e3183d 0xdd434b86ad850a))) (q (q (w 0x1e7637683450db6 0x14dc27f809b0cee 0x12cc35088b28a6f 0x14dc42046a18956) (w 0x1eee37680c68a6f 0x2112459c5371679 0x23b43f980df0db2 0x14dc04d88b31086)) (q (w 0x26e29b8a671082 0x14de5a288ff1049 0x20aa459c2711e51 0x1bf406387ef1d1e) (w 0x1afc5b58af691cf 0x132c49648f98c32 0x26b448283bd0a12 0x1bf406344cb8dc6)))) (q (q (q (w 0xc6c1348e9e8a13 0xa843e98d81113a 0x9a60b689c1164e 0x240e52f8c1106fd) (w 0x8744268ce310c1 0x1e246bd492d8622 0x2d2c28e8d448f13 0x171e2e38e4c9327)) (q (w 0xa84391899308cd 0x1f124c9c2cb1622 0x12a427a83f515de 0xdf46e543f5894e) (w 0x280e55483bc89eb 0x2c0c507c2b91ac1 0x222e4458a1494cf 0x1c1e436870710bd))) (q (q (w 0x15da50ac29106dd 0x22744698a5f062a 0x3ecc1d48d2094e3 0x3fc32a86b113fe) (w 0x48c5f7892e8d63 0x2a1603a8c41010e 0x2a4c29383f50a51 0x1f740b7882e87eb)) (q (w 0xfd631a846307ea 0x82c3588a851096 0x3fc2898d9112e6 0x211437e868f0d7e) (w 0x8a41ea8434950b 0x8a604380c3155e 0x149c781831b0bfd 0x5bc1388cf51166))))) (q (q (q (q (w 0x212c41784358fba 0x82c10682290c6a 0x364428980ff12e6 0x17fe347856b0a26) (w 0x211254ac66713fd 0x2a140f681f10bfe 0x280a0f6c5930dfa 0x16044ff824f0caa)) (q (w 0x7c607f8909128e 0x93e0f88a7f105d 0x21bc12181f110e1 0x7b4127883510d6) (w 0x82a0f6c5ab0b26 0x1ac44b983f5050e 0x2e6c37e80ff0d7e 0x93c42587f30a26))) (q (q (w 0x164c3f981ed03de 0xef20f6c81d108a 0x2134710894b1772 0x144c5cd882f11fe) (w 0x26c0f685430efa 0x195409088aa83df 0x23c54287c502a6 0x38841de87730bc6)) (q (w 0x3fc4b9820b1296 0x144c5cd8dd70fe6 0x1df44958a948243 0x18d421a41f188c6) (w 0x82c0f88121050e 0x211c4268e3d12e6 0x1fcc07f82a11482 0x15ac6eb85131736)))) (q (q (q (w 0x7bc425882f0136 0x211404d81ed103a 0x7b64df88448243 0x210a090c121105e) (w 0x16ac47f81ef843a 0x34220f8c1210136 0x48442281f11bae 0x1efc05e4121905e)) (q (w 0x12fc0db810505ce 0x2b520f8c5ab0a86 0x23fc400868f1c42 0x41417388c8849f) (w 0x48404d81b70fe6 0x369467e847887eb 0x45424781ed1692 0xb0c33a86bf07ea))) (q (q (w 0x7b604d8121036e 0x14405e82e7049d 0x1624261860d1472 0x150c2d58a090f9e) (w 0x2a22127c1b70cea 0x375c04187f705ce 0x93e0db8845049e 0x211408a8e8f0cb5)) (q (w 0x4840f6882f049e 0xa5c2b241218136 0x7b65278c5b0caa 0x7b2127c6e51175) (w 0x1214174819101fe 0x158c30b815283db 0x2c4406a817913c6 0xf6c79688010596)))))) (q (q (q (q (q (w 0x26c2d581210fde 0x1df409084ff03da 0x7b604d85430b56 0x1a541a587730779) (w 0x1b941e08a3503a2 0x1fec121880103a3 0x212c6eb84ff167e 0x7b6090809b03da)) (q (w 0x207464e81d11099 0x48404d81ed09fe 0x152445241d1905e 0x340e8884283db) (w 0xb9c73541d18242 0x13fc3f98485020a 0xa7c4bc4243836e 0x380c4268311057a))) (q (q (w 0x26c0db824301be 0x210c417812103a2 0x2d2090c121001a 0x19c11b817104be) (w 0x1d5454984190796 0x2d60798d0480cf 0x2e020e8c9b71055 0x251a121c1b7112e)) (q (w 0x1804426825f8dc6 0x2904422434b8136 0x207412187f28783 0x16b4300834b0782) (w 0x25e2121c09b0242 0x21c21a5c1b7112e 0xf06300825f137e 0x90c1e08e8f1089)))) (q (q (q (w 0x2f8a121c09b0242 0x186435f883d16d6 0x90e121882e8783 0xd24509827d1a1d) (w 0xb9c55d8d1b01ee 0x18042d681b7112e 0x3a3c40e87f30693 0x211462781ef0136)) (q (w 0x48430c81ef0622 0x3e720f7c82f0486 0x31ac33082410efa 0x90e49386e909fe) (w 0x4842d681ef149a 0x6dc73941218136 0x26c40e833f05c6 0x11cc09541ef8242))) (q (q (w 0x78c4b486e108de 0x6cc563836f050a 0x78e33a85890b0e 0x24243378e211169) (w 0x163409043cb8dce 0x82c07f897287b7 0xdbc1b982850d9e 0xd1456381e30c1e)) (q (w 0xcc41eb41e38a86 0x285431a43319342 0xd14563867507e6 0x211c5338a0687af) (w 0x37c19843f39096 0x151c1eb83318fe6 0x12c4150856b07e6 0x78c19843d79096))))) (q (q (q (q (w 0xf5c2c98a7b0b42 0x15ac1ed84b11096 0x7bc15081210136 0x19a412341e3908a) (w 0xa443f041ef945a 0x2bb42708af11952 0x1b9c1f687f7068a 0x874426885f10ca)) (q (w 0x78c090809b0cea 0x7bc02884c28663 0xb8c0db833f05ae 0x20746898a2d0cd2) (w 0x7be0f181210136 0x49c09680f51425 0x210c36c80d501eb 0xf5e4228ac70912))) (q (q (w 0x19a1edcb790fed 0x1c2c61a83f70e22 0x16843c987310dfe 0x34b4480801d01b6) (w 0x352c32086d90ffe 0x35141ed808316f2 0x217a00ec2a10962 0x743fc8a81059e)) (q (w 0x78c19881ef07ae 0x4841ab809b0ad6 0xe9c28783bc803b 0x32da033c6010dd6) (w 0x1a8c291868109c2 0x10442dc884d0962 0x2114449863d0686 0xa4c37586010b5a)))) (q (q (q (w 0x76090809b003a 0x1e720f1c6ed07a5 0x74526867509fe 0x30a00ec09b0242) (w 0x2f120f7c087050e 0x19846c843318cea 0x19a1a1c6750c0a 0x1bac30085ad13de)) (q (w 0x43c7c940678526 0x6e61d481b900d6 0x38c45286d10e3d 0x7442040e38032) (w 0x297c2dd8ce6803b 0x1cfc3ab8f3f1d46 0x36044a28b4b04ba 0x38a1d3c31102da))) (q (q (w 0x264c0c38005800a 0x6dc4758208830f 0x8d44474209867e 0xf4e06e80d7136e) (w 0xd2e2d686010695 0x61e58881870595 0x130c02480510179 0x19d42a185ab0f9e)) (q (w 0x9f44b243d7836e 0x141c4e78a750662 0x249c2d686010cea 0x9ec12843318dd2) (w 0x183c0d98353013a 0xd3c7b28e4486a7 0x2bc16a434f840e 0x2be16b88f1162e))))))))) (q (q (q (q (q (q (q (q (w 0xfb634787c71039 0xfb424782211039 0x2be1a780ae8443 0x88404a89eb10c9) (w 0x31c29b882a8443 0xfb61ab86fd0b6a 0x2ac44318ef5156d 0x21921fac5a70d6e)) (q (w 0x1a1c1fa887d0de6 0x2c1c353817b0c8e 0xfb442684b10622 0xfb6110801d0d7e) (w 0x208c43780c70e0d 0xd5c11086fd07da 0x8846d588488443 0x2b7c4174221803a))) (q (q (w 0x20e21fac22107db 0xfd442143f795be 0x142440d43f5812a 0xfd41108833086b) (w 0x2ba237c01d0d6e 0x2b6445e40af8cca 0x198c45444738d7e 0x207424781110d66)) (q (w 0x11bc35f8b7708e6 0x3f3c29c80a888e7 0x444465840d02ce 0xaac54e879e8153) (w 0x107c4cd44c39f42 0x130c33287e104de 0x742d380fd1f42 0x12c41ed833f0cf2)))) (q (q (q (w 0xfd4239888b109a 0xf6e237801d0d6e 0x72237c5130151 0x1ff2239c3db1b56) (w 0x21fc41c84a116f2 0xfd61fa822108e6 0x218a239c0db08a1 0x1adc1ed83f51b56)) (q (w 0x11ba1edc84b003a 0x741108835067e 0x8861ed886f0e0e 0x21b41108dab1045) (w 0x2a2110c01d07b6 0x7427f80a986a2 0x746d58221103a 0x9240e243db9092))) (q (q (w 0xf6c52682208493 0x195c5308fa48443 0x188c2dc87c50caa 0x17343478a3f0bd2) (w 0xf6e1a8840d1c42 0x742d3822104da 0x1734417881d020a 0x2e0a1fac513103a)) (q (w 0xfd4426446f867e 0x1424082846e87eb 0x20741fa85130d36 0x163c42343f58442) (w 0x1aec0a9866f01aa 0x38841de85e3011e 0x199c723894e811f 0xe8c20689ff0632))))) (q (q (q (q (w 0x25cc105808f0c1a 0x88433a8b9b1296 0x1a3c00e83f506ae 0x2112047c84d01fe) (w 0x2ac44b586fd17aa 0x88433a808f0d36 0x144c00e826d06ae 0x163c7108cd6811f)) (q (w 0xf2c37388471212 0xfd4110801d105e 0x6a2047c84d011e 0xf2e18681a98d0e) (w 0xf2c206c2f7136d 0x11be3f284b108e6 0xfd47db82a1011e 0xf6a047c845003a))) (q (q (w 0x144c1edc81d0222 0x742d3826d0442 0xfd6047835711ce 0x1286464866b14c1) (w 0x3694287c351179e 0x1a3c56f881b05e2 0x8841fa884d0a26 0x239a1fac08f003a)) (q (w 0x27c229bc69b06ae 0x198c33586e10b0a 0x2074088847708f2 0x14e62898675091e) (w 0x1a6c29b843515b2 0x23c11086bf07ea 0x144c088850e87eb 0x8843478ceb05e2)))) (q (q (q (w 0x23c1fa8823003a 0xd4429c86fc886b 0xfd44118435018e 0x2e22063c08f0442) (w 0x22421f6c3ed011e 0x20342e589bf05ea 0xb0c15083ed1002 0x1032047c08f018e)) (q (w 0xfb61e587e508e6 0x3edc150846f011d 0x212c422801d018e 0x31e5c8846c811f) (w 0x31a1fac1c91d35 0x3084331866b06a2 0x93c0f183f509fe 0x31e00e808f0442))) (q (q (w 0x78e13689150c45 0x20bc4fd80bb1039 0xa646e085e903c6 0x884372868f146a) (w 0x213400e85a7011e 0x44433284a083c7 0xc6440e824f979e 0x13fc1ab82f11562)) (q (w 0x34a440d4299803a 0x1eec41743f585de 0x8840f1829907ea 0x886063801d011e) (w 0x2f3406d831b0819 0x1f9418882cb1562 0x7411082a103c6 0x78c694882e83c7)))))) (q (q (q (q (q (w 0x31c11082c305de 0x23e425808f003a 0x23c00e86b71085 0x2fdc564408f9096) (w 0x104c10d8abf0b9e 0x1422063c8c50c46 0x1a046d641e38d36 0xc6c18f86db0eae)) (q (w 0x23d45588dab0632 0x86e33b8c5d0542 0x31f2047c08f1081 0x32fc4a24221943a) (w 0xfd60bf8e148533 0xe1a025c04b0491 0xa942298e2b095e 0xe00180db08e6))) (q (q (w 0x9260708f0908a5 0x2132206cbc31099 0x740478a33190e 0x11b6567884c886b) (w 0x3f4525850d0779 0x19e434786e3120a 0x11b4410884d0fee 0x348c236892c88df)) (q (w 0x36042ab8ab7046a 0x11bc09d80df02da 0xc6404786bf108a 0x206a236c01d043a) (w 0x128610e884311f2 0x210c5b5858d16a5 0x186435f821d08da 0x5ec5fc446d811e)))) (q (q (q (w 0x113c5838b45175e 0xc442588a9701c2 0x11b400e808f0c32 0x25a40c9800e8a1b) (w 0x2e2c3e885a91412 0x143628688448327 0x191c0bd8ef50655 0x762195c6a7160e)) (q (w 0xcac18a8a99141e 0x12c423982490796 0x1ff43758d968493 0x4bc417432b9072) (w 0x206c5c28ba28a1f 0x64a29bc6770d7e 0x2d2446e8163026e 0x14dc35f88371b4a))) (q (q (w 0x64c2898b6e8327 0x77c11a81ae8327 0xcaa0d7c18112aa 0x6bc5bc85370326) (w 0x1a6c18c808f0492 0x1434196876d08fa 0x64e236801d0d7e 0x143c0d7cc831071)) (q (w 0x64c2c9859f0493 0x1434047801d0a6e 0x11f629b808e8327 0x16c15c8f0703ad) (w 0x19240b886ab0fca 0xe1c4d88c6f0792 0x1b6432080e11202 0x20c2d284b11eba))))) (q (q (q (q (w 0x1dbc3b587770e66 0x64c421832d0ed2 0x1434236801d0d7e 0x2b3c43f4171908a) (w 0x21e448881d08327 0x746d58193190e 0x5c41618319011e 0x38f406d82f683a3)) (q (w 0xa847db858f12aa 0x5c418d801d03a2 0x30420e8c319086a 0x2f643f281d78792) (w 0xcb61508b45175e 0x12c45ec84990d55 0x2ef40be88be870f 0x7420bec19f0872))) (q (q (w 0x5c418d831f065a 0x74600e808f0c32 0x23c10e8dab0819 0x7440b8801d0632) (w 0x5c418d831f065a 0x74600e808f0c32 0x2dac6418ad11079 0xc641e4c6190d7e)) (q (w 0x1036047821d1086 0xa841f641d183a2 0x11521f6c4b11f6e 0x2fe222acf091ef6) (w 0x35845ec86ab0036 0xfb400e446d8962 0x2c120b8c1d102e2 0x1afc2368f0717f2)))) (q (q (q (w 0x1694258808f0c32 0x1b64320801b0106 0x2a8c43641d1803a 0x191c3708b8b0bd2) (w 0x12d460844998d02 0x2112286c6a70d4a 0x13fc4fb417182e2 0x23c63a86e90cee)) (q (w 0x14de18c850f9086 0x1b74300848508e9 0x20e223ac6e909fe 0xbbc1b845399b56) (w 0xb0c23a8539051a 0x29bc36e8601003a 0x3442184ff0cee 0x14da146c08f0dd2))) (q (q (w 0x28ca0b8c171001a 0x164c047801d0486 0x39fc23742439086 0xd84188808f108a) (w 0x23a1b8c08302e2 0xdc441743c98792 0x64a1b8c08f1906 0x23c4268c871caa)) (q (w 0xaa223ac01d02e2 0x11d4154c4b108aa 0x21141b88171003a 0xf2c23982f686e3) (w 0x20d217bc4b1129e 0x2cdc41244559906 0x21241c18a9888eb 0x129c239847512aa))))))) (q (q (q (q (q (q (w 0x338c2ec8c6b0d72 0xc24047868f0dc6 0x11d60b8801d06c2 0x230423a83511055) (w 0x23a23ac3710a26 0x128635f8ad90942 0x206a23ac37108ea 0x1afc56c84ff86a2)) (q (w 0xdc40b88475119a 0x17a44ca884886e3 0x1a3c00e8afd18d6 0x11d6289808f0dc6) (w 0x70e17c87d10385 0xd8423a83111099 0x21c223ac37102e2 0x21fa29bc9a90dc6))) (q (q (w 0xfde00e8e5507ee 0x180449d89530781 0x1afc5b5867707ee 0xf06289808f0c32) (w 0xdc400e81710552 0x23c23a845508ea 0x2d82154c0831086 0x2134421808f0dc6)) (q (w 0x20c0b883610626 0xf22189c2a9041a 0x20c42183718942 0x12c418a8b068793) (w 0xf2600e817b0792 0x20c04784551085 0xf2615483130792 0xf0604183c11085)))) (q (q (q (w 0xf041fbc2a10fc9 0x7418982a902e2 0xc0404742a98792 0x5c446682a90603) (w 0x20c28743139a12 0xc4c27f83c98552 0xf261e486bf15b2 0xa341a28313105d)) (q (w 0xa3615483130792 0x21142c988ff0f91 0xaa600e828d086a 0x23c3e480b51099) (w 0xd4415440b5803a 0x92440e42a9903a 0x742cf8593011e 0x209c00f88388493))) (q (q (w 0x23c30c801d0b3e 0x2e2c34080b6803f 0xe5423284e109ce 0x20dc25886411f32) (w 0x164c40e812f106a 0x209204ac095043a 0x24e404a83510386 0x924421801d0b4a)) (q (w 0x7e00f808f0c32 0x304204ac28d0552 0xa3205bcfbd12fe 0x1f22124c01d1466) (w 0x5c44a7819705f2 0x92404a801d051a 0x341214095811e 0x2f6204ac095051a))))) (q (q (q (q (w 0x5c61e58baf03ae 0x18644118ad31056 0x132c42641d78a8e 0x25412a826103ae) (w 0x21120ebc08f003a 0x9542a3861902e2 0x25404781d704c2 0x31bc2124171803a)) (q (w 0x1e643dc838706be 0x12c45a387550e12 0x2a6402d81da83af 0x38415c89010656) (w 0x1ee46b0838701be 0x18643a88709165a 0x2545a18473011e 0x16e258801d162a))) (q (q (w 0x27643538eef0655 0x3d1c0ed40e18962 0x35844bf844f0572 0x12c42398eef0afe) (w 0x20e20edc233045a 0x8cc07081db171e 0x23c23e805b045a 0x16e00e809504a6)) (q (w 0x16e02d835108f9 0x11540b883710a8e 0x21e2070c08f02e2 0xdf459841718996) (w 0x2a1c3e1864b0546 0x36c40c941db8302 0xe0c001870b08de 0x39d43bf88e10302)))) (q (q (q (w 0x954047861903b6 0xd440418095003a 0x14dc047881d02e2 0x5c6070808f003a) (w 0x9541358b4503ad 0x113416041db84c2 0xc440b08181138e 0x740b881db10d6)) (q (w 0x38404a808f0c32 0x5865a0882681c3 0xad40b08b410655 0x2c1c2288c4d0d3a) (w 0x7402d81811522 0xdc422a84b1011e 0x20c421808f01c2 0x64a02dc01d1466))) (q (q (w 0x740478dab16f6 0x586671808e81c3 0x14fc2fe82770f81 0x5844308bbd0872) (w 0x384431884d033e 0x186435f825504c2 0x7402d8095011e 0x10341e040e18106)) (q (w 0x2c2a070c0e100b6 0xf2c17b822f065a 0x5862588b431f6e 0x9540eb817d1091) (w 0x2542588b4304d6 0x1afc00e808f0c32 0x192415380b682e3 0x2c2c58681a8816f)))))) (q (q (q (q (q (w 0x67c6de80b7058e 0x23a0c9c4b11686 0x5f40c941a9835e 0x5c442181a91b7a) (w 0x25404786190d7e 0x12620b8c083003a 0xc6c1ac850d0a26 0x98433b869b0632)) (q (w 0x3bec05b4193906a 0x2ce416383f1054e 0x36f40cf8193132a 0x36f40be883504c2) (w 0x5c4436885f1906 0x186435f808301c2 0x7402d8095011e 0x386671887e816f))) (q (q (w 0x2d0c135825503ad 0x3840d481718962 0x167c30c85a50b16 0x5f600e808f012a) (w 0x6c5fc8fbd058d 0x210c36c864103a2 0x12c45a1817102fa 0x74c2c5884501c2)) (q (w 0x16c05b859f0b4a 0x2540478619003a 0x23c300825e8037 0x20c421801b109a) (w 0x20743cf87f280b7 0x12c41298c4d105e 0x7404a805b03b6 0x1afc0b0808f0c32)))) (q (q (q (w 0x2540478619003a 0x6a02dc84500b6 0x5c200dc05b016a 0x16c2d2808f0c32) (w 0x7c00d801d012a 0x8bc586401f80b6 0x2d0c0b8846d129e 0x1afc00d84b1003e)) (q (w 0x74c2d2808f0c32 0x211400e809500b6 0x3442183010037 0x94c1cc401d8036) (w 0x6c00e808f012a 0x6e420801b149a 0x7618d83111015 0x36044a082550401))) (q (q (w 0x3f43c4401f82da 0x2560c088da80b7 0x6a05ac3451901 0x3a7c63240b798da) (w 0x5b418783091382 0x21243f9826917fa 0x20bc150884b108a 0x3a070c0b7103a)) (q (w 0x2bca0b0c06b00e2 0x4447664171850e 0x384347867706a2 0x38628980e10a12) (w 0x2fac4d68b6311c5 0x1c460e814c82fb 0x338426d808900d6 0x2dc3f9414d852a))))) (q (q (q (q (w 0x3c0448bee8327 0x1fe20abc157077a 0x1a7c424419f98da 0x207416589c101ae) (w 0x25a20d4c16d109a 0x27c12886e11392 0xc640cb86070856 0x53445289b7077a)) (q (w 0x7a434f87e3052a 0xb2c06a80d701ba 0x6a4436882310e2 0x38433b801b02fa) (w 0x21320c9c193022a 0x18a441241418282 0x263c4538aa5001e 0x10f418388290fde))) (q (q (w 0x1a041a041a98902 0x229418c8b170ca2 0x120421e83110352 0x6c33b821f080a) (w 0x6a463688008353 0x6c10f84051b66 0x276c3f941a98cee 0x6a600d81a9035f)) (q (w 0xdec1c7889b106d 0x229418c8b1708ba 0x229c552800f1036 0x20e441e87f10aa2) (w 0xc1c2e181a91076 0x10f467784051b66 0x19dc00d821f0902 0x1b9c5f241a981c2)))) (q (q (q (w 0x74e039893483a3 0x75e2418ac71a4e 0x76e5098935001d 0x1fcc00d843d03ad) (w 0xfec75341a98352 0x10f46778677043e 0x38600d80e10902 0x2fe5a780bf0759)) (q (w 0x3c4665870f108d 0x22944db800f046a 0x1c0405f847f021e 0x20744268b2b068a) (w 0x6c21e86770d7e 0x212c07081d106ae 0x11fc06782b083a3 0x151419c84050cda))) (q (q (w 0x19c43738aed1276 0x10f433b868f1536 0x2c546a28750819f 0x332c06b84a70e0a) (w 0x69c387884714e2 0x3c445289b7046a 0x1c04656800f0022 0x212440e884d0542)) (q (w 0x1afc0e880cf1096 0xd5c00d843d0cee 0xb6a067c1a901c2 0x2be0888677015e) (w 0x33c070833f05c6 0x32445658c60819f 0x19c421e848305d2 0x6e426e84cc81c3)))))))) (q (q (q (q (q (q (q (w 0x1ffc3f88d590faa 0x6c338868f0ff2 0x10f433b8ca08353 0x13343ec41d18036) (w 0x19c4347881b1ab2 0x364452441d78036 0x5b46ac81190fba 0x6c338868f105e)) (q (w 0x6c56580cf1096 0x20a40e881d68403 0x183451f8319114a 0x3840d484dd0402) (w 0x38642280cf0036 0x2e6c53c820d0009 0x1fc45888311113a 0x6c22588010fde))) (q (q (w 0x28620d4c6fd0ad6 0x7465c585490d02 0x5b418c80dd1696 0x2c4468a83110596) (w 0x2074425884d105e 0x2dc33b80cf0352 0xc640e841d781c2 0x2e6c53c820d114a)) (q (w 0x2c4418882cb01ba 0x21bc41a882310e2 0x19dc05b81a903ae 0x38607086fd019e) (w 0x247c1de85dd0535 0x1a3c565824501a2 0x2dec4cf40d18a86 0x150c3be80d10dfa)))) (q (q (q (w 0x3842c9881d1bae 0x6c067843d0cee 0x386373852a81a3 0x26dc18c819718a1) (w 0x19dc30683a3114a 0x3c2d983bc8353 0x32843808b2b03d2 0x6a400d843d0cee)) (q (w 0x346068881d019e 0x7467198d4511d1 0x30e20ebc48305d1 0x7a43e542018dda) (w 0x12044fc801b116e 0x6c06880cf087a 0x3e941d4881681a3 0x6dc33b8b3b08fe))) (q (q (w 0xe2c0f483bc845b 0x2612119c0f116e2 0xea4571800f0bc6 0x2cec116847f121e) (w 0x2b2c347843d0cee 0x33c3388acb0466 0x344284801b01a2 0x8ce4bb8528845b)) (q (w 0x10f411683a3180d 0x8b6068801b019e 0x8b419f82e3049d 0x34429680d1019e) (w 0x64c41740cf8036 0x34464180ce81a3 0x64e0be884c81a3 0x1fc458880050595))))) (q (q (q (q (w 0xc6457a8b8a800b 0x345426d83d101aa 0x176c417863f0596 0x6a400281e9077a) (w 0x5f42258141103a 0x31b403385ad0ad6 0x82c106827d0036 0xd0c3008677139e)) (q (w 0x7d2002c0d1019e 0x2364588817905a2 0x9f4002882310e2 0x19c63689cf05da) (w 0x3442b586010b5a 0x5f430c86770d7e 0xef2002c01b019e 0x3c466540679142))) (q (q (w 0x10f467f8c0681a3 0x1408883510036 0x1600280cf0696 0x33c00286e90981) (w 0x86c3f840058036 0x2ae2067c7ff0fde 0x120a0c31102da 0x86e40e88491b56)) (q (w 0x1332116c67313d1 0x35643ee82439942 0x1a3c3388acb105e 0x6a421e8677109a) (w 0x1400d8a73103a 0x38442642458436 0x86c00d824501c3 0x20ba122c8451096)))) (q (q (q (w 0x1a6c37e80cf0282 0x33e00280b7048a 0x90e33b843d0485 0x3c46658bd1108d) (w 0x90c007863514ca 0x33c59587011942 0x6a4122843d0cee 0x1400d8a73103a)) (q (w 0x7416640cf8436 0x1c042d9800e803b 0x32841de801d1076 0x33c3ff8b2b03d2) (w 0x10f433b881d0352 0x2dc002801b0436 0x6a067c845048a 0xc6405741a9835e))) (q (q (w 0x6a4417826d1cfe 0x6c06789db05e2 0xe5460340af800a 0x2bc2e6884c8353) (w 0x9b41ed40af819e 0x29cc161884d105e 0x33c42580af000a 0x6c42580af01c2)) (q (w 0x2be06781e3108a 0xd1c00784db0ae1 0x44465089cd11ba 0x19dc057833f0152) (w 0x1400d80cf087a 0x2be00d81930153 0x21244178b7b16dd 0x8b44238dab0c66)))))) (q (q (q (q (q (w 0x326407c800f01de 0x20743f9848308f2 0x1400d843d0cee 0x20ba067c0af0152) (w 0x320c002881d003a 0x33e05480af019e 0x1f744fa890d180d 0x10f46c0825304d6)) (q (w 0x93a070c9db0fe6 0xc4407087d30632 0x276c17887f3105e 0x2bc002801b019e) (w 0x67a057c0a91906 0x712067c01b003a 0x1994029834f049e 0x4446038bcf1192))) (q (q (w 0x208c4ed82f106a2 0x10f46418835019e 0x5f40578871000a 0x20ba054c01b0152) (w 0x1fcc426801d0402 0x1204002881d016e 0x14b400d80a90192 0x1628980a90036)) (q (w 0x3a054ca2509f5 0x21c2057cb3b11ee 0x1f2205bc311195e 0x11fa064ca33093e) (w 0x19fc1d281b502ba 0x11fc2048590819f 0x6dc5c0891d0cd2 0xe8c33d82e7020a)))) (q (q (q (w 0xd9424e8e7481c3 0x5762ab8edd06c6 0x111407c80e50279 0x284043800f0416) (w 0xffc06080c31862 0x252c42640a18522 0x5f6294813d8962 0x252c56386f7143d)) (q (w 0x213c28c84f9105e 0x14920c9c84b000a 0x5f431a8193027a 0x4f64258a93077a) (w 0x59c02a8cab1039 0x3c1d280a5019e 0x284c0958e7101d6 0x20bc07f8fb3158e))) (q (q (w 0x149c25384e109f2 0x144278a930a52 0x7bc3a3817280ab 0x138427c882f01fe) (w 0x29603a8005109e 0x129c0aa80a1105d 0x18d403a80a50a4a 0xf9c3c680550822)) (q (w 0x212c549813d0776 0x1fcc002884f159a 0xb7c42040559082 0x44a02ac0550143) (w 0x17ac0d640a5867a 0xc5c1018dbb1242 0x29440e889d14ee 0x39c406a8931006a))))) (q (q (q (q (w 0x129c2588fb31426 0x1d945e587450a52 0x13e44178ac71792 0x33e002884f077e) (w 0x18d403a80891781 0x13e441780cf0822 0x14427884b077e 0xa440aa882e819f)) (q (w 0x1d4044878d0186 0x149c20886350826 0x2843f98acd019e 0x14420884f1096) (w 0x284a02ac055077e 0x16b40db8d071826 0x33e3788cf28143 0x4f617381050245))) (q (q (w 0x5563c68b1d1769 0x5ce4698f491139 0x5f66708ab30181 0x5741448d0f1091) (w 0x4f452b80d51d12 0x213c07f84e105ce 0x2ba4470415d800a 0x2074190836506c6)) (q (w 0x284c067882f02ba 0x12bc7d9884d1792 0x14a45d584a70962 0x41a0c9c005109e) (w 0x284c0cfc44501ca 0x336440e415d82ba 0x2f241da815d035b 0x1442784eb0fe6)))) (q (q (q (w 0x1d414a817c82bb 0x252c0ae841b0fba 0x104456680cd109a 0x1442787f30326) (w 0x2c540a288e8819b 0x2074341803f0876 0xa4c06789ab109a 0x64c28d80cd105e)) (q (w 0x144278acd09d6 0x96c3d840cd8fe6 0x2da42938e0502aa 0x1d414a8ce082ab) (w 0xf9c20a83bd0fba 0x33c417894b02aa 0x149c29284b1109a 0x2b3430c87f3019a))) (q (q (w 0x210416f8005109e 0x29140be405580aa 0x4f2066c29519c2 0xb9c03a8c41125e) (w 0x3c075813c82bb 0x44c16d82ad1426 0x284a089c2e70cfe 0x39c40a7817d826e)) (q (w 0x6be38a86248327 0x78e1938ca50d99 0x5f40b141ef82e6 0x9e4088895882fb) (w 0x25c0b84201850a 0x3fc089815d176e 0x5bc3ee81ad00ea 0x576002884f0fe6))))))) (q (q (q (w 0x4140b8c33d0225 0x1540ae882f0fe6 0x5cc06a81928437 0x14742588b6703c6) (w 0x2b1c002884f094e 0x1b140d74193905e 0x9f41b741af8632 0x58c0d781391096)) (q (w 0x147c07f88a50632 0x2b1c002884f09c2 0x58e3f9815d105e 0x30404b89311ce1) (w 0x2b1c31a80750522 0x213203ac411105e 0x1d414980cf011a 0x20740c981630a46))) (q (w 0x5744178ac70436 0x154002884f0fe6 0x12c45b381ee80eb 0x2074228808d8a3a) (w 0x20bc3ee82911356 0x5b40b580df109e 0x210402a800500ea 0xab))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1459219611286577171),(2,2089175),(3,220453289377796),(4,4990047236500454996156602895483013),(5,69823915677937673894011027),(6,15100207189),(9,572010483352526873),(10,3355648005),(11,16980287575),(13,2089172),(14,562985691240538137),(15,37783064370514574658838553),(16,990910675546194053),(18,64986515060305552884154408),(20,9408852909568586023105),(23,972885833689538693),(24,9445872508951670333652),(25,8449568142649289932933),(29,39034340671495),(31,69827377422381),(34,9076770979996406718599),(37,126455045546025),(38,9408879933364500881543),(39,1040435979809603719),(42,968390475097317416),(44,17593863905287),(45,9408758316381741719697),(51,981901830580969620),(52,936832844864520327),(53,79723788034088),(54,84121834545192),(55,7969682573058819375249),(56,79723788017704),(57,84121834528808),(59,648593671881523241),(60,684629066171596841),(61,83572548509737),(62,572025878998425662),(63,116556621946905),(65,6980034645),(66,8154420244067006873733),(69,14362337377),(70,314466089861089483448230617108),(71,17114726612),(72,123708011634800),(74,31435797944142600042151977),(76,139103255052384),(77,140203169316904),(80,72846303995918548825481256),(81,37480279499791652702765088),(82,7932969247590541484072),(83,139101174423664),(84,69219120722232883017269396),(87,74356870862036485903794308),(89,38388006967750141697253431),(90,1153061708313141441),(91,67707778957721768603164733),(93,139103321989175),(94,609136623815170812868958421032),(95,1035949973911953598),(99,1382800028217741466647947821708095577693487108),(100,8892312545358517182505),(101,9076843046387410673871),(102,1085487366695616552),(103,1139543209829146664),(104,1031445275377049733),(108,3320765255821773938694),(112,8523364149785433153576),(113,207993573673852650741372723218),(115,8301994206005082398760),(121,9335137995816192155860),(122,972878684850651176),(125,828746454008995975),(131,115461003051155),(133,69822255308819459793289256),(137,7932955736239890415656),(144,1148534466097618984),(151,9408924972660920164535),(154,495452590436827177),(157,46733606739993),(158,7932924194549488746536),(159,1126021967399051411),(160,4612194978515957129241),(161,1139541013222342862),(162,69827176095791),(165,38385793034159237124734982),(166,8892290022958508941352),(170,314470623480527537589153439776),(171,4949447750135758054342993802043432),(172,38388006967746843095261249),(173,67404920101851525834408071),(176,80274080735272),(178,626472017819337763989004935350),(184,7932969247038772527144),(185,4575080792545649082388),(186,72846303851792363083071528),(190,8191210136778948288552),(193,3837377684775725506565),(195,2535553769544134258031175299039256),(196,74357940935334443680751763),(198,95118829854760),(199,9335097462319832473640),(200,125905155432488),(202,94569074032681),(206,139103321989303),(207,118209782161555),(208,9482765964655509372982),(209,69822679736327),(212,999917328870596679),(214,12214853697),(215,477900470437841017714198052927),(216,100617059360808),(217,127005338427432),(218,100616522227752),(219,127005875298344),(220,1040449721154461736),(221,38388006967722099855269894),(223,9076838540037728886919),(225,77077913371533558714646569),(226,1035923583015108649),(227,36876001084446672572481586),(228,105565532897321),(232,2535538912147931941662282947641390),(233,972878684850528296),(235,8523395679382884524164),(237,7969822186296400986152),(240,572025879065714767),(241,69825297047599),(242,101716033871912),(243,1013427578131185728),(244,17114554581),(245,101715899654184),(246,30225543814817483055210500),(248,74357461333504272507281448),(249,6789194543930004275240),(250,8560118009300832780328),(251,8560081975006121230376),(252,468400752277266437),(253,8560118009300832550952),(254,8744801627218558124072),(256,74356870875547284786257960),(258,1139537163857698921),(260,9408879915220948164648),(265,572025878662881305),(268,9003096605238333579460),(270,8322211925),(271,9076811516241478590662),(272,65289004850700932082745490),(273,14227283989),(274,824257148368265256),(275,436884902009708561),(276,72543814110951425541546120),(278,8449581681490282053765),(281,37480279454750158468251680),(283,30239925592079),(284,4612194982366663794729),(288,633902378396466153429483135184),(291,8560329705973257527336),(293,628947897750361596845895565510),(294,1144046262788145343),(299,106115154255984),(305,1085494519158989007),(307,4381532846036382140717100620898402),(314,18610510446183395341354540591585837060),(316,106114751782952),(317,97318524297256),(319,77380587606836832525336721),(320,9335151512112028197054),(321,2416123923),(322,106114751766568),(323,97318390079528),(325,69822587381742383278506129),(327,1085485720649793719),(328,106114751537192),(329,132504104607784),(330,132503030603816),(331,1031444175261311109),(332,37783101264014815430705177),(333,71335183677961896652873934),(334,8892375605649576943782),(343,4611933738949297717252),(345,4027015188),(347,3837377684774584737813),(354,9039940546092263465166),(356,9445881510652964102334),(357,68723839262740),(358,562985691710414889),(359,3763527634443584086036),(360,1368119),(361,3837170492802037260324),(362,8191322751510859112615),(363,855785096552431766),(369,106115288719400),(371,101717107744808),(373,4686036001853272301576),(375,101717040627753),(376,105565532651561),(377,69826370838587),(378,4575080794194916556837),(380,1148550411634647206),(385,120960574431365),(386,72846340952451042572828712),(389,4686035998007196393489),(408,1148550411634614312),(409,1080989267780247616),(410,17114587340),(411,869292044929081486),(419,14295408774),(420,9408924972107942797352),(425,1148544910317723688),(426,628937015646912955181301923987),(443,4169459615997977272337),(447,68726725025812),(448,8560320643241081315348),(449,6778691589),(450,1787975236655292420),(454,9408879932813805543464),(459,563012082607030308),(461,1013430876934627473),(464,1085494516742807705),(467,37783101264014817041383449),(473,1751967332102340658),(474,224306412503116),(476,1139543211977138389),(481,4612235519711716900941),(485,68725986992187),(489,30830818417398885195653141),(491,77077544427636638461911080),(492,1099002018633785491),(495,1067476821644869837),(496,1040455223410811033),(497,69827377741871),(498,76473450412173454421926028),(500,436900846740561952),(502,563003285439963177),(505,8855464044822082101333),(506,12392854818207691282915334),(507,68723168092201),(510,8302025743848468627606),(512,463926289104052231),(519,1085494518219399313),(528,1153045214162247885),(535,123709689569425),(537,9445818456959042101401),(539,572025878998425655),(543,117112150016204),(547,120960574341252),(548,140203907473601),(556,990910679573102740),(558,1130522268021588116),(560,9261364524272049627284),(568,1819524076835168311),(571,999917878962077846),(573,9003096602489420095684),(581,1013428127484280985),(584,10268893333),(585,139103657705574),(586,1144053407936053374),(587,14765695123),(593,119860794851527),(594,137454054760658),(604,1567320846489067604),(606,4575211414528975290444),(607,8560329705974398378119),(608,1153054010859249877),(609,9408708772935536656529),(610,4575346525265165926444),(612,14698586260),(614,120960574431366),(615,968374537145385126),(617,963886880704430134),(633,4685968447862754230310),(634,4169432590551519764557),(636,38387564173826530413649952),(642,1085488469428805780),(651,76775054650753708889129102),(662,123709488275639),(663,59927410614292),(664,968380035106267314),(669,855775748757307536),(672,213861857525859),(679,4612149928225629724711),(683,35737148063764),(684,77077544265490008775008296),(686,2140070034721820844053),(689,1062977070777794724),(691,8707894651364685938852),(692,563009333223530517),(694,20605326119329653072569700807524859948),(697,139104395894977),(698,56631493320759),(699,30225285519868054475153412),(711,55529028526100),(714,1148541612991111208),(716,72544330867513709645316279),(721,9445872500154771898583),(725,128108608659496),(726,132506789404712),(727,132506789388328),(730,131957033582633),(731,131957033566249),(737,16108011625),(738,4685981960860659482665),(739,563005484933161025),(746,8892371100950303449128),(747,8302007727800557142149),(752,1153054010859233433),(754,2576123542324171619412141500735506),(764,65289853135177458511552553),(765,572025876515356719),(770,9076883578784056729640),(772,83571273113685),(773,9297717512285738139702),(778,69827377340436),(783,1639378441399312433),(789,2109625631959061982451267304226820),(790,1139534415145738326),(791,9445818456959042117785),(792,1139534415212847257),(793,7969952775289411477545),(794,131951059804241),(795,727940178934492589956379230213),(796,869295895434543239),(797,9408924972111030395086),(801,534854476883373740126638669879),(802,29017724939481407440912404),(809,896276805966422054),(813,127007955550332),(834,69827377619015),(838,9003002018100078551173),(844,76473634987712128990503090),(848,20771479603947184743181294286099922988),(852,132506252222648),(854,106115355779112),(855,572019281995980887),(862,46733271195673),(873,1013427024415604872),(874,14227931223),(875,16980385985),(879,1103486374659940518),(897,216055712751622),(898,218254266122244),(900,213858904293420),(901,222652312633348),(902,224851335888900),(903,38085775512841533916700718),(907,3219725),(908,3186959),(910,7932955736241568268423),(912,3252501),(913,2028448953938840895047116641206293),(914,8523571287),(916,3318043),(917,972878686863958164),(919,468430990793498671),(921,3318049),(922,6510305367),(924,3219749),(925,3252517),(926,8523368657784918974599),(928,3186983),(930,3252519),(931,12953575596),(932,628947897750361596845895303334),(933,224851805773830),(934,216057927548972),(935,213861052039244),(936,217707194990636),(937,216060075294796),(938,222105241501740),(939,224854020571180),(943,1819489987813892140),(944,508960090515578897),(947,15089995133836673368108),(952,1130522268155822230),(954,572019281593229374),(955,3219781),(956,1040453574210543748),(957,69827377356839),(960,3187015),(962,3252551),(963,3318087),(964,1148530067917422737),(965,220458121805900),(966,222657145061452),(967,217709342736460),(968,218259904036963),(969,224307217989731),(970,222108194734179),(971,1153045214363582677),(976,1040457421293019176),(977,3318109),(979,9335151512112028197038),(981,3318111),(982,9445872508950864920789),(985,122106193817057960447385617),(986,2535581006341135234067634657280044),(987,486445941139210281),(991,69823399006939383589814312),(994,76473561182726933536538816),(996,15301681193),(997,981903480318443653),(998,2213816478620012675078),(1003,1040437629076840593),(1005,73752592536779443454288006),(1010,68722832547881),(1011,9003056068993060839629),(1014,833201119059836952),(1018,15053106167432971141196),(1025,604187283280763150677002821838),(1026,1099002018432221337),(1027,7969952807728494854278),(1028,73753035317191153525227561),(1031,38386936975519726260879436),(1032,139102583701558),(1033,2535581007851886648673508796809222),(1034,869295895434543257),(1036,4685981960860659458085),(1066,963886881375584320),(1083,508963937866588197),(1085,37480722248663321169739820),(1092,56631359103055),(1094,69827377741886),(1095,252566064180143229947730870276),(1096,46733271162905),(1098,9335097462319832735908),(1100,4169459613798752854093),(1102,4026982420),(1103,8560329682882506645654),(1105,5963711797205984335449634703056900),(1106,507959),(1110,69827377725500),(1111,33854018585804027250196524),(1112,10268893316),(1113,4169459613798484156433),(1116,3542202753600629358668),(1121,119307280056404),(1123,119307280056406),(1124,1148519072331514006),(1127,1139543212379906212),(1128,69827377872990),(1129,3691282452),(1130,1108009217821393049),(1131,69827377872958),(1135,4612172464368527089705),(1138,37782068084199508924489749),(1140,3320765255823988736044),(1141,7932969250889076621465),(1142,1148550409083887656),(1143,4021822604766240997454),(1145,572025876515315753),(1149,9445872510600199151790),(1150,572025878663045185),(1151,8560320643241886785601),(1153,309518863433985402392478580756),(1155,72846340790326953545629736),(1157,2515258979331090100191407926362156),(1159,140200551833772),(1161,468430992873914404),(1163,2292184663456304618860934349520912),(1164,123709488152729),(1165,69825498669118),(1168,69826370822199),(1169,534855082268683806469490794558),(1170,98531513050719486512644174),(1172,100615582834820),(1173,127007486173270),(1176,10268876934),(1177,508942496047505425),(1179,140203907358760),(1182,972895730905170073),(1183,1040451374381850710),(1185,4026982436),(1186,15053106176229332672544),(1188,69822679736361),(1189,16980336855),(1190,1040457422299242536),(1191,4161200166),(1192,572025878663061551),(1194,468429889805295654),(1195,508962287592480806),(1197,69827377856604),(1198,69823350890534),(1199,46731861630983),(1200,1098998720098902164),(1201,8855464076159572877366),(1203,9445818464106941382829),(1206,1842042070945308704),(1207,508960090515308561),(1208,113812205387923),(1210,131956697178221),(1213,122060489080982),(1214,8892402627796626964589),(1216,74355948497810652302508182),(1217,32946549349750620708782124),(1219,1144053409075953751),(1220,990898032773046412),(1221,46732935462937),(1222,105181232211864157782966348),(1224,68725651283988),(1225,2535548817783977116510075702542360),(1227,127004800630824),(1228,172883881487289813921330340642348712984601),(1230,1002769818758124531896023195669),(1232,46732599918617),(1233,33854018585813373099032620),(1234,8412652158497456267406),(1235,15436906601),(1237,106115154444328),(1239,68726724984883),(1241,38388006967750691788636218),(1242,314473646348514927369418973228),(1243,450598),(1244,4686031508153813434415),(1245,3320792278522472734724),(1246,563017031214735452),(1247,53332018733081),(1248,30238717452293),(1249,140204712927445),(1250,38388006967746843095203917),(1251,563005484933021737),(1252,1085481871016599694),(1253,1031445275444158597),(1254,14295687315),(1256,8523260544995784310824),(1257,72543814246061062355009672),(1258,936832844864536709),(1259,628938829810491185067301806141),(1262,68727664943149),(1263,21442154627079),(1264,1013422079700615318),(1265,1135039063399301268),(1266,8302025743849005637831),(1267,1067415241476603952),(1270,55529364185129),(1272,968380035039117478),(1273,572024230469492830),(1274,999917327058567313),(1278,79167588868105),(1280,495453140528439334),(1282,1144046262788087982),(1285,74357424381469331945603206),(1286,140753663172792),(1288,1153045214162247888),(1289,84122438541352),(1291,69219305198682468769243342),(1293,4612194982366663966756),(1296,8781474434586324025489),(1297,121504424476732),(1298,1031444175731146949),(1299,1148550411231920335),(1300,1153027619828457617),(1301,572025879736918108),(1303,2576145825548512420449066393706528),(1304,120957957406868),(1305,15435898921),(1307,8855473099851636269140),(1308,9076843046387410083975),(1309,968391030222299286),(1310,572025879736934494),(1313,140750441873463),(1315,8523364137141049639047),(1318,15101247573),(1320,455617248347862551842549194846),(1321,8523251546600273756292),(1322,1139548160047939757),(1324,563012082606612500),(1325,120957353230469),(1326,56631627399206),(1327,8389091348),(1329,792725353370058887),(1330,131951059410985),(1332,1139534415213011092),(1333,123709353918617),(1334,4686036006805034360880),(1336,37782621459495174577225732),(1337,16106987561),(1341,15301746793),(1342,1139548160517701811),(1345,5841613771736172951134364904988697),(1348,1148519072331514009),(1349,563012082606768169),(1350,563017030140936269),(1351,1139543209829449914),(1352,4612172464368527310884),(1353,508960089911697440),(1355,68725651243028),(1356,31131979875570177766735876),(1359,106115221553215),(1360,140203907358906),(1362,117108257235078),(1363,1837530776884428881),(1365,69826371133531),(1366,123315119582654135588864081),(1368,563012080190865449),(1370,1837521980522930254),(1371,4648863265240792809516),(1372,508942496047636512),(1373,71939646596753318401589398),(1375,37480722248671019093557292),(1376,123315119582646988293447712),(1377,4161200147),(1378,9999917124),(1379,106115288473640),(1381,139103053717710),(1382,572010485097603104),(1386,9335178527112722571438),(1387,549494684507324453),(1388,106115690905654),(1389,14831755284),(1390,4685972947613352853567),(1392,1148531717184864401),(1393,139105000063189),(1394,7932924208294592167999),(1395,34155991781788153232621605),(1396,69822679752751),(1397,30239925542919),(1402,1130524467044843668),(1404,9408911456361258533036),(1405,1153060607123554452),(1407,572025879736918076),(1408,9408924972111030304961),(1411,68725651243044),(1413,4648867771589467684908),(1415,15302434957),(1416,68723839262756),(1417,55531981676569),(1418,8389361723),(1420,508963389318750249),(1421,69827176046639),(1423,752176461297090601),(1424,3542180230654153293840),(1425,22542136057863),(1426,140203907358896),(1429,14832804046),(1431,1013431976446304464),(1433,950363987329343654),(1434,8523368657784918950023),(1437,118209782145156),(1439,8523409190180357587097),(1445,68723839180832),(1446,486445391383175204),(1447,15436669071),(1452,9445881516150522314959),(1453,468429892825489444),(1454,787368252881775604444546121774),(1455,549710667369923768267649646695),(1458,8523265061247782141992),(1462,418872699906048006),(1464,9003002018100078477460),(1465,314474551271816547086895530004),(1466,9335178533160573640852),(1469,1564727),(1470,549499084701319205),(1471,572024229395554336),(1472,7932924208294592192552),(1475,108312969494662),(1477,631425591586592153365460287678),(1478,4169459613796336549933),(1481,9261094287949012394078),(1482,959350843269783592),(1483,56631627382825),(1484,1010196855490247782702537982030),(1486,4686022496006152257583),(1487,314470925970241356379577516064),(1488,1148557009576927452),(1490,1139543211641413805),(1491,9076811514592278274198),(1492,68725584339004),(1494,21104030014091880470053096371689832492),(1496,140754468831445),(1497,106111194366006),(1499,12819292332),(1501,4685981958108189401125),(1503,9445818456959444795598),(1507,38388006891177951707627582),(1508,1824027674583752780),(1509,1783495277937418316),(1510,5704744965),(1513,3320792278522472734741),(1515,38385719310238285677346822),(1517,1427703210793713745),(1518,3984965149814424215629),(1520,65289078628653534790451345),(1523,8523395679932774531204),(1524,120960037585041),(1526,38388006895683750626705463),(1527,792713258406567976),(1528,8117504247267299786887),(1529,1067478470777938068),(1530,8449613206687674122437),(1533,4685941425712012869679),(1534,463906499438460975),(1535,56628540227591),(1536,255033179546539802133392408580),(1537,15101231191),(1538,292766964148019217),(1539,999917328870719671),(1540,68727664902209),(1542,123709890928846),(1543,14966907031),(1544,33853944789819433645621292),(1545,968375087236694163),(1546,27490542362629),(1547,38387453335714109019439118),(1548,140750441865369),(1549,108308808376361),(1553,36557765885245140945728684983646011436),(1554,7010591510958125006983),(1555,2576138397604274149631861108916228),(1556,4686036006805437251688),(1557,4169450606599229276177),(1558,508960090381033489),(1559,7969952807728494854184),(1563,572013781216280623),(1565,572025328839942191),(1566,3288702996),(1567,76473634920157584555679894),(1568,828746454143213701),(1569,100615448576132),(1570,12282159236),(1572,140204712829121),(1573,572019281391788079),(1574,6174711833),(1575,4612190474917672091703),(1577,8523368657785120546951),(1578,572019281996062765),(1580,52232909922324),(1582,563012082606809129),(1583,972878684850667665),(1585,8301994201055266644008),(1586,53330676228116),(1587,8188084279),(1588,2361467000100808409132),(1589,9445881521099398504670),(1592,113812205420694),(1593,3837138962656105013255),(1594,1148550411231813822),(1595,8449622214436684669076),(1596,8117540287059971874949),(1597,8188084243),(1599,1013427027100229785),(1602,1031443076219510932),(1605,9113790571682171748500),(1606,9076770979996205965462),(1607,9445872513900345073837),(1609,436884902143926289),(1610,4686035998007800373303),(1611,9408924972111030304974),(1612,9076798002144061571207),(1613,8191327264457945718919),(1614,562996687028019225),(1615,5152341178370962201361577613508743),(1616,9076838537839242788999),(1618,7449534511),(1619,2535581002712844984566122597883908),(1620,508960090515251217),(1622,9076798001593970188423),(1623,139102651064473),(1624,106115221553324),(1625,972894627769155719),(1626,508950742049349673),(1628,1130525566757953671),(1629,40878466961410821040019089665035985094),(1630,572025879736934462),(1632,21460573363691889757585447),(1633,436871705521192977),(1634,8523409192930747539609),(1635,8302007728900203028615),(1636,32989040222253),(1637,8449599695888791535749),(1639,9003024536647971258516),(1640,571992890830938160),(1641,16979255380),(1642,73753182904656193364074521),(1644,8523358263),(1645,4685981958661636489263),(1646,4169459613797343305769),(1647,68723839221796),(1650,4685909879623900274705),(1651,10773348923201055662101),(1652,70126146975193350708174888),(1656,7969952775290217078825),(1659,1108005919353659542),(1660,7969862718693315764264),(1661,968387732090044561),(1664,7932955736241568268438),(1665,8486502191785355755670),(1669,7969880750134456926341),(1670,727940178934492593807220351012),(1672,30829748465705265861550086),(1674,563003284097843225),(1675,88255274405886844972728324),(1676,1144046262788145329),(1679,1837528577726980174),(1681,55528558764070),(1682,727940178971584252433408524294),(1685,1139543212715376833),(1687,855785096552431769),(1689,1139534415010627648),(1691,16980295893),(1694,10201301077),(1698,68725651161133),(1699,999899734134145166),(1701,47832447205383),(1702,8523620439),(1707,139104395829441),(1708,626473226744648405331644784657),(1711,572025879535558743),(1712,68725986992148),(1716,999903583162998919),(1722,1153045214430691535),(1723,69825565777970),(1726,137451705688247),(1728,436884902009765913),(1730,972895729361297556),(1733,1139532215988297893),(1737,125357547167876),(1738,990910679573217428),(1743,139104396026081),(1749,6912663593),(1751,55528692809733),(1752,3837386660635610390535),(1760,139103322218702),(1763,31133160660864922755940356),(1766,1139534415213011077),(1767,4685981960860726730799),(1768,3691298835),(1771,16107995241),(1772,120957957210257),(1773,572024230469156911),(1777,1139548161054703841),(1779,1153054010859307213),(1781,508963937866604583),(1782,1139534415213011140),(1784,1153060608197492910),(1786,1040455223477985427),(1791,38386900045993434027507756),(1796,30829305680793252013326340),(1802,885524789128048197636),(1803,1475820599486753849348),(1808,16980353230),(1809,1819524076835577921),(1810,495453140528029734),(1811,69825901027375),(1812,999917878961954963),(1813,55528692981780),(1816,7933050317332106633369),(1821,4686022496006420889679),(1822,55529699688493),(1824,1783478785128718412),(1832,1153060609606852813),(1834,56629010030633),(1835,9335137992517187502287),(1837,37783101318059662709833774),(1840,1787996129121304626),(1841,7896134314484615553175),(1848,968375085223280776),(1852,3800258986957171122180),(1854,6912925703),(1859,572013781887410217),(1862,34156250045217882449068076),(1864,69827377856572),(1865,162179173105668),(1866,968380035106267302),(1867,5704810521),(1868,34156176249234388490338350),(1869,1040455223410622617),(1872,255033179546539802133392465941),(1873,8389091364),(1874,572024229798355023),(1875,123709488275664),(1878,69826370871355),(1880,3542193746401240424526),(1881,3837206520499544596488),(1883,490945691066671136),(1884,508942496182009897),(1887,8389492795),(1891,13221142548),(1896,46731727372293),(1898,30829748429675369062522886),(1901,1010196855158192875277879296077),(1902,1819524072808636460),(1905,292768064666411025),(1910,120959500714117),(1911,554003234286264358),(1912,4685981958661636603942),(1913,4575080794195117850668),(1914,468430992672546863),(1917,37782363340203724858834988),(1919,22541666254855),(1920,98531291680774605307772969),(1921,508963938873499696),(1925,4648867770489754763308),(1926,712783),(1928,1040432131183337622),(1929,1842028878281981956),(1931,9445818456959310561485),(1932,53882311630898),(1934,69827377684559),(1938,563017030409134125),(1942,15101305038),(1943,88255274473444137918169092),(1952,549500184347164711),(1954,72846340961463739788607638),(1963,4575080795294830805029),(1965,117661570228367),(1966,53332153114649),(1967,55529699647508),(1969,34154294447124747430969348),(1974,972878686863958152),(1978,8523265057949247438998),(1980,74356059178275094828253334),(1983,35737148137492),(1984,292756517445337105),(1986,1040432681274671254),(1988,15033426007),(1991,140750441619496),(1995,69825297096763),(1996,1148550411634647238),(2004,1153060608197492909),(2006,16980353120),(2010,84122438606985),(2012,8707854109071898083473),(2016,139103053758670),(2021,59380406231060),(2023,1130507972356915350),(2024,4169459613796068098093),(2033,553978492522602516),(2036,1022421581367271574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2505799 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d63638fe30d99 0x213a060c0571ce1 0x6d4498415d800a 0xb9c33f80bd027a) (w 0x24c42228354827b 0x4f41a6806d1426 0x1407f881d0226 0x1fcc1ab80550b26)) (q (w 0x4140b8882e80db 0x26fc03687f3103a 0x44e0db8e9480db 0x26aa09ec2e30b86) (w 0x2074417813d0526 0x572036c05500da 0x58e036813d99b2 0x4e429d4171905e))) (q (q (w 0xa4413c87490416 0x2b1c0c78cb10e8e 0x1bdc52141938a86 0x2b1c33d80ff0326) (w 0x143f985c31bae 0x22920c9c5930a32 0x1fcc56381ef953e 0x2b1c1b7421b8526)) (q (w 0x5c410d81928487 0xbd202ac06d00aa 0xa844d080df1ac2 0x1b40b180551122) (w 0x14444fa40559082 0x21c53181c480db 0x3de416e833b06d6 0x27520b1c6691fd2)))) (q (q (q (w 0x65404e85111006 0x19bc7d48df113ea 0x18d42b0855f1b16 0x17ac2e28cdd0b72) (w 0x2074425884904da 0x15433785b50fe6 0x146400283570df6 0x59c6478bb682e3)) (q (w 0xef42888c07169e 0x1ffc41481051296 0x198472886670cde 0x4d428881a88327) (w 0x21244a585eb077a 0x14f47288193103a 0x1540b886610cce 0x146400283570df6))) (q (q (w 0x25b4560884a826b 0x15409a816d159a 0x2b145f4413582ba 0x20241bd839109be) (w 0x28a462081630cde 0x58e33f810505ca 0x177c4a5806d0779 0x18d4312406d8bba)) (q (w 0x33520b8c84b14ca 0xcf4133806d0a7a 0x58c3f9848f0222 0x212c42485eb02e2) (w 0x19bc09a882f103a 0x57402a85b50a32 0x123c5af4135909a 0x17ac19e8c1909c2))))) (q (q (q (q (w 0x20744258849147a 0x1a6c47e86f7105e 0x1428c815d026a 0x58e1798ef2826b) (w 0xaec06d82f31531 0xe0c5008e791c56 0x211c2f5818118aa 0x4d4427884b1092)) (q (w 0x30a06dc00500aa 0x200c6ec808900f2 0x32347888583077a 0x19943b88fcf166a) (w 0x9fc35d836d0cc6 0x150c33d806d0516 0x1e619e894b0cde 0x1e2061c6630d69))) (q (q (w 0x1b14459407995b6 0x11fa09ac7611926 0x388428883a30186 0x4d43ee806d0f8a) (w 0x1464002882f0df6 0x30e337884b0cf6 0x2b540ee81490181 0x81c33281970a76)) (q (w 0x3dd429882d714ca 0x30c172833d0fae 0x1e406140c1820a 0x37c66187dd0222) (w 0x146406087f3091e 0x3064304407980aa 0x1bdc42688fd105e 0x1464002881d00f2)))) (q (q (q (w 0xa03cc15d01b6 0x18c70a87130eee 0xa0c0b6814a8007 0x4d40ef80390006) (w 0xe0c0c0826d12ae 0x17a40cb8aba8007 0x2ac137817112aa 0x1f5c3ee40639096)) (q (w 0x18e08282e500c6 0x3bcc18b8bdb1739 0x12a42df86490546 0x31347e589a10582) (w 0x20bc03187f301be 0x211c1f981810006 0x1e42db881d1096 0xe06d805502ba))) (q (q (w 0x27c4e485111a8d 0x301a031c1110856 0x13841a681c500a6 0x19945c982db05ba) (w 0x2ad2029c67f0cc6 0x1e6275851d12da 0x10c45f480691261 0x252c03183bd0112)) (q (w 0x149c20a815480d3 0x3b1c1f240ab82de 0xef43f9808901be 0x2ac3ee806300d2) (w 0x29c41780791296 0x129c25884a9109a 0x1e6002884f0c32 0x25b4294841b0769)))))) (q (q (q (q (q (w 0x2ae27284eb02de 0x252c0318fc100d1 0x5bc055852480d3 0x23f442680690fba) (w 0x1a603c8005109e 0x1a441782e5051d 0x34f402a8003103a 0xc02a881d00f2)) (q (w 0x2dfc72a81c68007 0x5cc046868b064a 0x12bc25484b10542 0x14440b340699292) (w 0x27407f8be9077a 0x388203cc94b1bb2 0x1e607f807919f6 0x2361de84e112f5))) (q (q (w 0x17ac2f88e99038d 0x1f740b88c2b0d82 0x37c3f9807914ca 0xc64192817301aa) (w 0x12c442684a90542 0x25242578cd91096 0x1a204ec005109e 0x27445240698b1e)) (q (w 0x17443db8846813b 0x113404e8d2b0b72 0x213466c882f00d2 0x1442784a70962) (w 0x18d456e817080d3 0x2f247788e60813b 0x1d442e08683137a 0xfc4ad847111ca)))) (q (q (q (w 0x27403c884d115a 0x114406a80df0fe6 0x212c1508319064a 0x14427894900d2) (w 0x4e46384079914a 0x252c6ab8a8f077a 0x2741f6884c813b 0x114406f87f301fe)) (q (w 0x1e466c882f0632 0x2294002884f00d2 0xafa001c0550006 0x2dca034c2bd1eae) (w 0xc420407994be 0x2ae3328a7c813b 0x273414a806302ad 0x3062d5856080c7))) (q (q (w 0x2fd2061cbb71301 0x174466a40db8a22 0x11da09ac5430b52 0x8a205fc3fd017e) (w 0x4dc0b0800f005a 0x81c6ec815117de 0xef2016c087050e 0x1bbc2808de71cae)) (q (w 0x289c3748bbe810f 0x2e9c32c84a48273 0x28e403b41498886 0x2e943a3828080ef) (w 0xd1c665800e8297 0x3c7768b7082a3 0xb8c0524155868e 0x6c452a820a814b))))) (q (q (q (q (w 0x14c416b86650556 0x5be171833d0222 0x7f4011802716e1 0x6c42d880c30156) (w 0x29416b80af036e 0x19c419e81110a62 0x12fc0a840238cfe 0x3a013c5ab0a86)) (q (w 0x19ec65080a5929a 0x19ec65040af887a 0x13dc27e8a168187 0x44e171811282e7) (w 0xe8c0078d1919d1 0x91c25f8c130b12 0x16ac33f8543036e 0x121437a862e8327))) (q (q (w 0x6a62428cc4832b 0xc9c11b8deb182d 0xb8c0b780228363 0x19fc10089aa8047) (w 0xc543a8416f85c6 0x9ec47d41c5861a 0x27d4288815703fb 0x1374338894b005a)) (q (w 0x19c44a58062805b 0x55e1ea80aa80c7 0x2e404f8b2b1311 0xe8c0a1409f866e) (w 0x19ac0258d008173 0x27d2025cb4f180e 0x12c0b341438a02 0x4ac5ca8d848097)))) (q (q (q (w 0x3bc116416781fe 0x342c0c8856481df 0x38a400786550cce 0x19fc27e8c9b191a) (w 0x8061738485020a 0x284a050c2e70141 0x4ae095812701ca 0x32ea10dc485198d)) (q (w 0x8a633d83a309fa 0xa84561813b1801 0x8de088804a845b 0x246450884210945) (w 0x2f2455389c4848b 0x1064746424789ca 0x158c2dc86270c46 0x9262ce817902f6))) (q (q (w 0x159a127c99d0f29 0x3c4f1838f14b6 0x3bfc3e64251868e 0x22341f18c6884ab) (w 0xa84785425b89da 0x986328846084bf 0x3062a186730181 0x16ac2c442678b72)) (q (w 0x3002134c543036e 0x5ac02c426f98f6 0x9de1c7845c80b3 0x4e626881e90271) (w 0x1a0c45688ef0d49 0x9f60db8f4484f7 0x9fe1b18c051db9 0xa0628b84071eb5))))))) (q (q (q (q (q (q (w 0x22143ca130245 0x26339838f1916 0x2440484c91449 0x2dd2004c5430ce6) (w 0x54c4a6802b15ea 0x112459585048513 0x89405e428b964a 0x19f42d681b705ba)) (q (w 0x273414340bd85ce 0x89607682e701fa 0x201a146c4dd1bb1 0x5f4092428f99f2) (w 0x1cac5ca8f6c82fb 0x284a14ac48705ce 0x10fc22d40f781ee 0x24a41ec806e854f))) (q (q (w 0x102c4d2802f0ce6 0x29ac2438b2f076e 0x6d431c42a981da 0x212158c9cd001e) (w 0xac4148830302c2 0x3d744394085939a 0x147423342b190ba 0xb1e2b48a908587)) (q (w 0x1f3216dcc9d0439 0x259c48742df8bf6 0x3d2174cc750c0e 0x99c74842ed81da) (w 0x2a40df815084cf 0x63c26e8a31092e 0x19ec26485430b56 0xbde76a89b6837f)))) (q (q (q (w 0x6c2180c2891b25 0x1e320d8c2a1194a 0x1d5425984ab1c76 0x1a0c1868a2b0b76) (w 0xc1e19288a48607 0x35c60082171031 0xa844a182bd0032 0x8461088fd0842f)) (q (w 0x1cda123c2471479 0x1b1a189c18b0766 0x9a2193c5f109d6 0x2734016432b8cfa) (w 0x65c32982d4805b 0x44452882d709c2 0xb562f5833d0a62 0x217216bc66b009d))) (q (q (w 0x55c4f8432d8006 0x274c044804717e2 0x5542888097077a 0x19c419e809f0096) (w 0x2734088894b09ba 0xcf4055804e8097 0x22626e84cd00da 0x55e12c8eb31bb5)) (q (w 0x212025c56b0095 0x124c43f408585c6 0xce60028d36866f 0x116422b82d7068d) (w 0xd1c32b804e85af 0x20ca027c45905ae 0xb5e00288671892 0x2c546a28b0b1149))))) (q (q (q (q (w 0x2894027433b8542 0x32c1de404f9656 0x150c2d581650fce 0x2e466a433f8cde) (w 0x19bc2a185ab0f42 0x29a462983468173 0xd0e31688328683 0x3e1416e866514a9)) (q (w 0x5bc41342dd8cfa 0x30f45dd82c08697 0xd56699885a869f 0xd6635e85770581) (w 0xd7e2bc8cc10af5 0xd3a1a1c34310cd 0xd521a7c5eb0422 0x5ca1b5c34314d2))) (q (q (w 0x18dc382436d89a2 0xaac35643718e8a 0xb8c19e82d906de 0x18543978c688557) (w 0x2d21beca5f197a 0x26bc15e40b58dda 0xd446b484cc8707 0xd021c3c4d10a0e)) (q (w 0x268c46b43418902 0x11fa1c5cc69111a 0xb7466a86630b06 0x135c036866f14aa) (w 0x50c2a185010cf6 0x3b741e6899c85bb 0x1f445682eb1d22 0x2cec61f42eb8622)))) (q (q (q (w 0x2bea1c8c67f1b9a 0x1bc426e8bb117e6 0x252c0434395919e 0x22040028862810f) (w 0x21cc00188688733 0x20b21d2c01b10ba 0x291a1d6c821000a 0x7d401284bf0cd2)) (q (w 0x16b414982e3120e 0x252c0334025836e 0x7d62b9805480cf 0xc209ac66f0269) (w 0x1443343b38dde 0xc42b43b7910e 0xc542e48e908777 0x218c1a588388783))) (q (q (w 0x36c06184468697 0x19cc59580d11012 0x10f413185430b52 0x2c6c3bd81dc8793) (w 0x1bd426043d58d06 0x23bc58a43db905e 0x84c41143e59d7e 0x21ac4a68c4487db)) (q (w 0x6dc1068f251e8a 0x21b44298edd0b5a 0xf3403e8213133a 0x1a0c6048311115a) (w 0x20ca1f6ccd907da 0x21a21f8c83f000a 0x4be2d6812f004a 0xfce42f800510e5)))))) (q (q (q (q (q (w 0x5d209cc5070271 0x4244b8416182c2 0x1c4264800f077a 0x3a82035c1f700d6) (w 0xc2415940718542 0x5d6408882a8213 0x7de18a852f0705 0x85644e821511a5)) (q (w 0x3c433084bf001d 0x17644e6806715c6 0x1e9a033c11104fa 0x1744302829b098e) (w 0x19ec2d682630a86 0xace37880310ce2 0xfee1878cc919a1 0x1a0c58d877b1a45))) (q (q (w 0x3c1a68c2487ff 0x273426e80d115aa 0xb2417481c2869b 0x1ba464b85a9084e) (w 0x250c673889c8387 0x31a4174cef30593 0x9cc3138aa71236 0x1d5443d8bc91952)) (q (w 0x1cec3a6875b0eae 0x347c61644098ea2 0x102e48b86cd0c42 0x9a4206c11310c1) (w 0x17a4134c81d0cfa 0x31a41a5840b082b 0xebc20c8ef30592 0x1d5c3a8873b0812)))) (q (q (q (w 0x102e08b80428813 0xaec15e80190625 0xd2a189c68b0546 0xc1c1898163082a) (w 0x1cec17443138812 0x67443c42e98ea2 0x1a245ae440990d6 0x188c139841711d2)) (q (w 0x1da43ad887b0c42 0x13c436644158e9a 0x674436441b8652 0x2074204832b10fe) (w 0xebc1d8841a8843 0xba421085e9082a 0x1d5c3a687af0ed2 0xdac42242e98626))) (q (q (w 0xaf430580d506d7 0x10842f482f30d7a 0xc4c17482a3060e 0x188c20c8abe85d3) (w 0x2ba40d8868909d6 0x78e2f9814503c6 0x281440e87a10819 0x18640f1834b04d2)) (q (w 0x78e174822b0d7e 0x188c78183c51171 0x6c62f98ae90362 0x281440e87a10811) (w 0x1b340d884210c26 0x78c4dc8c3b0d12 0x1864174822b0be6 0xbd444e41e38d7e))))) (q (q (q (q (w 0x189a134c2a111a6 0x189a174ce99154e 0x148424d42f396fa 0x32a413982e905e6) (w 0x1d5c2f886c50d82 0x2ab2189c74d0eb6 0x16444c89171792 0x26dc01c811d0626)) (q (w 0x3bcc39489430262 0xc943ab875505ee 0xa8413480d7114a 0x9cc1e38c2c8627) (w 0x23a474c82e90aaa 0xec63a6875b0eae 0xec4194c3291235 0x3bcc3b482bd0c96))) (q (q (w 0x9cc17943b18e9a 0x1d6408c816b0a3e 0x42a179c2bf0e9e 0x47c02b881d05c6) (w 0x20456b83ce8217 0x1474139875b0e2e 0x189c129810b02d6 0x246c17984190b7a)) (q (w 0x1a41a58f9702f2 0x1a2c6d782bd057e 0x78c18983b10546 0x16413940698be2) (w 0x1d343ad875705d2 0x1d3438587690652 0xae417f40818eaa 0x1c9c30d81330ab6)))) (q (q (q (w 0xa8c3c589bb0466 0x213401188408217 0x129c40e865b0267 0x186408584190a52) (w 0xe7404980428217 0x1c1438d80938356 0x1e3c3a987450f0a 0x1d043c080928357)) (q (w 0x1d6c3ac87030e32 0x24e2de862704e6 0x45c0b5851f0356 0x1a2c06f86cb0216) (w 0x37406b80810696 0x78c18985f100d2 0x6ac20c80928217 0x1b1465480a3022e))) (q (q (w 0x37406b80df0216 0x78c18985f100d2 0x24ac09983aa8127 0x19f45b2859100a2) (w 0x3c6429e881d036e 0xc6417d849b094e 0xd2c04984e51236 0x35c04082a30d16)) (q (w 0x17c403480df01ba 0x78c18986190bd2 0xa8c19383b080a3 0x188a034c2bd0c92) (w 0x193461682730a96 0x13945e484bd0eba 0xa8c34582bb0d8e 0x37406f88990102)))))))) (q (q (q (q (q (q (q (w 0x1a60b1806901ae 0xc9c65482fd122d 0x1a427584130eea 0x1460f1831300a2) (w 0x1934056854d079d 0x23a474c841d0c4e 0x17c436286c10936 0x23a474c837680d3)) (q (w 0x188405886228103 0x2066bb80808127 0x105c1fc84c50c99 0x104049854b0102) (w 0xe408e817700d2 0x12e409889b7007a 0x1e9439487331286 0x1d5c3aa82f71de6))) (q (q (w 0x37c06b88a5064a 0xaaa01ec2a104d2 0x2df415d40418cfa 0x20632582b680d3) (w 0x217a049c36b1099 0xf45d940ad8686 0x214a01ec05103c6 0x37c049405186aa)) (q (w 0xc5c15e409381aa 0x246c3c686490eca 0x2c610187751bb6 0x2a9a085c51f0231) (w 0x192434482bd0ece 0x8bc312810b0d8e 0x17cc44c82030162 0xe401b823e8163)))) (q (q (q (w 0xde119861f023a 0x37ac31282310085 0xe7401b81170a3e 0x15543de874b0f0a) (w 0x191c3c683b50f1e 0x376c48d86cd17a6 0x37c2f988990eea 0x1b0c20580a2806f)) (q (w 0x20418b839d00d2 0x2f4c3b2874b0f0a 0x37c3c683b50f1e 0x188c31284131556) (w 0xdc11a823b045e 0x17cc10188990162 0x2b2c011881c806f 0x154c22980510c16))) (q (q (w 0x18641f383eb0c42 0x2f743104023815a 0x8c45c40438b7a 0x10c04981e3057e) (w 0x191c34486cd0362 0xdc4dc8c3b0c92 0x8e0f1803d0be6 0x186442782d7011d)) (q (w 0x2e7a011c82f0046 0xde138896f083e 0x212401ec32b108d 0x1f72021c5e9103a) (w 0x2134420881d005a 0x1a63448aa6805b 0x21ec27c8aad0c41 0x1882040cead0eae))))) (q (q (q (q (w 0x10c04084191d6e 0x1f64146881e8087 0x2060db81b31056 0x137414681fd1441) (w 0x208443387e10ce2 0x2124040802d10a2 0x1a429340818bd2 0x22643ab84f90d8e)) (q (w 0x37c02180811d5a 0x1bec01b811901aa 0x186428c816d0026 0x2072021c6bf06ae) (w 0xd04422403d807a 0x2064208069903a 0xb02049c60b1086 0x1b2c1ad835d15ce))) (q (q (w 0x1e3421186450d12 0x24c74b8b1309ea 0x17c408c8169007a 0x15b201ec8490bd2) (w 0x316427883af07d6 0x12ec22840a38126 0x24c58984f518b2 0xf408c80750146)) (q (w 0x1e6c3d287af19b2 0x212408487570eaa 0x24c424403d8086 0xf466c80df0086) (w 0x1f841a98dd8807b 0x19c4021cd5909ba 0x213c04780050d1e 0x18640b6811901aa)))) (q (q (q (w 0x144e1885e80eb 0x186403a884f011e 0x48442740758732 0xd5c63280930896) (w 0xf403a83b68127 0x270c021885e807b 0x23c002868f0ce2 0x376a021c0d5109e)) (q (w 0xc8c3128f031332 0x9746e785f31896 0x24c18f88a480eb 0x1d41cc83b70086) (w 0x8e30c8023007a 0x250c0bc8395105d 0x22941928ef3007b 0x212c424826901aa))) (q (q (w 0xc5c01e40438046 0x80c0d180070ec6 0x35406e80d70086 0x8c424884b04d2) (w 0x20bc012881c800f 0x20cc0538820807b 0x212c003803d0087 0x213442080231092)) (q (w 0x23e06f8268800f 0x23c22580030085 0x20f4012882a8087 0x1c047804310ce) (w 0x1e011884b1092 0x262a012c3b91089 0x94028889105ea 0x209a012c84d0542)))))) (q (q (q (q (q (w 0xf443f8839014e 0x212c00380ad004a 0x57442140078046 0x19a003c007004b) (w 0x15440e8997053a 0x210c01ec5ad109a 0x4e009884b1092 0x21344228fad010d)) (q (w 0x8c00988431096 0x144424007800e 0x1c012401390ca 0x2bc1d48c9e800f) (w 0x150c26e849702aa 0x164c02a8a7b0ce2 0x213430c867b000a 0x20bc0fa884c8047))) (q (q (w 0x212400380231096 0x20744e680268047 0x13744258cd914f6 0x33644268055007a) (w 0x8e42480070046 0x1cec00780111e5d 0x1a643a8813f053e 0x2e411584f70d22)) (q (w 0x12fc3a480df0276 0x336440e89970102 0x168453d85430cde 0x19ec00285930c32) (w 0x211436b882f1f5a 0x44043884a8023 0x8c42688451f5a 0x1442780071092)))) (q (q (q (w 0x196c19b40079086 0x1e00384630023 0x52c0a981bf0601 0x19c426e882f08be) (w 0x37c42083fb087a 0x14427821501aa 0x2074089882e8047 0x1364346800e804f)) (q (w 0xef432b82ad00aa 0x252c2888d01108a 0x27d40888bb70286 0xc3c60287dd0372) (w 0x265c40e820d004e 0x213400388490046 0x73408d40078022 0x9e4698023936e))) (q (q (w 0x5541c980db0185 0x2dc424b802b07ba 0x9c06a84dd02a6 0x26da015c43d0ce2) (w 0x2104001898b039e 0x20bc05d88450056 0x213c66c80071092 0x19a425f402b800a)) (q (w 0x13342db81c10e3a 0x137430c833d0112 0x29c66187dd007b 0x10e40e819d108a) (w 0xea40e0815b0185 0xf40aa814f00f6 0x19c421e8111139a 0x1c02180d509ba))))) (q (q (q (q (w 0xac40e80a71092 0x29c42285a7013a 0xac40e8007033a 0xa344fe811c807b) (w 0x3e141038c6501aa 0x2074034816d0222 0x1f2409a8a728087 0x255c6398d1080a3)) (q (w 0x211c13680750302 0x44404382dd1096 0x1f7409d8463103a 0x3eb402880df1f02) (w 0x21040288003108a 0xf4178882f0086 0xf6424802b000e 0x192415183271215))) (q (q (w 0xf442740518582 0x17c749403d800a 0x169c0ef8d0d18e6 0x19e0bd81ff04ca) (w 0x20bc7bf80430445 0x207403380a705e2 0x1c424817b0506 0x1e426803d0056)) (q (w 0x37c15f80511899 0x1e00380108057 0x248410b821102c5 0x461508bfb0bd6) (w 0x81400885731095 0xb52008c56b105e 0x4440e80a705c6 0x1540028205109e)))) (q (q (q (w 0x1c2b58843105e 0x4410e8cd28023 0x186428c804a8023 0x1864417881d02e2) (w 0x446d5859f0bd6 0x29c40e403d800e 0x446d5803d105e 0x210c19c884f000e)) (q (w 0x31c15e403d802e 0x2a4c08f864b03aa 0x37c2f5859f145e 0x31a021c17f0302) (w 0x58c12c8cdb0832 0x27ca025c5eb0b3e 0xaf422886490a3a 0x6040bf80430096))) (q (q (w 0x214406f834f0056 0x272015cd4d0b3e 0x1c008803d0b3e 0x125401580a68087) (w 0x36ac021885502ea 0x442cf803d0036 0xdc0164011800e 0x146430c859b0df6)) (q (w 0x4f4002816d06ae 0xae22580070022 0x332c06d8cad001d 0x9fa016c43d144a) (w 0x1004489870b0572 0x1f741bd802d108e 0x41c031894b16e2 0x2074425867f09ba))))))) (q (q (q (q (q (q (w 0x37406a843d0ce2 0x4f40b68c6501ae 0xc1405584ce806f 0x1744068800f036a) (w 0x212c4d384dd139a 0x47c02b8593103a 0x3540168b70807b 0x13744a589cd007a)) (q (w 0xdc40e89a70cfe 0x19c409e816d0ad6 0x15400380110056 0x2102015c005109e) (w 0x34dc016c843043a 0xc24038402b8056 0xde1508bfd061e 0x250c107831b00e1))) (q (q (w 0x319401b836706c6 0xde1508bfd02da 0x179201ec01b0929 0xd32021c59f0506) (w 0x2074423811100a6 0x10c0c0809d0ad6 0x5b41ab82f10b3e 0xac00880071d0e)) (q (w 0x279c3e240438116 0xc3c1848ab7047a 0x21941368ab906ca 0x19c426e88691742) (w 0x57401e8037002e 0x167c0b683570a32 0x1c008802b0086 0x20bc36b88448023)))) (q (q (q (w 0xec4af8a5c8057 0x30ec279403d81be 0x10e2cf85f70336 0xe7a025ccd90055) (w 0x1461af8d250bea 0x1e1c00080150c96 0x4243a687430eaa 0xec4ef857c8003)) (q (w 0x192c152870b00c7 0x1c2439b80011e5e 0x46a000c1090eaa 0xa940c280631c2e) (w 0x5a415e82c10c96 0x60008557061e 0x1d0c3aa878700a1 0x12c00040518e9a))) (q (q (w 0x2102031c02b08c6 0x19e06a884514d2 0xe452e406380c6 0x3d7c028803b0236) (w 0x14fc01584630212 0x44025806300ce 0x1e143d4404b800e 0x15e41f7892509e2)) (q (w 0x1b2436686470d12 0x8b2031c5f70646 0xc841fd898b1da2 0x142033c0df00c6) (w 0x14fc01e80519ebe 0x37c09d80670002 0xac23180630096 0x142025c0070022))))) (q (q (q (q (w 0x210a028c53f0212 0xf4028406999a6 0x37c03380630002 0x12c04c8069001a) (w 0x600380110056 0x21144238d9f1095 0x42cd85970022 0xe444234001800e)) (q (w 0x37b2025c841103a 0x2114420804b1836 0x1aea025c02b1d0e 0x444337806d00a6) (w 0x20747d687dd108e 0x3a1c02580df1f02 0x1c2a028c56b0056 0x14fc0c1803d0506))) (q (q (w 0x3dfc3aa80510302 0x10c02580df0276 0x1a401ec02b0b3e 0xbc401e8099149a) (w 0x4401583570002 0x5740344001800e 0x4600d884e800f 0x600080070896)) (q (w 0x17dc0cd8eef0d8d 0x6000884c800f 0x212c2078b2b0999 0x46c01c89b68057) (w 0x256a01cca5f05ee 0x223448d89b3175a 0x1bdc1ba403d91ae 0x1afc28c869b0c32)))) (q (q (q (w 0xc643ee82910056 0xbdc01a88a500b2 0x210c424882f00aa 0x1a0c0a28307007e) (w 0x5bc40e402b8002 0xac021c843105e 0xae00082131a9a 0xf4c452404b804a)) (q (w 0x19d41554051859e 0x20bc4278997103a 0x1643a540539092 0x14402940598232) (w 0x2172028c02b0096 0xe9c13a40538036 0xb3c4e0831b01ae 0x5b45a58d150622))) (q (q (w 0x18fc1e8833480c7 0x25d45c586010b5a 0x213c060845904c2 0x16e434d8849091a) (w 0x3afc06a84a702f2 0x2adc52f8b151d46 0xc64117825300c6 0x5b468a8d811696)) (q (w 0x14c02883570622 0xac02584631eba 0x46a015c0010a32 0x211c6d78bff00ca) (w 0x464425816b0b5e 0x1d5c0388593048e 0x30dc38487110eaa 0x12e01f83070542)))))) (q (q (q (q (q (w 0x57a028c59b048d 0x43c5f78097028e 0x18e07480f1001e 0x53406681e500d5) (w 0xa4c1b780630992 0x235c7a0894e80c7 0x5ac3ee80630632 0x12c028884b0232)) (q (w 0x1d5c3aa88d302f2 0x210c417805500e2 0xfc1508c370d06 0xac0218025060e) (w 0x84c012404b8002 0x462025c0010096 0x139c28e84b301b2 0x69c39a84670676))) (q (q (w 0x1466a689b7034a 0x1f740b580591289 0x14c417881d010a 0x12c0288f5d1a9a) (w 0x1fd2028c0010056 0x389415e40598966 0x166c29086a11bd6 0x371a031c5ef14be)) (q (w 0x39f4234874b1db6 0x1cd406b80dd0b36 0x19e27383e880cb 0x213c4258937105d) (w 0x3c4c02c406b9a9a 0x19e03380d701ba 0x146025805100d5 0x297c58a816d00cd)))) (q (q (q (w 0x2d2c01b822f156e 0xc440b68d151b02 0xac0258d4d00a2 0x51401c402b8002) (w 0x10c01281f70d06 0xf6c42040378002 0x3652025c8430073 0x211421e848109a2)) (q (w 0x2112028c8431082 0x142033c84b0096 0xdc06a80df0056 0x30dc00a8a70806f) (w 0x540c540518542 0x192c3c182bf0e72 0x1a1401d8ef5073e 0x7dc028837d00f2))) (q (q (w 0x17ac61485bb197a 0x211201dc0250b36 0x1bd41ba40398072 0xc64422882f0526) (w 0x12b425a8bc700a3 0x212c421803908a2 0x309a01cc0250076 0x277402182a11c4e)) (q (w 0x35c06e86830bd6 0xdc000802b0072 0xe406f802500ce 0xde0158001006e) (w 0x20bc4cb80411039 0xee16780399092 0x20bc427838d1039 0x2072020c8451092))))) (q (q (q (q (w 0x10e422882f0122 0x212453d84970149 0xd472d895b094e 0x1c9417b84ef0166) (w 0xc9442084670d8a 0x1a0c4ee88a5028a 0xdc01d80df0072 0x352c70440398002)) (q (w 0xa8445289b7046a 0x35c06e80390082 0xe601580370076 0x212c02180511149) (w 0x9ba01cc02b0072 0x389c01f8325002a 0x1a0c15088a50aea 0x192c00a8d168077))) (q (q (w 0x1cec3a587571dea 0x16ec3c783b50376 0x277461483c31cfa 0x166c65e86af0bd6) (w 0x10a020c1e10d06 0x227201dc0410076 0xf92020c1f704be 0x1e9419784b7075e)) (q (w 0x37c381874b0ed2 0x69419d8f190082 0x22942ba89b7034e 0x165440e40418542) (w 0x104422882f109e 0x401b80390076 0x1d2c5cc40378056 0x37c5e683588073)))) (q (q (q (w 0x17043d18725096e 0x2bfc7488e2313ba 0xc4434185fb115a 0x20741c387dc8077) (w 0x14c1888933109e 0xee01d8845001a 0x223a020c59b02b1 0x17b47584051863e)) (q (w 0x1c45c688771e32 0x35c028859b0aea 0xc7c4db8015194e 0x229416d82cb0636) (w 0xc4401d82a11622 0x211c0c88c42802b 0x8341e0816104fa 0x27343d98edd0fba))) (q (q (w 0x21042d6807d133a 0x54424884b103a 0x22b474883cd19b2 0x263201dc00d0622) (w 0x4240fb87570f4a 0xf342fd800d0076 0xee18888ad1d22 0x26d2028c0df07d9)) (q (w 0x1440fb8dff1e3a 0x1a0c437807d063a 0x22b474883cd0bf6 0xee00a803b0622) (w 0x212442783311095 0xdc00a803b108a 0x9ea01dc0010056 0x3418881e10e4a))))))))) (q (q (q (q (q (q (q (q (w 0x4e44254051908a 0x19e0068053109e 0x5401d8051108a 0x5600080370056) (w 0x87c26485d7127d 0x140424087790cf6 0x35442188491082 0xb1201dc0df002a)) (q (w 0x14d422d86f9084e 0x120475384d1087a 0x1afc42188410a02 0xdc1ab80010d36) (w 0x37c01d856b01aa 0x211400a8025002a 0x17ec1ac403b8056 0xdfc22982c10aa6))) (q (q (w 0x1461888bcd03ee 0x2104296889d1039 0x5402883111086 0x211400080370076) (w 0x5600a80250056 0x210c00e852d1039 0x32f40d78a3c8057 0x19ec33f884905de)) (q (w 0x14cc00784111932 0x19cc4e5817307b2 0x212c5398cf1108e 0xac417804b09a2) (w 0x112c4218481087a 0x29b2015c001002a 0x240c77d85a704da 0x42416085fb0302)))) (q (q (q (w 0x37c4c884b503ee 0x17c427840378622 0x223446b87ab18b2 0x191201dcc690eaa) (w 0x17cc53688d10786 0x10c2d3803b04b2 0xee52f81f70d06 0xec06f80231315)) (q (w 0xac42080df006e 0x8e00080150a32 0xe7c152837d038d 0x13945e587850e0a) (w 0x17c02e88d10786 0xf463483d50be6 0x29642d38a5f03ee 0xc0a015c683064e))) (q (q (w 0x27742d38a8b0472 0x31a401e40378d06 0xf6183855c8077 0x2e5c5a6891b1305) (w 0x3a8c1c58c691d4a 0x1a0c0c083ff0782 0x2a406a80788087 0x142c44680071656)) (q (w 0x28cc11b84e10a22 0x10c42383c91092 0x20bc40e833d1096 0x204c01a8150800f) (w 0x2c5475f84a70956 0xc9c4ee85a70076 0x27c1ba40358d06 0x35c01a815713fa))))) (q (q (q (q (w 0xdc01586f7108e 0x273400386190b4e 0x1a6c40e8111067a 0x20bc42186830d7e) (w 0x9a003c8450426 0x1fa015c03f007a 0x8c422802b000e 0xb7a003c0150002)) (q (w 0x7dc48140238622 0x1c2c02f83708057 0x1d4465e879318f6 0x169c03c87550eae) (w 0x277477f802314be 0xf0c59040358d06 0x17cc5ce84ef00c2 0x96c01a83e302ae))) (q (q (w 0x169c77f8a5f0046 0x9ea011c68313ba 0x8a01ac7251e3a 0x96c0e8402394b2) (w 0xc3415a8b5b1c76 0x60411c85bb1456 0x3428c8c5d1516 0xde34189dd0b4e)) (q (w 0x10455c811705d5 0x3c6201dc5a70622 0xf942e086af049e 0x14641518b151d7e) (w 0xd201ecf1d001a 0xbbc35440358622 0x212c01a882f0122 0x54003800d0a32)))) (q (q (q (w 0x9c01140358002 0xae454140238a32 0x1cb43828e911646 0x169c38487511cb6) (w 0x37478e868313ba 0xe2020c03b01ae 0x1040ab85f300ba 0x169c01b803d04b6)) (q (w 0xec78e868313ba 0x2f5c15740378a32 0xdc15088a515d6 0xd401180dd01ae) (w 0x3e240008015000e 0xf1c1c24007800e 0x286c0e282c701ba 0x60411c85bb14b2))) (q (q (w 0x2772011c5a71516 0x9201ac7e50c92 0xf3404a4037800e 0xda01cc8df138e) (w 0x159a01dc00700ce 0xb041c181790b72 0x119c7868d1e807b 0xaf40fc82a50e1a)) (q (w 0x169c77f8383152e 0x942020c26d0622 0x232416c810d0cd2 0x10408b81dd032e) (w 0x207418c89cd0cf2 0x7455c8eb905e2 0x1a6c1ab831104da 0x134401188470c32)))))) (q (q (q (q (q (w 0x1c427800d00a6 0x5401b803b0b4e 0x2994312401d8002 0x2d4208842f0bd2) (w 0x7a400e882f0052 0x34029850709a2 0xec2d38619006e 0x76003884f002a)) (q (w 0xa618885a50071 0xe655086971af9 0x7a01dc01b0561 0xe4177401f8622) (w 0x20bc3758345141a 0x213c422884b003e 0x1c00e80150002 0xe61618b06803f))) (q (q (w 0x194161861d0d55 0xa6401a825904aa 0x2a5c03182548083 0x18aa021c299006a) (w 0x5fc01a85a70082 0x396a01cc2990072 0x1d5c02c86a30e6a 0xd4324864b1632)) (q (w 0x3d8c0ec40419112 0x294a025c5a70506 0x207414f838f139a 0x150c01382bd007a) (w 0x1a045118260804f 0xcd41de860d0dc2 0x19d401380d5190a 0x2c5401c402783d2)))) (q (q (q (w 0x10c06b81170586 0x211c14c80271092 0x20bc1a2844b0046 0x9dc00740278282) (w 0x145402686e1068e 0x7a42a1804f0c1a 0x2b8201cc9cd0cf2 0x9240078a25021a)) (q (w 0x7540bc80330e6a 0x7a408d82bf00ae 0x36c4025403d939a 0xf406b82b91532) (w 0x21242da8041182a 0xc3412f881d0072 0x20bc3ee8345004e 0xa640a0884702d6))) (q (q (w 0x213c422848d0046 0x7c30c85a7006a 0x118c00e803b0896 0x400a8007006e) (w 0x28442140018fe6 0x1e4d380011bae 0x10144328e630179 0x19f419587a103e2)) (q (w 0x80424540158002 0x1c00a886d10c6 0x1e00082e70b26 0x433e81f11085) (w 0x1c30c8a7b0b86 0x65421b882e800f 0x213c40e8dd70002 0x3c5c1de401d800a))))) (q (q (q (q (w 0x1bbc2d183e11b82 0x4242801d109a 0x211442180071bae 0x5e4133401d934e) (w 0x7e15083110576 0x8e0008ac71009 0x622013c24118d5 0x1cf4552800f18ee)) (q (w 0x25342ea843d0416 0x181413184850ce6 0x49201ac67b0a86 0x121407f8df51426) (w 0x2b1c74d40378002 0xee0008b3f0073 0xf64a6836d03ad 0x7ba020c0391075))) (q (q (w 0x10dc41a8ac70526 0xec1f9886f1046 0x10e00388430002 0x20f41db8cd91055) (w 0x401a80390766 0x18c466c883a806b 0xd400988291106 0x3cc35d40138002)) (q (w 0x5e43498943016e 0x63c467820b106a 0x181433785d10566 0x4c437882310e2) (w 0x150c421867b0086 0x7400385930002 0x10dc0ca88388027 0x168c122401d8002)))) (q (q (q (w 0x7443f86ef006b 0x218c43e8827090a 0x4009886d0732 0x7ac0954013800e) (w 0x303c44a8931024a 0x8a412583bd0752 0xcfc7d6801d8a66 0x10dc426866f02ca)) (q (w 0x213c33d85430b26 0x1864422881d000a 0x40c0ed40438002 0x2b1c025c12b01f2) (w 0x210c021882f009b 0x4c463800714f6 0x4c30c85c30002 0x4e07e80bc800f))) (q (q (w 0x2cfa021c6f50bc1 0x13e1ab80010142 0x201bc0d5006d 0x235400040518072) (w 0x13c028882e80bb 0x41738e9a809f 0xd5c02fcb3f00a3 0x13c02080618002)) (q (w 0x211442488430002 0x13e0e989288083 0x18e00082e70256 0x41ab805f1091) (w 0x17c00040659086 0x17e42180010072 0x3e40818c63001d 0x17cc3da812b146e))))))) (q (q (q (q (q (q (w 0x30a471d830d062a 0x2b1c24286191d22 0x18c443f85bb0d06 0x17c43a88390002) (w 0x210c020800700ca 0x3a003c845004a 0x16640f983a9031a 0x19a41268a13050a)) (q (w 0x2e044758c131eea 0x140db810501c2 0x2020c001158e 0x140c013405f81fe) (w 0x5401d4027884e 0x564248843000e 0xc6417381b71a5d 0x421b807d1042))) (q (q (w 0x398c44f403b90c6 0xcac3d087490c22 0x196173867d036e 0x7b2033c2e707ad) (w 0x6406085e7041a 0x35463b894302f2 0x151c34d8311113a 0xe02035c001090e)) (q (w 0x72036c5ab006e 0x19bc19f816509ae 0x1440f806d1056 0x14433d85ab090a) (w 0x3364000803d0a86 0x4543f6804a803b 0xb22025c001090a 0x15043c88737038a)))) (q (q (q (w 0x1a0c0a2803f18ce 0x1b6026800080a3 0x1592028c0510095 0x150c46981791d8e) (w 0x16ac41e80370cde 0x151c02883550096 0x210c00e8001007a 0xe400380150c32)) (q (w 0x1e42480011086 0xe64030804d07e1 0x44218485000e 0x24a405e4007908a) (w 0x4043ed40158002 0x6dc05e8b330dbe 0x129c40e800105ce 0xc4403e88ad0632))) (q (q (w 0x760008845090e 0x7401bc2951055 0x1c00b8001108a 0x7414a8828803b) (w 0x134a00ec001108a 0x118c00e88590026 0x1c0008845001a 0x1fb402780bc8027)) (q (w 0x44228487022a 0x74021881a803b 0x20ea00ec001108a 0x211400e882901ce) (w 0x3dc483401d8002 0x79c2d681b7017a 0x4c00e885909a6 0x4422800d08c6))))) (q (q (q (q (w 0x1bd42194013800e 0x400ec487105e 0x212c009884519b2 0x10dc4c3884c8073) (w 0xde201ec6bf000e 0x79c56382930dea 0x4c01c8859007a 0x4422800d08c6)) (q (w 0xa544b14013800e 0x442283111d22 0x211400b80370c32 0xde66c8001000e) (w 0xa3a01cc2950001 0xe440d8c631162 0x408a87ed090e 0x5146114039908a))) (q (q (w 0x1a0c2688a6b01da 0x20dc41e803f0c86 0xa8424386190666 0x2b1c176403d8002) (w 0x21142438017007a 0xe401b8001000e 0x2052009c013006e 0x4c4204037836e)) (q (w 0x4e0038845001a 0xe60008349109d 0x54a01ec0ed0001 0x134453580ed161e) (w 0x3400980530002 0x52009c007108a 0x3541534015929a 0x86401583fd0712)))) (q (q (q (w 0x30242dc83cd1162 0x1f425383190646 0x5d43418311115a 0x121c339854708c6) (w 0x5466c86190002 0x4c4a68007108a 0x150c2d58064802b 0x1e5c6ba829a8057)) (q (w 0x22b474884a70b72 0x121c23181750622 0x1afc00b86f90002 0x7c426404b86ae) (w 0x118c00a802b0096 0x4c00b85430b56 0x1afc0008007108a 0x19cc011882e802b))) (q (q (w 0x5600a88450026 0x213c37480270c75 0x19c015401f8b56 0x211400a801f103a) (w 0x400384630026 0x8c00f806a8047 0x21344228013002a 0x200ac007002e)) (q (w 0x8e458801f985e 0x121c00a882f158e 0x4c0008845129a 0x1c422800d1082) (w 0x318c01140139092 0x4143df8128802b 0x120c6298aa505ce 0x9e11280008047)))))) (q (q (q (q (q (w 0x21dc391402b903a 0x408a81868097 0x5c426804d8026 0x94015844b0ad6) (w 0x13c66c802a809f 0x1462d08642809f 0x210c029c48300d9 0x18602783f10002)) (q (w 0x19603080171099 0x19e39087451145 0x390419784b31629 0x22944db823508ce) (w 0xaf400c80670ed6 0xa8400081150576 0x13c41740198026 0x6418a825e80cf))) (q (q (w 0x15ac225804f00c2 0x2a2440d401980ca 0x643f6883f13a2 0x1860008115009e) (w 0x401c88ed1059 0x1bdc2ac881c8073 0x2b64121837304f2 0x42b580130a32)) (q (w 0x13c00c87ed0072 0x18400b8001022a 0x21a40c980408073 0xeb41f88209025e) (w 0x45400c87ed0072 0x1bda00cc04f0002 0xc641b783730526 0x13a435f8519111a)))) (q (q (q (w 0x6201cc001158e 0x1062b580131a9a 0x1862b58d4d0025 0x256c30180cb12f9) (w 0x19a424b84a71656 0x110409b80d30cbe 0x640398a131162 0x407682930b5a)) (q (w 0x19416881fa80cb 0xa4c2d68001158e 0x120c0b3406580ce 0x1bdc7c7800080d7) (w 0x15ac009851900ca 0x19c34d80190d7e 0x33c02988668033 0x19c00c80410002))) (q (q (w 0x22c409b828680cb 0x1374144814f0002 0x2b1c00c804110ce 0x14c033800101da) (w 0x6603280670002 0x8e41980231035 0x1fb401bc0371041 0x10400c8023022a)) (q (w 0x1fb40358001009e 0x40278019022a 0x213c64a882e8033 0xec41940238036) (w 0x6c01188690077 0xb400c856b0026 0x4c00c80550032 0x124407a40238ad6))))) (q (q (q (q (w 0x40118ac70256 0x15ac00985190912 0x15ac00980550032 0x18400840238032) (w 0x4401d80418032 0x64016856b0032 0x2b1c02080368023 0x15401180010022)) (q (w 0x462b580130032 0x4e008804d1071 0x1d5c3c680590b8d 0xc6c3af84e709c6) (w 0x264c71e88a508ce 0xa84000811517fa 0x21342258013105e 0x1440254013802e))) (q (q (w 0x14d420886e91096 0x121c22581150a66 0x141c00082cb0622 0x14d200ccb1109a2) (w 0x170c3748b59181a 0x20bc42785070032 0x213400084870022 0x4e0098845002e)) (q (w 0x2c2a00cc0111091 0x26dc11a84690a9e 0x6600c8357114a 0x119c4a1851b10ed) (w 0x212c00c8d45062a 0x442788ed0b86 0x5c42682a10022 0x121c00a40198026)))) (q (q (q (w 0x2b1c00c8015908a 0xac01280010026 0x20bc64a881c8027 0xf3440740198026) (w 0xc4474888ad111a 0x2074417844b0642 0x5c42680130032 0x4c01c80148033)) (q (w 0x400c8ac7002e 0x210c0138017109a 0x5660188448027 0x6641384371071) (w 0x44009809b109d 0x210c00980151a9a 0x1f6200ac15d0027 0xc2c07f80ed17c2))) (q (q (w 0x1a0c66c80191d4a 0x4441780010906 0x52011c013002a 0x20aa013c82f19b2) (w 0x40118027195e 0x193c66740238026 0x4241805d007a 0x8c0d68835087a)) (q (w 0x4a00ac0150026 0xd2011c01500aa 0x340c18c89230342 0x208c24280ff0a02) (w 0x440008cd91056 0x4c2318023000e 0x14045bd8d02800f 0x206c41a848501fe)))))))) (q (q (q (q (q (w 0x8c0088001000e 0x4c23180250026 0x140418c80be800f 0x12142538bc701fe) (w 0x208c4568ba9079a 0x33641888c09103e 0x4c23180110002 0x8c00a882f0d06)) (q (w 0xc640be4015800e 0x35445280ff0a02 0xfc41f982cb090a 0x8c0038015075a) (w 0x1e00984630002 0x402a8caf1099 0x367c42240158026 0x444d3884d0b86))) (q (q (w 0x235a00ac015000e 0x257400c83210ade 0x207400a80070022 0x4c002884f105e) (w 0x4c0358054800f 0x460008007158e 0x211200ac06d0025 0x4c0008015090a)) (q (w 0x7a003c0070022 0x41417380550906 0x460098001000e 0x400388c700c5) (w 0x1e00984630022 0x207c4188ce50fbd 0x207c74388308023 0x4e00383bb0006)))) (q (q (q (w 0x17c0e48a3b0001 0x201a009c013000e 0x3fc000843d0e7a 0x4c00381c90002) (w 0x4407f8c5e8027 0x72400080130006 0x3fc5f04011800e 0x227411380d50fd6)) (q (w 0xfc41d2843d13ae 0x118c0008011075a 0x20d2008c007000a 0x118c41183f319b2) (w 0x207c66c88308027 0x442418003065a 0xe00280010026 0x41450580451965))) (q (q (w 0x3a008c0010cfe 0x314c67b89cd0f96 0x41421e8c8d0022 0x274001867f0002) (w 0x120c04e4003908a 0x231c00180010023 0xe23180010006 0x121400381c91b09)) (q (w 0x2132009c0010006 0x4188802109ae 0xef421686f8802b 0x144f285350a66) (w 0x14040008919090a 0x1fa418c8ee28033 0x129c26a88ad13c2 0x19fc5d380070032))))) (q (q (q (q (w 0x448c8485020a 0x7c26b8020803f 0x38a4007806f002a 0x49448c85010092) (w 0xc2428013020a 0x2b941b0401f8002 0x9ac0ee8015032e 0x19ac007806f0fd6)) (q (w 0x140446a80491c52 0x49402b801f1232 0x1c009867f020a 0x40018485000a) (w 0xf7c6f18018800b 0x32e416283bd09aa 0x246428081490752 0x3ac007821b0206))) (q (q (w 0xc242800501ca 0x92001c82f0002 0x28ca002c463035a 0x40c003843d166a) (w 0x67c5c340138002 0x213433788cf08f6 0x12fc539800111fe 0x28cc2c987c90a86)) (q (w 0x11ea00ac0071082 0x23545f38655052e 0x32400a88450a02 0x1f241318cf7077a) (w 0x1c0018a731466 0x400281050cfe 0x21344a583bc8033 0x1f2413188ff002a)))) (q (q (q (w 0x231c4208a731466 0x400280190906 0x1c001859308c6 0x36ac0034003905e) (w 0x24f2002c81d1092 0x2cac22340158746 0x3fc67b8c8d0f96 0x1421e873d0cf6)) (q (w 0x6604e80010906 0x5600a8f2d0351 0x5200cc0191089 0x40028019090a) (w 0xab40088220800b 0x408282e50a62 0x21140028003067a 0xc19e8e3111aa))) (w 0x1600080050cfe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,1761472),(2,1761384),(3,40),(4,38552297681424040659027150601815490601),(5,69823915677937673894011027),(6,15100207189),(9,972895731307307113),(11,16980287575),(13,2089172),(14,1085491219549855808),(18,1032278),(20,4612140929824145809449),(23,972885833689538693),(24,9445872508951670333652),(25,8449568142649289932933),(30,1745045),(31,69827377422381),(33,1085491219550183577),(45,9408758316381741719697),(52,16980295764),(59,609136625549358398486132850729),(65,6980034645),(70,927853686176268383),(113,207993573673852650741372723218),(119,8449581681490282094725),(125,828746454008995975),(162,69827176095791),(202,1085491219684401305),(225,77077913371533560996610089),(227,36876001084446672572481586),(228,105565532897321),(275,436884902009708561),(299,106115154255984),(305,1085494519158989007),(320,9371954913422083604630),(325,1148550410426392724),(333,71335183677961896652873934),(340,68009936603160825574924433),(357,68723839262740),(358,562985691710414889),(361,3837170492802037260324),(380,1148550411634647206),(387,8523309111),(459,563012082607030308),(461,1013430876934627473),(464,1085494516742807705),(485,68725986992187),(492,1099002018633785491),(506,12392854818207691282915334),(507,68723168092201),(510,8302025743848468627606),(609,9408708772935536656529),(711,55529028526100),(764,65289853135177458511552553),(793,7969952775289411477545),(834,69827377619015),(873,1013427024415604872),(874,14227931223),(903,38085775512841533916700718),(922,6510305367),(943,1819489987813892140),(963,3318087),(964,1148530067917422737),(982,9445872508950864920789),(996,15301681193),(1026,1099002018432221337),(1028,73753035317191153525227561),(1034,869295895434543257),(1094,69827377741886),(1106,507959),(1111,33854018585804027250196524),(1112,10268893316),(1121,119307280056404),(1138,37782068084199508924489749),(1145,572025876515315753),(1172,100615582834820),(1185,4026982436),(1191,4161200166),(1192,572025878663061551),(1197,69827377856604),(1200,1098998720098902164),(1243,450598),(1252,1085481871016599694),(1270,55529364185129),(1293,4612194982366663966756),(1298,1031444175731146949),(1300,1153027619828457617),(1305,15435898921),(1330,131951059410985),(1333,123709353918617),(1337,16106987561),(1350,563017030140936269),(1368,563012080190865449),(1377,4161200147),(1392,1148531717184864401),(1397,30239925542919),(1404,9408911456361258533036),(1408,9408924972111030304961),(1413,4648867771589467684908),(1418,8389361723),(1423,752176461297090601),(1429,14832804046),(1462,418872699906048006),(1524,120960037585041),(1526,38388006895683750626705463),(1544,33853944789819433645621292),(1575,4612190474917672091703),(1596,8117540287059971874949),(1599,1013427027100229785),(1602,1031443076219510932),(1611,9408924972111030304974),(1626,508950742049349673),(1647,68723839221796),(1702,8523620439),(1711,572025879535558743),(1722,1153045214430691535),(1749,6912663593),(1768,3691298835),(1920,98531291680774605307772969),(1988,15033426007),(1996,1148550411634647238),(2010,84122438606985),(2012,8707854109071898083473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2505799 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc424187ad0535 0x98c2a186f10ba2 0x20240058a248023 0x4c0778673001e) (w 0x150c2c980010906 0x28cc53987c904c6 0x2a32005c007000a 0x304418c83bf011a)) (q (w 0x3fc4728145129e 0xf2c01f895b08a2 0x6544228c4f0962 0x1a0c13185a50b4e) (w 0x28cc3e48011109a 0x4001859314e6 0x2c4208463004a 0x2072005c007000a))) (q (q (w 0x29cc519800b0742 0x1c0008003000a 0x112c034884c8007 0x134463c40058006) (w 0x2e093812d1162 0x3147da8033001d 0x21840bc80fb01c6 0x89c4f689430fc2)) (q (w 0x20cc07683110596 0x112c0018001022a 0x3c02008c00707ee 0x139c6d589b70396) (w 0x337c3af84670f0e 0x1c15083f7059a 0x1c0e48011105e 0x2a008c81d000a)))) (q (q (q (w 0x72401e8001090e 0x2e0088845000e 0x2fb2008c0031085 0x13a439a846b0d0a) (w 0x4076828a8027 0x212c0088013109e 0x2c5425981c6802b 0x1cd458584e70d0e)) (q (w 0xfdc45284671b56 0x4400980070542 0x37441fa401986ae 0x66416981dd083e) (w 0x408a8259196a 0x7e00382a115d6 0xe5c3878ac316d9 0x640c0858f1436))) (q (q (w 0x2bac1ab8015003e 0x4400980070542 0x4021884a8027 0xff200ac013108a) (w 0x22c41de8d7506d2 0x32141c7880512c2 0x3b453584d10ce6 0x1c2fc8487108e)) (q (w 0x540008845090e 0x2074002800b0026 0x4e36a80108017 0xe247dc400b8016) (w 0x16c26d84310ba6 0x19cc4b08a24802b 0x7e21482a88033 0x1418882270fb9))))) (q (q (q (q (w 0x52010c007108a 0x3534425884f06a2 0x5600080110016 0x100c20389c915f1) (w 0xbe47cc842b037a 0x2112011c601192e 0x211a00ac021002a 0x4404180070052)) (q (w 0x2fa200ac005002a 0x3f457087891656 0x353400080ed109e 0x2ac418c80210016) (w 0x1c0088845002a 0x9ac3ee4015800a 0x11c170831906c2 0x7c32e866b0da6))) (q (q (w 0x289422d8929001e 0x13441ec8961071e 0x1c00580ed14d6 0x5424380050622) (w 0x18cc42386730002 0x140038001090e 0x95c4174005802a 0x3e00280010016)) (q (w 0x48a00ac0fd0985 0xb9407e8815163e 0x1c005882f14ca 0x1430c800101da) (w 0x28a400a86f6803f 0x5c005882f05ca 0x7c30c80010022 0x20ba007c005001e)))) (q (q (q (w 0x3c005800118fe 0xc0344005800a 0x1600280128017 0x22005c44b0015) (w 0x22bc4ad83e7094e 0x20741fb83071822 0x167c2d385930006 0x2a344a88d5f1466)) (q (w 0x44076868309d2 0x142d2800b109a 0x161a004c001000e 0x2433e80fd0502) (w 0x357c44685e90632 0x164c00186bf09d2 0x2c42680110a32 0x1c0008a330a86))) (q (q (w 0x26dc40e4009800a 0xc4411387dd0046 0x2c0417c882f032e 0x29cc5198009109e) (w 0x14005884d0006 0x1c00287c9000e 0x213c479801c8013 0x21345398a330386)) (q (w 0x211400380050016 0x1f2400080030012 0x1da005c007000a 0x1b4c00c802f0736) (w 0x164c0768a6b09a2 0x19f42a1844b1186 0x2c40e80fd1466 0x244228007000a)))))) (w 0x1c00287c90002 0x213c0068f888003 0x400d88431082 0x6))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h26 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h94 h100 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505799 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1046 21),(R u101 Z1988 101),Z2837⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4153,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1217,Z2250,Z3105⟩,⟨Z546,(R u85 Z1487 85),(R u79 Z2415 79),Z3318⟩,⟨(R u26 Z898 26),Z1731,Z2626,Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R Z2032 u36 36),(R (R Z2880 u64 64) u184 184)⟩,⟨Z336,(R u57 (R u26 Z1239 26) 57),(R u101 Z2316 101),Z3178⟩,⟨Z607,Z1560,Z2450,Z3415⟩,⟨Z946,(R (R Z1788 u33 33) u36 36),(R u60 Z2658 60),Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4103 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u121 Z2100 121),Z2909⟩,⟨(R Z404 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2356,Z3226⟩,⟨(R u78 Z654 78),(R u79 Z1587 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3498⟩,⟨Z982,(R u37 Z1906 37),Z2767,Z3820⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z1193,Z2169,(R u121 Z2939 121)⟩,⟨(R u26 Z479 26),Z1393,Z2382,Z3263⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2589,Z3601⟩,⟨Z1020,(R u101 Z1940 101),Z2798,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4022 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z2841⟩,⟨(R u78 Z288 78),Z1221,(R (R Z2270 u100 100) u124 124),(R u57 Z3117 57)⟩,⟨(R u79 Z551 79),(R u26 Z1501 26),Z2420,Z3323⟩,⟨(R u26 Z903 26),Z1755,Z2642,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4061,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1128 u94 94),Z2046,Z2888⟩,⟨(R Z349 u69 69),(R u57 Z1251 57),Z2330,(R (R Z3183 u58 58) u190 190)⟩,⟨Z615,(R Z1574 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3447⟩,⟨(R Z957 u17 17),Z1811,Z2674,Z3753⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4107 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R Z2112 u97 97),(R u57 Z2925 57)⟩,⟨(R u65 Z434 65),(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R u78 Z2362 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z704 78),Z1592,Z2547,Z3505⟩,⟨Z989,(R u37 Z1911 37),Z2771,Z3854⟩⟩,⟨⟨⟨Z172,Z4132,Z172,Z172⟩,Z1197,(R (R (R (R (R Z2194 u11 11) u41 41) u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨(R u78 Z492 78),Z1437,Z2388,Z3298⟩,⟨Z794,Z1639,Z2593,Z3608⟩,⟨Z1026,(R u37 Z1959 37),Z2806,Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,(R u21 Z1078 21),Z2011,Z2851⟩,⟨(R Z296 u69 69),Z1225,Z2276,(R u121 Z3137 121)⟩,⟨(R u79 Z557 79),(R u26 Z1513 26),(R u79 Z2426 79),Z3351⟩,⟨Z925,(R (R Z1760 u97 97) u100 100),Z2646,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1132 21),Z2053,Z2896⟩,⟨Z373,(R (R Z1282 u81 81) u90 90),Z2341,Z3196⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1578 u15 15),Z2478,Z3471⟩,⟨Z967,(R u37 Z1875 37),(R (R Z2694 u100 100) u124 124),Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4114,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1180,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨(R u65 Z449 65),Z1372,(R u78 Z2368 78),Z3246⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u79 Z1598 79),Z2557,Z3521⟩,⟨Z995,(R u101 Z1932 101),Z2790,Z3871⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1202,Z2204,(R u121 Z2978 121)⟩,⟨(R u78 Z503 78),(R (R Z1446 u90 90) u124 124),(R Z2404 u15 15),Z3305⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1654 u94 94),Z2606,Z3612⟩,⟨Z1035,(R u37 Z1970 37),Z2814,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4033,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1084 21),Z2025,Z2859⟩,⟨Z332,Z1231,(R u37 Z2291 37),(R u121 Z3150 121)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1553,Z2435,Z3382⟩,⟨Z941,Z1784,Z2651,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R Z2062 u100 100),Z2903⟩,⟨Z382,(R u26 Z1305 26),(R Z2352 u14 14),(R Z3208 u94 94)⟩,⟨(R u79 (R u78 Z647 78) 79),Z1583,(R Z2486 u80 80),Z3489⟩,⟨Z972,(R u101 Z1891 101),Z2753,Z3810⟩⟩,⟨⟨⟨Z146,Z4120,Z146,Z146⟩,Z1189,Z2165,(R u121 Z2935 121)⟩,⟨Z463,Z1389,Z2372,Z3259⟩,⟨(R u79 Z764 79),Z1608,(R (R Z2565 u58 58) u178 178),Z3545⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),Z2794,Z3902⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4146,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1213,Z2219,(R u121 Z3038 121)⟩,⟨Z542,(R u21 Z1456 21),Z2411,(R Z3312 u124 124)⟩,⟨Z883,(R (R Z1658 u80 80) u94 94),(R (R Z2615 u59 59) u179 179),Z3635⟩,⟨Z1039,(R Z1983 u167 167),Z2826,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1050 21),(R u101 Z1995 101),Z2838⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4163,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1218,Z2253,(R u57 Z3106 57)⟩,⟨Z547,(R u85 Z1488 85),Z2416,Z3319⟩,⟨Z899,Z1732,Z2630,Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R Z2033 u36 36),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u79 Z343 79),(R u57 (R u26 Z1242 26) 57),(R u101 Z2317 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z612 u80 80),Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3418⟩,⟨Z953,Z1808,Z2660,Z3747⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u131 131),(R (R Z4104 u36 36) u100 100),(R (R Z113 u11 11) u131 131),(R (R Z113 u11 11) u131 131)⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z2910⟩,⟨(R Z405 u80 80),Z1341,Z2358,Z3227⟩,⟨(R u79 Z657 79),Z1588,(R u121 Z2516 121),Z3500⟩,⟨(R Z983 u81 81),(R u37 Z1907 37),Z2768,Z3823⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4126,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1194,Z2170,(R u121 Z2940 121)⟩,⟨(R Z481 u14 14),Z1425,Z2383,Z3292⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2590,Z3602⟩,⟨Z1021,(R u101 Z1941 101),Z2799,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4023,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1999 101),Z2842⟩,⟨(R u78 Z290 78),Z1222,(R (R Z2273 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨Z554,Z1504,(R u79 Z2421 79),Z3325⟩,⟨(R Z906 u17 17),Z1756,Z2643,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2047,Z2889⟩,⟨Z353,(R u121 Z1274 121),Z2332,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z616 u80 80),Z1575,Z2467,Z3449⟩,⟨(R Z958 u17 17),(R (R Z1813 u97 97) u100 100),Z2677,Z3755⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4110 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),Z2117,(R u57 Z2927 57)⟩,⟨(R u65 Z437 65),(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R u78 Z2365 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z706 78),(R u79 Z1595 79),Z2548,Z3506⟩,⟨Z990,(R u37 Z1912 37),(R Z2776 u53 53),Z3866⟩⟩,⟨⟨⟨Z173,Z4133,Z173,Z173⟩,Z1199,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u78 Z496 78),(R (R Z1442 u90 90) u124 124),Z2390,Z3299⟩,⟨Z795,Z1641,Z2594,Z3609⟩,⟨Z1029,(R u37 Z1960 37),Z2811,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2019,(R Z2854 u117 117)⟩,⟨(R (R Z324 u5 5) u15 15),Z1226,(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨Z558,Z1515,(R u79 Z2427 79),Z3352⟩,⟨Z928,(R (R Z1761 u97 97) u100 100),Z2647,Z3668⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u21 Z1133 21),Z2057,Z2900⟩,⟨(R Z375 u136 136),(R u26 Z1293 26),Z2343,Z3205⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1579 u15 15),(R Z2483 u80 80),Z3473⟩,⟨Z969,(R u37 Z1879 37),(R (R Z2697 u100 100) u124 124),Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1182,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨Z455,Z1376,Z2369,Z3252⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u79 Z1599 79),Z2560,Z3522⟩,⟨Z996,(R u101 Z1933 101),Z2791,Z3872⟩⟩,⟨⟨⟨Z181,Z4140,Z181,Z181⟩,Z1203,Z2214,(R u121 Z2980 121)⟩,⟨(R Z509 u90 90),(R u21 Z1449 21),(R Z2406 u15 15),Z3306⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1655 u80 80) u94 94),Z2607,Z3613⟩,⟨Z1036,(R u37 Z1971 37),Z2815,(R (R Z3928 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),Z2026,Z2862⟩,⟨Z333,Z1233,(R (R Z2299 u41 41) u173 173),Z3158⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1554,Z2437,Z3384⟩,⟨Z943,Z1785,(R u60 Z2652 60),Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4075,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R Z2063 u100 100),Z2906⟩,⟨(R Z400 u80 80),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2353 u14 14),(R Z3209 u94 94)⟩,⟨(R u79 (R u78 Z648 78) 79),Z1584,(R Z2487 u80 80),Z3491⟩,⟨Z979,(R u101 Z1895 101),Z2764,Z3813⟩⟩,⟨⟨⟨Z147,Z4122,Z147,Z147⟩,Z1190,Z2166,(R u121 Z2936 121)⟩,⟨(R u26 Z469 26),Z1390,(R u78 Z2373 78),Z3260⟩,⟨(R u79 Z765 79),Z1609,(R (R Z2567 u58 58) u178 178),Z3546⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),Z2795,Z3903⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4147,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1214,Z2220,(R u121 Z3039 121)⟩,⟨(R u79 Z543 79),(R u21 Z1461 21),(R u79 Z2412 79),(R Z3315 u124 124)⟩,⟨(R u26 Z894 26),Z1712,(R (R Z2616 u59 59) u179 179),Z3637⟩,⟨Z1040,(R u101 Z1985 101),(R Z2829 u53 53),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4018,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1996 101),Z2839⟩,⟨⟨(R u78 Z284 78),Z4164,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1219,Z2256,(R u57 Z3111 57)⟩,⟨Z548,(R u85 Z1490 85),(R u79 Z2417 79),Z3321⟩,⟨(R u26 Z900 26),(R (R Z1734 u33 33) u36 36),Z2639,Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R Z2034 u36 36),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u79 Z344 79),(R u57 (R u26 Z1245 26) 57),Z2325,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z613 u80 80),Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3441⟩,⟨Z954,Z1809,(R u60 Z2662 60),Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4105 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1159 85),(R u121 Z2106 121),Z2911⟩,⟨Z406,Z1352,(R u78 Z2359 78),Z3231⟩,⟨(R u79 Z660 79),(R u79 Z1589 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3501⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),Z2769,Z3824⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4129,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1195,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨(R u78 Z486 78),Z1426,Z2385,Z3293⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2591,Z3603⟩,⟨Z1023,Z1957,(R Z2802 u117 117),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,(R u101 Z2000 101),Z2849⟩,⟨(R u78 Z291 78),Z1223,(R (R Z2274 u100 100) u124 124),(R Z3129 u53 53)⟩,⟨(R u79 Z555 79),(R u26 Z1507 26),(R u79 Z2424 79),Z3327⟩,⟨Z921,Z1757,Z2644,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2051,Z2890⟩,⟨Z367,(R u121 Z1277 121),Z2335,Z3186⟩,⟨(R Z617 u80 80),(R Z1576 u15 15),Z2469,Z3469⟩,⟨(R Z959 u17 17),(R (R Z1814 u97 97) u100 100),Z2680,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4112 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),Z2135,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z440 65),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2366,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1596 79),Z2551,Z3517⟩,⟨Z992,(R u37 Z1913 37),(R Z2777 u53 53),Z3868⟩⟩,⟨⟨⟨Z175,Z4134,Z175,Z175⟩,Z1200,Z2200,(R u121 Z2945 121)⟩,⟨(R u78 Z498 78),(R (R Z1443 u90 90) u124 124),Z2394,Z3300⟩,⟨Z796,Z1650,Z2600,Z3610⟩,⟨Z1030,(R u37 Z1961 37),Z2812,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2020,(R Z2855 u117 117)⟩,⟨(R (R Z326 u5 5) u15 15),Z1227,(R u37 Z2284 37),(R u121 Z3143 121)⟩,⟨Z565,(R u26 Z1518 26),(R u79 Z2428 79),Z3372⟩,⟨(R (R Z930 u81 81) u90 90),Z1765,Z2648,Z3670⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u21 Z1140 21),(R Z2058 u100 100),Z2901⟩,⟨(R Z376 u136 136),(R u26 Z1294 26),Z2346,(R Z3206 u94 94)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1580,(R Z2484 u80 80),Z3475⟩,⟨Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2698 u100 100) u124 124),Z3773⟩⟩,⟨⟨⟨Z139,Z4116,Z139,Z139⟩,Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z459,Z1381,(R u78 Z2370 78),Z3257⟩,⟨(R u79 Z761 79),Z1601,(R (R Z2562 u58 58) u178 178),Z3524⟩,⟨Z1001,(R u101 Z1934 101),Z2792,Z3895⟩⟩,⟨⟨⟨Z184,Z4141,Z184,Z184⟩,Z1205,Z2217,(R u121 Z3036 121)⟩,⟨(R u79 Z539 79),(R u21 Z1452 21),(R Z2408 u15 15),Z3310⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1656 u80 80) u94 94),Z2610,Z3632⟩,⟨Z1037,(R u37 Z1972 37),Z2823,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4053 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),Z2027,Z2863⟩,⟨(R u79 Z334 79),Z1234,(R u101 Z2304 101),Z3167⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1557,Z2439,Z3385⟩,⟨Z944,(R (R Z1786 u33 33) u36 36),Z2654,Z3742⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1144 21),(R u121 Z2093 121),Z2907⟩,⟨(R Z401 u80 80),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R Z2354 u14 14),(R Z3210 u94 94)⟩,⟨(R u78 Z650 78),(R u79 Z1585 79),Z2488,Z3495⟩,⟨Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3816⟩⟩,⟨⟨⟨Z149,Z4123,Z149,Z149⟩,Z1191,Z2167,(R u121 Z2937 121)⟩,⟨(R u26 Z473 26),Z1391,(R u78 Z2374 78),Z3261⟩,⟨(R u79 Z766 79),Z1614,Z2579,Z3550⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1938 101),Z2796,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4150,(R Z193 u100 100),(R Z193 u100 100)⟩,Z1215,Z2221,(R u121 Z3040 121)⟩,⟨(R u79 Z544 79),(R u21 Z1462 21),Z2413,(R Z3316 u124 124)⟩,⟨Z896,Z1729,(R (R Z2618 u59 59) u179 179),Z3639⟩,⟨Z1041,(R u101 Z1986 101),(R Z2830 u53 53),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4019,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1060 85),(R u101 Z1997 101),Z2840⟩,⟨⟨(R u78 Z287 78),Z4167,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1220,Z2262,(R u57 Z3112 57)⟩,⟨(R u79 Z550 79),(R Z1496 u94 94),(R u79 Z2418 79),Z3322⟩,⟨(R u26 Z901 26),(R (R Z1735 u33 33) u36 36),Z2641,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z2045,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u79 Z346 79),(R u57 Z1248 57),Z2329,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z614 u80 80),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z956,Z1810,(R u60 Z2665 60),Z3752⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4106 u36 36) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨(R (R (R Z429 u11 11) u41 41) u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2361,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z702 78),(R u79 Z1591 79),Z2541,Z3503⟩,⟨(R Z988 u81 81),(R u37 Z1910 37),Z2770,Z3825⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4131,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1196,(R (R (R (R (R Z2193 u11 11) u41 41) u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨Z489,Z1428,Z2387,Z3294⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2592,Z3604⟩,⟨Z1024,Z1958,(R Z2803 u117 117),Z3914⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4025,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),Z2009,Z2850⟩,⟨(R u78 Z293 78),Z1224,(R (R Z2275 u100 100) u124 124),(R u121 Z3132 121)⟩,⟨(R u79 Z556 79),(R u26 Z1511 26),Z2425,Z3328⟩,⟨Z922,Z1758,Z2645,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4067 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2052,Z2892⟩,⟨Z371,(R u121 Z1280 121),Z2340,Z3187⟩,⟨Z618,(R Z1577 u15 15),Z2473,Z3470⟩,⟨(R Z962 u17 17),(R u37 Z1873 37),Z2686,Z3757⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4113 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1171 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z2930 121)⟩,⟨(R u65 Z446 65),Z1368,Z2367,Z3245⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1597,Z2553,Z3519⟩,⟨Z993,(R Z1931 u166 166),(R Z2778 u53 53),Z3870⟩⟩,⟨⟨⟨Z178,Z4137,Z178,Z178⟩,Z1201,Z2201,(R u121 Z2977 121)⟩,⟨Z500,(R (R Z1444 u90 90) u124 124),Z2399,Z3304⟩,⟨Z797,(R (R Z1653 u80 80) u94 94),Z2601,Z3611⟩,⟨Z1033,(R u37 Z1969 37),Z2813,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),Z2021,(R Z2856 u117 117)⟩,⟨(R u79 Z331 79),Z1228,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨Z576,(R Z1524 u14 14),Z2429,Z3373⟩,⟨Z936,Z1782,(R u60 Z2649 60),Z3690⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4071,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1141 21),(R Z2060 u100 100),Z2902⟩,⟨(R Z377 u136 136),(R u26 Z1296 26),(R Z2351 u14 14),(R Z3207 u94 94)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1582 79),(R Z2485 u80 80),Z3488⟩,⟨Z971,(R u101 Z1889 101),(R (R Z2699 u100 100) u124 124),Z3774⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,Z1188,Z2164,(R u121 Z2934 121)⟩,⟨(R u26 Z462 26),Z1388,(R u78 Z2371 78),Z3258⟩,⟨(R u79 Z762 79),Z1606,(R (R Z2563 u58 58) u178 178),Z3525⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1935 101),Z2793,Z3900⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4144,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1206,Z2218,(R u121 Z3037 121)⟩,⟨Z541,(R u21 Z1455 21),Z2409,(R Z3311 u124 124)⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1657 u80 80),Z2613,Z3633⟩,⟨Z1038,(R u37 Z1973 37),Z2824,Z3930⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4054,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1105 85),Z2031,Z2875⟩,⟨(R u79 Z335 79),Z1235,(R u101 Z2310 101),Z3168⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1558,Z2444,Z3412⟩,⟨Z945,(R (R Z1787 u33 33) u36 36),(R u60 Z2656 60),Z3745⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1154 u151 151),(R u121 Z2096 121),Z2908⟩,⟨(R Z403 u80 80),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2355 u14 14),Z3211⟩,⟨(R u78 Z651 78),Z1586,(R u57 Z2490 57),Z3496⟩,⟨Z981,Z1905,Z2766,Z3817⟩⟩,⟨⟨⟨Z155,Z4124,Z155,Z155⟩,Z1192,Z2168,(R u121 Z2938 121)⟩,⟨(R u26 Z475 26),Z1392,(R u78 Z2375 78),Z3262⟩,⟨(R (R u79 Z771 79) u80 80),Z1620,Z2588,Z3598⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1939 101),Z2797,Z3907⟩⟩,⟨⟨⟨Z247,Z4152,Z247,Z247⟩,Z1216,Z2222,(R u121 Z3041 121)⟩,⟨(R u79 Z545 79),(R Z1470 u157 157),Z2414,Z3317⟩,⟨(R u26 Z897 26),Z1730,(R (R Z2619 u59 59) u179 179),Z3641⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),(R Z2832 u53 53),Z3936⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
