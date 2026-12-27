import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2752905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772319828) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 7449731087) (lf 1153052362329948336)) (node (lf 1207006484530044932) (lf 97318390276241) (lf 1761367) (lf 69827176415294)) (node (lf 5838659591) (lf 1548349) (lf 12913153249393756520526) (lf 3211583)) (node (lf 303139) (lf 14430101703) (lf 61029942616135) (lf 125353990062096))) (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 1513254010252525584) (lf 2056371)) (node (lf 44533509398537) (lf 1482805) (lf 14564384981) (lf 3195139)) (node (lf 2147647496) (lf 17114325179) (lf 14967038159) (lf 3244363)) (node (lf 95119098552453) (lf 14564237449) (lf 66527500755045) (lf 16643981347))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 15101206673) (lf 140754200461528)) (node (lf 1543675923) (lf 12819308711) (lf 4501428942933745877018) (lf 3227925)) (node (lf 14832607381) (lf 1597507) (lf 8302034753247350751392) (lf 3211615)) (node (lf 10846892702916925472774) (lf 1925325) (lf 7315693613) (lf 116560312827956))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 51132995510293) (lf 8255283293)) (node (lf 5704425491) (lf 4228358203) (lf 123709890978005) (lf 3260711)) (node (lf 14966841487) (lf 15369609413) (lf 57731139018789) (lf 3211631)) (node (lf 57727649128485) (lf 15906513101) (lf 17114718415) (lf 15302418532)))) (node (node (node (node (lf 155655) (lf 125358687682646) (lf 155655) (lf 155655)) (lf 385069) (lf 16040730831) (lf 1007699)) (node (lf 11610988677) (lf 797232803100295312) (lf 47834259308566) (lf 1153061709118554334)) (node (lf 14429642899) (lf 4094074925) (lf 140202833862875) (lf 3195205)) (node (lf 1351717) (lf 14430036103) (lf 495453140528414790) (lf 136349106503696))) (node (node (node (lf 2483200005) (lf 139653278580836) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 15101206735) (lf 1126034062429536434)) (node (lf 97316511015053) (lf 32988905898004) (lf 16711885015) (lf 3293443)) (node (lf 1794203) (lf 2089151) (lf 1843297) (lf 3178833)) (node (lf 125905424130181) (lf 118760544960648) (lf 1621353597059760168) (lf 13087604776))) (node (node (lf 4764803079) (lf 3288719399) (lf 5704933395) (lf 140754200232120)) (node (lf 3422740499) (lf 12819161239) (lf 14967070875) (lf 3277079)) (node (lf 990895282853200020) (lf 811075) (lf 9445746396616225063072) (lf 3162467)) (node (lf 11342766215) (lf 1794243) (lf 15906480301) (lf 126455917625396))) (node (node (lf 1140924421) (lf 16040452239) (lf 50583239688212) (lf 8188166236)) (node (lf 5704687637) (lf 8254906427) (lf 15101305045) (lf 3195179)) (node (lf 999903581619568782) (lf 15369543813) (lf 468429893160960036) (lf 3342703)) (node (lf 468396903785332744) (lf 14832738445) (lf 140203773452463) (lf 1925187)))) (node (node (node (node (lf 9518817198302440767492) (lf 136353804124246) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 13893165199) (lf 679987)) (node (lf 9731956871) (lf 3959840787) (lf 118211661586583) (lf 1148555359906676926)) (node (lf 14429642887) (lf 12685107381) (lf 15101321431) (lf 3342661)) (node (lf 55528894308389) (lf 127007486173319) (lf 495453140528185382) (lf 548899))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 1712333) (lf 16443547861)) (node (lf 114910844559501) (lf 134702591025317) (lf 16711950553) (lf 3227913)) (node (lf 10805797013) (lf 4228259873) (lf 53332622934048) (lf 3293521)) (node (lf 125906229436549) (lf 745549) (lf 876643) (lf 125355600674856))) (node (node (lf 4765048839) (lf 7449468967) (lf 14430150867) (lf 1007675)) (node (lf 12013707411) (lf 104465954029718) (lf 53332555817045) (lf 3178789)) (node (lf 14966595739) (lf 1859779) (lf 15504023779) (lf 3178857)) (node (lf 15503581351) (lf 5436448837) (lf 69826438291535) (lf 139650057355316))) (node (node (lf 92918464454791) (lf 3288719377) (lf 117112149942421) (lf 7248511036)) (node (lf 14295408787) (lf 12685107379) (lf 1826911) (lf 3326251)) (node (lf 270353) (lf 125908377182341) (lf 130307497435301) (lf 9663963152)) (node (lf 101716168335525) (lf 5436465223) (lf 16040960209) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 15033262176) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1712209) (lf 2007251)) (node (lf 13892706439) (lf 12148170899) (lf 972895731106496662) (lf 17249018081)) (node (lf 2214764553) (lf 8523341883) (lf 140202699612375) (lf 3293511)) (node (lf 88253503491431971867082756) (lf 13356277897) (lf 130857387704518) (lf 15033172003))) (node (node (node (lf 13221601413) (lf 17047576702) (lf 13221601413) (lf 13221601413)) (lf 15906250925) (lf 14027432081) (lf 141303956283609)) (node (lf 7674638256168252850316) (lf 9002839869819446395028) (lf 6241869907) (lf 3326221)) (node (lf 14832328845) (lf 4161241120) (lf 141302345490649) (lf 3178845)) (node (lf 1026919682631049348) (lf 12175328519692063703106) (lf 1925347) (lf 136350717116456))) (node (node (lf 11208351879) (lf 11879702695) (lf 14430134419) (lf 17114816731)) (node (lf 14161240211) (lf 16711622825) (lf 6510321749) (lf 3309861)) (node (lf 14966546583) (lf 55531042021381) (lf 59930162520133) (lf 3244397)) (node (lf 26940786663461) (lf 7315497029) (lf 13503584176538449985582) (lf 14362894422))) (node (node (lf 9731907717) (lf 11215841098488869093392) (lf 9003002018649834406036) (lf 69827243532351)) (node (lf 14295670933) (lf 16845889723) (lf 69825498701911) (lf 3227955)) (node (lf 1319057) (lf 56630151012359) (lf 1099004218327990436) (lf 13087408144)) (node (lf 101716705222821) (lf 7449731143) (lf 17248690353) (lf 123159530176596))))) (node (node (node (node (node (lf 155653) (lf 136353669906516) (lf 155653) (lf 155653)) (lf 828755251310133384) (lf 4058707078566841466894) (lf 140753461969072)) (node (lf 9731940485) (lf 11879686313) (lf 52232641372183) (lf 69826371108926)) (node (lf 1252047976952643590) (lf 4094124085) (lf 12913288357932669026382) (lf 3277119)) (node (lf 319523) (lf 15503843527) (lf 61029808365639) (lf 126453501706256))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 15101206735) (lf 1859795)) (node (lf 1771031555610981269512) (lf 32988906012708) (lf 136903762043093) (lf 3227907)) (node (lf 155037179535378) (lf 17114325179) (lf 17114587351) (lf 3260747)) (node (lf 125905692598437) (lf 118761216065732) (lf 57731273498665) (lf 17046683683))) (node (node (lf 1105927) (lf 15906218125) (lf 1728595) (lf 140754200461496)) (node (lf 3422724115) (lf 12819308695) (lf 14967087323) (lf 3277077)) (node (lf 14832607373) (lf 565315) (lf 9445746397716005191840) (lf 3277151)) (node (lf 10847144907794593103878) (lf 1695939) (lf 13429720636300764741676) (lf 117659824472116))) (node (node (lf 1122313) (lf 11745419407) (lf 50583239802948) (lf 8255283261)) (node (lf 46732801122323) (lf 4094124083) (lf 15101305051) (lf 3309863)) (node (lf 855771900466610318) (lf 13758931077) (lf 59930162274341) (lf 3244399)) (node (lf 57727649128457) (lf 14832738501) (lf 17114718383) (lf 15435874371)))) (node (node (node (node (lf 286727) (lf 126458199326806) (lf 286727) (lf 286727)) (lf 483373) (lf 14027448463) (lf 1007667)) (node (lf 13758472325) (lf 1466419) (lf 51682885550102) (lf 1153061709118554302)) (node (lf 1237127) (lf 499765) (lf 15101321435) (lf 3227973)) (node (lf 29140078370853) (lf 15503777927) (lf 495453140528414758) (lf 139647641436176))) (node (node (node (lf 4630683653) (lf 15435915366) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 123709085573265) (lf 16712114405)) (node (lf 97316511015049) (lf 103916265447589) (lf 15101272277) (lf 3318163)) (node (lf 14698111123) (lf 17114325167) (lf 53332690051153) (lf 3211601)) (node (lf 99517413499013) (lf 118761216065672) (lf 1925227) (lf 116559507521576))) (node (node (lf 4764852231) (lf 4228259887) (lf 6107619411) (lf 2056315)) (node (lf 5570224147) (lf 104465954128038) (lf 14698569883) (lf 3293463)) (node (lf 990895282853200012) (lf 1614019) (lf 1859683) (lf 3195235)) (node (lf 15503532199) (lf 1925339) (lf 130307497500845) (lf 12080472116))) (node (node (lf 2751537157) (lf 8781505959783715618958) (lf 121510599237843) (lf 8188166204)) (node (lf 46732801122309) (lf 3959840795) (lf 15101305037) (lf 3244331)) (node (lf 999903581619536014) (lf 125908377247941) (lf 486444291670442020) (lf 3252619)) (node (lf 468400752277372936) (lf 15906480269) (lf 140203773255855) (lf 1597547)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 876591) (lf 16040845519) (lf 67076786634802)) (node (lf 11745239183) (lf 11289668610479358230546) (lf 122609976533143) (lf 17249067257)) (node (lf 2214780949) (lf 12685058221) (lf 140202833862863) (lf 3162439)) (node (lf 55528088969221) (lf 127008023044231) (lf 495452590436827174) (lf 1597475))) (node (node (node (lf 13221568645) (lf 16643981419) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 14027432081) (lf 16443547829)) (node (lf 97317584773257) (lf 6936804533563976614036) (lf 1117015867454570708) (lf 3326217)) (node (lf 12684894363) (lf 4094042145) (lf 53332622835744) (lf 3162451)) (node (lf 810742502202318980) (lf 745551) (lf 1007723) (lf 126455112319016))) (node (node (lf 10134560903) (lf 4228243471) (lf 14698586323) (lf 8523833435)) (node (lf 14161191059) (lf 104465551376534) (lf 6510321755) (lf 3195173)) (node (lf 14966595735) (lf 1613893) (lf 1053968771944571074) (lf 3211625)) (node (lf 15503515783) (lf 6241787981) (lf 69826438291503) (lf 14227767363))) (node (node (lf 9731907719) (lf 3288703017) (lf 121510599237781) (lf 2089087)) (node (lf 117110136283283) (lf 12685107355) (lf 53332690034775) (lf 3211569)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 1099008066820260036) (lf 92368640737296)) (node (lf 92919941079177) (lf 6376005711) (lf 17248936145) (lf 17046683715)))) (node (node (node (node (lf 1597587) (lf 15772418144) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 53331750412305) (lf 2007219)) (node (lf 13892968591) (lf 1532083) (lf 999917878962077846) (lf 141304291852512)) (node (lf 2147663892) (lf 8523341871) (lf 14967070935) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 14564335815) (lf 130857387704486) (lf 15301640227))) (node (node (node (lf 11074183301) (lf 139654620758136) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 1843409) (lf 141303956283577)) (node (lf 7674638256168252850312) (lf 9002857884217955877012) (lf 8255152219) (lf 3293455)) (node (lf 14832607387) (lf 34088887386144) (lf 141302345474265) (lf 3293533)) (node (lf 1368103) (lf 1695949) (lf 2056427) (lf 139649252048936))) (node (node (lf 11208417415) (lf 12819243183) (lf 14698569875) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 136901614280873) (lf 6510321741) (lf 3326245)) (node (lf 12819062927) (lf 11953868503918561476612) (lf 59930162520101) (lf 3309933)) (node (lf 22542605918217) (lf 7315628109) (lf 17114718439) (lf 15033172035))) (node (node (lf 11342520453) (lf 97318524493969) (lf 9002984002601856041108) (lf 69826438225983)) (node (lf 117110136283269) (lf 12550824091) (lf 69825498701903) (lf 3277107)) (node (lf 1843361) (lf 56630687883271) (lf 9003074083391570215076) (lf 116557896908816)) (node (lf 97318121808009) (lf 5302181903) (lf 140753462198480) (lf 125358553464916))))) (node (node (node (node (node (lf 286725) (lf 139652204838996) (lf 286725) (lf 286725)) (lf 828759099802173576) (lf 14027448519) (lf 140753327751344)) (node (lf 11611021453) (lf 11879686289) (lf 51682885648454) (lf 141304358985919)) (node (lf 1237139) (lf 499771) (lf 12913288357382577635406) (lf 3350935)) (node (lf 417827) (lf 13893165191) (lf 56631493189671) (lf 9664552976))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 128655344124076) (lf 1712335) (lf 1859763)) (node (lf 2951623176328392572936) (lf 32988906012692) (lf 15101272279) (lf 3252619)) (node (lf 1269907) (lf 1564847) (lf 17114587343) (lf 3293515)) (node (lf 99517145063557) (lf 972891882010476680) (lf 66527500754985) (lf 98967321215016))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 5839167571) (lf 1153058410180837560)) (node (lf 5570207763) (lf 12416508055) (lf 16846135515) (lf 3326229)) (node (lf 846764701211852940) (lf 581699) (lf 9445746397716005126304) (lf 3318163)) (node (lf 11745435815) (lf 1794255) (lf 15906676941) (lf 123157382692916))) (node (node (lf 1140924423) (lf 16040452263) (lf 50583239802900) (lf 8255152189)) (node (lf 3556941829) (lf 8254890043) (lf 14832853205) (lf 3326247)) (node (lf 999887088542466190) (lf 15369674949) (lf 486445941139456068) (lf 3285391)) (node (lf 216195324652584968) (lf 15906480325) (lf 16040714415) (lf 15436636262)))) (node (node (node (node (lf 548871) (lf 14362173526) (lf 548871) (lf 548871)) (lf 876589) (lf 14966972615) (lf 811091)) (node (lf 13758734477) (lf 3959857203) (lf 119311441748167) (lf 1153061709118423230)) (node (lf 14429642887) (lf 499757) (lf 123710025162959) (lf 3260741)) (node (lf 55528357437477) (lf 127008023109831) (lf 4058752127208773959718) (lf 11274616867))) (node (node (node (lf 4630814725) (lf 15772467302) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 14027448465) (lf 16712114389)) (node (lf 97316510998665) (lf 134702859493557) (lf 136904298930389) (lf 3326211)) (node (lf 12550627475) (lf 4228358193) (lf 53332690051105) (lf 3244369)) (node (lf 125906229502117) (lf 118761216049288) (lf 893035) (lf 117659019165736))) (node (node (lf 2617434119) (lf 7449485359) (lf 5839151123) (lf 1040507)) (node (lf 10134659219) (lf 104465954128022) (lf 9224371956933029675162) (lf 3162395)) (node (lf 990895282450497676) (lf 1630403) (lf 6913040483) (lf 3228003)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 1067481769849749676) (lf 15772057652))) (node (node (lf 2751602697) (lf 1450033) (lf 119311307530389) (lf 8188035132)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 14832804045) (lf 3260715)) (node (lf 999903581216882830) (lf 117111747289221) (lf 486445941139210276) (lf 3187075)) (node (lf 468400752277356552) (lf 8707854109071898083468) (lf 9372022478413690945710) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 876603) (lf 16040714383) (lf 2056437)) (node (lf 13892722831) (lf 1482931) (lf 999917878962176198) (lf 141304358969569)) (node (lf 1543675913) (lf 103916332548268) (lf 15101321423) (lf 3211591)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 127008828350631) (lf 14227767331))) (node (node (node (lf 10000375941) (lf 16644923512) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 15101206733) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 9002857885867424759972) (lf 1794139) (lf 3178765)) (node (lf 10403094669) (lf 34088887386144) (lf 53332488618016) (lf 3277139)) (node (lf 1026915284316102788) (lf 876623) (lf 1941739) (lf 11275165736))) (node (node (lf 11208302727) (lf 7449600047) (lf 14295916691) (lf 8523833403)) (node (lf 10403111059) (lf 12416622761) (lf 6241869909) (lf 3227941)) (node (lf 10403111055) (lf 55531042086981) (lf 1876069) (lf 3178861)) (node (lf 1035923583082487942) (lf 7315529805) (lf 13503584176538450182222) (lf 14228676692))) (node (node (lf 11342520455) (lf 3288702993) (lf 9003002018649834406084) (lf 69827243663455)) (node (lf 12147925125) (lf 16845873339) (lf 69825498701915) (lf 3162419)) (node (lf 794657) (lf 1630279) (lf 1099008066820260004) (lf 98965710602256)) (node (lf 101716705222823) (lf 7449747535) (lf 17248936113) (lf 17047249022)))) (node (node (node (node (lf 106662426886276) (lf 136354475212896) (lf 106662426886276) (lf 106662426886276)) (lf 1925293) (lf 53331750395921) (lf 2056419)) (node (lf 927837190414786694) (lf 1466515) (lf 999917328870719638) (lf 3162371)) (node (lf 1476558856) (lf 1432213954964701230) (lf 17114587355) (lf 3162443)) (node (lf 88255274414894044026257412) (lf 14564253833) (lf 127008761233574) (lf 15435874339))) (node (node (lf 13221666949) (lf 11611185293) (lf 15101206673) (lf 136905641107641)) (node (lf 7674638256168252833928) (lf 9002857885867424645268) (lf 6376087635) (lf 3326223)) (node (lf 14832377997) (lf 4161142816) (lf 123709890961569) (lf 3342685)) (node (lf 56628003282983) (lf 1679555) (lf 1941613) (lf 12080144436))) (node (node (lf 13355901063) (lf 11879702671) (lf 8043744303020015894674) (lf 16846119099)) (node (lf 1220629) (lf 136351858458792) (lf 6241820749) (lf 3211559)) (node (lf 12819030159) (lf 11953940561512599404548) (lf 55531981545509) (lf 3342701)) (node (lf 26940786663433) (lf 14027432133) (lf 16040911055) (lf 15033983072))) (node (node (lf 11342585993) (lf 11879702697) (lf 9003002017000365523092) (lf 69827176546398)) (node (lf 1237015) (lf 16845856923) (lf 69825364451415) (lf 3309875)) (node (lf 15100813457) (lf 12027664488512300269574) (lf 1099008066820014244) (lf 117657408552976)) (node (lf 101716705222793) (lf 7449862223) (lf 140753462198448) (lf 126458065109076))))) (node (node (node (node (node (lf 548869) (lf 123159664394326) (lf 548869) (lf 548869)) (lf 828759099802157192) (lf 14966989007) (lf 1007715)) (node (lf 13758505101) (lf 11879653521) (lf 51682885648406) (lf 141304358887615)) (node (lf 14429642899) (lf 4094124085) (lf 123710025195735) (lf 3178821)) (node (lf 811043) (lf 15503909063) (lf 61029808136231) (lf 15771762704))) (node (node (node (lf 1409392645) (lf 136354743648356) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 14027448465) (lf 1728691)) (node (lf 2951695242168969052172) (lf 29140413874196) (lf 136904298930391) (lf 3260675)) (node (lf 1532059) (lf 17114325167) (lf 9371954918371161194702) (lf 3342667)) (node (lf 125906229469349) (lf 114362498449544) (lf 66527500738601) (lf 11274838056))) (node (node (lf 2617319431) (lf 1433647) (lf 6107603027) (lf 136905573990584)) (node (lf 1812127763) (lf 12013854871) (lf 16846151899) (lf 3227927)) (node (lf 990879889287708812) (lf 680003) (lf 9445746397715736690848) (lf 3342687)) (node (lf 127005338443943) (lf 1925327) (lf 15906676909) (lf 125356405981236))) (node (node (lf 2751537159) (lf 16040583343) (lf 46734747664404) (lf 7315628093)) (node (lf 5704425477) (lf 4228341811) (lf 123709890928845) (lf 3162411)) (node (lf 999903581619568790) (lf 14295801989) (lf 486445941139456036) (lf 3309935)) (node (lf 468400752277372964) (lf 15906611405) (lf 140203773452495) (lf 876611)))) (node (node (node (node (lf 548883) (lf 15772336214) (lf 548883) (lf 548883)) (lf 385059) (lf 16040714439) (lf 811059)) (node (lf 1216014783430647814) (lf 3557187603) (lf 122610110881991) (lf 1153061708313116862)) (node (lf 1761431) (lf 4094074925) (lf 140202833862871) (lf 3293509)) (node (lf 29139809902597) (lf 118211393151111) (lf 468430992672604198) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 136354877866086) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 15101206733) (lf 16712114357)) (node (lf 114908697043081) (lf 101716973625493) (lf 16711885013) (lf 3350935)) (node (lf 14698373275) (lf 4228358177) (lf 53332622934096) (lf 3260753)) (node (lf 125905692565637) (lf 647245) (lf 909419) (lf 123156577386536))) (node (node (lf 4764917767) (lf 4228243495) (lf 102157552558725185994768402) (lf 1007707)) (node (lf 10403094675) (lf 101167016493206) (lf 1810525) (lf 3326235)) (node (lf 990895282853150860) (lf 1728707) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 11745419399) (lf 1679437) (lf 1957999) (lf 136351522422836))) (node (node (lf 9740061023700435124228) (lf 3288719401) (lf 121510330785989) (lf 67077457805372)) (node (lf 12147925139) (lf 12819341499) (lf 1008927827197329612) (lf 3309867)) (node (lf 1318945) (lf 125907840311429) (lf 130307497681061) (lf 3219847)) (node (lf 97318121824421) (lf 1695823) (lf 17248936173) (lf 16643981379)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 2007267)) (node (lf 11745222791) (lf 12550840499) (lf 999917878962176150) (lf 17249067233)) (node (lf 2214780937) (lf 1564735) (lf 17114603743) (lf 3227975)) (node (lf 55528894275589) (lf 14564253893) (lf 131407143297191) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 17046683755) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 123709085556881) (lf 2039929)) (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 6376104027) (lf 3244301)) (node (lf 12684845197) (lf 4161241136) (lf 123710025212121) (lf 3342675)) (node (lf 1026919682362613892) (lf 745539) (lf 1958123) (lf 15771959336))) (node (node (lf 13355786375) (lf 4058562945784431820814) (lf 14698602707) (lf 8255135803)) (node (lf 14161207443) (lf 16711622837) (lf 53332555767885) (lf 3260709)) (node (lf 12819062935) (lf 46734412128261) (lf 57731139264581) (lf 3195245)) (node (lf 1384489) (lf 6241755205) (lf 13503516619794991923246) (lf 14362001475))) (node (node (lf 92918464454789) (lf 3288670225) (lf 8117540287063797563540) (lf 69827243663423)) (node (lf 14295408773) (lf 12819325083) (lf 53332690001999) (lf 3195187)) (node (lf 6509830161) (lf 56630687948871) (lf 1062975421309026468) (lf 9664225296)) (node (lf 97318121824393) (lf 6375989319) (lf 17248919761) (lf 117661971955796)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 1513262256791076940) (lf 2056403)) (node (lf 1187857) (lf 12550824083) (lf 123709622509781) (lf 3187075)) (node (lf 2147663880) (lf 1564859) (lf 140202699579599) (lf 3195211)) (node (lf 99517413531813) (lf 14564335813) (lf 130857387475110) (lf 1925155))) (node (node (lf 13221798021) (lf 15906218149) (lf 1712273) (lf 141303956054201)) (node (lf 1204243) (lf 12416606375) (lf 8255168603) (lf 3178773)) (node (lf 12684796045) (lf 4026925088) (lf 9445746397716005191888) (lf 3162463)) (node (lf 56627600613383) (lf 1794253) (lf 7315693645) (lf 13087703092))) (node (node (lf 13356032135) (lf 16040468655) (lf 1744981) (lf 1144052309766652090)) (node (lf 3556941843) (lf 1531963) (lf 12839366271999406669900) (lf 3227943)) (node (lf 14966841495) (lf 14295867589) (lf 59930430971973) (lf 3162479)) (node (lf 26940786647049) (lf 14832771277) (lf 16040911023) (lf 15301640259))) (node (node (lf 756683911430455428) (lf 11879702673) (lf 9003002018649834291348) (lf 69827176546366)) (node (lf 5838659603) (lf 9224227824150620029082) (lf 69825364418639) (lf 3326259)) (node (lf 15100813457) (lf 12027736546106338197510) (lf 1892455) (lf 123154966773776)) (node (lf 828759099802173604) (lf 6375989263) (lf 130857723101360) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f61bb84f70909 0xace159861b0579 0xaf607a81ab0626 0xaca41fc2950599) (w 0x1a02420c0f5034a 0x111424348438c9a 0x8ec11e8144908b 0x19a43048462908f)) (q (w 0x212e30486809093 0x14540b5805d082d 0xdca426c25b04be 0xa92427c6330c6a) (w 0x147c24a485181d2 0x215626d853090a7 0x15de2bb86170af9 0x166a134c2690139))) (q (q (w 0x187c344457d8c4a 0x145428583cc90af 0x216e308848690b3 0x11e401e80f10039) (w 0x186423b485d88ea 0x187c23c447788fe 0x217e222846488ff 0x218609280ef0289)) (q (w 0x218e28683810935 0x3ec432c36708f5 0x1b863b286e090cf 0x1f02434c54d0b11) (w 0x1c7a435c7cf095e 0x18b4320486d8ede 0x21c6195822490df 0xb32439c32905a1)))) (q (q (q (w 0xe1c2ce48758652 0x21e61c3849890ef 0x19f243dc511092d 0x11d243ec4850c12) (w 0xa5443a487f86be 0x69c41282249103 0xe2424d4883833e 0x221e2d08814910b)) (q (w 0x1b2a444c35f08ed 0x8fc11246ab8d56 0x1bbc3a287248d97 0x892445c2170772) (w 0xb3a446c5b70bc6 0xa6415b488f8392 0xfec200887c9123 0x21f61c4801c8803))) (q (q (w 0x1bc2449c3170599 0x1262378c2170d5e 0x22561c486470c32 0x1b1a44bc60f0ad1) (w 0x13b41e646c78ed6 0x8d4112489989ca 0x1fc63f8801c9137 0x11da44ec3890931)) (q (w 0x227e1af84ed01e2 0x892450c1cb0b3d 0xd3443e43218642 0x228e222846690fb) (w 0xb3a452c5110935 0x184423348a78c4e 0x1bbe37782169153 0x17ea455c40f0bd9))))) (q (q (q (q (w 0x4ac26648ad87ca 0xca40b5412b88b6 0x217644c885c915f 0x18a244cc1910551) (w 0x3dc23b44c5898a 0xf3400e84ed06be 0x217642e845308aa 0xeb2458c4ed1111)) (q (w 0x17fa459c41900c6 0x193433648b58b7a 0x149a45cc30b116f 0x58c20684c98992) (w 0xd942bc48bb82d6 0x22fe32e8628917b 0xeb2460c0dd0551 0x19b2461c35f0862))) (q (q (w 0x13e424248c58c16 0xee44368760918f 0x79a465c5d71193 0x1a4c32048cd8312) (w 0x23463b586a2919f 0x1c82469c0110dd6 0x23461dc801111a2 0x19aa46ac17902d5)) (q (w 0x1dac39048d78b7a 0x236e303856691b3 0x231a46ec2950571 0x5dc29a48df888a) (w 0x238e0c8856891c3 0x36a356c6af0d59 0x37423446af8532 0x239e2de866891cb)))) (q (q (q (w 0x23a6231860d0ac9 0xadc18f823b0449 0x23ae14a883f0572 0x18a2476c0ef0039) (w 0x1e41d648ef8536 0x2246077889091e3 0x892479c19103cd 0x9b419f48f58536)) (q (w 0x23e6185866c91ef 0x14c247dc39b0c05 0x17142b948fd82ea 0x2406074846491ff) (w 0xf32481c4d911f9 0x180c2fe84050b92 0x17242fd4905869a 0xf3432082250736))) (q (q (w 0x16ec30a86590cb6 0xb04347868b081a 0x8e42fd439b869a 0xca434542398c06) (w 0x7441cd86430c2a 0x128c320439b8b2e 0x8e42e649078c5a 0x196c11249098bf6)) (q (w 0x2436185833e9217 0x5e43bb490f82ea 0xc2c47b88fa9223 0x5d42cb863710d6) (w 0x201247dc64105ae 0x235c2fe4913895e 0xc2c0ba890d04da 0x245e28d8496922b)))))) (q (q (q (q (q (w 0x243413b843f0ef5 0x9b448649198c06 0x1eac0ba89191237 0x18bc31687c10396) (w 0x245247dc59711f6 0x47a48ac64d0b2e 0x24543e0491981fa 0x2014321862d0c5e)) (q (w 0xe6c47d86430c5a 0x245620c853491f7 0x15d248ec64d0cd1 0x1824232491f91ce) (w 0x193426c88f89243 0x1a9435180109247 0x1a96315891e8d47 0x247e0c481911052))) (q (q (w 0x3a4492c61108c9 0x24a63158572924f 0x3a4493891f054d 0x13642ca87bb1242) (w 0x23ec074839b0396 0x248626c8924923f 0x6240c886a51011 0x16541c38921054e)) (q (w 0x247c26c864d10be 0xa9a352c8fb01d2 0xe1c3d6491f924a 0x1364074885f0d4a) (w 0x482352c8fb0396 0xf842e6492182ea 0x59a492c5fd0c06 0x237c3e14927824e)))) (q (q (q (w 0x18bc3e8892b870e 0xc04336492d86ea 0x24ae1ba892a925f 0x1f42498c06d023d) (w 0x24d6321893385ae 0x190c49a82d71255 0xe6c47d86a5125a 0x23ee22b88be8d4b)) (q (w 0x46a495c6f10ed1 0xf64334492d81fa 0x245648a85fe926b 0x23d60e888f50599) (w 0xad248ac4d91229 0x71c1124937852a 0x234e46982169273 0x237249dc1ad126d))) (q (q (w 0x192c33448dd85ae 0x3a430582a4927b 0x1e9447cc8f90616 0x1bae3758216927f) (w 0x250623286090cd1 0x15924a1c60b0cd1 0x1c841dc49458c0e 0xc4c18882248e43)) (q (w 0x25263498838928f 0x252e23186090cd9 0x14744a6c1290999 0x5e405e494f8cb2) (w 0x254e01d82b692a3 0xa9a4aac23b056d 0x214122495781d2 0x256e0ba853292b3))))) (q (q (q (q (w 0x20fa4aec2d7126d 0x182c340495f85ae 0x258e26b846292c3 0x1a7634f869d0021) (w 0xada34fc0e90241 0xec4764965928e 0xb5c4a3895d056e 0xd34476c1d1052a)) (q (w 0x3a442f496780be 0x122a4b5c4d912d3 0xca4348496d81fa 0x14c44b8c4f112df) (w 0x25ac0ba88df0fa2 0x185426c859706ea 0x23e43e148df8c5e 0x237e31784d911be))) (q (q (w 0x1f42485c5bb1215 0xd34349883911da 0xdd446388df00be 0x14743484973888a) (w 0x25ca4bbc65912eb 0x23e24b4c4d912d2 0x13c4298497389b2 0x203c46f896692f3)) (q (w 0x1a944b489730f86 0xd4c23148df870e 0x25a609483cc92cf 0x25ee07e80dd0235) (w 0x24aa4bec4450911 0x1a0412a85d70632 0x18c08f492b8cfa 0x26063b686d092ff)))) (q (q (q (w 0x15e24c1c4af0c8d 0xb5c4c1498586e2 0x13e429849878c5e 0x18bc40088ec9313) (w 0x261c46f834d00be 0x261e072812091db 0x9cc49583f50a65 0x1e542bf867d121a)) (q (w 0x201432681750ffe 0x1a4c40284f90d26 0x23b43e081cb0f56 0x235a352c8df0d4a) (w 0xe1c3fb48d78616 0x522352c8df0d4a 0x12bc42e48df824a 0x2176316805f069a))) (q (q (w 0xa92476c0850171 0xc2c152498b918a 0x1b363b686cc931b 0x2e245ac26d1169) (w 0xe0c42e498f850a 0xdc423b485d8d4a 0x1eb427c87ba9323 0x265609280da9327)) (q (w 0x115414e899781e2 0x266e19186909333 0x267631684af0c81 0x18a422188c71291) (w 0xdd442e85bb101e 0xafc1c3899d0b2a 0x1a9431684af0c8e 0x1a9609481488b2b))))))) (q (q (q (q (q (q (w 0x19b2067c0cf02c9 0x114424b485d89b2 0xbf417d86289293 0xbf613b833e85f7) (w 0x14141dc886d0e81 0xbce179831490db 0x27218ac65b1335 0x3f4244409d84c6)) (q (w 0x267e2de86709337 0x190a4d0c0d708b9 0x19224d1c62f05ae 0x3a415449a58962) (w 0x26a61858191134f 0x18ac3168829100a 0x26b625886409357 0x1eec4d187d11356))) (q (q (w 0x16541cd881f0396 0x59c20889688737 0x25a61a6885902d6 0x11da4d5c5110a81) (w 0x1a6440f49af86a6 0xe6c349839b0b2a 0x414096816c8737 0x183c2b349b1863e)) (q (w 0x18b44c149b3854e 0x18b42518646936b 0x1fb44d08628936f 0x26862dd83cb0b72) (w 0x190a4dcc0930175 0x15442ce49bb8d32 0x26fe042814e937b 0x254e14a895312b9)))) (q (q (q (w 0x85c0ce89810dcd 0x115c28384949303 0x42422c84989383 0x271628b868c9387) (w 0x1cac384c76f0e11 0x17402f82ce938f 0x17442e9888a9393 0x273621d83ac9397)) (q (w 0x7524e7c5510b35 0x189c45382cd04c2 0x274e217854893a3 0x21663df87cd10b1) (w 0x210a4eac4eb0a91 0x24c13549d7862e 0x276e0e882ca93b3 0x25224eec12705fd))) (q (q (w 0xc41594949893e 0x173c2cc49df805e 0x226e12d889a93c3 0x1a224f1c61d0d15) (w 0x1ab400849e58bb6 0x279e287849a8d5b 0xb3a4f4c055059d 0x24c0b549eb83a6)) (q (w 0x27be04880ba93db 0xb2c2f185db03a9 0xc9c19049f18d16 0x27ce21d86048643) (w 0x27d631981b10571 0xb3a4fbc2650595 0x27e614a883f04c2 0xae24fdc54d0b15))))) (q (q (q (q (w 0x143c24b495592aa 0xb44131816a93fb 0x110405e49ff864a 0x280e01b814e9403) (w 0x23aa502c54d0b1d 0x10ec1d548eb93f2 0x15402c80b4940f 0x282e02d82ca9413)) (q (w 0x28362e283610ae5 0x16624f0c37513c1 0x193433f4a0f8aa2 0x284e1c58a069423) (w 0x1a3c34685e31215 0xee446c870a942b 0x285250bc35d11b3 0x21c62ed831510e2))) (q (q (w 0x6d22bdc61d0af5 0x9a250cc037047a 0x16404e4269882a 0x197e2dd865e813b) (w 0xe522f6c5b70bd9 0xd442a94395869a 0x11761a7845c8aa7 0x213a1b9c34b06e5)) (q (w 0x1294431484f8696 0x17362da85cc90c7 0x2572455c5b71155 0x18bc46e495d8c5e) (w 0x286e34c89a491bb 0x7022e1c5ad0b85 0x60c0e141c18306 0xa4e0c282928387)))) (q (q (q (w 0xd72227c347089d 0xd141be435d8686 0xdfe1a2837e86fb 0x17620ccc1810331) (w 0xd0c1ad45d98b5e 0x17562d785d486b7 0x153a2ebc5af0bad 0x6040cd454f8b62)) (q (w 0x6760c0819c8337 0x254a45ec6311179 0x18c44c2495385ae 0x22562548894930b) (w 0x25a2482c21d1209 0x13fc200496982f6 0x272e2d789ca8803 0x4212ec25d1099))) (q (q (w 0x1a8400846a98d52 0x4635380108d43 0x85a353c6e7042d 0x1bb410b46e78dd2) (w 0x1ba637c8292842f 0xa4a376c6fb0525 0x1bf414946f78dee 0x1bd637a82928df3)) (q (w 0xee2149c6ff0525 0x1c7c1dc46fb8e3a 0x1bfe39183b88dfb 0xee238ec7250771) (w 0x1cd422743b98e4e 0x1c8e39b844e8e3f 0x153a227c733089d 0x1d2c2a747258e9a)))))) (q (q (q (q (q (w 0x1cce3a7854e8e4f 0x1c4a2a7c7490a9d 0x1db439f47138eda 0x1cde3b6875e8e6b) (w 0x1bd2353c76d0d4d 0x1db437d46f58eda 0x113e3b6844e8df7 0x1b4a2a7c76d0a9d)) (q (w 0x1dbc3ab46d38ede 0x1a863b786a08e7f 0x1bda373c76f0dcd 0x1dbc37e46f78ede) (w 0x1c9e3b787268dfb 0x1b02358c76b0d61 0x1dac36a46c18ed6 0x1b7e3b586de8dab))) (q (q (w 0x1c5a385c76b0e15 0x1dac37447178ed6 0x1c963b587248dd3 0x1c3236bc7650dad) (w 0x1d94397470d8eca 0x463b280108e5f 0x1bfa10bc765042d 0x1d1435d46ff8eca)) (q (w 0x1c3e3a2870e8d77 0x1cc238cc7450e31 0x1d1439d47318e8a 0x1aa63a286a88e77) (w 0x1af238ec7450e39 0x1c1436d46bd8e0a 0x1b3e38286ce8db7 0x1aca372c7050dc9)))) (q (q (q (w 0x1c1436246b38e0a 0x1ae638286b88d8b 0x72149c7050525 0xf0c00e47058fda) (w 0xd3e1a7801c8787 0x721a5c34b0039 0x1fac00e47458f26 0xd061a0801c8e93)) (q (w 0x721a6c34d0039 0xef400e435186a2 0xf261e4801c877b 0x723a5c7a90039) (w 0x1f5400e474d8fc2 0x1d5e3fa801c8e9f 0x723afc7d90039 0x1f7400e47658fca))) (q (q (w 0x1db63df801c8ed7 0xf3200ec7790039 0x541e6401b8036 0x6600c83cc802b) (w 0x1cca1e6c62f12a5 0x61c2a74733830e 0x1c9e0c387268a9f 0xb42392c1870e49)) (q (w 0x6444d9476f91ea 0x1e4e0c8856c8ef3 0x1ea60c888970545 0x1efe147828d11a5) (w 0x1f5615482a5031e 0x1f6621d83650759 0xae44aa80310369 0x6400d87f08fbb))))) (q (q (q (q (w 0xeb23f0c835002a 0x16723f2c43b06d2 0x10d42fd47eb8396 0xc8416647ed8b8a) (w 0x8b41ec888a8feb 0x21362b385690b5a 0x14fa44bc1a50571 0x15f247ac5130852)) (q (w 0xd4c2b249538bb6 0x28760e5859a9367 0x28862a88a1f8bb6 0xb3a511c35308f9) (w 0xad2512c1111412 0x1c1c1ad42b58076 0x159c3038668944f 0x112422388d09453))) (q (q (w 0xacc0c485689457 0x11a423180dd0c1a 0x22a645482a4945b 0x191631684a30c89) (w 0x28be0de81bf11a5 0x79a518c10f107d 0x3bc3a74a338376 0x31e0638122946b)) (q (w 0x79a51bc29713b9 0x36a51cc1830302 0x49414c8459020e 0x20c3a68a3b81de) (w 0x40c00886c8947b 0x39c070804d0d93 0x28e4090811f03d6 0x29062ac8612947f)))) (q (q (q (w 0x118a521c0dd08cd 0x13d42984a4589a2 0x15743094a4789a2 0x292e26785309493) (w 0xa5406e81890575 0x159c0c9835a949b 0x128423c4a4f8aca 0xd02529c0f914a3)) (q (w 0x214a52ac0f301f6 0x146c3f04a578702 0x643ab4a598a42 0x2f252dc839002a) (w 0x27ba52ec08300f2 0x21405a49ef80e6 0x159c3cd4a5f8122 0x1d5a530c181030e))) (q (q (w 0x4344424a638222 0x299626c8534910b 0x299e2d685b30cd5 0x53c0d583e70489) (w 0x28f4112801501ea 0x24c09481270e9a 0x5ac0b38091012a 0x11e21f3ca3b104a)) (q (w 0x16cc3344a3d81ba 0x114431a8a5294d3 0x19b4327886c94a7 0x43444e4a6b916e) (w 0x29be035835a94db 0x19b2538c5210935 0x27bc3f84a738ca2 0x18d44334a7594ba)))))))) (q (q (q (q (q (q (q (w 0x139427687e090cf 0x1144250847914ae 0x1fc253bc63501f2 0x19fa53cc107021a) (w 0x118a53dc24b049a 0x180253ec3470686 0x48253fc67f0b9e 0xa5415d4a8181ba)) (q (w 0x47c02681e89507 0x1bec3944a8580ce 0xd245274a878842 0x108439587090dfa) (w 0x293e1c384948e13 0xac1ad86ad0e21 0x1afc0764a898686 0x128424b4a8b8d3a))) (q (q (w 0xc944ec4a8d88a2 0x177c547c1d113b3 0x1dec40087fd044a 0xac0904a91951a) (w 0x2a562d885669527 0xb9c54bc6e90dd5 0x2a6e2eb867e9533 0x29a254ec2e30c25)) (q (w 0xfcc5438a698b5a 0x19a42df84f50a6a 0x1ba43094a9f8c9a 0x1e4400783490dd6) (w 0x29a454f8305068e 0x22dc115864d14f6 0x184a54fc2a104ee 0x8ac3384aa18a9a)))) (q (q (q (w 0x23a2552c5c11547 0x1082553c5bf06aa 0xc14554c6ef0e62 0x29f41f98a6914d6) (w 0x2aae1828a7294d7 0x17fa535ca6b0a69 0x16343ce8aad8bb6 0x1c4c39b837d0bb2)) (q (w 0x29842de84210e52 0x60c00581870f46 0x2a94136826f14d6 0x2a9c29a83f30832) (w 0x2514334458d84ee 0x2aa2394c5bf07a2 0x14d439483f314d2 0x271c21047379556))) (q (q (w 0x6040c3856906b6 0x2a941378737000a 0x5d429a872907e6 0x271e2ad8612800b) (w 0x2a7c2c682770009 0x163a002c8fd02ea 0x9244fd4a6b809e 0x39c0904aa5849a)) (q (w 0x15342b34aa980d6 0x11a41aa8a2a955f 0x1622558ca7d08ca 0x2ad61fb8ab387fa) (w 0x2012549c06b1525 0x1345354ab7951a 0x2ae62ed860294d7 0x15b255dc54d0ac9))))) (q (q (q (q (w 0xb4a55ec3d707b6 0x1d8454d4abf821e 0x16c444586fd0632 0x2af42b38aaf0c0e) (w 0x16cc2d7867c9537 0xc6432a86809583 0x2b161ed85649587 0x2b1e2ed843f0bfd)) (q (w 0x176c564c3870b31 0x2b362a68a6a9597 0xe9a567c45108f9 0x1aac0814ad1887e) (w 0x15a42a681c30dc6 0x14cc1fa867c8d57 0x16b454a4ad389f6 0x1704115866a952b))) (q (q (w 0x16c437a86128457 0x1afc22786fb042a 0x47c09080c101da 0xce237ac1df0326) (w 0x222c3338ad58632 0x2b4c37a8a951536 0x136c26c82a102ea 0x19341158a7b09a6)) (q (w 0x2a6e52987d28deb 0x18d422880f91445 0x61c3ca85691447 0x19844e34ad78302) (w 0x25164a2866a938f 0x141628284210a65 0x2a4256cc1d1128d 0x165c3fe4a918626)))) (q (q (q (w 0x186431a8691093a 0xb4c5488a830c2a 0x271a56dcab7052a 0xc1419c894505ce) (w 0xd6c28283b50d4e 0x136456b84d309b6 0x1c343978735099e 0x3b435f86c3089e)) (q (w 0x9bc08f81210182 0x77c0c9817504ee 0x1bd426982a10452 0x133c26c8a9b15ae) (w 0x113e0608a8a876b 0x53c56781790ef5 0xb3456d8a190562 0x1ff2158c2951522))) (q (q (w 0x17c0e9849b0942 0x1b0e01f834a8a0b 0xb4c2828adb0562 0x3d43a742b1852a) (w 0xb4c28282b101f2 0xb7c1828339062e 0x199c2b642b1852a 0x1c1c18e835b0672)) (q (w 0x2a5437386a70e02 0x1a6c20c86048e1b 0xac427885230a66 0x16f455082b18a52) (w 0x1c3418286510cd6 0x1b2405f80cb0192 0x2b5c54d84db03ae 0x5d454284cf09b2)))))) (q (q (q (q (q (w 0x1aac0f4472f81fa 0x1cbc001806b1526 0xac2355c175150a 0x1944087866b0b7a) (w 0x2b5c26d870d060a 0x2a82158c4cf09b2 0x30c38682b10ca2 0x1ac54580bf018a)) (q (w 0xa84355811f0236 0x2b5c54d84db03ae 0x5d454284cf09b2 0x9b413b826f04e6) (w 0x136454d8ad70dea 0x1600283b5099e 0x3162e088db0455 0x1426c8a530ff5))) (q (q (w 0x3cc3a6422b899e 0x126443384790712 0x2942158c4510942 0xed6228811b01ba) (w 0x219a355ca1912a1 0x444084874d0942 0x1bd63fd8a8d08a2 0x1192386c02903d1)) (q (w 0x2a12065c0e10196 0x1bac35486d5033a 0x32c397caab0dde 0x1f7c3cd88230542) (w 0x1cba39ac1751552 0xa8439a811b01c2 0x9bc3ef879b1046 0x1bd40ba8aa904e6)))) (q (q (q (w 0x1bd60ba853109e2 0x5400d80190e99 0x1cd61168aa28e5f 0x16002822b0de9) (w 0x1b9c3808ad30639 0xb8451c822b9116 0x127237ac33f067a 0x1a424a2c61f070e)) (q (w 0x7544a289518bb6 0x141614a82d30a0a 0x21b41fb8a05156e 0x148c282494589e2) (w 0x18d407c8a8294a3 0x28145288a85900a 0x2514299870907e2 0x7ac0c4806d0e13))) (q (q (w 0x91c18d824f03ce 0xc040eb80fd0dea 0x1bd619e8317067e 0x79c08781890e11) (w 0x8ac123831b049e 0x75c37a811f00da 0xb8418b83011472 0x8ae19f830d067a)) (q (w 0x16c43ff8a230ac9 0x134c33386650456 0x8ae19f84cf09b6 0x1bd60c9806b03d9) (w 0x8ae2678a9b0455 0x1c2622884a110f1 0x8ae00284d90455 0x7b24a2c5db0b3d))))) (q (q (q (q (w 0x11f2511c121149a 0x29462288a4d81f2 0xe9a115c1750455 0xc5c3404a9186e6) (w 0x384351872c9527 0x19c0368ab10842 0xf544744a9b94fa 0x158c33448e987a2)) (q (w 0x28ac3908463097e 0x7ac065804d0d46 0x29a454d811f03da 0x23a41f98a7d1552) (w 0x32e51c85350a62 0x2ac2550c22b000a 0x43c2824aa389f6 0x27ec0f38189150a))) (q (q (w 0x91c12a831b049e 0xc0418683170dce 0x75c19f833d1556 0x29a429884f11472) (w 0x1ca4210872b000a 0x8ac29a853107e6 0x1b1c081450580da 0xcf4555824f0dd6)) (q (w 0x7ac0268a691472 0x13608f81210182 0x1414081c1ed031a 0x1592115c22b000a) (w 0x19fa282c5ad0b62 0x2a8411546c78caa 0x10b405c422b82ea 0x3f4158472b812a)))) (q (q (q (w 0x1d32158c635076a 0x28ec1f38a5d021a 0x17d434843b582f2 0xa1413f890b142a) (w 0x1340368781076a 0x14d4298841909e2 0xc5c18084d9061a 0x1360ba833f067a)) (q (w 0xed60ba82b10ff6 0x3f41f3c1bb05a5 0x288c08f81eb0c36 0x6c1a64a23862e) (w 0x295c24a8019150b 0x128427284ed10ce 0x209402687fb08a2 0xed4267853109e2))) (q (q (w 0x136115800502ea 0x6ec0f3822f1301 0x43c51182d300d6 0x134414831b052a) (w 0xc0419e831705c2 0x141508175067e 0x16115879b1046 0x1361e883d51091)) (q (w 0x8ae38e875b0b85 0x1c821dac7690bad 0x27bc3a649818e2e 0x1272511c43f14ba) (w 0x188c29186910592 0x25142ed85990c3a 0x19a42de86049543 0x14a432684d90d36))))))) (q (q (q (q (q (q (w 0x1e0421f8aa11052 0xac43fd826d04ee 0x169c2d28821070e 0x234e18688d2956f) (w 0x19a429a83d51115 0x193426c830d15a6 0xc6418d833f148e 0x2a865508829067a)) (q (w 0x208c15887fb156e 0x20841c387df0f36 0xac600285a70b4a 0x114425089790929) (w 0x288e0bc8a22956f 0x9b413b87811476 0x2a843fd4acf8b4e 0xac42678acf156e))) (q (q (w 0xe1c3ef879b1046 0x142d385a51042 0x193c336400582ea 0x152c4d9847c8563) (w 0xc1435349b38c46 0xd6c30387070cd6 0x1ac0ef856d0ace 0x2a0a550c27304de)) (q (w 0x2a840f4818915b2 0x16f44d9859b0376 0x1e5c40785db0bfe 0x3e431a845f101a) (w 0x9dc3be843f04da 0x2a240c985689543 0x48453580c1089e 0x2362535c54d023e)))) (q (q (q (w 0x28144fd835b07f2 0x1ac0ef81dd0ad2 0x2a84405854d14d6 0x20343eb87970542) (w 0x166a0eec45f0b4e 0x202c0dd88d98bb6 0x26cc0c48aaf03ce 0xcfc18086671506)) (q (w 0x136c26980f903ba 0x1cda0eec6350b4e 0x14c413b826f04e6 0x233454149b38b4e) (w 0x1b439b80f9049e 0xcf40818301061a 0x14c4081c9b3067e 0x18d42d3879703ba))) (q (q (w 0x1cde1828ad483bb 0x26ce13782730ddd 0xcf4186831b1115 0x2a864d9833f14d7) (w 0x134c569871d0e6e 0x1f5c3cb864d09b6 0xc6c19e4ab7901a 0x1ca454f8a6a959f)) (q (w 0x1f5c3cb88b71556 0x13d429a83f3101a 0x1440485a70a62 0x177c0e8859a94d7) (w 0x204c55b8a6a953f 0x776002880903ba 0x1364065858d0a61 0x1fdc40485a70ce6))))) (q (q (q (q (w 0x2a1a55bc00503ba 0x14d4474827707e6 0x291c26c80cb0a62 0x7743fb8ab71026) (w 0x20242d3880d0fae 0x1e5c08141dd800a 0x133c31a85a70a62 0x40e002880903ba)) (q (w 0x40c3fb858d0195 0x77426785310ce6 0x32e00288090b4e 0x133c0658a6b1025) (w 0x1d7a002c00503ba 0x203c00d80150032 0x160ba80048197 0x133c26c8a531005))) (q (q (w 0x77600288110207 0x28ec2c6c17914e9 0x9dc3c4826d087e 0x19c2535c0051022) (w 0x1ac54d4a758b7e 0x1c0e381831c9537 0x166254dca9b147d 0xe1c2ed849d0c46)) (q (w 0x2b5603681ea956f 0x1fbc41987a11535 0x29dc401853507e6 0x200c55388111076) (w 0x29ac41d881114ee 0x29ae2988005104e 0x14d454385bf0cd1 0x9dc32687ef1066)))) (q (q (q (w 0x28fa53bc4f509f6 0x200c5538a8700da 0x1fbc4198a8d0a6a 0x29dc27a84fb09e2) (w 0x29ac2988811021e 0x776002882703ba 0xb2451fc61d0d21 0x176c4a28ab70b32)) (q (w 0x1c745504a6b870e 0x16642ee87e1079e 0x43c24e862308ae 0x20ec55584fb09ea) (w 0x20cc3d084f114d6 0x14c408183870fde 0x209c08185a3105e 0x16002881103ba))) (q (q (w 0x15a2081c44708c5 0xf5433441dd8a9a 0x2a6e48c849c94ef 0x293e2508451149d) (w 0x1f82550c3870755 0x2e256bc4250862 0x5d40024ad98106 0x2b6e1f98530800b)) (q (w 0x166256ec5df0b3d 0x27ea56fc6890c3a 0x13d438e4ae18b9e 0x13d43904ae389f6) (w 0xe0c2cf4ae589f6 0x111c5224ae78bba 0x20e400d8a5a948b 0x2ba60ec856894b7)))))) (q (q (q (q (q (w 0x11e2575c5231009 0x241a576c4510946 0x246424c4aef8d26 0x2bce26c853095e3) (w 0x14d257ac10f10e9 0x188c2ce441d883a 0xc044a54af7893a 0xe245424af9945a)) (q (w 0x9fc05c4a858702 0x2bf6079834c95f7 0xeb2433c45110cd 0x2c062198aff86c6) (w 0x2c0e1c085210929 0x12582c0730755 0x1e41d54b0785ae 0x1e45804b09887e))) (q (q (w 0x1cc21f83aa9603 0x2c364bc84969617 0xe8a2a9c5b90aa5 0xe8a587c3ab0066) (w 0x3cc23d4b1186e6 0x124624889d09627 0x191a15ac2b5056d 0x14254862f160e)) (q (w 0x2c5622c834e960f 0x2bd258bc64d0cf9 0xc8c3454b19852a 0xa1413f890b044a) (w 0x2c762f089089637 0x2e258fc087029d 0x276a590c27f0126 0x3e44b24b23864a)))) (q (q (q (w 0x246648c88ea92cb 0xada592c6931345 0x193414a862f125e 0xb5c4da87f709b2) (w 0x3745518530925f 0x26d43fb84d9125e 0xb5c0ba880d0f2e 0x144048b251026)) (q (w 0x24be583806700d6 0x5d44078a811231 0x2c1c16b862f125e 0x2c6c3014005800a) (w 0x24be186833e9233 0xcf2540c55f08c5 0x29f43e94aa3954a 0xa0c13e8224960f))) (q (q (w 0x14ca58dc5ff062a 0x176c58d4ab5956a 0xd74387875a9637 0x8cc0158b258b86) (w 0x157c0814b2788ca 0x16fc1aa88489653 0x2b6e56d85349093 0x2cae1fa83f10b11)) (q (w 0x17644fd4ab5956a 0x2cbe13a833e965b 0x20fa598c1c50595 0x146424a497b92f6) (w 0x2cd6083874c9667 0x166259bc2310331 0x39c2344b398bb6 0xe6c2cd4b3b86b2))))) (q (q (q (q (w 0x19aa1cdc6730b32 0xbe432f4b3d8616 0x6d2342c685167f 0x12bc3244b4186ca) (w 0x145421185469687 0x2d1e2068394968b 0x12125a4c62d08f5 0x4943a54b4b89e2)) (q (w 0x19be2df866e969b 0x7525a7c5c50c09 0x99602f82650b2e 0x267a5a8c6930c91) (w 0xd9c5a04b538602 0x1a74383835c9683 0x2d5e04280bc96ab 0x15d25acc45308f9))) (q (q (w 0x166a5adc5c7035a 0x15d25aec5990b2a 0x1a4c3214b5f8aa2 0x2d8e2a8892896c3) (w 0x2d9604982590169 0x1d2a4fbc26713ed 0x12625b3c1050216 0x3bc3a54b6988a2)) (q (w 0x2db65a0847696d7 0x257a5b7c1d31379 0x752505c2951416 0x6ec1684b7180b6) (w 0x2dd63158b6096e7 0x190a200c4010805 0xe1c1d144038c56 0x114423a4b778952)))) (q (q (q (w 0x2dee254864696f3 0x1a3c34689f71215 0xd9423a4b7d8642 0x12ac5b64b7f8956) (w 0x7525c0c2b916db 0xc4c49d4b8384b2 0x2e1607a89f49277 0x2daa5c3c11116d1)) (q (w 0x5640a34b6b81ea 0x13cc298415382a6 0x1cd419f415989a6 0x10ec2a34735861a) (w 0x11a25c5c4a51713 0x1bf435084dd06ae 0x12dc25e846486af 0x2e360748466897b))) (q (q (w 0x18a25c7c343068e 0x184a5c8c62b0aa2 0xf423c4b938c9a 0x2e5e3168b9588ea) (w 0x46a5ccc4d914f9 0x1a6429f4b9b82ea 0x2e7e46387da973b 0x14fa5d0c5e30d1d)) (q (w 0x11da5d1c43b094a 0x15125d2c0f706ce 0x10ec2a04ba78882 0x2eae0d882ba9753) (w 0x179c5d6c3830b31 0x2ec62d38568975f 0x2ece1a38345118d 0x15025dac1a703fd))))))))) (q (q (q (q (q (q (q (q (w 0xd142444bb78852 0x144c3474bb9868e 0x102c0b54bbb8bc2 0xd0c0c88bb08817) (w 0x8fc0d94bb18692 0x2efe1b2847a977b 0x1a3a5e0c5170d1d 0x2c425e1c5e10a4a)) (q (w 0x5ec5d44b11961e 0x2f1e34b89c4978b 0x1f4a5e4c3650aed 0x103424c4bcb971e) (w 0x128c24b4bcd892e 0x21ee253887a979f 0x11ea5e8cbb30fb5 0xcf25e9c47907c6))) (q (q (w 0x173c2c44bd584ee 0x2f660be854697af 0x2f6e24a805d092d 0x2f7621a84290031) (w 0x2f6a5efc38f0935 0x19025edc4510946 0x2f8e2538be18d32 0x15ca1cdc5db0735)) (q (w 0xa1c3014be586ca 0x2efe3188bbe97cf 0x1f7a5f4c4250759 0x22125f5c7e30b42) (w 0x15025f6c511094a 0x143c5c54bef885e 0x133c2748b069717 0x2fc621d8544960f)))) (q (q (q (w 0x11da5f9c06d0241 0x143c29f4bf586ca 0x2fe622a847897ef 0x15e25fdc25b0c01) (w 0x14542a04bfd8aa2 0x30061c3859e97ff 0x300e275817b0a81 0x13325ecc51717b1)) (q (w 0xc2c1514c0589c6 0x10e404380bc980f 0x302e2a885729813 0x22cc29a4c0d86ca) (w 0x16842b248b38242 0x2de2607c3490686 0x115c48b4b7986ca 0x304622b8496922f))) (q (q (w 0x188c2bc8bbd0ae5 0x72c1014c138c32 0x1fa4190876e982b 0x30662e38576982f) (w 0x306e309828b05a5 0xd241a383170cee 0x307612885d88cef 0xcda60fc1cb059d)) (q (w 0xae2610c31704da 0x70a611c2950c66 0x8f40d94c258dbe 0xe2c14e8340984f) (w 0x7c43f581a905a6 0x15cc11f8c1705ba 0x301a60bc5510af2 0x7c416e4c298516))))) (q (q (q (q (w 0x62461482cd05a6 0x164a615c2a10af2 0x1a4416985cf0376 0xd241a2861d0c4a) (w 0xca460b87e31856 0xa8446387f306ca 0x122424284f101fa 0x18c43eb8345068e)) (q (w 0x30ae2e38574982f 0x305c616c4ab0fb5 0x305e5c787d30c6e 0xca4617c95305a5) (w 0x12ac3ed88c70fe6 0x3f45c787d30396 0x1e9c1a283470912 0xba419c4c319762))) (q (q (w 0xa3415286130226 0x70436e86e70606 0x16242b48251032a 0x30c43f185a1140a) (w 0x122460b87df1762 0x1f9c3c88347068a 0x1f5c1a48343001a 0x19d44b787f29763)) (q (w 0x19d62e784f10c96 0x2a6419c82e3152d 0x1e4600787e70f22 0x9cc19e86770639) (w 0x1bdc37087010382 0x343c8820b0dda 0x19de12881bb001e 0x1f6c23384ab0fa5)))) (q (q (q (w 0x184c33b81750226 0xd142c4858f0cea 0x3f41a48343068e 0x13e461687d28ceb) (w 0x21d406e87f308ce 0x1f7c16a81a71846 0x19d42d285a10f4e 0xd14244848501fa)) (q (w 0xa543eb8343068e 0xb4a33acbb10f7a 0x2143bb46778652 0x2c1c1898277029e) (w 0x5ec06e8113067a 0x1f6c25587d31146 0xc7c3d38bb3044a 0xb4c16a8317064a))) (q (q (w 0x1f5c1a187e9059e 0x3f45d887bd052a 0xd0404482248def 0x5240a78125024e) (w 0x5ec06e8b07128e 0x1fa43e984b31146 0x1e463eb86370686 0x74c3c884ab173d)) (q (w 0xd1c1a286f703a2 0x1f8c5d887bd0fae 0x4b417f46f78cea 0xaac112890b0682) (w 0x154445e81ad0362 0x4b619482950fd2 0x9b413b8ac70eed 0x16f45418301067e)))))) (q (q (q (q (q (w 0x169c2b485650312 0x1f6c0ba812d0fbe 0x1e4431a84ab14aa 0xb540e881d30f4e) (w 0x1fcc19482cd0cee 0xd241a180fd0dee 0x1f8c5d887bd052a 0xd1c1a284890cea)) (q (w 0xb5415b412d8fae 0x1bde250812c8ceb 0x1e4616a81a71845 0x4b42528b990fb5) (w 0xce2096c6f70fa6 0x10a458e46f78616 0x1d3a52ac6970776 0x200400c80150036))) (q (q (w 0x28de1918a36952f 0x9fc112890b128e 0xe4c58a4ac7850a 0x51a58ac49b092e) (w 0xe5258ec4eb010e 0xe8c1d6840f00ae 0xf6c25b83b8973f 0x21be256886e9763)) (q (w 0x70260bc03f0365 0x30b62c4858f04a2 0x252a618c5510fd5 0x3cc3574c3389b2) (w 0x3340674c3588aa 0x1efe3df82a4819f 0x2cca5bcc63116f1 0xc3c3364b3388ae)))) (q (q (q (w 0x21fe273887e986f 0xc3c15182310ce1 0x30ee1f8837e9873 0x301a61ec6930f45) (w 0x211261fc181030a 0x30fc3c74c4189f2 0x1e343c8879a8f1f 0x1e5a61fc5a50b42)) (q (w 0x1e52621c62f16f6 0x310c4da84f91206 0x42c3a24c4385ae 0x311e07a8744988b) (w 0x26ea61ecc431879 0xce24ddc2d70c5e 0x30f44d14c43862e 0x1e5a4ddc9bb0f32))) (q (q (w 0x1e7c4a34c3d821e 0x312e26788b69893 0x225e31a80fb112d 0x219a447c111111d) (w 0x43c16748678942 0x313e30c80da989b 0xb3c0e480ef188d 0x80a628c2d5052a)) (q (w 0x3114629c1a5005e 0xb2606682d50592 0xb24165805b188d 0xb5414a8c51019a) (w 0x13e40b985328593 0x314619282d0988f 0x11145c94c55838a 0x61c0c286350f2a))))) (q (q (q (q (w 0xb440828c4498af 0x69462481c5064a 0xa5462b82b70572 0xaca622c2c905aa) (w 0x315e0d28c49928e 0x41408581c50e8a 0x1e8c43a83290596 0xb5414a879f188a)) (q (w 0x6940ff4c458592 0xb2c084825b0e8a 0xb5444781c513f2 0x311461e4c59852a) (w 0xb243cf8c56987b 0x31143cb82d518b2 0x8940cf8c4898af 0x1d1422c80db05ee))) (q (q (w 0x316461e883f18ae 0x1e7c6228797111e 0xb2616482d5052a 0x1dc217bc1d1139d) (w 0x18c1a9837515a2 0x7a4233858f04ee 0x3e43ca84451472 0x61c0c081830b4a)) (q (w 0x1e8406e82c90f1a 0x16f42b349cf9376 0x10fc17b85ff0f36 0x9b413b87710bbe) (w 0x30f60c381811472 0x169c3cd85df05ed 0x273c61ec79d187a 0xb243c689bb0f42)))) (q (q (q (w 0x31161c389bc939f 0x177c3cb81d11801 0xdf438b87629893 0x163c2c583f90bb2) (w 0x61c00581830ce6 0x26ec3d085a5041e 0x1a6a005c2c90f1a 0x180c1d5820f894a)) (q (w 0xdd42e78771087e 0x162c136827700c6 0x60c51c81e90b1e 0x1e842d281870302) (w 0xb243c689bb0016 0x3126624879d0f2e 0x2c3ce49cf939e 0x184c32687a28017))) (q (q (w 0x1e5425984450d2e 0x16f4557879b06ca 0x180c2ff83a70756 0xdd42e78771087e) (w 0x162c136827700c6 0x60c51c81e90b1e 0x12040c38181030a 0xb243c68c3f18af)) (q (w 0x26ec3d08c49139e 0x1e344dd87a1187a 0x43c24e49cf8592 0x19f422184f1187b) (w 0x1e8c2e7864d0c26 0x6141c38acb0b32 0x169c3cd8551030e 0x239a61fc5a50f3a))))))) (q (q (q (q (q (q (w 0x2dfc624c573099e 0x13e43ca879906ca 0x184c33e8443088a 0x173c2ed87a30c9a) (w 0x31662a88187030a 0x1d14112865d0035 0x15cc0d881ad0b8a 0x11143ca8365117a)) (q (w 0x1e7c0c2864b0c26 0x74c31989cf030e 0x15442cc83830b36 0x16943ce85a70f36) (w 0xb243c689bb0f42 0x13c44b787a28e8b 0x110c30984850c9a 0x16641ba87450c52))) (q (q (w 0x15440c3818518b2 0x30fc3cb85a50f3a 0x1e342d3879b0c66 0xa544dd87a10592) (w 0xd942b4879a8e8b 0x1e5425583ad06a6 0x1e860c38181088a 0x17fc2ed869b0c09)) (q (w 0x7a40368771087e 0x28e413681810306 0x1e343a28c570f3a 0x2e4a61fc9bb0592) (w 0x176c3d18c3f0f42 0x315c3ce843f0bfe 0x28e41368187030a 0x7a4036877100c6)))) (q (q (q (w 0x1e343a281810306 0x1d9a5c9c9bb0592 0x2b4c2eb84210e62 0x14cc29883d30cfa) (w 0x1a6a61fc4f902ea 0x110c3d086291216 0x13c418a87a28f43 0x1e8430984850c9a)) (q (w 0x3164301859906ea 0x18cc2e38551044a 0x315c3ce843f14c2 0x1e7c0c28b930b7a) (w 0x9b44e78295030e 0x1b43b880631472 0x6040c189bb03d2 0x616164878d0e8a))) (q (q (w 0x2c3d0c5511595 0x6143cb864d0f46 0x2e3a285bd14c2 0xeac2a085071509) (w 0x1e64252817f0fca 0x133c529879509b2 0x10fc53085c50cd2 0x18c3cf85bd0016)) (q (w 0x60c0f4806d0ee2 0xb243c687450302 0x83a005c1850f2e 0x83e2a88aa11596) (w 0x173c107858b0f39 0x60c21f86050bfe 0x1d144dd826d030e 0x1e5625283ac841f))))) (q (q (q (q (w 0x15a43cc8353087a 0x2c107879b000a 0x1b43b881850f2e 0x60c51c81e900c6) (w 0xb243c681870302 0x12845df400b8e8a 0x188c45e418188a2 0x6162a88ac88307)) (q (w 0x12720c3c6ff0e3d 0x19f2107c6910c3e 0x217a164c64d09f2 0x170c335471f89b2) (w 0x71e0e38adc8e8b 0x11f2005c00b0f1d 0x233a3b8c63106ca 0xb64323478d895e))) (q (q (w 0x1e5e26c84648f1f 0x26e23ccc0dd135d 0x13e447e427b84f6 0x1e76192816a8f37) (w 0x1e7e21d84ab0a91 0x2b4c1f88609118d 0x26be20c85328f47 0x19224ddc175067d)) (q (w 0x13644c549cf8952 0x298621e8a5c9473 0xd243994aa182fe 0x1c961a487248e67) (w 0x1c9a2a7c3490a9d 0x18b457647278692 0x282e16b8a0a9593 0x2de256ec451179d)))) (q (q (q (w 0x12ac3ec4aed8942 0x23d634b88f48fb3 0x2812528c63514a1 0x16844fd4a058b42) (w 0x2b362d08acc96f3 0x2dfa49dc6331275 0x5fc58e4b7f8c62 0x2e4e2d68bb0963b)) (q (w 0x2122557c5a1155d 0xf1c52a484989ba 0x259631a896494ab 0x7725d8c17117a9) (w 0x8a40624bcf8b46 0x2e064aa8b80818b 0x23a2553c4dd154d 0xf4c39448e987a6))) (q (q (w 0x13626e804c87a7 0x2082394c6351701 0x1e225c0c5a50b4e 0x1dca62bc7b900fa) (w 0x1e0a62ccb6b00e6 0xee262dc7810b42 0x238a62ec4d109ae 0x317e2d088e38a9a)) (q (w 0x31860df806703d1 0x2e9a5aac00b16a9 0xb643214c638d2e 0x319e2a9862898cb) (w 0x1222634c43d0a91 0x1cba635c44d01fe 0x12ac29f472f904a 0x3045444c6d8876)))))) (q (q (q (q (q (w 0x31be0058121023e 0x1eea638c0ff090d 0xddc4684c738b4e 0x2c422848501fe) (w 0x1bf43a0850291a3 0x31de3f9883718eb 0x11e257ec0fb15f9 0x2bf423e8c79872e)) (q (w 0xee426a846298f7 0x2c3568b5518fb 0x137449a846298ff 0x19b401588d29903) (w 0x234e005846508c6 0x72641c2290339 0x1e1c00c80150036 0x10d42758544990b))) (q (q (w 0x32260748778990f 0x19b233ac2950ce9 0x5c45974c8b861a 0x27061c389c0965f) (w 0x323632984fd0cf9 0xdfa647c17d02c9 0x2b0c4e54c918e36 0x17042a084f10cfa)) (q (w 0x22dc33584cf09aa 0x222a649c00b0c9a 0x325600584fd09fe 0x52428c28d10a1) (w 0x22ba64bc4370856 0x11f2134c59904d2 0x24aa457c6170c46 0x2c4e5492b8016)))) (q (q (q (w 0x1f5600587d49397 0x2132517c00b145d 0x2c34e484d8016 0x4600580108d3b) (w 0x28aa350c00b0d41 0x2c3564a2b8016 0x1a8e00586a28d5b 0x1bba354c00b0d51)) (q (w 0x2c37846ef8016 0x1bae00586ea8de3 0x1b9a353c00b0d4d 0x2c10b46e78016) (w 0x2ac60058ab0842f 0x222a364c00b0d91 0x2c54c488b8016 0x26ce00589b29533))) (q (q (w 0x113a545c00b1515 0x2c544444f8016 0xd5e00583569513 0x21ea005c00b0f7d) (w 0x1aa437747bf821e 0x2a1c13a888a90f7 0x32662a88a1c84eb 0x1c241c382c50b3d)) (q (w 0x17fa64dc62d16f6 0x8d42ff4c9d8bda 0x1aa436c4c9f847e 0x18ac6324ca18336) (w 0x1bac36f81c09947 0x5400c876a994b 0xee2653c81b0036 0x42424b4ca98d5a))))) (q (q (q (q (w 0x5440a74cab88b2 0x644153414d829a 0x1bec39c84de82a3 0xa940148ca08e73) (w 0x85c3814ca18546 0x32b616a89368e07 0x32be27b84f30e41 0x1a42658c24d0bad)) (q (w 0xb5444b4cb38642 0x18d407d847c912f 0x16d43188be4996b 0x1a9c3834be58b72) (w 0x166c02f8598996f 0x1c1265cc5b90b6e 0xad415b862901a6 0xdfa15ac5b90b76))) (q (q (w 0x19fa38bc7210e2e 0x3a43e64cbb9396 0x6ec1654cbd88ce 0x33063158b7a997f) (w 0xb32661c5b71781 0x32425b8c2cb16e2 0x1bc41da4cc58d5a 0xb4c1ba896c876b)) (q (w 0x16dc2dc8a1c92db 0x15d460b8572943b 0x16e42da821d182f 0x33262268612998f) (w 0x206c34c84410bf5 0x16d42db8b5d1997 0x18d44004ccd8b72 0x333e22184450c52)))) (q (q (q (w 0x13c4288880f090a 0x19b40b784cf0a82 0x9b42dc85bb067e 0x16ec6674cd18c9a) (w 0x259c4004ccf8b72 0x2ac26784e9139a 0x1214278816b0a82 0x11041ba817f199e)) (q (w 0x259e110821d0512 0x259c669c387101d 0xafc16282c105ba 0x88410e8289199a) (w 0xafe2db85b90b36 0x44c31a84651001 0xc5c180833d056a 0x150441f8cd1099e))) (q (q (w 0x121424484f101fa 0xdd41368295199e 0x200430d8a3c92cf 0x110c22282cd054a) (w 0x122c24280fd0c22 0xc5c267854109e2 0x1f3418583370cda 0xe1c407817d12ce)) (q (w 0x19341368cb9057e 0x11042fd86971072 0x87414485b70b6a 0x166215fc3750442) (w 0x7924b3c5b70b72 0x39c0358467005a 0x13fc27e83b90d5a 0x320424280ff0202)))))))) (q (q (q (q (q (q (q (w 0x12ac400844512fa 0xdd432687e90b56 0xafc2cd81bb19a6 0x17ec34b883912ce) (w 0x16e42da85b70882 0x87414487b704da 0xc6c61f42bf8442 0x13e446386091096)) (q (w 0x20e41c38375101e 0xafc40d809f0afe 0xafe110821d0512 0x25c62db85bb12e1) (w 0x28f63e68295199d 0x28f215fc2bf12cd 0x20942d381e70322 0x1214222880117ca))) (q (q (w 0xdd4666883512e2 0x16dc2dc859b0376 0x9b44b382bf19a6 0x88410e82890f6e) (w 0x5dc1438786857f 0x2094441857492cf 0x16e42da82230442 0x28f60ba833c8447)) (q (w 0x1e1a15fca1d057d 0x287619f828702e2 0x238261fc4cf08c5 0xa1c2fd87870832) (w 0x125a470c5b50b6e 0xc2c50e4cb9894a 0x6943824a1d84da 0xb5414a82ca999b)))) (q (q (q (w 0x28743e68c21199f 0x209431982229843 0x41408587048447 0x186c16a82cf1082) (w 0xea2668c3010f9a 0x26844e4846d08e2 0xb3c15a862903f6 0xb5414a8675126e)) (q (w 0x66215ac5b90b76 0xc0415a446d8052 0x28743e68c2119a2 0x8bc1198566856b) (w 0x223c6668202926f 0xb3c08482d5052a 0x28743e682d5052a 0xa54626488f856a))) (q (q (w 0x1f3415a888f03fa 0x268416741fd943a 0x52215ac62f052a 0x206a01ac14b006a) (w 0x186c165488f8d32 0x287627c895a9343 0x9b434c890f1035 0x25cc40d490f8f9a)) (q (w 0x17ec31684411002 0xb5c3e6890f0c82 0x87414485b50b6e 0x25cc4004c218442) (w 0x18bc316881b0f9a 0x19243238c4d8d32 0x17ea610c1fd1842 0x16dc31f8ccd887e))))) (q (q (q (q (w 0x88410e82890b6a 0x136447c87cc99a3 0x12bc2548801056a 0x332c0fe8c2119a2) (w 0x7f414485b50b6e 0x126a15ac221043a 0xc2c1544c21821e 0x270c585834a9997)) (q (w 0x32aa584c3a31612 0x18645414cd18a22 0x43c64984970602 0x16fc3e6817d0a22) (w 0x20042a6856511c6 0x1f9401e8367104a 0x11041a983990d86 0x1694110821d0512))) (q (q (w 0x20b43db8835094a 0xe2438287e9057e 0xe24668870511e2 0xa2422084a51612) (w 0xad440d8221043a 0xc6c54c403d83fa 0x118c0708667066e 0x111445182310c26)) (q (w 0x317c2a685650ad2 0xda41b388251002 0x1e41ca83a706a6 0x19342d583c70026) (w 0x9b415f882d0b4a 0x2a40a34b09901e 0x228c06e8125191e 0x14ec29c84ab1002)))) (q (q (q (w 0x213c3e640a982fa 0xdcc451857501d2 0x16e42da83c11002 0x49461a4c8f86a6) (w 0x2f9441288e30f9a 0x18c0f68189191e 0x9b41a980a90756 0x2a615f882d0b4a)) (q (w 0x2ac29c812502c9 0x41405483a70746 0x5f41e383950e0a 0x2a658482bf101e) (w 0xc14055c30d1115 0xcdc27f84fd0ba6 0x111464088430cfe 0x12ac0b58801062e))) (q (q (w 0x9b43f485ab0a72 0x324e32682bf105a 0x3fc07384ff18fd 0x25f44518555090a) (w 0x20041b984451902 0x19343f485ab0782 0x4dc0b14cd186a6 0x213c07c83171506)) (q (w 0x238c27887cd0d02 0x2d0427488250a82 0x27341a98cd117ca 0x18405b83751926) (w 0x10c08580730122 0x203c0be8b090152 0x11042fd864d007a 0x16d41e085b71036)))))) (q (q (q (q (q (w 0x1694110821d0512 0xafc41681fd0f6e 0x18201ec2b5106a 0x2a603980910216) (w 0x17ea427c5d30dd5 0xa2421f8b098d36 0x16dc2da8221043a 0xad40fe86730a52)) (q (w 0xc5c46a403d807a 0xb4414a82dc856b 0x110434b85fa91ab 0xcfa649c5b50b6e) (w 0x15344124cd1845e 0x134c5438be51656 0x14cc29888551002 0x1fa42d5817515e6))) (q (q (w 0x13c45f2c2bf105a 0x16ec2d283290d22 0x1edc15f882d0b6e 0x20e4649881b013e) (w 0x8740fe8289007a 0x10644ad4cd38442 0x1a4c34485fb09e2 0x324c40d8cd3106a)) (q (w 0x7f4144803d1072 0x8842db85bb043a 0x1b54375403d8b6a 0x19a24adc19903fb) (w 0x2712649c64f09aa 0xca46614cd38652 0x335604180b69987 0x7de02a81f703a9)))) (q (q (q (w 0x2e1e0ea805f170d 0x16e42da81ef0ae9 0x33663188cd7807a 0xeaa66dc4a1170d) (w 0x874144843f03ee 0xf411081d500be 0xad419e4cdd857e 0x12ac40d852702ea)) (q (w 0xf2c1e3867319ba 0x16c10e828904da 0xf466d81d500b2 0x2f9215ac2bf0442) (w 0x1a5c661452792e2 0x2f94293881a97cb 0x1edc2d282b51072 0x874144809f105a))) (q (q (w 0x1da204fc221057e 0x32b215ac5d90de2 0xc0418587cd0c6a 0x7bc1368175067e) (w 0x281a293c03d013e 0xdd4293881b0956 0x27c66c8825140a 0x88401e81f70376)) (q (w 0x281a04fc2bf105a 0x6ec4168a0506ea 0x88415f803d03ee 0x18341118cbc8a4f) (w 0xdd402f858f03aa 0x149c4e683ab06a6 0xf40fb81bb0876 0x200415f882d0442))))) (q (q (q (q (w 0x7bc2bb4527813e 0x424449833697cb 0x17c1ca87050616 0x1f3450387e50c36) (w 0x209411181f519ae 0x149c2d285a10f6e 0xf40fb826d078e 0xf1e15f882d0442)) (q (w 0x12941b48c8f101d 0x1edc41281ef17ca 0x20b42da85a50b42 0xf1c04f803d057e) (w 0x1f344bd82b28a4f 0xcf448d8301062e 0x7bc0fa826d067e 0xf4143878702e2))) (q (q (w 0x27c2aa8a9083df 0xa240fb844100be 0x754009821d0782 0xafc01e822103de) (w 0x209464785768783 0x16d4252880f0782 0x75400983c7013e 0x79c0c482bf0442)) (q (w 0x9b401e81bb0f6e 0xf0640d852703de 0x285a1e3c1890545 0x193c5aa858f06f2) (w 0xac07183d90c0e 0x262c619866d0ce2 0x6ec3f485ab0616 0x155415f882d007a)))) (q (q (q (w 0xf0404f880109b2 0x1edc466857486f3 0x16e42da82230c66 0x155401e81bb04da) (w 0x149c1bc87cc8a4f 0xd4c1858c3286f3 0x1edc1118be50f9a 0x16d42aa83790b4a)) (q (w 0x200415f882d007a 0x2382111c3c1013e 0x27c40085f909b2 0xde61a983a70782) (w 0x9b41858967067d 0x9b447987b70782 0x20942d0803d0376 0x149e15f882d0446))) (q (q (w 0xde2382c1750781 0x28141ba822103ee 0xafc4168223104a 0x28b20fbc03d0376) (w 0x27c40081f709b2 0x88c41283c10b42 0x149c3e682bf105a 0xcfa0fac03d03ea)) (q (w 0x9b40fa83010e0a 0x176433d853083eb 0xb84378876918ba 0x5d419f833d04aa) (w 0x7d43db81e7031a 0x200413687e90b56 0x28144fd83f9013e 0x88c41283c10b42))))))) (q (q (q (q (q (q (w 0xf40dd82bf105a 0x7d64b9888e813f 0xa242da85b71999 0x7de10e81ef0442) (w 0x7d604f883503ea 0xa54314889508b9 0x7d43e6862f05ae 0x16e41e585bb08be)) (q (w 0x7bc0ea805b002e 0x20d415f803d0442 0x26d4400403d813e 0xf604f8835007a) (w 0x20d401e82d7121d 0x2e1a01ec1f7013e 0x1934335409f8946 0x16d42db85fc83df))) (q (q (w 0x7de34981f5807a 0x5d42ff84f9135d 0x12b44db881b101e 0x20e401e85b50b6e) (w 0x16dc0ba8914843b 0x874400803d0b6a 0x7d444781f70c8e 0xb5c10ec1f5189a)) (q (w 0x106450e88388443 0x16dc01e81f70bfe 0x134c4e541f78b6a 0xafe0c882a28447) (w 0x18a414582d90f6e 0x20040fb880f08a2 0x8843e6830b12e6 0x16e410e863b0b76)))) (q (q (q (w 0xb6466341f783ea 0x18ec0fb88250442 0x7d444781f5043a 0x7de27c852e83eb) (w 0x22a210ec44508c5 0x6ec5bc422181d2 0xf06356872286f3 0xf2e2b48b370ac9)) (q (w 0x19f2293c28d0545 0x16e627d85ab8ba2 0x1c0a2ddc02b089d 0x1354081463b851a) (w 0x1c8e35387548e0b 0x30b23c3c6a91365 0x1ede2a68acd0906 0x17fc20c89710a65))) (q (q (w 0x16dc29481750d36 0x7d60fa803d0b6a 0x115414e8105132d 0x3fc070811c8f9b) (w 0x20061bd8a048fd3 0x10ec2ff480f837e 0x16d42db81f51036 0x16d42db85fd007a)) (q (w 0xc64363403d807a 0x16d625289aa83eb 0x16de32784b70cd1 0x17f6422811310bd) (w 0x206e07f81010d59 0x209632883070cd5 0x228a416c2d5107d 0x17f4579483586a6))))) (q (q (q (q (w 0x5d437b45fd89b2 0xc6c18c86ee8def 0x223e04e816a9073 0xee244ac4451901) (w 0x3dc4c848e187f2 0x245630c8496921f 0x107248dc6970c01 0x9542c5441d89b6)) (q (w 0xa744ca4967849e 0x25ee0bb8bd492e3 0x4724c8c3f918fd 0x7aa4cac0670202) (w 0xdfc4cbc04900a2 0x1c5440d84891357 0x1d3238ac6fd0772 0xbfa4d7c0f501de))) (q (q (w 0x6c092865d063e 0x2543a58947044a 0xf414a80910126 0x28761fb8488940f) (w 0x8bc3774a2d908a 0x7b4354824f05c2 0x40419e833f03d6 0x672548c113022a)) (q (w 0x7ac0f3811919a2 0x1ab41bd8488966f 0x12dc0814b879036 0x2f5638883b906ba) (w 0xdec0f5804512f9 0x98c0ea4c4d837e 0x19dc194816b00b2 0xb8c19b4c8f82f6)))) (q (q (q (w 0x159265ec6f905ce 0x1c841aa84631726 0x211424483f7097e 0x38407384451522) (w 0x1a8c65e86130b66 0x39c2228b870d52 0x31362a68c4d01c2 0x303c0898667067d)) (q (w 0x303e6268a7d1772 0x6643098663155d 0x1aa449b86d9197a 0x15340898acd067e) (w 0xbae17584c0989b 0x13061aa8ac508c5 0x854562c6ed0c25 0xff44fd4cc38b66))) (q (q (w 0x15a439088d103b2 0x1bbc555846109aa 0x15341378273088a 0x38407386a30d52) (w 0x39c22280111986 0x28120ecc54d01c2 0x7641a2834315d2 0x11142a6880f0982)) (q (w 0x44c5164ae98542 0x135417387210672 0x194455583050c26 0x111435486a30dde) (w 0x31f2516c0e101ce 0x184a63ec71106ba 0x76c4fd4cc78976 0x2aca668c5af152a)))))) (q (q (q (q (q (w 0xee4559c8d106ee 0x1aa465e86130b66 0x2aba66bc445170e 0x6f40ed888b0b82) (w 0x79c0c689ca99b3 0x2a5466c4cdb93f6 0x184c1488cdb03b6 0x1bf266cc54d0c9a)) (q (w 0x3364281874119a2 0x1fa4422848907ee 0x111426a8cd701fe 0xa84668c80f0a9a) (w 0xd6423283d70686 0x323a66bc44508ce 0xfe458b4c8f8a2e 0x336e27f848519b3))) (q (q (w 0x135438a8c8f1062 0x337614a882b088a 0x1c8266fc17100dd 0x443518cc31566) (w 0xa443094ab3888a 0xfdc557884d0cc2 0x1fa4422848903be 0x203c26a8ab301fe)) (q (w 0x11941eb83430a9a 0x9bc222846706b2 0xf5c1a18cdc99c3 0x1114233835908ca) (w 0x1e1a66bccd7102e 0x20c407f81011586 0x20ac2788517108a 0x104404883948f0f)))) (q (q (q (w 0x1a0266ec3a70176 0x206c19883b909fe 0x3374031811d0242 0x318c41884d50c9a) (w 0x205c21d817d0f0e 0x9dc67087831056 0xa842408cd704da 0xf5c1a18353099e)) (q (w 0x1114233835908ca 0xe9c21d84b28f0f 0x199419b4cd78752 0x32f40e18613049e) (w 0x157435086a90dba 0x4740f581ed0202 0xd641a184450fd2 0x1bbc12781e699c7))) (q (q (w 0xc3430985b10aba 0xcfc65e82e10cca 0x3fc08b86a9067a 0x19c66b83750912) (w 0x117c31b8ce300c6 0xd0c1a984650902 0x15fc222846706b2 0x19aa671c2a10abb)) (q (w 0x70c32881e90ac6 0x1aa453386dd0dde 0x48408083330d42 0xd641a187e9023a) (w 0x184a3f4c26f04e6 0x19ac19c855905ce 0x1aa43778651060a 0xdd424480ff022e))))) (q (q (q (w 0x19c0ef8cd7152a 0x117c31b87e900c6 0xd641a183530902 0x9cc2bf844508ce) (w 0x45e3c38ce304de 0x1e1e2998c3b0909 0x334438a855d1055 0xd6423283d70686)) (q (w 0x12f438f844508ce 0x2a544c0455d87ee 0x157467081df06fe 0x119c23283d70686) (w 0x19c1fb84bd088a 0x21142aec489023a 0xa8438f811701fa 0x145c6314117888a))) (q (q (w 0x1c5466d87ba8e2b 0x206c0b883b90ee6 0x1fa63da811d0242 0x2fc427f86970f75) (w 0x121440d84f10772 0x18c66b83750912 0x18dc26a817b0fd2 0xd4c267848108be)) (w 0x119423383d70686 0xd643d787b5088a 0x1fa608b844508ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(5,2150098844208105591415719610859524),(8,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(26,990895282853200005),(30,235),(38,5704917069),(78,113260906021007),(79,75264118741675602070536359),(84,108862792409223),(85,262470492037476332793393266734),(98,57181383041069),(99,155037179535383),(101,981902380337037398),(103,999887088206897294),(129,50583642480708),(139,3671532122687995655528079534923796),(149,1126021967399051411),(150,14563614787),(166,1004423675800354956),(168,454892702778335252),(169,1004423673317326988),(172,53332421566496),(192,125908511531156),(193,125908377297060),(194,130857387729111),(195,2150158273189152981948456065581074),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(224,1324083581899038726),(225,1324114368627269638),(227,127006881996969),(236,1159778963442032056899663555545180771956465670),(238,468430992873914404),(247,8523710524),(250,8523726907),(251,572010485164728400),(254,1319612968828518444),(263,77077802650529023699435670),(267,1806001728584532012),(270,50583374045252),(272,46733808074805),(273,2576140873485902440565880637571116),(277,269902968788186869195566759980),(284,140753461969069),(302,68009752131199995640807559),(306,131404995559591),(308,5172586445541825858189525102231686),(314,2150158271677774314969489413120046),(317,7674633757517434462344),(329,1842004136921817106),(344,6174761020),(345,846777897163456660),(346,38085258972469627871150124),(350,101167217877125),(351,454896551270432809),(356,69826371133527),(373,36875705900513246224801843),(377,103915929829531),(379,130857387729071),(381,1099002567986733211),(382,32988100558865),(394,140203706269883),(400,140203437580460),(416,80273342496835),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(427,7971249444727402216368291585343494),(429,1459212463857246212),(430,1459221259950268420),(441,1026937276964839556),(444,752167665607172197),(446,1468220762757849094),(447,1468229558850871302),(458,1035945575865442438),(461,140204444541154),(474,33551602663459632861003820),(476,15053020595190753755202),(478,112709740839044),(480,222855202075917003446466691076),(481,113809252466820),(483,90713736257586),(484,120406322233476),(485,722988418740655753939327975428),(486,136901815607429),(489,57181383303245),(499,104465551245351),(512,38387453479846891496267846),(513,140754200338616),(517,8191295734861366821014),(526,53331481591825),(551,25389877416324768745963524),(558,981902380739747986),(566,10773132750418941878293),(571,990910679573102740),(575,9261364524272049627284),(584,69521167678161807784345734),(606,52232909922324),(608,3837377684775725842509),(610,9003029042996780351666),(612,9371954918370892693659),(642,58830852235332),(659,32989308690468),(679,213861857525859),(681,15436906723),(686,164713947602438025096176886994137344294932),(699,129757741613220),(701,9261364533069014925476),(702,130857387319462),(710,9150521906049252991096),(714,1121523314164293729),(725,572024229798330447),(730,1013430876867526816),(731,7248535643),(732,572024229798355023),(733,25389988159855548839403526),(737,1639370194458083372),(742,130307430383788),(746,1648386740300070990),(747,1648378493358686254),(748,1648386740299874350),(758,1144045712428351662),(766,53332622893141),(797,38085074311360362433593388),(802,1153058408234655928),(815,139654822838458),(823,549494686051049532),(826,1098981675319500948),(827,140199679279254),(834,141304090280127),(846,1751936540138848260),(847,46732801212424),(848,1769950938648330244),(849,1787965337157812228),(850,990912327162527892),(851,1751958533056086060),(852,1823994134176776196),(853,68916446356294430599815304),(854,1842008532686258180),(855,7748447747163028619411),(856,3252489),(857,3350793),(860,3350797),(861,3318031),(862,3350799),(864,3252501),(865,108312969494662),(866,3350805),(867,69826370846779),(868,3173137230899041058820),(869,1067481767030931621),(870,3186971),(871,3350811),(873,3219749),(874,3252517),(875,3285285),(877,3350821),(879,3252519),(880,3285287),(882,3350823),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(886,1801471740275482642),(887,1819512527466643500),(888,1842030525603495980),(890,468429889805295621),(891,6510067765),(892,1819486138784964626),(893,14352044320389790793794),(894,14499618272979467206722),(895,14794766178158820032578),(897,4649056922773817245740),(898,6107603012),(900,127008023158934),(901,3252549),(902,3837107435808439205893),(903,3318085),(905,3187015),(906,1148541614802862225),(907,262474119257666047147430658054),(908,3318087),(910,14942340130748496445506),(911,53332153114644),(912,14610298737421724516418),(913,1643872141999194156),(914,218259904036963),(915,216060880781411),(916,557139516457641665558668968084),(917,932341890627543180),(919,1026940575633997924),(920,3318097),(921,222108194734179),(922,6174384160),(923,8523309088),(924,262472305979671137239970709570),(925,3318109),(927,3219821),(930,13429779179795774930988),(932,80273342496875),(933,756685010740740136),(934,1026900988382969956),(935,954843394345042004),(939,1143994578694602878),(943,963850593599782998),(946,1035908187637710950),(949,1008886589873487968),(950,810728206269186100),(951,8634116662475946819734),(952,1031445275242807444),(956,3984965149811403989012),(963,807167736801559848777068838918),(966,140204444647637),(967,136905573990569),(968,125906229469332),(969,3984965149812410720297),(970,1013428127618597000),(971,53332018872340),(972,990910679572062229),(973,69825498677335),(974,999895335282327694),(975,1153045214430666912),(976,140203236565207),(977,4685909891720273322016),(980,3837377668281373466665),(987,5963328036398969960842355181682711),(991,136904298914002),(998,1745043),(1002,2150098844208105591415721020260358),(1004,125909182619784),(1006,604183654732200676539210301577),(1008,1117012568181407864),(1010,1031448024222597253),(1012,3671532122687995655533027471826964),(1013,127008761233577),(1014,1153052361860325581),(1016,1116972980930379896),(1018,9408893421071692562582),(1024,4464575992130506637319),(1031,4464575992130506661895),(1037,1842020080779714564),(1042,7248240693),(1046,104465752727702),(1050,108307734503444),(1052,1819524075560099884),(1054,463924093772251215),(1055,104465954152598),(1056,846777897163497605),(1057,8523595838),(1058,51682885672982),(1059,779213455983067284),(1060,6778691661),(1061,69825297276990),(1062,17282012711237326575327518455906025508),(1063,119688342114800850189107244),(1064,46733271195701),(1065,9408812373322977894598),(1066,53332622811168),(1067,1153061708313116883),(1068,1013432525396541492),(1069,51682885394454),(1070,67076719550524),(1071,50583374045204),(1072,846776246486589580),(1073,123709488226454),(1074,9002984002601855647877),(1075,118211795656837),(1076,495453140528439366),(1077,977380083239649332),(1078,311992929939422362203222278210),(1079,140754200305877),(1080,9445881512302634320044),(1081,140200081932438),(1082,140200082030742),(1083,127008761372838),(1084,1040450275608510614),(1085,262463237744553761983627837444),(1086,118210855846020),(1087,9003024536647971258573),(1088,140200082055318),(1089,6863004042621361627236),(1090,122060287959175),(1091,8412724170455587283040),(1092,990910679573176468),(1093,262470492037476332793191841836),(1094,140203773083820),(1095,67102983902946036691419280),(1096,1098981675520925843),(1097,101167016362047),(1098,67076048461901),(1099,959366238378991749),(1100,454896551270359060),(1101,1053947328648847525),(1102,972895731106103431),(1103,118761551667347),(1104,130857387475113),(1105,47834460618772),(1106,1013428677844189334),(1107,116010826121366),(1108,382843355748802580),(1109,1144045712428294318),(1110,1153052360450875589),(1111,1022438075987951764),(1112,118761551667348),(1113,7969876198701979140116),(1114,130855843242033),(1115,8523579452),(1116,8523579445),(1117,628941247698974383220416757902),(1118,125909249728676),(1119,9003029041896664555698),(1120,81917643235364),(1121,118761551667336),(1122,6174507059),(1123,572010484829143110),(1124,13540387581146570522690),(1125,274854729019115366590001463342),(1126,743151116342337574),(1127,140204444647640),(1128,144296839291692997547935750815164783443972),(1129,20272877098944614066588075082010214406),(1130,9150440842906704330902),(1131,15905800245),(1132,140203236540582),(1133,554002134774620196),(1134,136901345706132),(1135,990895282853150867),(1136,123314529255307582965866562),(1137,3837386693623106936873),(1138,81919790981188),(1139,15905800284),(1140,468429892288651341),(1141,9003065051450283573396),(1142,7674638263316085088398),(1143,1126034062429536443),(1144,972891881875841157),(1145,3837377660034230853670),(1146,1148541614803321039),(1147,11878760480),(1148,6174711861),(1149,9003029041897000100018),(1150,6510329948),(1151,1099004218328064196),(1152,50583239802933),(1153,6510329941),(1154,9445804942310728138925),(1155,140754200223957),(1156,9445804951108767580364),(1157,140204578291884),(1158,3557163040),(1159,1031445275444158597),(1160,10805075984),(1161,1144051209113419860),(1162,1103503968993730710),(1163,120411020517526),(1164,9445881514501858787473),(1165,9408911464060658778288),(1166,8523710556),(1167,414377898519330836),(1168,6509723656),(1169,69825498619957),(1170,9445804951108767318188),(1171,999903583431557270),(1172,1121526064957112516),(1173,38387896255756103330676780),(1174,10133700628),(1175,3221594144),(1176,22542136033297),(1177,1144051206965936180),(1178,67076383940677),(1179,468429893160902701),(1180,8634116660276118233255),(1181,125906430894253),(1182,16845209692),(1183,810740298078134312),(1184,59379802611732),(1185,7248511027),(1186,140203236311206),(1187,128655545508014),(1188,1013431976379195542),(1189,50583239688252),(1190,1126021967399051474),(1191,140202498285778),(1192,1148555359436914878),(1193,140203236155558),(1194,9002839869819446468756),(1195,46732801359908),(1196,8707709976289488437393),(1197,262460819671553603842240454660),(1198,136901815607460),(1199,136901949825174),(1200,69825297104947),(1201,436895898602676292),(1202,8634035594383917990062),(1203,468430992672546863),(1204,8634089648575770771606),(1205,53332153114677),(1206,7342659923133277651031),(1207,140204511707358),(1208,115458788458643),(1209,6510256181),(1210,1148555359906652350),(1211,140203706245310),(1212,122602056810528),(1213,53330475032593),(1214,47834460635158),(1215,9194176534),(1217,136905573966008),(1218,1031448573777313925),(1219,29139205685253),(1220,572010485164728352),(1221,50581561843732),(1222,3557179412),(1223,7674624745369370738828),(1224,151102985212292262870683385175672348524548),(1225,9371909852130196578344),(1226,47831507435527),(1227,468413397130878983),(1228,14295416979),(1229,83018967040070),(1230,17181909205),(1231,15905554492),(1232,134702926594214),(1233,17181909173),(1234,140754200305848),(1235,46733271146532),(1236,55531041890345),(1237,98531291680769657035685929),(1238,140754200461537),(1239,1026920230843105380),(1240,122058341245070),(1241,1819512527466668073),(1242,16711852216),(1243,136903627808952),(1244,7674638264415596716168),(1245,6510051376),(1246,127008962560166),(1247,8117414164280642797713),(1248,1040455223679320279),(1249,118761685827731),(1250,1153061709118447806),(1251,4021845122763840700453),(1252,109413756452999),(1253,314470321470415540720478142508),(1254,123709555245192),(1255,140754200223928),(1256,8486452634594114191494),(1257,9445746396616225038496),(1258,9445746394416664912032),(1259,12818833502),(1260,1071953480082833553),(1261,1040435979876712623),(1262,1126004373065261234),(1263,846777897163235461),(1264,127008760520775),(1265,1153061708313157822),(1266,1153061709118496990),(1267,9408852906269715513494),(1268,828760198038495367),(1269,1040432680938946695),(1270,8191210148874247389329),(1271,936845490254913671),(1272,633902378359342955309231833222),(1273,140753327890608),(1274,8449437547608159715461),(1275,131403989008559),(1276,101167217893526),(1277,495453140528439334),(1278,9408852906269715611798),(1279,999900284091367574),(1280,8301827554674377588872),(1281,8117414159882596286597),(1282,544992186539229222),(1283,505134246268209359946672799784),(1284,6494006103054195196039),(1285,136901949825159),(1286,134155788370125),(1287,130857387729094),(1288,8523726910),(1289,1040455223477338247),(1290,1153061707239112876),(1291,262473514794756239832709087236),(1292,125355601207437),(1293,16711950520),(1294,427889798859579414),(1295,140203236540585),(1296,140203236565161),(1297,1026917481862799460),(1298,532369834048249402894339637383),(1299,1747442840008957956),(1300,486445941139406884),(1301,262468981064678267941168398340),(1302,17614258835718552493202331152729415686),(1303,2150190453584585897409895756611588),(1304,118210252177589),(1305,752158315597078564),(1306,7822234720708013883476),(1307,1148555356550946997),(1308,436895897126084628),(1309,14429888659),(1310,6510067760),(1311,1148548762098712766),(1312,4501496501875354673202),(1313,81919321194564),(1314,53332421550148),(1315,572010485097603104),(1316,4501460462632102674469),(1317,121502545199136),(1318,9003002017000365523125),(1319,127008492937429),(1320,990910129817288885),(1321,120960709206197),(1322,140203035205839),(1323,1148536666665402575),(1324,1117015317564457080),(1325,1144034165945630846),(1326,936845490254913669),(1327,6494033124651959386247),(1328,1013406683920212101),(1329,9371914346387263750270),(1330,53332018855968),(1331,876604),(1332,876636),(1333,140203236507863),(1334,118761685926023),(1335,11953868503918561271817),(1336,972895730905170070),(1337,6174507067),(1338,55531511849020),(1339,67076383973453),(1340,1117010915222388856),(1341,69827176046639),(1342,6174711875),(1343,77379960255384546129690686),(1344,4021863141561068068946),(1345,1098981675319459988),(1346,8634058129426028748932),(1347,32039854998555396720312336),(1348,3099395315889445421062),(1349,25389877416323669033009156),(1350,122060220833942),(1351,1071983716719779985),(1352,17614380530170430972451434583310876676),(1353,105011884277854),(1354,58830852235300),(1355,981901280825409620),(1356,32038858743756181790359570),(1357,8191322758108934307848),(1358,549493036112388155),(1359,15503999151),(1360,123706870472837),(1361,3837386693622704234528),(1362,468430992873758767),(1363,57181383336013),(1364,46731995906053),(1365,753723),(1366,1148547662855405744),(1367,544994935452770340),(1368,262473817100029646078455365636),(1369,1159778962943632410663611667451112498042814468),(1370,3837386691975785865248),(1371,1148544913472413846),(1372,1153061707843240112),(1373,486445941273698372),(1374,468429892825489444),(1375,118210252128422),(1376,8523702366),(1377,8523595835),(1378,120897083408414749952999442),(1379,1148546559988080785),(1380,1121517267924459668),(1381,140203236540631),(1382,544992186538844167),(1383,69822209974304),(1384,108864805675144),(1385,572024229395554336),(1386,468400752277372945),(1387,136354073288824),(1388,7674638256168252850309),(1389,53332488609824),(1390,1121518367436087446),(1391,9445881514501657575622),(1392,1076417492459233318),(1393,122408425186410819356295234),(1394,119688342092277903713206338),(1395,15503843494),(1396,30076237833718425214418269025958436885),(1397,1004420928631717972),(1398,125908847091925),(1399,140204444410069),(1400,7969961829224419688456),(1401,53332622876704),(1402,140202162454706),(1403,8523395679381877997718),(1404,55617265892057517652615236),(1405,7674633752568625479820),(1406,959376134184804486),(1407,972891882479747205),(1408,118761014304901),(1409,118761685926095),(1410,972891882010058887),(1411,15101304899),(1412,9372063013009763336400),(1413,118760544542855),(1414,65289927304980062171529248),(1415,118761216065669),(1416,8412688191693260423366),(1417,73752444949314404689027219),(1418,8523395679932774531204),(1419,8523726942),(1420,140202162454709),(1421,77077728917604722093457577),(1422,1013422626436186257),(1423,8117490733720645304465),(1424,936844940499099788),(1425,127005942497455),(1426,4021840609817492029444),(1427,269901155104287026273338302525),(1428,4021863141561068118101),(1429,468430992672694351),(1430,906210193757602915668940144678),(1431,4026900497),(1432,855785096216961193),(1433,1148538315999994054),(1434,8412683654553561759844),(1435,5922721126019523290834496206839812),(1436,140203236540614),(1437,55531511914501),(1438,8188166197),(1439,139654822838463),(1440,959375034069352613),(1441,140754200207544),(1442,1153045214162182304),(1443,1035950524204638342),(1444,9187451443338951557268),(1445,122601385640006),(1446,756689958543065128),(1447,1153047412648550576),(1448,140204444418232),(1449,15906349148),(1450,30225949706249592599789572),(1451,7674638263316085088392),(1452,9003002020299101733012),(1453,1099004218327867565),(1454,1121527164602957921),(1455,1099008066954502308),(1456,140204444647608),(1457,1121526065091354820),(1458,6457112614906776092808),(1459,92369111253032),(1460,972895731307823254),(1461,815243901531111464),(1462,68010194880076613185478804),(1463,127008962560135),(1464,8486358059002610696360),(1465,104465953898535),(1466,140204444524728),(1467,1121523315238371524),(1468,544996034964398118),(1469,136905573982392),(1470,77380661348778229997387948),(1471,1031448024491663570),(1472,1035953266741813289),(1473,1035925232349929606),(1474,1031425481885761669),(1475,123616465476733269268643844),(1476,1153045214564909216),(1477,1153061707440644256),(1478,46734747664437),(1479,5704802357),(1480,9224493560170953719986),(1481,15053034108739421585474),(1482,9003002018649834406021),(1483,9187469459386929922181),(1484,6510256195),(1485,6509740052),(1486,9187491980684071469264),(1487,8818579613909079687364),(1488,1153061707239112879),(1489,1153045214564942039),(1490,120960776315013),(1491,9445746397716004733073),(1492,1013431976714764448),(1493,73752924452054386326274181),(1494,130857387704527),(1495,140203236540623),(1496,4161085457),(1497,69825498636355),(1498,8449437547608025669798),(1499,8302034753247350743200),(1500,5839020054),(1501,1153061707440578750),(1502,1067452079008948356),(1503,1031443076219551892),(1504,1153061708313141438),(1505,140754602811582),(1506,123709958095064),(1507,140204511600830),(1508,129757741752484),(1509,14227628085),(1510,972895731106570390),(1511,463926291520102436),(1512,123153825849411),(1513,9002984002601856114836),(1514,8275485591804860788177345702281220),(1515,1076417492459208774),(1516,9445881507353825247377),(1517,1121518367436087431),(1518,1053966022494265479),(1519,8191327264457945694343),(1520,136905574064344),(1521,136905574064343),(1522,8707894634869595381927),(1523,1153052360450580625),(1524,118761148940424),(1525,1035953266741813315),(1526,15101255815),(1527,8302034753247350726816),(1528,1153045214564941984),(1529,22542136016913),(1530,1031445275444158612),(1531,77380661308244735987212496),(1532,9003002018649833898131),(1533,9445804952206936891567),(1534,1099005318040944804),(1535,8302025743848535875744),(1536,130857387614374),(1537,1013431976446263501),(1538,9224385468831423414426),(1539,3557179428),(1540,923334691372802184),(1541,1099008066954502340),(1542,1099008066954502357),(1543,20106683061891809031244081701067235349),(1544,999919528296767638),(1545,8449559153044570308740),(1546,1040432680335081608),(1547,73753182891143742128226472),(1548,125907236135076),(1549,7010510428019333283922),(1550,1648386740299874343),(1551,1040432680939102358),(1552,122060287959238),(1553,1031425481885646996),(1554,1787985130246430726),(1555,810740302977540228),(1556,12012920868),(1557,1099004218327802020),(1558,88859885128367218314510342),(1559,1148544911324528790),(1560,127008962560169),(1561,53332018757692),(1562,959366236768223379),(1563,67076383744045),(1564,50581092057133),(1566,122060220809414),(1567,121501739794500),(1568,572010484829167638),(1569,12818284576),(1570,127008962699430),(1571,572010484829126673),(1572,9003042556544575635578),(1573,14832099388),(1574,11053765911278395249513169217002184414818409267204),(1575,9039706321523815121043),(1576,101166815166614),(1577,6789217063577542893701),(1578,101166815191190),(1579,1116968032187777040),(1580,6678478041343066439696),(1581,8486529173794392449040),(1582,123314344747336099095494722),(1583,4464575992129231691817),(1584,468430988847120391),(1585,9408852909568585629841),(1586,140754200461481),(1587,9224471041622993944754),(1588,9445746396616224669841),(1589,5839044627),(1590,1153045214564942037),(1591,3099395315890183536646),(1592,51682885648403),(1593,9371702663459204046949),(1594,311992929976338370547801489474),(1595,76771438557433324471173196),(1596,73752592523266994566897812),(1597,73752592523266994566766726),(1598,8275485591804491839785072629137412),(1599,17614299395585093018868970260237697028),(1600,67075914219597),(1601,10773348927599706152964),(1602,981897982155816976),(1603,1153045214564819104),(1604,3984965149813551570985),(1605,8188035117),(1606,69826371084375),(1607,9408875429213171417238),(1608,1837524728295251974),(1609,7248502869),(1610,2576128491667288936085707345477676),(1611,8634089656273022886021),(1612,130857387729065),(1613,1121527164602867925),(1614,76775497444674020832575662),(1615,130855843766437),(1616,2028404386586195586886435954900998),(1617,140754200338601),(1618,32038674249289998237229062),(1619,1008926177124515936),(1620,262470492037476332790507159556),(1621,122060287959187),(1622,1098981675319500964),(1623,119687567288493311217205314),(1624,1648378493358686257),(1625,9408965508356302946476),(1626,8117526774614708363397),(1627,1463728156904374316),(1628,1013431976379170966),(1629,2576168108166508387948204992708652),(1630,1819482840182947858),(1631,104465954127911),(1632,136904567349432),(1633,14757877198009343049746),(1634,30830486412040401280090116),(1635,441403896880578610),(1636,549493036447842323),(1637,3557064724),(1638,140753462198417),(1639,104465752727718),(1641,140754603163873),(1642,7674566190327676338309),(1644,69825297244231),(1645,69824827506767),(1646,569517103277352646072343863432),(1647,9740061033046283960324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752905,get4 s2752905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee4657883d0f0d 0x40440d86a30e36 0x5d4268811b01fe 0xd6408b87b50fd2) (w 0x1194233834307ae 0xa846078117888a 0x12223c3c11715d2 0x1fa640d86ad132e)) (q (w 0x20f624483f71355 0x2a424c0c445108a 0x1a8436e81c30426 0x260408a810103d6) (w 0x39c22287e90e36 0x4b42a0498181c2 0x13c4574c17b132f 0x1f6c24284cf0876))) (q (q (w 0x2604222834514fa 0xca434b868e9303 0x1b1a61dc5db0a2e 0x20e427f8cd19962) (w 0x330e2d88cc299af 0x33463b18cd10dd5 0x32c426086070cfd 0x1bf2670c7690772)) (q (w 0xbb43b0860f0982 0x48c36386550bae 0x48e67086cf0de2 0x181c2ad83050cd5) (w 0x70c51686eb03d2 0x1a8400886dd1986 0x111408a81010d46 0x9bc13980e101ce)))) (q (q (q (w 0x1bac26a8aaa8ab7 0x135415846cf8e42 0x299c0918c748563 0x47c19883330562) (w 0x12241fb8cc500ce 0x1114553855b108a 0x9cc07080e70542 0x265a091c98104de)) (q (w 0x133c21d817f09e2 0x29f43ed8777090a 0x260413b8123068a 0x330c5484123888a) (w 0x1114080855b0022 0x156e55380e101ce 0x48e08b87870245 0x203c60784c103b1))) (q (q (w 0x1e1e2228b990a9a 0x14c41f884d10e41 0x1114299848510aa 0x31744748534901f) (w 0x330c40784f7195e 0x40440d86a30022 0x3312474c175088a 0x122408f84f700ce)) (q (w 0x5d422288e9108a 0xa8409187871732 0x48e08b80e101ce 0x2b0c32986f90c25) (w 0x1b7464787b70f76 0x40435086a91566 0x13042bf87a701fa 0x1b3a329c4450a9a))))) (q (q (q (q (w 0x184c37c820b0422 0xee435186a9097e 0x2114244837706f6 0x15345c384c10ca6) (w 0x13063da87a7088a 0x20c00a84eb029d 0x25409281290e96 0x145c3b9816b02ce)) (q (w 0x74c12987bb0146 0xb4c37780811072 0xc5c18082e1061a 0x5ec3da833d067e) (w 0x1a5c48c40a3807a 0x194e01e843b0bb6 0x74c21e8a5d1699 0x1b3e194867702ce))) (q (q (w 0x2943dd87730a2e 0xfc41fc83fb162e 0x1ecc22284851922 0x1a5c4f943fb82f6) (w 0x13f42db87bb0b7a 0x9b43da87a70772 0x1eec36787728f0f 0xfcc1ff84ff014a)) (q (w 0x2041fd84f10f0e 0x2a9c051826d018a 0x1a8c35486b702f6 0x44c08a81011036) (w 0x1ecc3d380dd01fa 0x39c07082950982 0xfee09182a1022e 0x20e41ffc5c10cd5)))) (q (q (q (w 0x16642e78a11065e 0x1c7465e86130a96 0x194c3dd84fd0c9a 0x1dcc3d787b50f4e) (w 0x25422d801a8ca7 0x49458e816501b6 0x9b452e8b670e96 0x5c43b9843d0ca6)) (q (w 0x10c024811f02de 0xdd41fb8aa7198a 0xfec422848909e2 0x11143d784c10f66) (w 0x38407380dd0542 0x48c14a81170f4e 0xd5423143fb807a 0x13cc3568c5d0772))) (q (q (w 0x2114244804909ee 0xfec0ba88e9023e 0x38409187a70f6a 0xa84222811701ce) (w 0x182c17586f8822f 0xbae17386f88247 0x7a40f682490385 0x46c40d8c5c87f7)) (q (w 0x1114232852d09ee 0x1ab4033811c8983 0x1440f446539036 0x1ade08080670912) (w 0x2d52367c91d0a05 0xd14080878781fe 0x23a61eb84850f6f 0x1d543a2c6510e89)))))) (q (q (q (q (q (w 0x135437d888b1233 0x6f41398a671303 0x2aa40f481ed0666 0xddc5aa8025005a) (w 0x19aa4cbc3d7068a 0x170c3738ab38ca2 0x9cc39f8cc3163b 0xccc12486dd0dc2)) (q (w 0x2aa40f483fb03da 0x265c4748025005a 0xa84232846707ae 0x40407f8445090a) (w 0x8240e14997908a 0xfec641819d03d6 0x2b0c4d98a908387 0x2d3607f81010d52))) (q (q (w 0x824117831d0669 0x826641819d0416 0xc1432884dd0cd9 0x161413989b3145a) (w 0x8240f481ed037a 0x1b6466181c3169a 0x1aa400886dd0e02 0x39c08981150d42)) (q (w 0x3fc08b82a1132e 0x12141a288450202 0xd0c5aa41c3888a 0xbb219ac0ff0413) (w 0x1d5436686a7018e 0x183c303866b0b86 0x299c4c083fd0b12 0x120c19982730662)))) (q (q (q (w 0x7b40f483430492 0xcd45548025005a 0x119c25e899507ae 0x70c2228465022e) (w 0xccc1398b1c818f 0x1b74370873f1986 0x2aa407f80c707f6 0xb40f681e90492)) (q (w 0x11941eb8335004a 0x119c1508117132a 0x10f41d340c7888a 0x14b450b88190f0a) (w 0xfdc031806b00da 0x122408e811b06ea 0xd4c1a183d7018e 0x11142328467097a))) (q (q (w 0x1d12063c1c3022e 0x2a444d98273060a 0x11140088cc30eb6 0x40407380e10d52) (w 0x45c06384dd0542 0xfee080833485db 0x40435087410d9d 0xec41e883d90a6a)) (q (w 0xbb423183fb075e 0x39c0e18117088a 0xbb6063811301c2 0x317423183d10a69) (w 0x5ec0968ba887f7 0x2e6427887db0d9b 0x70c1768a7d099e 0x1ab464186b685db))))) (q (q (q (q (w 0x1ada39fc6db0fd2 0x330c36b8011033a 0x161c33f4745841a 0x26cc19881e90caa) (w 0xcda2c3c6d91906 0x674309822f0cf2 0x7ac0f68cbd0b0a 0x1aa466286d90b0e)) (q (w 0x1b54668422f87ee 0x8a41378c830662 0x8bc1bd86b71356 0x1c6c24483f7023e) (w 0x2a72117c7450e7e 0x195436383390b06 0x161e13989b31072 0x32f433c85850c25))) (q (q (w 0x1b642c3833d166e 0x19c08c86a9198a 0x1d1c2818119845e 0x3845dc873f0e8a) (w 0xfdc150811701ce 0x12dc22282ed0912 0x1d1462e80c70386 0x1cfc0e1848907ee)) (q (w 0x39c07082ed1772 0x11141508117018e 0x140c1d88bd4845f 0x12241fb81188b0b) (w 0x39c0708bb90e8a 0xfdc3a28585088a 0x2ee439f87470912 0x70c22280e701c2)))) (q (q (q (w 0xa8408b80c705da 0x14d41e8835c8233 0x1cfc388811902ea 0x39c07082ed1772) (w 0x118c1508117018e 0x1b3a063c445045e 0x7aa08cc3b107b2 0x2da0e1c1e91906)) (q (w 0x31640488165026a 0x1e72117c77316d6 0x49c0438225140e 0xaec0a4814f035a) (w 0x184c2c185d685db 0xd5c1dc87610526 0x2c5c42183f904aa 0xa84561864d09aa))) (q (q (w 0x119c1eb87b50f4e 0x3fc222848508ca 0xd5e06388450202 0x2dac4a38bab0e95) (w 0x59c0e981d1024a 0xca433b8517191e 0x18cc0bd83570f76 0xa5407e81170f62)) (q (w 0xf406387af108a 0x16160128b5486af 0x1614090817506ad 0x45c42280ff0202) (w 0x119423383d70f4e 0x2d521abc0c7088a 0x119c1eb87a7022e 0x40407f844508ca))))))) (q (q (q (q (q (q (w 0x18cc1764587818e 0x27b2176c03d052a 0x8bc1768947064a 0x4840b88773087a) (w 0x3f42c3801f004a 0x133c23381170f62 0xd5c278844508ca 0x8be01e80c702f6)) (q (w 0x4741fb8025142d 0x9409042ed8912 0x1194260852d0b0f 0x1eba260c44508ce) (w 0x12f417684c1045e 0x1ed43d3811706ae 0x1114232846707ae 0x12f4176422f818e))) (q (q (w 0x119423383d7108a 0x24743dd4357888a 0xf64662857f191e 0xa543d3835d075e) (w 0x1114242871108c2 0x11144c88b168cf3 0x1d2a363c7b50f4e 0x9a4367c26d14c2)) (q (w 0x59c2a880a3024a 0x19dc28b8c8f03a6 0x1ec436387bb0652 0x1a7435a82950d52) (w 0xdd43d7817b0f4e 0x118c26e8445090a 0x1ebc06e84450cf2 0x4661d7811884d3)))) (q (q (q (w 0x19e664585c30b6d 0x1d1c230811916a9 0x1b3c04e46c78f4e 0x5ac0e980a3024a) (w 0xca433b8c8f02ce 0x2f541f784ff0f76 0x1ebc0bd87b50f4e 0x1b1c23184dd09e2)) (q (w 0x3f406e844504d2 0x1a7435a82950d52 0xfec65740a38f4e 0x1a8c051880f09ee) (w 0x40408981151036 0x45c3da87a7088a 0x31c11780e101ce 0xb7c0e886ca8147))) (q (q (w 0xa4c2ce85730af2 0x153c3d986130aa2 0x285c383837b097e 0x11141ae8b5517aa) (w 0xdd43d887b50f4e 0xa8401e835307ee 0x1d2a08ac7b10c66 0x6c41128a071362)) (q (w 0x15e43b981d1047e 0x15440b8859d0ae6 0x10c02487b3023e 0x1d043a386a1170e) (w 0x13c431987a70232 0xf3c1a9848906ea 0x21143d88115007a 0x45c23084450912))))) (q (q (q (q (w 0x28c11780e101ce 0x82c66b4115818e 0x193430986e9197a 0x1d845c387250a06) (w 0x1c741dc87210e86 0x1ed43d386ff0dfa 0x137425b848907ee 0x45c150811508c6)) (q (w 0x211411780e101ce 0x45606384450146 0x12435683fb0771 0x4540ba84f3023e) (w 0x38407387b50f4e 0x111424483f7045e 0x28e06380a3108a 0xaa2063c8750fa1))) (q (q (w 0x45664481910cce 0x1f4434b851717e1 0xee40bd83f9162e 0x135408a87cb0f8a) (w 0x119423383d7099e 0x111424283450ca6 0x2cf208bc84501fe 0x23a208cc5ad0b66)) (q (w 0x11942338845022e 0x1c543ba4117888a 0x210c15487d10f8a 0x5bc0b883310666) (w 0x940168aa903da 0x119423384cf022e 0xca45e34117888a 0x2d3406387d10c42)))) (q (q (q (w 0x3a407387cb0f8a 0x211407e82dd022e 0x28c2228485068a 0xcd417641178c6e) (w 0x8be1a189950f96 0x16cc2d8828f0c25 0x9a608e83570b0a 0x10f4198c079074d)) (q (w 0x16404e82650eda 0x188414e869102d6 0x1f44063832910e6 0x206c1dc83ef09fe) (w 0xcd63e584f101fa 0x4543e2817b0aba 0xf5c1a18353097a 0xb74222846508ce))) (q (q (w 0x45631b80a3022e 0x9a41a189950f0d 0xd0c25e8995045e 0x1114232846707ae) (w 0x45608b80a3022a 0x4042ad81d91521 0x76655380e101d2 0x1adc117c6a90df1)) (q (w 0x2aac2ac85630c26 0x12dc25f85b708c6 0x335c2814269888a 0x1d0c3b082731366) (w 0x1bf438e8b870fd2 0xfdc13483b90dfe 0x111455381d90912 0x3a43e587bd01c2)))))) (q (q (q (q (q (w 0x193444a83b883b3 0x19e2134c4fd09fe 0x1d741d884b7097e 0x111407080e90e7e) (w 0x153e1b4834a87f7 0x5ac19a829d00b2 0x122407e80c710e6 0xfec28183af07ee)) (q (w 0x1f14278817b0652 0x1f4416e87470f8e 0x3840ec873f04d2 0x45c3de87cb088a) (w 0x45407480a30c6e 0x1f4427f8980822b 0xb7443982730666 0x45c55480070f96))) (q (q (w 0x3f41ac846507ae 0x7b412481bb023a 0x39c233802d03d2 0x1ac31b80a3088a) (w 0xccc1544007822a 0x119c01681ed000e 0x454073806b1552 0x44c4074007888a)) (q (w 0x1c7c07386a30f96 0x12141a280ff0202 0x258a08ac845088a 0x3a43cb411786aa) (w 0x456222811503b3 0x19c19ac175023d 0x32bc1dc86a31036 0x38407384f309ee)))) (q (q (q (w 0x1ef408a87cb0982 0x14d208bc445022e 0x156e1e883fb82ea 0xee462e855d88c6) (w 0x39c07081170e7e 0x11143de87cb0982 0x28c08a84f309ee 0x111400381d9000e)) (q (w 0xc240ca82a8800f 0x1a0c25d88e0822b 0x263208bc8390d02 0x45a0ecc8750516) (w 0xd6408a881b0d52 0x40407f83d701d2 0x12ee1eb87b6822f 0x255c154832f12c1))) (q (q (w 0x161409084bb005a 0xb740ec87bb022e 0x119c1eb87b50f4e 0x12143d280e908ca) (w 0x40407f80fd088a 0x1c31b80a3108a 0x46c0248cde822f 0x1acc40d8489023a)) (q (w 0x1eec07e81d88977 0xee41fb84ff0912 0x1ed43d383590976 0x1114232846707ae) (w 0x18dc16e8117097a 0x1c05187a501d2 0x206c0168cca8983 0x7643dd84ff0772))))) (q (q (q (q (w 0xb74260835701fa 0x119c1eb87b50f4e 0x45c25e844508ca 0x28c00387a501d2) (w 0xc341ff40a38c6e 0x76634b8bf0822f 0x79a1abc43b0745 0xc1455943ff833a)) (q (w 0x130661286ea897b 0xb32329c1d30b39 0x1c3233cc64b1526 0xa40f646b58042) (w 0x16c430946c78042 0x24403046cb8b66 0xbac1fc871c8d9f 0x2b0430589610cfa))) (q (q (w 0x195417086808e1b 0x1cfe2ed8a0e8cab 0xc82399c71d0e65 0x13543904321807a) (w 0xc1c293474389ba 0x1bac32b86128a4f 0x33141dc8aa50246 0x330c35486a30d5a)) (q (w 0x94c04740118022 0x48e0bd8bf0811f 0x164201bc037184d 0xf642e14253837a) (w 0x154446c46578ce2 0x1e1e38786d88e8b 0x1dba112c03d0449 0xf4475476f807a)))) (q (q (q (w 0x1ede01e89248f3b 0x25a23f4c03d128d 0xf4484480f807a 0x21c601e887091c3) (w 0x1fd244dc03d1135 0xf400a47f5807a 0x6601e8018802b 0x259200dc03d0035)) (q (w 0xf458d48e9807a 0x242601e8a8491d7 0x2b1a492c03d16f9 0xf45ee4947807a) (w 0x258601e8c9692af 0x24e24b1c03d1965 0x543b6403d807a 0x259608582d09273))) (q (q (w 0x29024b4c22f0c25 0x184a4c0c91d0526 0x643b2498d8186 0x1a4c8c0150036) (w 0x2e1c1dc400783ae 0x118c53e80e106aa 0x265e2228b3b08ca 0x31d41fb83fd10d1)) (q (w 0x11142318a7d06aa 0x26c619482ca9357 0x8bc37182110381 0x21a42c5837b0d52) (w 0x200411746e38a9a 0x1b8c2ec821104a2 0x11940618b870ed2 0x1c22286131676)))))))) (q (q (q (q (q (q (q (w 0x24043e846e38a9a 0x6c00c89389003 0x281e0d18c2a9273 0x28520d1c1a31831) (w 0xec42814a2d8642 0x6c3a54503875e 0xcac5d04a41802a 0x1f240708b8694c3)) (q (w 0xf1c2bb4a85888a 0xf1e33685bd0c16 0x66a548c0830081 0xc2c3384a938ac6) (w 0x1ab40248488953b 0x5d4070881b023e 0x13dc1dc8aa7888a 0x118c0158a7d09e6))) (q (q (w 0x182c1514ac7888a 0x118c2ad8ac69637 0x28a2adc85f088a 0xc243774ac785aa) (w 0x21d44184b1d8606 0x307c388835d1356 0xfdc24480fd1036 0xac53e855b18ea)) (q (w 0xa5442f844508c6 0x1a5c49249ab958e 0x19c418082b3033e 0xd541ec8829102a) (w 0x13c405187911356 0x118c42f80dd0ab6 0x24965638295088a 0x47c197833304ad)))) (q (q (q (w 0x175402880490096 0x4043b186eb0912 0x1564309822f0dd2 0xac5558a7d0dc6) (w 0x19b4150844508c6 0x12e42f80e11916 0x21d408581050e99 0x28c0d2804b1052)) (q (w 0xc0415b86330566 0x217c06e8ac70cda 0xecc25f85b7052a 0x3a43e2404b924a) (w 0xca40e58c2e84af 0x122443480fd0f92 0x3a463a83f707fa 0x118c53e855b06aa))) (q (q (w 0x12c40080a310be 0x4045aa45d5888a 0x38463a83f70912 0x118c0158a7d0ab6) (w 0x1d8e2ea885f088a 0x2a14281c7470a05 0x140a3a3c3751862 0x1f1c3a384891036)) (q (w 0x17543b183d9153a 0x118c0158a7d0ab6 0x28c025885f088a 0x10ec47587c88a07) (w 0x28c53e84f10dc6 0x156c12b84451002 0x3a42db85bd0766 0x12c42f8503097e))))) (q (q (q (q (w 0x30c45428c7c8ab7 0x17563e3844506ea 0x122440d875d0b85 0x322c074855b0baa) (w 0xecc1d884bf0b6e 0xac53e80a30a06 0x12c42f844508c6 0x140e58d866c8097)) (q (w 0x3074502455b8ac6 0x3a43e345b790d2 0x1b8e0738aa68bab 0x7623a3c4d90095) (w 0x133c27881d982f6 0x200614382048ec7 0x6ec0e58591102d 0xca41fb83fd0596))) (q (q (w 0x12dc26e87db18ea 0x1ebc56382950096 0x762475c747000e 0x13c402581d9899e) (w 0x137463a48eb91d6 0x31d2492c4b709b2 0x19408f49ab896e 0x26ae4d5804a94fb)) (q (w 0x12c3a387630f89 0x72c40b474791d6 0xa2c30786770b12 0x122407e830b054a) (w 0x95c49283f707fa 0x1f6c3a382a1088a 0x12c26c80070f5e 0x9f414182248e8f)))) (q (q (q (w 0x892492c20111d7 0x1d8c3a34aa7824e 0x1b440cd47478096 0x19ac34e85630462) (w 0xa94154860b005a 0x3a408080ff0442 0x69c6564221800e 0xc7c11247638c66)) (q (w 0xb4449d8b37864a 0x164443481bb1052 0x122407e8c1f1062 0x31dc14a83f707fa) (w 0x12dc22287d1158e 0x136426e80070f76 0x28725a6c7470096 0x1fcc22289ab0442))) (q (q (w 0xc2c02584dd09b2 0x119a025cb4d0e8e 0x1114371881b0b0e 0x17f602585fc8b0f) (w 0x2052371c2390641 0x22023a3c7c50f22 0xcea440c84501fa 0x12c440433b954a)) (q (w 0x1a5c28b81229103 0x181c44a4123899e 0xddc5bc858b18fe 0x1db43e485cf003e) (w 0x6ec0e481cb0d22 0xa7428b88730652 0x3fc06384850c42 0x1f1442280fd0202)))))) (q (q (q (q (q (w 0x12c22288810f7a 0x1f22440c0a30bfa 0x176c3e386130a9a 0x271434781a30c96) (w 0xd4c1178697142a 0x11942318aab01ce 0x1114242804f068a 0x764422851701fe)) (q (w 0x2b1c3e285170652 0x28c2fe804b1102 0x14742928ca683b3 0x26ae21d86029103) (w 0x88250ec6a30e85 0x5c43bf42218616 0xea4031807d0242 0x12141ba846706a6))) (q (q (w 0x120422f84b304ae 0xa840258637088a 0x17f400387af03b2 0x111409184648bfb) (w 0x48e0ec85fd01d2 0x29020ecc51713c9 0xa2c16645fd8032 0x307c31287ea9483)) (q (w 0x14c42c38c5c954b 0x1cd4008458782ea 0x2be462683550a9a 0x1e4435188290e86) (w 0x1fcc06e811301ce 0x1f4414a8c1f1062 0x2da008c7bb01fa 0x1fa421e807d0126)))) (q (q (q (w 0x1e443b1878b027e 0xd64090882902e2 0xf5c26a88d1004a 0x5ec008846708ca) (w 0x161c40f80ff0202 0xa5460f883106ee 0x1eec07e87d1158e 0x21142228485000e)) (q (w 0x884091804b0fe6 0x48c3f9804b108a 0x12e14a8c1e8023 0x215440d83f10771) (w 0x44c0738533148e 0x1d92091c34509f2 0x72c16542218fd6 0x161e40d826886ab))) (q (q (w 0x812468c1c912c9 0x2cdc5984af991d6 0xa5442082bd0fd2 0x414085876a9663) (w 0x11841ac84ba969b 0x6625aac007088a 0x15942b480e70b82 0x265c2a68b5508ce)) (q (w 0x2cc45a6804b102e 0x1c22282690db6 0x2b1c3ed84ff09fa 0x4427c80a30e8e) (w 0x38407386ac8acb 0x217c5aa82ec8e8f 0x12241a2826909fa 0x443268895088a))))) (q (q (q (q (w 0x285c555898085db 0xbb407080e708c2 0xd1413484ff09fa 0x193444a84450912) (w 0x30c37c49818022 0x2aac48e85590c26 0x19340158461142e 0xd4411049978e3a)) (q (w 0x3840738b871662 0x8861ba8345088a 0x8844c0c98108cd 0x12241a282690146) (w 0x42c0828011088a 0x27fc3f44b7d958e 0x884092817b0292 0x118c26787470086))) (q (q (w 0x13f42788445132e 0x193444a856509fe 0x2b1c008834504d2 0x111424489810146) (w 0x8a419f422196fa 0x161c58386cc9303 0x159400884f101ce 0x49c44146cd8442)) (q (w 0x27fc3f481490566 0xd0c2c3835902f6 0x1b3442f8467099e 0x159400884f1088a) (w 0x28c563822101fa 0x111417684668443 0x1f40e4880085db 0x15961ac8781135e)))) (q (q (q (w 0xc0433585bd0aed 0x5c42b281a70ec6 0x206c56380250242 0xee41a9864d05da) (w 0x13fc27e885f07ae 0x111406e84670686 0x28e05182210022 0x193444a8445132d)) (q (w 0x159612a85d68443 0x13541dc80e71035 0x12141a2864d112a 0x2114222846708c6) (w 0x121458b83f90022 0x28c2ebc011088a 0x30423088d28d9b 0x184c064870c9107))) (q (q (w 0x217c26a87170b06 0x225418d83f91106 0x2b0c3268843162e 0x1114242804f068a) (w 0x1b342c1c011108a 0xbac50840a38146 0x167c2a585cf0c26 0x12240e583750fd6)) (q (w 0x9a42c3871d150a 0x1ef4222864d112a 0x39c07084ff09fa 0x1c3d2844508ce) (w 0x203a2c3c0a30022 0xa1c59b80bd010e 0x1f421e83a70346 0x1f1c09081710eea))))))) (q (q (q (q (q (q (w 0x3f45aa802502f6 0x884176885f0976 0x1f143de844504d2 0x13fc2c3835309f2) (w 0x4400387a509fa 0x160c2eb80a38146 0x11145c640a38146 0x2be2176c0a30443)) (q (w 0x2a9460f839d0536 0x20e450844bb8396 0x19fc65883368b07 0x2cdc49382248b0f) (w 0x1b3653d83368baf 0xaa4118802d1525 0x1184386c30b0cd6 0x1b6c051864d000e))) (q (q (w 0xbb41a1801104d2 0x9a622280a31202 0x118c07180eb1439 0x1b5438642ed88ce) (w 0xbb432684610e86 0x12140278b1707f2 0x21ea176c445171e 0x30dc32a80e301d6)) (q (w 0x95417688b708ca 0x21142428b17009e 0x11143268843171e 0x9a40518011000e) (w 0x414025882a8023 0x7c0e087490b16 0x854661822f0dc2 0x1f9c2d885af0426)))) (q (q (q (w 0x1d22025c7cb0f6a 0x20aa051c0bf1662 0xdd41bd88231862 0x4040cc8489152a) (w 0x330c02586d70002 0x234405187b5041a 0x1114309867f062e 0x1ed42d885af0b66)) (q (w 0x443e58ac7000e 0x72c2c5882a8097 0x28e2d885af0376 0x20dc00387b51362) (w 0x1f2c56382950096 0x1e00881190022 0x4608581050fe1 0x111442281230909))) (q (q (w 0x2fe26c89888097 0x191a071c69918c9 0x1f440041238976 0x9a60b8811e841b) (w 0x1f82176c5df0b35 0x242c51b43f989c6 0x313c15b44bb844a 0x1b5e14c80ef024a)) (q (w 0x1f82370c5150fc1 0x1c452f470d8a3a 0xa5c0cf82249003 0x21ee3f482b70566) (w 0x1daa400c2811001 0x13ac00d488381de 0x17ac34848d389c6 0xddc27f84849203))))) (q (q (q (q (w 0xfe627583f8932f 0x26be2e283610aed 0x27fe28485130fc1 0x1b32386c5250e19) (w 0xd4c52146cd8636 0x28de2e7859e943b 0x48e091861b183d 0x1fc2521c3690aed)) (q (w 0xb44544a5f824a 0x2a4e4e4834c950b 0x163a54ac4830b1d 0x13544454aa5808e) (w 0x1c8c2e14ac789ba 0x249e19189268e47 0x46a57cc32505a5 0x10c43024b0782e2))) (q (q (w 0x269616c89a49663 0x51a5aac4b11711 0xe741024b7d8252 0x32a25c4c1cb0fd6) (w 0x28da5c6c37b06ee 0x25405d4a3786ea 0x7f60fe819a9743 0xa6c5d4c2ed0449)) (q (w 0x2eae59b82d30c4a 0x3372091c2d90245 0x9b40f64bb980fa 0x2f560b98bf2978f) (w 0x9ea498c1731261 0x25c1124bdd80fa 0xda40d88578812f 0x1ebc2d3881497e7)))) (q (q (q (w 0x30666398828981f 0x1e9260ec5e90b35 0x209a612c7c70b4e 0xf460e4c279132) (w 0x177452d403d844a 0xc8c1124c1d8bb6 0x26e613f89b88647 0x23f25d6c5dd1759)) (q (w 0xa3c1534c2f899e 0x79c59b8b72854f 0xe7c11a860496e7 0xe7e4948c170aea) (w 0x272a61bc9890fa1 0x3136340867d0632 0x1522627cb3702d5 0x2cdc3b7454982f6))) (q (q (w 0x316620d85328edf 0x317603681710241 0x47a639c51d0bf9 0x74457c4c7580ce) (w 0x17a62f482f698fb 0x117263fc18b0545 0x23bc17f80d90996 0x12944e040d98536)) (q (w 0x117614a889685ff 0x238a265c62b0c81 0x5f438a48978b46 0x238e31589ac8e2b) (w 0x2fca4e0c69916a9 0xd1c5154b558c66 0x2fce1a28cc49457 0x12ea2c2c3450b09)))))) (q (q (q (q (q (w 0x18d463d44bb8fd2 0x285e1a18a1698f7 0x2e3238bc3450e2d 0x188433c4b8d868a) (w 0xe7e315839e8cf3 0x1612495cac11255 0x5e440045858092 0x320e4e48b6e9003)) (q (w 0x322621285e50c05 0x42645c385074d 0x18841694c918106 0x1b8628586e0992f) (w 0x175e59b89ed0bad 0xdca4f6c12902cd 0x1541d343738072 0x25fe4bf83a69953))) (q (q (w 0xe9a134c06d04d1 0xcac4804cb380c6 0x5ec2a249018a4a 0x2f7621f8bdc9987) (w 0x2e043d885a10f65 0x1ebc2d28816998b 0x13e4560804a99a3 0x1eec2d288308097)) (q (w 0x337e2118bfe99af 0x20c2670c6250599 0x1f22671c8290b42 0x205a672c7c70b42) (w 0xc5c3414887910e 0x167c31285cf05a6 0x121c1ba80fd0b3a 0x1212341c4f9118e)))) (q (q (q (w 0x42c3ab4ce78b02 0x6c00a835099d3 0xa6c01e4ceb8032 0x3fc08d4ced8c4a) (w 0xaa40cb800a99df 0x4042434cf1822a 0x33d641c833899e7 0x2a60e9838b0151)) (q (w 0x2b3a67bc03b08ed 0x3dc0a74cf984de 0x258405b4cfb8106 0x5aa4b0c12902aa) (w 0x33fe28a8cfd812a 0x2ea680c5511179 0x340e04a816b080e 0x892621cc4305a5))) (q (q (w 0x15f44b64d0584b6 0x19f418b85cf0b3e 0x13e434186091096 0xd441a687ea8d07) (w 0x2cdc0d08c149097 0x42c082884b0586 0x20c0bd8960982b 0x341e14782a492c3)) (q (w 0xa92684c1cb0d05 0x3c43b64d0b851a 0x237e07888de9a1b 0x260618489810551) (w 0x2fd2687c07d1741 0x31e44574bf58956 0x6c1a54c798c46 0xdc61b8836b0032))))) (q (q (q (q (w 0x121a688c1750671 0x40463a4d138886 0xce418c89b298eb 0x4ac00d4d15867e) (w 0x34661af847c9a2f 0x346e27e844b090d 0xaa205bc091016d 0x1e660c887a90f32)) (q (w 0x2a2268ec2770d8d 0x208a68fc2a9051e 0x18342424d218b42 0x58c264816a9a47) (w 0x1762264c0931a06 0xd4c3c94d038ece 0x349628489e48f27 0xeaa693c52514c1))) (q (q (w 0x344c23e4d29884a 0x34ae00c834e9a27 0xc8a696c4f10915 0x32d2191cbc31a4e) (w 0x9fc1124cb586ce 0x34be2de85729a4f 0x5e452e89ef0e95 0xafc68f87a89a63)) (q (w 0x1ac40d4d1f8322 0x261e03589869a67 0x20da3d1c7a30a65 0x13e43d14d359582) (w 0x15962b2867c8f47 0x1214243804f0e2d 0x10cc21385fc809f 0xdd4241897e9a6f)))) (q (q (q (w 0x34e613f84c892ff 0x1ab269dc01f0ed9 0x2e8269ec0e501be 0xd941d34427884e) (w 0x34ae00a8d2a9743 0x1d5a69fc1c116f1 0xd9466e4d418122 0x33a60828ce899bb)) (q (w 0x15ca6a1cb3711a1 0xd3a1f0c3e107ba 0x7c41694d45802a 0x35263128ce11a8f) (w 0x352e18d85d30cfd 0x253a6a6c60f12cd 0x15c1d14d4f88a6 0x42c1694d51875a))) (q (q (w 0x355606f8cee9aa7 0x355e21284310029 0x3566080837b0915 0x1d5a638c44d18e1) (w 0x10440b44d439a86 0x5bc2a04d5b881a 0x357e0e98d529abb 0x1fc2667c1cb199d)) (q (w 0x2bb43ff4d61839e 0x2bb653484cf09b2 0x13643e58a530ffd 0x16b45348b3d099e) (w 0x2b2a6b1c80d0b66 0x20ac34b89e50c3a 0x7fa565c8370a1e 0x358c40c4d6585aa))))))))) (q (q (q (q (q (q (q (q (w 0x1a32565c80d1596 0x18b43c64d638586 0x35a608789fc9acf 0x12946b4862715e9) (w 0x35ae087880c9ad3 0x6443da80a310e5 0x28e2d085ad155e 0x1f2c14a8379059d)) (q (w 0x35ac57688230146 0x2b2c6b488190b5e 0x1912051c80d106e 0x25cc3ff43798d26) (w 0x1f2a1bcc83706f2 0x286c40c83791632 0x20dc40680a31066 0x25cc48387fe8147))) (q (q (w 0xde616b87cb0d26 0x2944322cb3d0f95 0x16b42d0850506a6 0x2bb441145058b66) (w 0x133c26c87ff0a0a 0x28c1bc883314d2 0xde6565880d106e 0x1622282c4a51031)) (q (w 0xb5441987b50b4a 0x19142d885af05ae 0x16b428289e706ea 0xde408788190b66) (w 0x2b2c41b880d0146 0xde60bb82fc8147 0x16c42d785a50b15 0x279e2ee8a0e8a0b)))) (q (q (q (w 0x1252507c10f10c5 0xe1c4154acb8c32 0x189c16981bb0b26 0x43c24d849706ea) (w 0x16c42d78a11062e 0x252608789488b27 0x203405184a50b25 0xb322c9c80d0a22)) (q (w 0x16cc33f8317021e 0x2bb40024d698b5e 0x20346b482d50f6a 0x1f2a576c819052a) (w 0x28c2c98aed0232 0x142c27085408147 0x145420585408b27 0x2cac1f98d228817))) (q (q (w 0x2cae142822495db 0xb4a5d3c17d174d 0xe0424a4d2380be 0xd5a6b4c50d094a) (w 0x6c00a834b1212 0x24e26b5c4a50032 0x13946a74d6d886a 0x444084834a9a9f)) (q (w 0x47c010811a9adf 0x24be139892e8043 0x35c618683051929 0x35ce39a8aab0dd5) (w 0x2f26bac36512fd 0x2ac26bbc43f050a 0x2cec08d8121008a 0x1cfc02f87449563))))) (q (q (q (q (w 0x35e61c189e680bf 0xee263fc30f18fd 0x1e6c42a8d7b89a6 0xc743268ad309f2) (w 0x5d437886e70e02 0x1140128a2a9afb 0x46c090846908ca 0x11c024858e9457)) (q (w 0x2a1a023cacd023e 0x29443a74acd84e2 0x344a528c4cf09b2 0xb22689c4cf0a56) (w 0x1a546694d7f8b9e 0xbf60b882fc9b03 0x18126c1c4f1162d 0x235c2bb4d8591ae))) (q (q (w 0xaa415281890c16 0xf7464e4d878616 0x2ef449443dd8776 0x1ce25dec62b0af2) (w 0x13ac5f74d8987b6 0x362e1fb888a97df 0x5ac2088415041d 0x10562248464841f)) (q (w 0x20e24e9c4e713a5 0xc5c37b4d8d95c6 0x150e27085429b1f 0x33ca6c8c10f0ced) (w 0x137c354844b09fa 0x1cec07280e901be 0x364e21e85b499e7 0x1d8a6cac10f0bad)))) (q (q (q (w 0x39c3544d978602 0x18d423a4d9981c2 0x367604281449b37 0x293631a84cf1499) (w 0x11d26cfc2950c51 0x16ec0904da1895e 0x18d45ac45bb823e 0x1a8606f86a096b3)) (q (w 0xcee2a689670675 0x21340ef822912b5 0xcec19f833905d2 0x3e2a68003001e) (w 0x1b440cc81db1659 0x1bc4353864d0ed2 0x2a8a0edc2e50006 0x159a0efc54d12ce))) (q (q (w 0x24dc0ef81db0cc6 0x184c36584bf001e 0x47c08d80df0186 0x1cc05b400f8a9a) (w 0xb961c18b1083b7 0x296a174c8c5057d 0xc7225fc42b086e 0x199419f83390496)) (q (w 0x77c445431d8ca2 0x1996316878e8cc7 0x1992368ccaf0a61 0x33a416748c5895e) (w 0x2a8e5e7883092b7 0x20ec31689331305 0x12fc5ff4933900a 0x52450c812906e2)))))) (q (q (q (q (q (w 0x13a407c8477029e 0x12fe0b781710f16 0x2cb61b28c1316fd 0x140a5e7c365036d) (w 0x133c0c48bff8616 0x11d45ca8bce9b47 0x2f3e01f8cf6972b 0x18b45ca83651825)) (q (w 0x368c5cacbcf036e 0x20ec257883b0542 0x368e6ab83ac99ef 0x298a6d2c4e514b5) (w 0x26643ab4a63820e 0x24cc4628cf69b4f 0x1d5a462c8051076 0x12842288a6d01e2))) (q (q (w 0x33de07c87d09267 0x20140c0803b1265 0x13b427280148303 0x139c27080149267) (w 0x298c6b48da9979e 0x2ffa6b4c451093e 0x2ffe0c487d1099e 0x2f3a6d5c4810009)) (q (w 0x1eec6d58bff0942 0x6da5ffcd69103e 0x207c5ff8dab800a 0x2ffe3dd84811ad2) (w 0x6043dd84811b55 0x10342768a5a9ad3 0x2f3c24c84970986 0x2ffc6b484a108a2)))) (q (q (q (w 0x125a5e7c8050302 0x127c2288da90a1a 0x1d5c2868bde9ad3 0x139c27080f314b6) (w 0x6dc31a8d9b08f6 0x2f7e24f84511ad2 0x6242888b151545 0xd4c24f87bb1052)) (q (w 0x2f3c40f8bdf007e 0x2a8e402818117fe 0x2f3e4188ce303b9 0x20a4228818910f2) (w 0x128401f8a6306a6 0x2f3e5e7882897bf 0x2014462818117bd 0x130c06688ae97bf))) (q (q (w 0x7cc52d875710ee 0x1094218803100a6 0xe1c52783a30752 0x7ce67184a10e12) (w 0x332a589c6351625 0x20140c48cf701ba 0x21a412882b497ff 0xe34418854d0b1e)) (q (w 0x9461f7883706ea 0x296c12885211595 0x140c18384ed09ca 0x18d451487d10b82) (w 0x2ffc23b847b099e 0x2f7c0f984510312 0x23140c088291546 0x60640284a1100a))))) (q (q (q (q (w 0x7ce119822d067d 0x35606680d50289 0x2c4a128cd2f0cd5 0x13845ac42b588aa) (w 0x2db411d84be871b 0x11ea551c4e90956 0x1d457e875708aa 0x12ac21d89cd0746)) (q (w 0x9f4474447b8c6a 0x296c2298a4c9597 0x102420c84310a6a 0x5d456587b70c0a) (w 0x18dc23d881f0d36 0x350a204c7d105aa 0x1e7223dc2d501e6 0x18d423d82d519d2))) (q (q (w 0x1f440cf81a50fa2 0x40453e82788f6f 0x1bbc37386a90de6 0x2b2e19f83390496) (w 0x12241fb84b718ed 0x216e0ba811310b6 0xaa428180e51596 0x1edc185828f051a)) (q (w 0x6243f988370f76 0x347a3dbc6111026 0x32da57ec5a70616 0x1bd41ad824f05ce) (w 0x1a72589c1e7066e 0xd6c38386a70522 0x12fe25584be8523 0x48411d8d11103e)))) (q (q (q (w 0x1ac01581b51532 0x20dc148801f0006 0x201435b81d70fe6 0x18440c481811026) (w 0x20dc589826f0fa2 0x2bf430785690aaa 0x204c30885a70d6e 0x1a760c488c50302)) (q (w 0x26cc2dd870f14dd 0x1c4c41e45bb8666 0x1c1c0de80ff18e2 0x1bd41ad8291045e) (w 0x1a7418285bb03ce 0x169c2b486b715fa 0x20dc2e085bf0f6e 0x204c40281890fe6))) (q (q (w 0x184430788c50302 0x207c25f87d0837b 0x28f419e83010616 0x93c3814291866e) (w 0x79c14882e7097f 0x15a60eb8189106e 0x75c3188c0d19ad 0x33fc0438a5a8b77)) (q (w 0xc9467484b51642 0x207c11284df0882 0x34440d681b102de 0xc1417387d10672) (w 0x1cec16f828d1556 0x170c3aa875b0d4e 0xb9e0de8829106e 0x3fc638897f0911))))))) (q (q (q (q (q (q (w 0xccc3748365087e 0x2aac33686eb0616 0x9bc3c582e707b6 0x204c41b856904ee) (w 0x16ec308860b0302 0x23142de81bd1052 0x1f6440f42e7900a 0x7cc0f6817500c6)) (q (w 0x6242dd82e704e6 0x20a42de88c5100a 0x184442d42e7837a 0xce412587028d3b) (w 0xf6c34e81f3067e 0xc2c14682a90a06 0xb9c3dd81a70fa2 0x62441b81bd1052))) (q (q (w 0x46a0dec1811026 0x1bac37480ff0186 0x296a173c26f0666 0x1a765d685c516b2) (w 0x30642a885bb06ca 0x1eec173856919ae 0x1f4431a80f90cea 0x133c180830d060a)) (q (w 0x6f44a1866b167a 0x204c40288370c16 0x1a720dec8c50302 0x335c2dd85510ae2) (w 0x35f440f42e78f76 0x79c1488b6d049e 0x1fcc41b81ad05ce 0x19d43dd8305061a)))) (q (q (q (w 0x1f4431a830101f2 0x1a9a2b4c189180e 0xd6c1488707049e 0x1bd455e81e70ada) (w 0x133c2b488291832 0xc1418688370cd2 0xc0407c86750f76 0x6f460387d10c6a)) (q (w 0x23140c088130312 0x30642b34569900a 0x12fc148456d9052 0x1eec0c4883703ce) (w 0x2eb42e28da4897f 0x335c2dd82e70aa2 0x15a4303856d097e 0xc1407c86750f76))) (q (q (w 0x1f4431a8301061a 0x23140c481bd180e 0x2fd42b642e7900a 0x33a462a44bf8312) (w 0x15a616a81a511d2 0x5d440f80f9097e 0x19c419f8607099e 0x1f4414a82e70cd6)) (q (w 0x20140c481bd180e 0x33a46d342e7918a 0xc0419b831711a2 0x67c0d2847b0cea) (w 0x207a23dc63505aa 0x35da25fc1751546 0x18c036878b02f2 0x6b411e8c1903da))))) (q (q (q (q (w 0x2db22b6c1890f76 0x16ec60c457189d2 0xc146be45bb8f76 0x15c40f9833f103e) (w 0x93c3f98837097e 0xa442de85bb03ce 0x15b423d81890f76 0xb9c07c881308f6)) (q (w 0x6240de8c070fa2 0xa464628181100a 0x14d429883f30841 0x13a40bf814e85cf) (w 0x20a42df82e7103e 0x1e2c07c81ad047a 0x14d41ea82e68843 0x3e42108571103e))) (q (q (w 0x1eec13b89b30e62 0xc1433383330cea 0x3e431a88370602 0x6240de8c070fa2) (w 0x1d5a210c291100a 0x5e44cc8a5d13de 0x2ea23dc11f01fa 0x5e44cc8a5d1a82)) (q (w 0x35d4355456d81fa 0x2a2c638844d0912 0x19c035856d0236 0x1e2c21f847b00c6) (w 0x301c3f981d704ee 0xa441368189037a 0x11ee0c08813100a 0x333c5e783530811)))) (q (q (q (w 0x1eec0d3819f034a 0xa5419c831708f6 0x6240de8c070fa2 0x10842de88c5100a) (w 0x1f413d88e88813 0xa5425f843d05aa 0x5d440f816f01f2 0x15a213dc1710f16)) (q (w 0x9ec2044421852a 0x6240de8c070fa2 0x1cc2b64409900a 0x14c429987571a26) (w 0x10fc5a0881f14ba 0x175c278827b0ae2 0x3e413686351332 0x6240de8c070fa2))) (q (q (w 0x5e440281811026 0xa443dd82770f16 0x10f62678a288303 0x6c467d88291832) (w 0x10f40a7447b8312 0x6b411e88291832 0x11ec67481810312 0x6f460387d101f2)) (q (w 0x102440288c50312 0x1eec13b878b02f2 0x9ec18e41818522 0x19ac33886e70e02) (w 0x20dc0c083011566 0x6240de8c070fa2 0x9cc1378409100a 0x15020c0c2910f76)))))) (q (q (q (q (q (w 0x10840c0427b8956 0x6240de8c070fa2 0xbcc0a74181900a 0x141c60841bd828e) (w 0xbce2148b9c8523 0xaa46c385611051 0x20ec00388a306a6 0x2ff218ec30b01d2)) (q (w 0x146c1b844098c56 0x10f61c383568843 0x1b3a23dc4e508f1 0x24445d84c904b2) (w 0x9ee274827a897f 0x14d2264c6971571 0x1bba2b0c4d9009a 0x2cc22b4ccf915c6))) (q (q (w 0xe0400a456d8b92 0x233c3e843819212 0x16ee2148d6c8ae3 0x2d7233acb0f0ed9) (w 0x12a4467469d93c6 0x2c5c4f084848d57 0x1c062188b4e8d9f 0x22f2387c5c51815)) (q (w 0xbfc49c47138352 0x34243e844238846 0x215c429473b943e 0x1f660ba8a648f6f) (w 0x1a405280270241 0x128c2288494804f 0x20f62e38c0a814b 0x214e28d85211271)))) (q (q (q (w 0x215e1c08d291271 0x285a42dc4431879 0x11941e888bb8056 0x22ec23248c588c6) (w 0xb1c24e48d188c6 0x22c1f642c78c4e 0x43c608490986c6 0x266621f8be69287)) (q (w 0x36522b2c5650d01 0xe145d049e182f2 0x13cc46849e380ea 0x128444e48d1888a) (w 0x343244ec10d08a2 0x3341a649ef81ee 0x2960528bdb15ba 0x24e2537c4ed10a5))) (q (q (w 0x22244294aa389ce 0x15a4298485394de 0x29be08784968ad3 0x27ba429c85308a2) (w 0x2aa429c853113a 0x1a0458b82550caa 0x13944a640ab8c9a 0x22762728b7c8cab)) (q (w 0x20c56c8b211655 0x2ae621c80b8929b 0x15ca55ec0910171 0x12844294ad99a92) (w 0x2bf63168da090a7 0x2aec0ef81f31115 0x31606286629627 0x128c5cb80a51591))))) (q (q (q (q (w 0x351c16640a588a2 0x22344b146638642 0x2a8e2708aa2911b 0x1c22247c48f0d21) (w 0x1a82595c3671ade 0xfc457646a181ca 0xbbc11b8d0495db 0xb5462988dc846f)) (q (w 0x2362598c1a50396 0x10cc0ed48d98c2e 0xb4c04e816283b7 0xd6a219c29b024e) (w 0xe2c3294b41804a 0x131622d84c4969f 0x2db6319855116b5 0x1aba45fc45b117d))) (q (q (w 0x1abe14a82b7058a 0x74417b826705a5 0x103c506801a85ef 0x18cc2a8859d16fb) (w 0xb0415b4b9788b6 0x6a160c29505de 0x15e42ba83e5175a 0x36441f82ab173b)) (q (w 0x115430f86330aa2 0x35e22d80d708b2 0x35c1608b970b35 0x35e319855101a6) (w 0x19742ce8b7d0b35 0x154414a80d70c52 0xabc5ce40d98c66 0x36435780cd107e)))) (q (q (q (w 0xbec17a865d05f2 0xa542a880d70c52 0x2d6c11240d78c66 0x35c319855103a2) (w 0x8941578c2a81b3 0xa5406682f7059e 0x154406c80d70c66 0x15d412082ba8583)) (q (w 0xb045d48633035a 0xa542a880d701b2 0x3662a88b4e81af 0x1daa160c2c90ed5) (w 0x15441648b4f16aa 0x158444542f781ae 0x19b427a84fb061a 0x136457983190636))) (q (q (w 0x1f5c40381751422 0x193417b880d0fee 0x2d3c5aa875685ef 0xbde06b855105ee) (w 0x16640e98b550699 0xbee06b85510b36 0x13c45d3445b8bb6 0x247433e807f099e)) (q (w 0x17bc2f882f7074e 0x1d5c2b9864d0b7a 0x364425834d0696 0x173c06b86330aa2) (w 0x15445aa845b05f6 0xbde3198b5a81b3 0x6c42bc89850695 0x166c2cc81d3069a)))))))) (q (q (q (q (q (q (w 0x36406b86330aa2 0xe8c25582c085f7 0xd343af85730be2 0x2d541b28d010302) (w 0xbec2e785db169e 0x18cc2a880d908be 0xe4c32940d981ae 0xdbc2ee80148583)) (q (w 0x294448e42fb8696 0xf0c60e8d6b0ed6 0x15cc0d885bd077a 0x89447d82fb0af2) (w 0x16742cc81d116da 0xb0406b8633052a 0x3641c3855101b2 0x36607a804081af))) (q (q (w 0x15ca17dc26f0e05 0x1c3e1437186e2 0xdc21c9c7c10f9e 0xdc1f643718c62) (w 0x194e46a82d288b7 0xd943188ad91791 0x28441fe86808cfb 0x1abe2e187550df6)) (q (w 0x9341fe84b71195 0x299c19b86810cfe 0x22dc3268b3d07b6 0x139c2fe46818616) (w 0xa6c44d44e189c2 0x2d743118b489097 0x10fc2f9807f005e 0x235625783a30752)))) (q (q (q (w 0x20f631883651079 0x19c412583d51115 0x1cd4555833f0672 0x161c1ed88c894a3) (w 0x12dc32688b70cd6 0x210c1fe864d0cda 0x196c01e48c99422 0x5fc631403d8c3a)) (q (w 0x279412d890a95b3 0x2f5c34849e58992 0x2c5a303c64b0c0e 0x5a25a4c84304aa) (w 0x145c4404b5b824e 0x252628889489103 0x33fa4f7c0f913dd 0x12ac43f4b6d82fa))) (q (q (w 0x5f60be8d9290ff 0x10f247fc62b11fd 0x114c32a443d894a 0x83e292820e8cab) (w 0x108a5bec4af1729 0x147c3db4423885e 0xed62d783b4885f 0xf7228fc1790bad)) (q (w 0xeec17243dd87ca 0xa9e06f82a685cb 0x84e13a82131599 0x11a13aca691ae5) (w 0x2b0405540478b42 0x175e5348a508157 0xf5c08e858512f9 0x1ede451844508ca))))) (q (q (q (q (w 0x211400183f7142d 0x361a3dbc97d0f6e 0x2a7241ac0e9106a 0xc2c1a98461078e) (w 0x294618e87d0878f 0x288606b86371442 0x25f418b80fd1835 0x2b36222864d1422)) (q (w 0x72c64c83750b9e 0x1d4c3938a211862 0x155400381d70b52 0xd2439947278afe) (w 0x193456688950b62 0x111424284ff191a 0x26f41ba857f0aaa 0x16c62a8859b0b9e))) (q (q (w 0x116e2e2845b135d 0x118c2328a691175 0x3f44498a108e67 0x794145897d1962) (w 0x942d486130e2e 0x1c943b08001005a 0x1c8437e8a170ea2 0x225422280070df6)) (q (w 0x16b4322402d8c9a 0x32f465881f48b53 0x184c06180e90dda 0xb439287611146) (w 0x1bfc39086fd0e3a 0x150409682dd0b52 0x13fc39984cf02f6 0x225436784f109fa)))) (q (q (q (w 0x35c2d881bb0c9a 0x155421d84450c6e 0xb639385510afe 0x330a0fac3610e1d) (w 0x228a2d8c4e30a16 0xc0618645942e 0xbac17185868007 0x1b3e69a804e85d7)) (q (w 0xac46498b270205 0xac622283b109aa 0x6400a834d0e7d 0x15445d68a5b0036) (w 0x13ac22d46ed805a 0x1bb41b081f50c66 0x3492376c7270876 0xc7237fc6970cb2))) (q (q (w 0x1bb437f87d10c6e 0x1512016c0d7005a 0xd4c19e816f187e 0x27cc13682350aee) (w 0xa4a376c3210b8e 0x184c41a800305d6 0x1bf438e87250ec2 0x336c149c3b90e42)) (q (w 0x1f8c418864d112a 0xb42aa84451056 0x35c448c42eb896a 0x174c2d786fb1396) (w 0x1f2c6cb8a668e1f 0x1c3c2c147218f6a 0x28742bb45838e3a 0x3272387c1a70f22)))))) (q (q (q (q (q (w 0x1c3c3ba828717ba 0x2d9c0d88a428e4f 0x1c9c3d287730a3e 0x7bc2de81f302de) (w 0x160c113830d165e 0x16942aa88350e42 0x336c3268895000e 0x7ba390c4f1088a)) (q (w 0x1d8c38783010b7a 0x13c457487208e1f 0xbac1e2802d0876 0x225466d8733099e) (w 0x11142aa84b50c9a 0x1c9e6738b16878b 0xbac2228007078a 0x1f4416a893a85d7))) (q (q (w 0x4a40b3831d166e 0xf1607e850b02f6 0x119423384dd0f6d 0xc743e8879101ba) (w 0x15542228637078a 0xb40038cd7096a 0x1bb2175c2eb106e 0x1964284868d062e)) (q (w 0x10ec22282eb0d2e 0xf161438d0e85d7 0x2642376c30d165d 0x8e40d685e1135e) (w 0x145c41a87c9145a 0xb421d88310d2e 0x26bc2fe475185d6 0x27cc2f08283046a)))) (q (q (q (w 0x28b421d85c70472 0x365c3e847538b4a 0x1e2c0b8831d067e 0x18dc4d5899904da) (w 0x1f443f487628f23 0x296a3dbc637063a 0x179613e85e50e02 0x224e2e3828313e5)) (q (w 0x1eec3db85e50f21 0x1c3a885a505d6 0x179428b87528bcb 0xbae003875105d6) (w 0x9f40e282d51769 0x1eec18e87b70fa2 0x1d442d282eb0d2e 0x1dd2175c0070c6e))) (q (q (w 0x160c1e2830d165e 0x20d43de817b0e42 0x336c339802d0876 0x1554158864d112a) (w 0x111417587270e1e 0x193438785a9000e 0x1f222f2c2eb088a 0x111438785e5106a)) (q (w 0xa4a2f2c2eb005a 0x1554158882b0fc6 0x111466d864d112a 0x6c404180d88527) (w 0x147c5b3836900f2 0x89c1868b2f0ee6 0x13c441a85830f4a 0x169439387b50f4e))))) (q (q (q (q (w 0xb400385e50526 0xac4326889519b6 0xb6222855505d6 0x228c08e83531965) (w 0x316a06cc97d06ea 0x25fc1d3817100fa 0x47a149c375198a 0xbae03183a11aba)) (q (w 0x2f7405e83dd06e5 0x151462d8697050e 0x331421d816f02e2 0x2fcc69083b886e7) (w 0xdcc08f80490e8e 0x133c26a84dd05d6 0x384149835308c6 0xfdc27880d901ce))) (q (q (w 0x117c4be8845068a 0x1c016843b088a 0x8bc36583b88527 0x2cf408080ff1036) (w 0xee42d685b3042a 0xa1c5dc42159036 0x4840bd817118b6 0x39c4518353004a)) (q (w 0xb4662843b0902 0x2ca4158422f800e 0xac600384d51926 0xa5416a887519c5) (w 0x320423285d50c9a 0xbae66284dd1092 0xa0c3258d8519c9 0x145c5168cd3105a)))) (q (w 0x336c67186970652 0x3f411782eb042a 0x331421d84450526 0x1c01682b117d6) (w 0x2cf42e08838845f 0x149c64d0d02 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150183033198975198640224734699539),(2,1026920227353051177),(3,66527433515093),(5,2150098844208105591415719610859524),(7,2109625644956748708408587375001619),(8,136349576364152),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2147663877),(19,360305563516649477),(22,1031448017846853717),(26,990895282853200005),(27,98967322140813),(30,1148555909192319145),(35,4464575992131244785671),(37,572010484829167637),(38,5704917069),(39,262474119405294048980687765580),(47,140203236565127),(71,1216014784571498502),(75,102266125279367),(78,113260906021007),(79,75264118741675602070536359),(81,876630),(82,1121518367771648213),(84,15503335559),(85,38386863166017186210267197),(91,7674566190327542120583),(95,572010484829167648),(98,144297005627761392682585259239464449220640),(99,6789212564924643917876),(101,981902380337037398),(103,999887088206897294),(106,846764701010518156),(107,15504023733),(108,936796556953305108),(113,136905574064297),(129,50583642480708),(138,55528894341140),(139,8188108845),(140,876597),(145,136904701190294),(149,1126021967399051411),(150,14563614787),(166,1004423675800354956),(168,454892702778335252),(169,1004423673317326988),(172,53332421566496),(190,123709823836305),(192,139649050722388),(193,125908377297060),(194,130857387729111),(195,2150158273189152981948456065581074),(204,10773132750418941878276),(205,10773348923201055662084),(206,10773348927599370608644),(209,125907236135081),(222,8117378134933868019852),(224,1324083581899038726),(225,722988418703555085364703068164),(227,127006881996969),(236,1153061709118496993),(237,923325894273106055),(238,468430992873914404),(239,468430992873742368),(247,8523710524),(249,7315234848),(250,134155922612429),(251,572010485164728400),(254,262473513614020486333089488900),(260,3689691126247949647876),(262,101166412513425),(263,9408807865323961450646),(265,262470492148165809932799000625),(266,222855504233562418311564812292),(267,1806001728584532012),(270,50583374045252),(272,47834460618805),(273,2576140873485902440565880637571116),(274,12483674284),(277,269902968788186869195566759980),(279,1035951617474224213),(283,12819341489),(284,140753461969069),(296,9003042556542897307708),(297,4058752127206894723113),(299,1008905279020638229),(302,68009752131199995640807559),(306,131404995559591),(308,2751643665),(314,217709476692000),(317,1013431976244936864),(328,1013430327178879126),(329,122106193731509911244259381),(339,3557064723),(344,66526561099861),(345,846777897163456660),(346,972894630655205523),(350,101167217877125),(351,454896551270432809),(352,127008761372807),(355,999917328065257639),(356,69826371133527),(370,8523422701530337902799),(371,12396648917279309037584),(372,454914143926263849),(374,127008761045158),(377,9187491980684071469263),(379,125909249466541),(381,38085074311363111078428713),(382,4026867729),(383,127008694296791),(394,140203706269883),(398,9372062951427111821365),(400,17114325164),(401,140754602811564),(408,936857587298738309),(410,6509740040),(413,3837386693622570016800),(416,80273342496835),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(426,1040435979876712617),(427,123709555261636),(429,1459212463857246212),(430,1459221259950268420),(440,8707894651365021622478),(444,53330340814865),(446,1468220762757849094),(447,1468229558850871302),(448,119861197504711),(454,8302021238598835544212),(457,9150548947440507879476),(458,1035945575865442438),(461,140204444541154),(463,633900564454280362779431305384),(474,4095636594410358423596),(476,15053020595190753755202),(478,112709740839044),(480,222855202075917003446466691076),(481,113809252466820),(482,936862533289246865),(483,1031371048542969877),(484,120406322233476),(485,722988418740655753939327975428),(486,136901815607429),(489,57181383303245),(496,1099004218328096973),(499,104465551245351),(508,1117016417478754424),(509,6510313552),(511,5922721126019523290836145675747332),(512,38387453479846891496267846),(513,140754200338616),(516,1121523316177797284),(517,68010194893606654997430422),(522,50583239294995),(526,53331481591825),(528,8449613206687674122437),(529,8523409190181498421300),(531,932341890627543176),(535,77380661366789332052598982),(537,7600914345112611504272),(542,127008694264004),(551,25389877416324768745963524),(557,69219120677191388044361896),(558,117110136447109),(566,10773132750418941878293),(571,990910679573102740),(573,9002997515050207035540),(575,9261364524272049627284),(583,77078245444445487419154622),(584,69521167678161807784345734),(605,140199880671404),(606,884795),(607,42207532655818064186526375102639046791),(608,32040297616812779986280454),(610,9003029042996780089491),(612,1148544913673683120),(613,140754200338648),(624,8302030245798761267240),(641,50581561843748),(642,544994385696464934),(655,122057334636689),(659,3959857188),(673,77379554490088964776173728),(676,1153045214430691536),(679,125907303022726),(681,15436906723),(685,4021845122213212553269),(686,436899747094741069),(688,53332018831392),(690,13503588686185123004494),(692,21103644608691702278830153960083759136),(694,140751247114413),(696,9187577545775771533364),(699,129757741613220),(701,9261364533069014925476),(702,130857387319462),(706,3689691127350883926025),(707,110621398517228526578942012),(710,9150521906049252991096),(713,8302021240249244057760),(714,1121523314164293729),(724,12080595051),(725,572024229798330447),(728,140752589643984),(730,1013430876867526816),(731,906210194384796718875747663942),(732,572024229798355023),(733,1013429776953016372),(737,1639370194458083372),(742,130307430383788),(747,27808614629904193937702944),(748,1648386740299874350),(756,140203236565167),(758,1144045712428351662),(766,981897982156013608),(771,77077212210552893074104390),(797,38085074311360362433593388),(802,2150183033198975198640224734445572),(809,1116997172468170902),(810,137453853434069),(811,13429680096205456506924),(815,139654822838458),(817,9408641212894886011030),(818,136903694917801),(823,549494686051049532),(826,65289668996536330672455732),(827,140199679279254),(828,1130504671607119966),(830,8707894644216316633238),(832,572013232198762549),(833,1040422781911310423),(834,141304090280127),(846,77380661416341023655182433),(847,46732801212424),(848,1769950940997263366),(849,1787965337157812228),(850,990912327162527892),(851,1751958533056086060),(852,1823994134176776196),(853,140204444647639),(854,1842008532686258180),(855,21103969156960153774326526741991374892),(856,3252489),(857,3350793),(858,468396903785209861),(859,3837314625581896466439),(860,3350797),(861,3318031),(862,3350799),(864,3252501),(865,108312969494662),(866,3350805),(867,468400752277233669),(868,3173137230899041058820),(869,7181320242),(870,69827176136751),(871,628904371033766610350828535884),(872,980480551227323694692463820832),(873,3219749),(874,3252517),(875,846777897163341971),(877,3350821),(879,3252519),(880,1117016417612955768),(881,1153061708313002175),(882,3350823),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(886,368657),(887,1819512527466643500),(888,1842030525603495980),(890,468429889805295621),(891,6510067765),(892,1819486138784964626),(893,14352044320389790793794),(894,14499618272979467206722),(895,140203236532443),(896,140752857964720),(897,4649056922773817245740),(898,6107603012),(900,127008023158934),(901,3252549),(902,1148554259388268664),(905,1031448573777354885),(906,140202833838225),(907,32040297760945562395926534),(908,3318087),(910,14942340130748496445506),(911,53332153114644),(913,32947139744644019507281964),(914,218259904036963),(916,557139516457641665558668968084),(917,932341890627543180),(919,1026940575633997924),(920,3318097),(921,30226540096645993136242764),(922,6174384160),(923,8523309088),(924,262472305979671137239970709570),(925,69823804821806999726121012),(927,140203236565190),(929,14610298739071461736514),(930,140203236565158),(931,1842018981268070406),(932,80273342496875),(933,756685010740740136),(934,1026900988382969956),(935,954843394345042004),(939,1143994578694602878),(943,963850593599782998),(945,125906699329705),(946,1035908187637710950),(949,1008886589873487968),(950,810728206269186100),(951,127005942448278),(952,1031445275242807444),(956,3984965149811403989012),(963,2662693),(966,140204444647637),(967,136905573990569),(969,7268503610982702424105),(970,1013428127618597000),(971,53332018872340),(972,544758907138607916221928480809),(973,69825498677335),(974,1098979476296089748),(975,1153045214430666912),(976,140203236565207),(977,572010484829118496),(980,3837377668281373466665),(991,136904298914002),(998,1745043),(1002,2150098844208105591415721020260358),(1004,6510256208),(1006,604183654732200676539210301577),(1008,1117012568181407864),(1010,1031448024222597253),(1012,12685058222),(1013,127008761233577),(1014,1153052361860325581),(1016,1116972980930379896),(1018,1148519071996018838),(1024,95119098388615),(1031,1013422079700615318),(1037,1842020080779714564),(1042,7248240693),(1046,104465752727702),(1052,1819524075560099884),(1054,127008962683053),(1055,104465954152598),(1056,846777897163497605),(1057,8523595838),(1058,51682885672982),(1059,779213455983067284),(1060,6778691661),(1061,105015374389413),(1062,17282012711237326575327518455906025508),(1063,119688342114800850189107244),(1064,46733271195701),(1065,118211795648564),(1066,53332622811168),(1067,65894427130823214699184180),(1068,1013432525396541492),(1069,122060220710995),(1070,67076719550524),(1071,50583374045204),(1072,846776246486589580),(1073,123709488226454),(1074,9002984002601855647877),(1075,118211795656837),(1076,495453140528439366),(1077,977380083239649332),(1078,311992929939422362203222278210),(1079,140754200305877),(1080,1153061707843354796),(1081,140200081932438),(1082,140200082030742),(1083,127008761372838),(1084,1040450275608510614),(1085,9002839869819178000532),(1086,118210855846020),(1087,1099002018432434381),(1088,140202699489376),(1089,8264956578477043122272),(1090,122060287959175),(1091,8486529217774857560160),(1092,990910679573176468),(1093,262470492037476332793191841836),(1094,1148555358832640172),(1095,67102983902946036691419280),(1096,1098981675520925843),(1097,1153047413789139113),(1098,67076048461901),(1099,463926291520200745),(1100,454896551270359060),(1101,105015844151461),(1102,986405427121127564),(1103,118761551667347),(1104,130857387475113),(1105,47834460618772),(1106,1013428677844189334),(1107,116010826121366),(1108,382843355748802580),(1109,1144045712428294318),(1110,1153052360450875589),(1111,1022438075987951764),(1112,118761551667348),(1113,7969876198701979140116),(1114,130855843242033),(1115,8523579452),(1116,8523579445),(1118,125909249728676),(1119,9003029041895120978067),(1120,81917643235364),(1121,118761551667336),(1122,262473514868597264271750602830),(1123,572010484829143110),(1124,4685950432362250092604),(1125,274854729019115366590001463342),(1126,743151116342337574),(1127,140204444647640),(1128,2150183035314890562401150941380684),(1129,123709890871443),(1130,5213195832101368705872068086906977),(1131,15905800245),(1132,140204176105638),(1133,554002134774620196),(1134,136901345706132),(1135,990909028627644563),(1136,1153052361793077452),(1137,140754200338657),(1138,81919790981188),(1139,15905800284),(1140,959367887847833774),(1141,12483698857),(1142,7674638263316085088398),(1143,1126034062429536443),(1144,972891881875841157),(1145,3837377660034230853670),(1146,1148541614803321039),(1147,11878760480),(1148,6174711861),(1149,9003029041897000100018),(1150,6510329948),(1151,1121522216464916676),(1152,140204511453359),(1153,6510329941),(1154,9445804942310728138925),(1155,140754200223957),(1156,1062970472298815621),(1157,140204578291884),(1158,3557163040),(1159,1031445275444158597),(1160,10805075984),(1161,1144051209113419860),(1162,1103503968993730710),(1163,120411020517526),(1165,9408911464060658778288),(1166,8523710556),(1167,414377898519330836),(1168,6509723656),(1169,69825498619957),(1170,837762450564874376),(1171,1148539963320828054),(1172,1121526064957112516),(1173,4686022489958167199788),(1174,10133700628),(1175,3020234784),(1176,53329065590801),(1177,121510330744965),(1178,67076383940677),(1179,468429893160902701),(1180,981897982156111924),(1181,125906430894253),(1182,16845209692),(1183,810740298078134312),(1184,59379802611732),(1185,122060489294039),(1186,140203236311206),(1187,140199880695953),(1188,15101255893),(1189,50583239688252),(1190,7674683292164526555269),(1191,140202498285778),(1192,1148555359436914878),(1193,140203236155558),(1194,9002839869819446468756),(1195,123709689569415),(1196,8707709976289488437393),(1197,9371774749643564417150),(1198,136901815607460),(1199,136901949825174),(1200,8301732974134400450693),(1201,1148555359906676908),(1202,104465954029703),(1203,468430992672546863),(1204,2474696632678618259810439525351428),(1205,53332153114677),(1206,7342659923133277651031),(1207,140204511707358),(1208,115458788458643),(1209,6510256181),(1210,1148555359906652350),(1211,140203706245310),(1212,122602056810528),(1213,53330475032593),(1214,47834460635158),(1215,7674728292422779461664),(1216,29140078297108),(1217,136905573966008),(1218,1031448573777313925),(1219,29139809861637),(1220,572010485164728352),(1221,50581561843732),(1222,549493036112060435),(1223,7674624745369370738828),(1225,9371909852130196578344),(1226,47831507435527),(1227,572013783364026447),(1229,83018967040070),(1230,17181909205),(1231,15905554492),(1232,134702926594214),(1233,17181909173),(1234,140754200305833),(1235,46733271146532),(1236,55531041890345),(1238,140754200461537),(1239,15369609380),(1240,140200082030758),(1241,1819512527466668073),(1242,16711852216),(1243,136903627808952),(1244,936844940499099784),(1245,6510051376),(1247,8117414164280642797713),(1248,136904298971296),(1249,118761685827731),(1250,1153061709118447806),(1251,4021845122763840700453),(1252,109413756452999),(1253,314470321470415540720478142508),(1254,123709555245192),(1255,140754200223928),(1256,8486452634594114191494),(1257,9445746394417000456352),(1258,9445746394416664912032),(1259,12818833502),(1260,1071953480082833553),(1261,1040435979876712623),(1262,1126004373065261234),(1263,846777897163235461),(1264,122060220498065),(1265,8449568166842706763911),(1266,633902377658524327387961221292),(1267,127008962633926),(1268,828760198038495367),(1269,1040432680938946695),(1270,999919526551486614),(1271,117107988676660),(1272,633902378359342955309231833222),(1273,140753327890608),(1274,8449437547608159715461),(1275,131403989008559),(1276,101167217893526),(1277,495453140528439334),(1278,9408852906269715611798),(1279,9408956494009484279928),(1280,8301827554674377588872),(1281,8117414159882596286597),(1282,544992186539229222),(1283,1099004218327802025),(1284,6494006103054195196039),(1285,136901949825159),(1286,134155788370125),(1287,15101255887),(1288,8523726910),(1289,1040455223477338247),(1290,1153061707239112876),(1292,125355601207437),(1293,16711950520),(1295,140203236540585),(1297,1026917481862799460),(1298,532369834048249402894339637383),(1299,1747442840008957956),(1300,486445941139406884),(1301,32039928803546090067722260),(1302,140754602934444),(1303,2150190453584585897409895756611588),(1304,118210252177589),(1305,752158315597078564),(1306,7822234720708013883476),(1307,127004733988935),(1308,436895897126084628),(1309,14429888659),(1310,6510067760),(1311,1148548762098712766),(1312,104465953898547),(1314,53332421550148),(1315,572010485097603104),(1316,4501460462632102674469),(1317,121502545199136),(1318,959382182505652317),(1319,127008492937429),(1320,9372062981116543033429),(1321,120960709206197),(1322,140203035205839),(1323,1148536666665402575),(1324,1117015317564457080),(1325,1144034165945630846),(1326,936845490254913669),(1327,1116977928732704888),(1328,140754602934447),(1329,1144032512986611838),(1330,53332018855968),(1332,876636),(1333,140203236507863),(1334,118761685926023),(1335,122060287959250),(1336,972895730905170070),(1337,6174507067),(1338,55531511849020),(1339,67076383973453),(1340,1117010915222388856),(1341,69827176046639),(1342,17593662578695),(1343,77379960255384546129690686),(1344,4021863141561068068946),(1345,1098981675319459988),(1346,3136216737647807332357),(1347,32039854998555396720312336),(1348,3099395315889445421062),(1349,25389877416323669033009156),(1350,122060220833942),(1351,1071983716719779985),(1352,7231862348606625349765),(1353,896317492863058052),(1354,31435871780664538833403927),(1355,981901280825409620),(1356,32038858743756181790359570),(1357,8191322758108934307848),(1358,7248511029),(1359,15503999151),(1360,123706870472837),(1361,8302030245798761365556),(1362,3837386691973973352455),(1363,11678351515),(1364,46731995906053),(1365,753723),(1366,1148547662855405744),(1367,544994935452770340),(1368,32040260876468462656159764),(1369,7248248891),(1370,3837386691975785865248),(1371,1148544913472413846),(1372,7563957791725995540620),(1373,486445941273698372),(1374,7674638256168252833927),(1375,118210252128422),(1376,8523702366),(1377,8523595835),(1378,120897083408414749952999442),(1379,262471398990104467996261335084),(1380,1121517267924459668),(1381,17614035677211874224287235610173915140),(1383,69822209974304),(1384,108864805675144),(1385,572024229395554336),(1386,468400752277372945),(1387,136354073288824),(1388,1148541614937571473),(1389,53332488609824),(1390,1121518367436087446),(1391,9445881514501657575622),(1392,1076417492459233318),(1393,122408425186410819356295234),(1394,119688342092277903713206338),(1395,15503843494),(1396,8302034753246813167683),(1397,1004420928631717972),(1398,468430991934496847),(1399,140204444410069),(1400,7969961829224419688456),(1401,53332622876704),(1402,140202162454706),(1403,8523395679381877997718),(1404,97868280283286),(1405,7674633752568625479820),(1406,1121517267790217412),(1407,972891882479747205),(1408,118761014304901),(1409,118761685926095),(1410,972891882010058887),(1411,1476558865),(1412,9372063013009763336400),(1413,118760544542855),(1414,65289927304980062171529248),(1415,118761216065669),(1416,8412688191693260423366),(1417,144297005627761392682585259240564497793056),(1418,8523395679932774531204),(1419,8523726942),(1420,140202162454709),(1421,67623992074276),(1422,1819512527668027438),(1423,8117490733720645304465),(1424,936844940499099788),(1425,127005942497455),(1426,4021840609817492029444),(1429,127008023158981),(1430,69219305198679717640994948),(1432,1121523312956350597),(1433,1148538315999994054),(1434,8412683654553561759844),(1435,1564844),(1436,140203236540614),(1437,55531511914501),(1438,8188166197),(1439,139654822838463),(1440,1459212463857246217),(1441,140754200207544),(1442,1153045214162182304),(1443,1035950524204638342),(1444,8523595823),(1445,122601385640006),(1446,123155436830816),(1447,15503999111),(1448,140204444418232),(1449,15906349148),(1450,125909249466501),(1451,7674638263316085088392),(1452,8117553797861740028052),(1453,999903583431557262),(1454,1121527164602957921),(1455,1099008066954502308),(1456,140204444647608),(1457,1121526065091354820),(1458,6457112614906776092808),(1459,92369111253032),(1460,972895731307823254),(1461,815243901531111464),(1462,1013423728363749521),(1463,127008962560135),(1464,8486358059002610696360),(1465,55616934057831420054020132),(1466,140204444524728),(1467,1121523315238371524),(1468,544996034964398118),(1469,136905573982392),(1470,9187469457735447543973),(1471,1031448024491663570),(1472,1035953266741813289),(1473,1035925232349929606),(1474,1031425481885761669),(1475,123616465476733269268643844),(1476,8523413694878959665321),(1477,1153061707440644256),(1478,262474421489161483201370275844),(1479,5704802357),(1480,9224493560170953719986),(1481,15053034108739421585474),(1484,6510256195),(1485,6509740052),(1487,8818579613909079687364),(1489,1153045214564942039),(1490,120960776315013),(1493,127005137092758),(1494,15503999183),(1495,140203236540623),(1496,4161085457),(1497,69825498636355),(1499,8302034753247350743200),(1501,1153061707440578750),(1502,75264081897717705106325636),(1503,1031443076219551892),(1504,1153061708313141438),(1505,140754602811582),(1506,123709958095064),(1507,797194311400980488),(1508,129757741752484),(1509,14227628085),(1510,972895731106570390),(1512,123153825849411),(1513,9002984002601856114836),(1514,53329065574417),(1516,9445881507353825247377),(1520,136905574064344),(1521,136905574064343),(1522,8707894634869595381927),(1524,118761148940424),(1526,15101255815),(1527,1013431976446238880),(1528,1153045214564941984),(1531,77380661308244735987212496),(1532,9003002018649833898131),(1533,9445804952206936891567),(1536,130857387614374),(1537,1013431976446263501),(1538,9224385468831423414426),(1539,3557179428),(1540,923334691372802184),(1541,1099008066954502340),(1543,8412724196295184293984),(1544,999919528296767638),(1545,8449559153044570308740),(1546,1040436528625672328),(1547,73753182891143742128226472),(1548,9371972902526926135401),(1551,1040432680939102358),(1552,122060287959238),(1553,1031425481885646996),(1554,8412526037911579992116),(1555,74961813071869564577718292),(1556,12012920868),(1558,88859885128367218314510342),(1559,14831853662),(1561,53332018757692),(1562,959366236768223379),(1563,76773430810295235261136928),(1564,50581092057133),(1565,17114652897),(1566,122060220809414),(1568,572010484829167638),(1569,801732003203874848),(1570,127008962699430),(1571,572010484829126673),(1572,9003042556544575635578),(1573,14832099388),(1574,314473646016437503046470615084),(1575,999893686014886030),(1576,101166815166614),(1579,1116968032187777040),(1580,436900846203306001),(1582,2751627281),(1583,4464575992129231691817),(1584,468430988847120391),(1586,140754200461481),(1587,9224471041622993944754),(1588,9445746396616224669841),(1589,5839044627),(1590,1153045214564942037),(1591,3099395315890183536646),(1592,6308945939),(1593,9408843893572164190248),(1594,47831507533831),(1596,9003033546046249164948),(1597,8117526774614909689990),(1598,127005539819670),(1599,29140413947945),(1600,67075914219597),(1601,1040457420353454215),(1602,981897982155816976),(1603,1153045214564819104),(1604,140751381332143),(1605,936862535100989575),(1606,69826371084375),(1607,9408875429213171417238),(1608,1116975730447720568),(1609,7248502869),(1610,2576128491667288936085707345477676),(1611,138001461330070),(1612,130857387729065),(1613,1121527164602867925),(1615,130855843766437),(1616,2028404386586195586886435954900998),(1617,140754200338601),(1618,32038674249289998237229062),(1619,1008926177124515936),(1620,936857587298918535),(1621,122060287959187),(1622,1098981675319500964),(1623,119687567288493311217205314),(1624,1648378493358686257),(1626,990909030104211589),(1628,1013431976379170966),(1629,2576168108166508387948204992708652),(1630,1819482840182947858),(1631,104465954127911),(1632,136904567349432),(1634,1035953269896061033),(1635,441403896880578610),(1636,549493036447842323),(1638,140753462198417),(1639,127006345175209),(1640,8486511172590022500448),(1642,7674566190327676338309),(1644,69825297244231),(1645,69824827506767),(1646,4665521250063267500877322965360776),(1647,1013430876934627488),(1648,124807321944214),(1649,9371981942711529709673),(1650,8486529193585601749044),(1652,139648111247486),(1653,124809201172684),(1654,1148544910586380457),(1655,47830903455763),(1656,262473816140686350512724017158),(1657,8214690355266556165292224770646037),(1658,14905541226988136923168),(1660,69822142816288),(1662,8191286718314249896081),(1664,127008962683044),(1665,1819523526139953198),(1667,32988905766931),(1668,1040424431178752087),(1669,32989308690452),(1672,6510067772),(1674,14905541226988136898592),(1675,9224371956932157210771),(1676,9003002017000365596820),(1677,69825095983126),(1678,468396902644326405),(1679,257522056647699677509469937670),(1681,896320791397974151),(1683,102266461061265),(1685,981900731069595794),(1686,122601385541654),(1688,7674638260566366494760),(1689,15089828501748629823497),(1691,981899629007347752),(1692,5152286701149666038394332898271368),(1693,810728206268530693),(1694,1842008535035191302),(1695,727945317164594566679364960262),(1698,8043730788922128744582),(1700,1022421580360491158),(1701,69827176489007),(1702,468430990323638319),(1703,17114554581),(1704,118761216049287),(1705,104465551376519),(1706,47832312840211),(1707,14631444613),(1708,56631157776391),(1709,932354537024651418),(1711,127006345150599),(1712,9150373282313747333240),(1713,9445881521098123059351),(1714,815248300920062116),(1715,17114800341),(1717,1013429777355882700),(1719,118210721669252),(1722,69218862422713875655352352),(1723,779210706197250184),(1724,15504023759),(1725,123314344747336098625716290),(1726,262472607989657014075478360108),(1727,131400163139671),(1728,140204511797473),(1729,14966317166),(1731,125907235151892),(1732,269902968640626434002379194434),(1733,2150170653798176453410861072367660),(1734,314468810091802611547632033836),(1735,12818587701),(1736,140202162405542),(1740,1824004582758588422),(1742,6936754982421592703121),(1743,1126034062429536437),(1745,981903479177019525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc175ca811239 0xf7645688e086e7 0x7bc59e83050df1 0x269c65e45458c9a) (w 0x199c2e1822d0462 0x1d5430980030a8a 0x1d0c37d871d0e4a 0x193444a83731046)) (q (w 0x1c22282b119b6 0x30c06480d88007 0x4941a640d9997a 0x53c0a485990106) (w 0x2a43098b6b0a96 0xcf40b8877301b2 0x161c2e78cb10602 0x1e9408b88391422))) (q (q (w 0x1c740bd87610526 0xc2d387b50dfa 0x13c41b984cf15d2 0x193466d88950d9e) (w 0x10ec00384450562 0x19cc117857f005a 0x25f41ba87ea86e7 0x155c45180e7042a)) (q (w 0x212466d86130a96 0x8563268007088a 0x20e406c8cb11421 0x1bf438e87610526) (w 0x21242228cdb0562 0x333a06cc64d022e 0x16bc2d48a11062e 0x15fc326821501b2)))) (q (q (q (w 0xb5443d40d98562 0x71e3f581c70c2e 0x133c2788ae901b1 0x336c17588490d9e) (w 0x10ec00384450562 0xdcc339822f0afe 0x3643ef800281b3 0xe117857f005a)) (q (w 0x187448582590b35 0x176c34b84c903b2 0x294206cc22f0876 0x36460c8b37199e) (w 0x8bc01680070c6e 0x67c6b240d98006 0xa0c0e5831d0fa2 0xb400386371832))) (q (q (w 0xe06c8003045e 0xc2ed86970471 0xe21d822f01b2 0x35aa016c429082d) (w 0x10f46bc82ff06c2 0x205444b881681b3 0x193c25b866c83b3 0x8be34c8c68842b)) (q (w 0xa4e04685c907d9 0x2fe20edc08703b5 0x110457d42eb81e2 0xbce28682f285ff) (w 0x2c5a18ec3f719b1 0x8921b9c3f507e6 0x10a6312829b140e 0x4940a2823702d1))))) (q (q (q (q (w 0x9542c840cf819e 0x142c2a144b7849e 0x305416c83548993 0xe8c1f18b1086ab) (w 0x12464e484908a1b 0x2e922a1c2d70f39 0x2fbc1c0454589d2 0x160e0948c048aaf)) (q (w 0x52c0b284c309dd 0x161e0428d7689df 0x1fa22d4c5c7073d 0x175615b85b39646) (w 0x179634985db0d39 0x1a7632c851d0d19 0x1be61328ca903a9 0x1dc2387c2d70c8d))) (q (q (w 0x146c61e472189ca 0xa54167472588ae 0x1d462d08aba8e4f 0x1572132c265091d) (w 0x123e3e087c3088a 0x1f2c63a86a30da1 0x38424781750f7a 0x1f04222846501ce)) (q (w 0x34cc090448f8f86 0x18b4467455d8236 0x1b463e087cf10d6 0x2c4a3a9c8530f81) (w 0x10743e38ce506a6 0x31ac0378d7512fe 0x47c01080ed0012 0x2aac3e087cb0236)))) (q (q (q (w 0x14c41f984f30832 0x15fc0ba85350f7a 0x21a2359c6c50d66 0x10a42e787c719ca) (w 0x19dc64b861b0d22 0x1f34194876d0392 0x3f440d8483003e 0x1f2c37882470d66)) (q (w 0x2aac39a87a50f82 0x5d43de853109e2 0x5e41e246b38afe 0xf3c20e89390eea) (w 0x254430e873a878b 0x1acc51e87c9062e 0x353c1e283b90426 0x13c41f984f30832))) (q (q (w 0x1f2c55585310a6a 0x1e943e081750f7a 0x25121e2c7530f86 0x1ace0e5895312da) (w 0x3f421481c90ced 0x7c01086310eda 0x35645bc86ad0f8e 0x9543e686b30f92)) (q (w 0x28f41238317049e 0x1ef43e582131116 0x1f2212acc7102ea 0x47c55681011a7e) (w 0x2acc05085bd0456 0xc1447585d9067e 0x1bb412a82df0422 0x1b940ba852b150e)))))) (q (q (q (q (q (w 0x1c743b386730f4a 0x1f2c26d87bd09a6 0xa6c400888c8423 0x9c33b8c970eea) (w 0x23c00f876d0392 0x1af43de81011036 0x14b427880fd0652 0x1f2c26984f70772)) (q (w 0x1f0c3e684db0f7a 0x8aa12ac7c110a6 0x17640e08ab316f2 0x29c19682710de2) (w 0x23c03786ed0102 0x46c01080ed0012 0x14b43398255023e 0x32bc36f86c10d62))) (q (q (w 0x1d9c1dc86b90d7a 0x1ef426984f70e3a 0x1b443d287cb09b6 0x263e088530f86) (w 0x10fc0bc8cdd0f8d 0x9243ba8b7900fa 0xc144458271049a 0xcf419c826d061a)) (q (w 0x1b443de87cb0012 0x13dc29684db09a6 0x1e943e088530f86 0x18744a840098afe) (w 0x2419487c9143e 0xee2004c7a509e2 0x134c3de87cb0422 0x106442987c309b6)))) (q (q (q (w 0x171407e867c80df 0x2bb449c848b19ca 0x1f2403783ef06ee 0x353c19486b30a66) (w 0x1f0442987c30f4a 0xfac2e6406f8da2 0x24dc0f740818486 0x13e45a440a78b82)) (q (w 0x1d9c2db822a8383 0x8e44f242118e3a 0x176c37f868f0b76 0x1a5c63642438d2e) (w 0x13a45d28b2c84ab 0x1bec51342df8956 0x10a61c58b0487d7 0x123e22f84d9091d))) (q (q (w 0x31bc2ae87111681 0x1f12296cc751512 0x12a4258886b091e 0x13643a945b78c6e) (w 0xa0c2b689388cfb 0x1a4c5e18a150d3a 0x10cc0e782248d1f 0x10ce0858b3705a6)) (q (w 0x2692358c9f716e1 0xa1469346b38d32 0x190430a8d808d73 0x1b060bd89d48d7b) (w 0x16c43608b451271 0x1e942db843b02f6 0x2f8a2dbc6990d66 0x1ec1d646b38c56))))) (q (q (q (q (w 0x1ec57f46c586d2 0x1b7e26c89788da3 0x1b962db81750f89 0x19f62db867d0f89) (w 0x1f12388c62b0f1d 0x186433e85b7161a 0x1b96372878f021e 0x16dc3e2867d11f9)) (q (w 0x250c42b473b89e2 0x1cec655876d06c6 0x1db21ccc3990712 0xd8c42b47679956) (w 0x126c22b8d6f0066 0xce39d8399092a 0xcc1d684190fb1 0xce2db87c50ea6))) (q (q (w 0xe662db83350f89 0x233c1e785690fa1 0x126c60886190702 0x18c1cc80fd092e) (w 0x1f2c555892f0066 0x1cec3d2867d0f7a 0x16dc3e281750dca 0x1ef4677852c8067)) (q (w 0x37426d87c302ea 0x123c3e0835308ee 0x133c2db87c50066 0x2bf45be81828733) (w 0x304c01888bc8307 0x233c61b452d8c46 0x123c3e0862d0732 0x1f0c2db87c502ea)))) (q (q (q (w 0x19943d243998066 0x2fc3e845698732 0x1f140ba82d916a2 0x1f0c2b487c10b6e) (w 0xe661cc87a50066 0x1f0410ec4d90439 0x16dc3e2878f0c5a 0xe661cc80330f86)) (q (w 0x2b4c38e88391085 0x1ef43e5879b09a6 0x193408b84f910aa 0x1f0c2db87c502ea) (w 0x1f0431685710066 0xcc1cc87a5091e 0x60a2b4c5b70f8a 0x13e40ba83651496))) (q (q (w 0x1f1c46787d10f86 0x123c3e0862d0ad2 0x1f1401983990f4a 0x3f406340338b6e) (w 0xe6608b8c4c8307 0x1d741dc85c31925 0x15c648187c48ad3 0xcc31b886b0b6e)) (q (w 0x13c4194868e8ccb 0x1e9405f87d10cca 0x12a43e18175091e 0x16dc3e2803310d6) (w 0x7cc0f740338c6e 0x35f426980ab091f 0x2b4c421853110aa 0x19340ba87370382))))))) (q (q (q (q (q (q (w 0x1ef43e580ab89f2 0x34ea332c7d10b6f 0x74c16686a9053a 0x29c32982dd1072) (w 0x1f2c5bf87c7184a 0xc5c01987cf0f7a 0x72c2be82d28cfb 0x183407e81010cfa)) (q (w 0xc5c2e7848b0886 0x210c58b831d19b6 0xfbc55184ff18e2 0xcc3e780030f82) (w 0xf3c32a89388cfb 0x89c27888390e3a 0x89458b8c8d0cfe 0x15f417685cf0bba))) (q (q (w 0x1f2c31086250536 0x72c33e864d0f7a 0xcc3e780030f82 0xd9c221847485db) (w 0x4143b684890956 0xc5c1698d5f01fa 0x166c1ba85cf0cfe 0x1f3c00187c10fd6)) (q (w 0x15aa2bec1cb0066 0x7c334819907ae 0x4143b686d50b7e 0xb4c6af86eb192a) (w 0x1f2c18b83190636 0x66632681170f7a 0x5ec2c185bb04f5 0xbb42be861d0c46)))) (q (q (q (w 0x1f1c08b892b09e2 0x1f3c00187c10cfa 0x15ae326857f0066 0x664169860d1335) (w 0xdd42e7867f062e 0x15ac30b87eb0b36 0x15fc3e381171256 0x72c0eb867d0c9a)) (q (w 0x15442be419985da 0x1f0432681990c62 0xbb401987cf0006 0xbb6042898e8333) (w 0x15ae45b8d8903dd 0x1f1c27881171255 0x19340bd82df0a82 0x15fc0cc843b0956))) (q (q (w 0xcc3e780030f82 0x1f0427487c50cfa 0xcc3e787c50006 0x22820ccc7d10cca) (w 0x360c57b42df870e 0xb7c2e7810f070e 0x1f440cc87c30396 0x15f662287c685bf)) (q (w 0x1db460b81af16bd 0x24e430c84590b8a 0xb046bc8725187a 0x165c58b84f10aa2) (w 0x1f0c2e787c70afa 0xb7e16f87d10332 0x612171c2e30dd1 0x6643e187c705be))))) (q (q (q (q (w 0x184c07082e2830b 0x156461e844308ca 0x23f448e84f115ca 0x10f43e284d910ba) (w 0x19343de87cb06a6 0xb7e42987c11092 0x1f0426c885b08c5 0x221433a42e390a6)) (q (w 0x1f1425284231386 0x270c33a42e385c6 0x74c2b884a50846 0x13c458b85cf0b3e) (w 0x1f041c382df05c6 0x6640c287c310a6 0x41433b41858fa2 0x6660e58185053a))) (q (q (w 0x72c0c2838b1289 0x68403d892485bf 0x86c0cc82df0eda 0x122c3e141998396) (w 0x2284278849306ea 0xb4c07e803d12c6 0x66419081cb19da 0xf60c285db030a)) (q (w 0x31d408d80211515 0x13c43e28c7102ea 0x27c434881830d2e 0x16640e9861d0c4a) (w 0x1c33987bd128a 0x1f0c2d382dd0bb6 0x1e940c280330f9e 0x90c3e24183807a)))) (q (q (q (w 0x31d4245817509e2 0x35dc0de41998202 0x24e4041807909da 0x1f346a781790eda) (w 0x2a2c4f78c5d0eea 0x169c00383930f7a 0x1e9401987cf0f86 0x32fa0d0c185007a)) (q (w 0x64c3b681e9053a 0x6640d0801f00d6 0xdd41c1838b18d6 0x169c0c282dd0306) (w 0xcc3e787c30f4a 0x2d2c348403d807a 0x24e20c1c61f0886 0x176c37f86970fda))) (q (q (w 0x89448588ee8333 0x1544318883d0343 0x192c44a41e98bd2 0x13c427b869111a2) (w 0x1f0422284d9090a 0xdd43e2818303d2 0x2ebc2ed873f0332 0x15443e181850f96)) (q (w 0x29aa01ec03d0f8e 0x1a420ccc1850a46 0xf20f4c49d0b2e 0xf60c283290332) (w 0xc0c2c0ab0f89 0xcc3e787bd0f96 0x1cd4115891c8333 0x136452385b90ac2)))))) (q (q (q (q (q (w 0x1d9a121c64d02ea 0x10ec2528bed0d8a 0x1f0c12187c50a22 0x33943de87cb0332) (w 0x1f242d287a50b42 0x66601e80330f9e 0x1a5c28b88931459 0x324c5928a4485bf)) (q (w 0x28ac46880e710da 0x13642b0873507e6 0x1f140ba8af30fb2 0x1e940cc87d105be) (w 0x1f2c2d28ce50b42 0x1f3c01e87c90f7a 0x186c2b941998066 0x15dc0d18d490cc6))) (q (q (w 0x1534023896885bf 0x1f3c01e87c90f7a 0x67463042e38066 0xb7c36d87470f4a) (w 0xd4c17187c70ad2 0x111c6498a450b7a 0x21b407380e10c9e 0x1cd41f98aab1456)) (q (w 0x2bcc3ec84d90ac2 0x1f243de87cb02ea 0x43c3e78007007a 0x6641c987d10652) (w 0x27f216fc03308be 0x1a5c4e2861f094a 0x1f4419482df0f8a 0x117c0cc8393021e)))) (q (q (q (w 0x32e41c942df8066 0xb8e3e2803308be 0x108e31382dd0921 0x2fb41c086d10ed9) (w 0x116401e848d0846 0x117c1c984570b76 0x129424d44238066 0x14441718423087b)) (q (w 0x6641c9810f0f8a 0x312171c03308be 0x90c42487370b72 0x3160ba8a470c9a) (w 0x6643de87cb147a 0xb7c01e87c905c6 0x1ef43e580c48487 0xb8c0cc803d0f92))) (q (q (w 0xc346c640c585be 0x1f2c062833f15e6 0xb8c0ba82df0f7a 0xb8c0ba85610486) (w 0x6660bd827a818b 0x10ca121c84309e2 0xd7c0ed861b0526 0x102c3b6885910fe)) (q (w 0x1f340bd8ba504f6 0x10ec121831709d2 0xb7e06287c10956 0x1f0442985b70f85) (w 0xb7c3e242e3818a 0x12ac2a242df85c6 0x42c082876d0727 0xb7c211c0c50f82))))) (q (q (q (q (w 0x1f2c42987c3030a 0x61606287c10f7a 0xb7e08785231519 0x17845bc83710f8d) (w 0x25bc34685cf0bde 0x31c67081bb0c42 0xf140eb82dd0ca6 0x1f3c01e87c91a9e)) (q (w 0x1f043e883290066 0x25ba1b8c7c5018a 0x1dc431087c715c2 0x194c06e80c70376) (w 0x1ef40eb855d05ba 0xca401987c902ea 0x1f4401e82df0f86 0x10ce06287c1030a))) (q (q (w 0x136c29583b90012 0x1ef43e58371099e 0xb7c3e184f309ee 0x3143e081850fa2) (w 0x14ac00443718f8a 0x1f241b885a5078a 0x6143e880c5007a 0x2601987cf0f8a)) (q (w 0x16942198aed0771 0x14cc26784d300de 0x1f2c00488550a62 0x1f3c3e481750f7a) (w 0x1f1416f87c30066 0x1f040c287d1007a 0x340c4fd4009818a 0x6ec3e3871d03be)))) (q (q (q (w 0x1694329845b15da 0x1ef43e5806f03ae 0x1f4416f87c30652 0x14c426984cf10aa) (w 0xf43e485330832 0x1f041af80330f9e 0x149428e8939018a 0x1f140ba800909e2)) (q (w 0x3a004c1850fa2 0x355c6ba87c719ca 0x3b46a7844d18d6 0x1f2408d80210f82) (w 0x14d2007c0330f9e 0x5e466a406f8bae 0x107449c8775012a 0x1afc6ab86fb079e))) (q (q (w 0x1f2c27b800f1a9e 0x18c0ac87c10f7a 0x2a2a007c175023e 0x1db40078c711ab2) (w 0x42c08280210236 0xb7c3e1800901fa 0x1f0401e87c90f7a 0x5d40c287d1018a)) (q (w 0x9342c840098f8a 0x3b625b833d0492 0x1f04124c4e904a9 0x240c287d1018a) (w 0x240c287d10a2e 0x1ec16e89d08013 0xb7445341858026 0x6143b6807500aa)))))))) (q (q (q (q (q (q (q (w 0x2422a803d0066 0x61621180c50f82 0xd7c3e888f51271 0xc5c1d2824308de) (w 0x189c16e82cd1526 0x61425584230066 0x114c22a876d12ae 0x61606287c10012)) (q (w 0xc5c12183290fa1 0x255c0c281c905a6 0x114c22a86270eda 0x3143e084230012) (w 0x3143e084ab0a8a 0xe9c2188938830b 0x114c30f896f0a4a 0x7243b6807b06ce))) (q (q (w 0x3143e0800908aa 0x6143e282e30fa2 0x28144fd83750b9e 0x1db438987c719ca) (w 0xf43e481bb0392 0x1f0400484550c46 0x90e01987cf018a 0x2ac3e8800f090d)) (q (w 0x1f2c07e810b0eda 0x1154221803d0f7a 0x1f0400484510f86 0x3e0c287c5018a) (w 0x3c17186770fa1 0x6143e280090c4e 0xb74063400f8486 0x189c24380fd05c6)))) (q (q (q (w 0x2422887c30886 0x1f1400780c50f82 0x1ac2055c033030a 0x1f44194896f05ba) (w 0xf405584f109f2 0x11443e186270c3e 0xcc06287c10012 0x2600781850f8a)) (q (w 0x3e26d8a770a5d 0x232a019c62104c9 0x145c0cc403d89a6 0x31625285568157) (w 0x32a063c3d71269 0x2a2a0c2c5090a26 0xac1f542438d6a 0x5a409b8b208057))) (q (q (w 0x36a126c09302f2 0x8943a6845305e2 0x25404980910e5e 0xbd411240db82c6) (w 0x1f34085874c84cb 0x353c292872e85bf 0x4fc16f80da85c7 0x4dc0bc80850106)) (q (w 0x145439740db810e 0x43459a41378a16 0x148428d872e827f 0x21459b80da85e3) (w 0x2be057841681b7 0xe3c130826700c2 0x4a4086801902d6 0x5e446f81490e9a))))) (q (q (q (q (w 0xbc404980db0106 0x4fc0b24371810e 0x5e417883710272 0x4fe0498083010e) (w 0xbc609c82df02c9 0x976215825d0175 0x17ac13580b1082d 0x20c16f40b19052)) (q (w 0x15e02b80ae84d7 0x15c03084050175 0x5ac130826704b6 0x1d34094801904d6) (w 0x5e417888df0292 0x24c06d8083010e 0x96c16f84be80af 0x1a92030c08302f2))) (q (q (w 0x1544ec40af89ca 0x18405d40ad815a 0xb8c09f8093015a 0x1cbc2038413026e) (w 0x21c0bc80db015e 0x1f343a6405780ae 0x58a02bc08300ae 0x49c59b806185be)) (q (w 0x20c0428057044a 0x36c057872f012a 0x18202bc08702f2 0x1d34048813502f2) (w 0x2cdc041805701e2 0x13c44814057810a 0x21c09b881500c3 0x2772056c0570ff6)))) (q (q (q (w 0x1974095829f0286 0x24439782250e9a 0x21c04280950126 0x2c206dc0ad0106) (w 0x202412e88151882 0x434029805d00b6 0x89407e872f0e9a 0x2d6c0b58129024a)) (q (w 0x2140bc80db02d2 0x15c3fd8083010e 0x15e0428b37015a 0x160c02dc9731029) (w 0x584049822505f2 0x24469805a815b 0x16e07887fb01de 0x1f7c41186af1679))) (q (q (w 0x20a432588f909ba 0x89c02d894f1a2e 0xc5c39784b5015a 0x1fec0698161012a) (w 0x16e077800901e2 0x89412083a107d9 0x150411b82ef017a 0x2b646984370296)) (q (w 0x2c640a89730011 0x3bc3fd805b015a 0x49402b817901e2 0x16e0b08093012a) (w 0x13b4056c9730ff5 0x36e46980d3902a 0x36c3978d4f0159 0x2440a88b71052)))))) (q (q (q (q (q (w 0xc043f484cf11a6 0x24c02d8145028e 0x49402b8179012a 0xf7c203872e80b7) (w 0x51c11b84c30172 0x4dc27740ad828a 0x36e0bc816500ae 0x50406d84eb0161)) (q (w 0x5e402b8165015a 0x10dc09b40b18ff6 0x2e40318921102a 0x2c40a58237016a) (w 0x2b406e80f101de 0x15c0bc805b02ca 0x10ac469405b824a 0x2b419a8814815b))) (q (q (w 0x51c05a80b900c6 0x5740af80cd019e 0x15c0bc805b01fa 0x34c397405b824a) (w 0x2540b384c311a6 0x58c04987e90012 0x1b3a056c179024a 0x7542bf844519b6)) (q (w 0x135416982cd05b2 0xf3c00188f9104e 0x145c09b88091052 0x1fec4b988150a22) (w 0x2b40a380f101a2 0x13c404987e90012 0x5e4082816702c6 0x16c092801700ae)))) (q (q (q (w 0x2c642f8808815b 0x250411583730a5d 0x148c4148465088e 0x208c4c5830f0162) (w 0x1cbc1e784f10fbe 0x2543fd88d3102a 0x130c00480dd01e2 0x5140b38163099e)) (q (w 0x2b406a814b10c2 0x15c0bc812500b6 0x16e09687ee80af 0x13a056cb2b0751) (w 0x2192027c4f919b6 0x3a451c40b181ee 0x33e28585828173 0x196428c812b10f9))) (q (q (w 0x34e1838a7281a3 0x11da06ac3d91649 0x36e26786670f26 0x2222095c0430411) (w 0xe141d1413789ce 0x50656d8ab0827f 0x5761dc8caf18b1 0x5440c780c71649)) (q (w 0x30e4334891f08d2 0x1e5c26c86110c12 0x57e1478cc882a3 0x180a12dc387161d) (w 0xc402425d8bda 0xc54b42619026 0xd341ab40cb8196 0x15402982d084cf))))) (q (q (q (q (w 0x35bc1a683a284d7 0xe8a084c1110212 0xe0400c801b0696 0x129450781090522) (w 0xb7e2838ba2853f 0x1ff209bc4ab026d 0xaa2171c80b0006 0x3a40a842ef8462)) (q (w 0x12e025871e82a3 0x2d02178c4cf0ee1 0xbe655781dd07b2 0x822111c4db0445) (w 0x2c7468a420981c2 0xdc6354833599f2 0xb6465185f51711 0x30a400443a58aa2))) (q (q (w 0xb321e2c18901ae 0xd2c08283df9b1e 0x15d401f83c51906 0x18ac2f7863f1252) (w 0x35c004855116ba 0x35c1d2839e878b 0x6a1cfc55116ba 0x1714112854f117e)) (q (w 0x2a7c315839f0b8e 0xe7e2a88b5d0bba 0x74c5b7805d1885 0x240ba830b073e) (w 0x2cf21cfc3c501ae 0x16f40c084058c9a 0xe6c1cf8b630812 0x35c00489730aa2)))) (q (q (q (w 0xa6c2d48224873f 0xe9454f83c5073e 0xe7e06b855116ba 0xf1622988c108f1) (w 0x197a203c3650fed 0x2e4424b8413898e 0x35bc361829d08b2 0x60416484070582)) (q (w 0x305c01f821b12e6 0x132c2f789290aea 0x18ac1cd839f0e22 0x2d742e780d70012) (w 0x37c650439f8aa2 0x11645c84407854a 0x154416086c3053a 0xe961d287108847))) (q (q (w 0x27b2215c2c50931 0xc2c4d344338a3a 0x111e3058b3c886f 0x116e0048405103d) (w 0x2d6c00a841113cd 0x104629e853709c6 0x2cdc208817b0379 0xdc01d822508b6)) (q (w 0x2ef447f85bd0b8e 0xe6c06b8b630812 0x22a201bc551153e 0x12c43fc830b04ae) (w 0x24257803706a6 0x104c58a403781ae 0x15d401f84231ade 0x18ac10d85c71252))))))) (q (q (q (q (q (q (w 0x329a01dc5510736 0x8942e2829b11f6 0x35c6bc803b182e 0xdc5f08551153e) (w 0x235c60b403b8c56 0x102606b80090aa2 0x2dbc1c883c50031 0x1fe41b582eb0ed6)) (q (w 0xd4c0c4803f0442 0x10242e389290aea 0x207c01d88070c9a 0x2418585510736) (w 0x18ac01b8be101ae 0x2f8440f830b1896 0x1544315839b006e 0xde1cf80d70012))) (q (q (w 0xde01b83a51931 0x28a43bc80dd01b5 0x10c678403b8322 0x36e18686f0807f) (w 0xba2110c4470549 0xada1b5c799099e 0x78c19f43918fd2 0x78e185817506d6)) (q (w 0xe42002c0050011 0x17cc5bb439f81ba 0xe964838b2b1936 0x10fc3bf830b05f9) (w 0x64421b87f8878b 0x23c2204c037102a 0x1046214876b06ce 0x1f3420882fd0efd)))) (q (q (q (w 0xf1420484af0616 0xa8412b8b06878b 0x26d410687f90efe 0x48c07e82d90396) (w 0xf32106c3c50f5e 0xb5c14a8b4d0b66 0x220a1e2c20d0012 0x18bc3ce89eb01ea)) (q (w 0x241e2829505ae 0x138c00a420d841a 0x133c2a443c589d6 0x104650d820c8813) (w 0x3a436080cf152d 0x102447c44138012 0xaa40c887ab0813 0x10ec004830b0826))) (q (q (w 0xdc437843b05ca 0x26b430c86150962 0x10243fd42e58d32 0x24437803705ca) (w 0x268c34c84b10876 0x104416c820d0d32 0xb963f4814e841b 0x33c2204c30b06d5)) (q (w 0xe741aa44118636 0x185c30d859d183e 0xb640e58c650c92 0x201416487f686ab) (w 0xe6c4d1800912e6 0x83430b8b5d0b9e 0x104e4e7839b8c5a 0x21dc10685950855))))) (q (q (q (q (w 0x185c30c84130c7a 0xca42f2439b8736 0x25cc4ce87f68827 0x12a44d18009041a) (w 0x8321cdc39b0c82 0x2b4c1da44138826 0x64416481170a4e 0x24326817519f2)) (q (w 0x108c4ce87fa8847 0xe6c4b980370afe 0xe6e10689a30012 0x25cc1aa899d0f55) (w 0xe6c10689a30012 0x25cc4ce880486ab 0x8341aa89a30012 0xd8c5bb43558826))) (q (q (w 0x104e0e986828737 0x2e943118bad1265 0x25cc00244238162 0x13e44c987f70853) (w 0x111e07a8a348857 0x27ac215817515e6 0x1a4c10681230f3a 0x26d41aa8b7b052a)) (q (w 0x1d7a091c03705ae 0x3f40668c4101ea 0x10ae14a85d4819b 0x336215810b0199) (w 0x282c4ed84470721 0x13e44eb829505ae 0x26d409180cd0fee 0x33610682d716f6)))) (q (q (q (w 0x37c3548c751595 0x114678412381ca 0x20e409181210236 0x45c37b831b0632) (w 0x1ffc3e987fb02ea 0x2174185864d0fee 0x832022c64d0616 0x48e06680091246)) (q (w 0x2a5c2f9839b069d 0x188c2908b5d0582 0x43c43c89170936 0x12a41c389c30246) (w 0xd541068037008a 0x1df2091c0cd0012 0x1d7c1c58b0b05fa 0x1eb418587cd0846))) (q (q (w 0xb6425780cd0012 0x33609183a5136a 0x332160c20d0826 0xd2a066c20d0d06) (w 0xb6446a83670f9a 0x16541aa89b50582 0x336091820d019a 0x11443c825b0211)) (q (w 0x18e45ae80090be6 0x185c30c862f0c5a 0xd541068037019a 0x5d40f18120808b) (w 0xb5c004878f0f76 0x20a4106862d0c8e 0x1141aa8693006e 0xb144b88756819b)))))) (q (q (q (q (q (w 0x139452d8ae703a6 0x18b4323847917a6 0x4261aa8693008a 0x188c22a8b4f0ead) (w 0x11406680dd0212 0x1c3a066c3550d26 0x108c06641098c5e 0x8344b988050c5a)) (q (w 0x1a4c02281090012 0x3742ea40cd86aa 0x111400482950f2e 0x18fc01b89730852) (w 0xd5410680cd0c72 0x1a4c02280cd1226 0x244c066403786aa 0x48e1aa8693008a))) (q (q (w 0x2414a8b3112b5 0x1eec0e5812312e6 0x114066863f006e 0xde10683550d26) (w 0xaea022c96b103d 0x1d5a066c29901e6 0x11d2091c07900e6 0x78e31684510946)) (q (w 0x2cf2106c45308f5 0x13643d5425b91b6 0xcac0b44299916e 0x1fa46ce42c18126) (w 0x3bc09282c10976 0x51404284ba8657 0x240c3d543558582 0xe460948ca686cf)))) (q (q (q (w 0x1eb21cdc7e90011 0x12a43fb43a58952 0x25cc3fb4413895e 0x10ae28d8ca68847) (w 0x2222dc4db0cdd 0x144440442db85b6 0x8642e689f288df 0x2c4447088ab04be)) (q (w 0xd4c6c3447b8876 0x12462208772891b 0x264a249c9150c81 0x14c43d584f1014a) (w 0xbd432f40b98172 0x180432588e685eb 0x293400444bf8d12 0x131e2928c728987))) (q (q (w 0x1eaa265c52519f9 0x41c3a544e78006 0x128443388850936 0x1eac00387ac820f) (w 0x123e247883889df 0x175a283c0e91455 0x139c3dc4513842a 0x246a273c4b10956)) (q (w 0xff429987af0876 0x84443483f50b9e 0x16f433987b50f4e 0x222c328815e8423) (w 0x65c1088377171a 0x16fc19d826d03ba 0x15343a8833f0b82 0x1ed43d387b3198a))))) (q (q (q (q (w 0x22108c30b0f62 0xfd6185833b81f2 0x14662f18bfb0d15 0x1364355862f127d) (w 0x14be2918a2c8a3b 0x1a4c4ce851d0f55 0x26bc32f8c668a3b 0xa2c169809f043e)) (q (w 0xc5c15482a50312 0xefc01b810f0672 0x2f4c06e851d0616 0x5d4251862d08a2) (w 0x14743dd830b0532 0x4260848008813f 0x22dc18683051975 0x28c2145c4d90c9a))) (q (q (w 0x13d4145831705ae 0x128c3d584d90a62 0x27c00481750212 0x1ecc3d3851d0f76) (w 0x22c204fc3cf006e 0xa6619d828b895e 0x34c2251c0fd0a85 0x1a8c03487731a6e)) (q (w 0x5e405b451d8f4e 0x10640508773010e 0x9b428e8caf0a66 0xefc1e787b50f4e) (w 0xcfc03180ff0086 0x46c090830b02ea 0x3dc07880a18e96 0xa640ba828b01ba)))) (q (q (q (w 0x1222145c09f0f5a 0x56407380e1171a 0x24fc31784a308ca 0x1ecc1e787b502ea) (w 0x1eac26c8445006e 0xa6604f87ad0516 0x374232c71f0f59 0x1476185898a8947)) (q (w 0xa2c3d584a30531 0x146c2fe409f813e 0x4345b5428b979a 0x126c1c78b6a821b) (w 0x43448b85fd0a42 0x43604f89730012 0x43c228828b15b9 0x43608687ab013e))) (q (q (w 0x1a72145c95f0011 0x5d419c83170d26 0x37423287ab07ea 0x5b4098816a8533) (w 0x1d2c04c83290263 0x17f429280f701e2 0x37423287ab0532 0x260411182c88533)) (q (w 0xcec37b89890632 0x46c07e82990f76 0x1e9c3d684650f56 0x5d406e80370f66) (w 0x43424083a48533 0x29c2086c09f0532 0xa6648b85fd0702 0xe3e5e1869d0bf9))))))))) (q (q (q (q (q (q (q (q (w 0x27c254810f0531 0xe9629085fc8533 0x191a251c4f1185d 0x12bc00482d70c5a) (w 0x206c07289808a6f 0x134c26d888b0772 0x2e437b83190636 0x1ed43d385250f76)) (q (w 0x2e60ba83ef0616 0x1ab40218ba50e95 0x37c07284db0772 0x2e40ac811b0a62) (w 0x13c43da87a702ea 0x134c29840b987de 0x115405c85fc8a7b 0x14dc257847908a6))) (q (q (w 0x43404f862d0946 0x1eaa05cc2990f5a 0x105a05cc0b900c2 0x233c21287bb1afe) (w 0x1d2c2fe8099070a 0x12bc5d2820d05d6 0xa643d680b9013e 0x1eac31684cf021a)) (q (w 0x1964348409989b2 0x14c419289f71326 0x18bc16b8295073e 0x14c2086c465127e) (w 0x1eaa1cfcd4f1326 0x4362fe839f021a 0x1a4c21286e31785 0x43429889930bc2)))) (q (q (q (w 0xa6405c809902ea 0x1a4c5e14099813e 0x2e61e68008813f 0x15ea07cc0f905c9) (w 0xca434e410d8c2a 0x2cf41148b1a8533 0x7ce18481f3067e 0x23b2114cc87152d)) (q (w 0xc4c00442e58122 0x6ae0d580088613 0x220cfc19f0011 0xaf400442b98572) (w 0xc4e41f8008857b 0x2215bc2b70011 0xaec00442d785ae 0xace15980088577))) (q (q (w 0x221cfc8610011 0x3d400443cd9082 0x3be077800881eb 0x22079c0f30011) (w 0xabc00440fb81f6 0x11963178008855f 0x2223cc6350011 0xab400444a38c66)) (q (w 0x6960d28008855b 0x2216ac2d50011 0xa5c0044295852a 0xc461888008852f) (w 0x220d3c1a70011 0x6c400441ad835a 0xb7615082dc8363 0x6da0d9c2a10365))))) (q (q (q (q (w 0xa840dc41b78542 0xaae15580088373 0x24fa29bc95d0011 0x1e7400445438542) (w 0x153e46e80088a93 0x222abc9a30011 0x2554004455993be 0x15ee4fc80088ae3)) (q (w 0x222bec9f50011 0x1f7400445839476 0x165654180088b23 0x222cbc8e90011) (w 0x294c00445a99632 0x16de49d80088b67 0x222ddc7290011 0x30d400445cd970a))) (q (q (w 0x175e1508c128bab 0x222f2cc230011 0x31ec00445eb928e 0x117622e80088beb) (w 0x22304ccad0011 0xa8412b462f905a 0x12ee25d800884af 0x22319c6d70011)) (q (w 0x224400446358ec6 0x18f65aa80088c73 0x6f231fcccf0011 0x367c00441bd8542) (w 0xe361c680088c83 0x2215ac2b50011 0x35c004464f96b2 0x71e0e3800881af)))) (q (q (q (w 0x2217bc2f70011 0xa8429646558e4e 0x33606680088543 0x22296ccb50011) (w 0xcac0044447888e 0xd561aa80088657 0x22083c1070011 0xdc3fe400981f2)) (q (w 0x2a1415440f99006 0xd841f640eb81d6 0x4143af4663810e 0xc0415d46658216) (w 0x19d61e9888a8cdf 0x19f61cd89bf0975 0xa5e14b83110575 0xe6a06dc30501b5))) (q (q (w 0x2b62160c3550582 0x295a188c50909c6 0x9521aac4510942 0xa4400a42558a2e) (w 0x12943f28031135e 0x1a2634b8bd88d07 0x22dc0f782151b11 0x1a960bd8c868d1f)) (q (w 0x8a2357c46517c5 0x8a634b85b10a2e 0x127235ac0d70009 0x6ca29cc4990a72) (w 0xf6c2e146bf847e 0xc2c3368b3d0b87 0xdac4b984128d8b 0x1b3e569888a8827)))))) (q (q (q (q (q (w 0x1b461d88b251925 0x147418583c71865 0x6442e143c789b2 0x170e1058527104a) (w 0x2ce2a380b30c05 0x1ec01782a1177d 0x7d41ca402f86ca 0x2fa400c41f58776)) (q (w 0x175c1a78a0d00ea 0x243c175862308a6 0x11d61b2863108ea 0x175c1a7842513c5) (w 0x151e1b284551a56 0x4fe00c8425027d 0x10fc00e81731165 0x3c41a6876b0746))) (q (q (w 0x133c2a38bbf01ba 0x13b4272813f09d2 0x368a301c36508ea 0x11d42728603005e) (w 0x18f41e1402f86ca 0x8343118d2b027e 0x18c419d88b1177e 0xbe1b2802f056a)) (q (w 0x32146a781f70f15 0x1c8209fc1730efa 0x4fc29a41f78676 0xcec327413f8942) (w 0x1df427c878a856b 0x14cc6a7899317aa 0x133c229877101ba 0x109421f813f02ea)))) (q (q (q (w 0xbc25084190862 0x22f435f857288eb 0x18c423a8d5719d6 0x11d6212843106ca) (w 0x6400d834f0985 0xad421284311aae 0xd9409f84cf08ea 0x10c421f8419005e)) (q (w 0x374178413f884a 0xc2c6c382b58a06 0x11d60c482f186ca 0xaa209fc13f034e) (w 0xc8434542b5856a 0x180e19d87708a07 0xfee30184cf07f5 0x13943b880dd1b0d))) (q (q (w 0x22f467583fb0c07 0x10942188419027e 0x114c695413f86ca 0x37439043fb88aa) (w 0x1afe1b286028c9f 0xfec09f81f7194d 0xbc2558431084a 0x329c1b286030daf)) (q (w 0x10c421283fb027e 0x19c209fc02f0956 0x1afc0fb44258cde 0x3224480869a83ef) (w 0xcec14b88eb044a 0xbc25584af0c62 0x22f430e83650346 0x1d46454297834e))))) (q (q (q (q (w 0x26bc14b8ca68c07 0x7dc01784ab034e 0x3dc07883c2852f 0x19be1b2813f0c06) (w 0x1dc435fc4cf1539 0x15dc65385bd0cde 0xa5c0fb8365135e 0xa5a0fbc02f0956)) (q (w 0x7de0fb818905e2 0xa5e112831713b9 0x28343898547034d 0x7dc3118453117a) (w 0xb744e841f78c62 0x2eb41ba848901fa 0x28346958013074e 0x115422985d70542))) (q (q (w 0xd9431884430c46 0x1284403813f095e 0xa8601784ab03ee 0xa8417845d788ea) (w 0x1a742f7897485e3 0x213c2c545ef8642 0x20940af8a2f0d46 0x63c2f7881f0c9a)) (q (w 0x193c4ca82f10316 0x334415088190fb6 0x16f445e854b0c3a 0x201c1b285770b8e) (w 0x1ebc2eb8d01102e 0xbc25584a103ee 0x15402982d282bf 0x16f42024053874e)))) (q (q (q (w 0xa862eb83650aee 0x178419085250d21 0x57c65382a1103e 0x22f42bb861d0b8e) (w 0x12ac1b285d7135e 0x26c112415f805e 0x17842928417062a 0x19645068ca68137)) (q (w 0x2f1c2ff42a18c3a 0x22044d785c50312 0x178c25d42f18d22 0xe7404d82a105e2) (w 0x12ac3d7863100c6 0x348a150c321005e 0x1874624405d80ba 0x181c0c186910bea))) (q (q (w 0x1741ca8b470bc2 0x334415083a706ea 0x35c14a8321102e 0x201c09f83650c62) (w 0xbc25581f70942 0x6b42bb418382be 0x57c0c182a18b8e 0x32a4329418386ca)) (q (w 0xfec1a78b4d070a 0x1f342ca87710362 0x19ac26783010676 0x18c42de85c5123a) (w 0x7dc326813f095e 0x12ac0c1881f166e 0xd940af82a1005e 0x2d3437c865285e3))))))) (q (q (q (q (q (q (w 0x17ec30281b104be 0x1a6c59b82f10aee 0x7dc09f84af01ae 0x60c1b2815f0542) (w 0x28fa0afc02f0956 0x114c2a341838a4a 0xbc64cf857683ef 0x7ec13e88ab074d)) (q (w 0x7ee34d86050bf6 0x7e65f281f90595 0x17fc2f084ed19d5 0x7ec19084e503f2) (w 0x15cc60585770c4a 0x68c09f84ab0c62 0x7e601784af06ca 0x7ee017846b08e9))) (q (q (w 0xe9c09c813d1ab5 0x1f341a8807b0082 0x139467541398c06 0x22f42398b370272) (w 0x68c0fc85c503f6 0x4e609f802f06ca 0xd942bb85bd0d7d 0x2c242de891c827b)) (q (w 0x6cc01883a7081e 0x12bc09c813f06ca 0x117c09e8181099e 0x6cc499802f0956) (w 0x15ca0d1c139027a 0x1a4451f864b11ce 0x139400a840f081a 0xe9c0fa81a30642)))) (q (q (q (w 0x18c40d980130062 0x133c09f84a106ca 0x68e09c813d005e 0x1a6c34382dd16e1) (w 0x327c2b986050c4a 0x86441e85c7046a 0x12ac1b286310346 0x4f401784af027e)) (q (w 0xa5c33f41398272 0x17ec30e825f0b9e 0x16f418085730c0a 0x133c326891d0cda) (w 0x15dc5a98594827b 0xa84267813d0302 0x18c422f82950d36 0x11cc09f84ab095e))) (q (q (w 0x4f61b28139005e 0x133c318893d0c81 0x16f409c802f08d6 0x165418086708347) (w 0x4e423981a30ade 0x16f4318802f099e 0x13944808cea8347 0x15cc30e84bb09da)) (q (w 0xd9415086310346 0x12ea09cc13d0272 0xd946c3413d94c2 0x178451f41a381ba) (w 0x17402941f5968e 0x1760fa839480a7 0x1bc20facb3700a5 0xc3c1dc822304a6))))) (q (q (q (q (w 0x7bc2d284d309b6 0x202c3d68825123a 0x60402d88c7101a 0xdd45a3840f12c6) (w 0x2eb40098031074e 0x6a42de85c707de 0x187c22183fb03ee 0x1dc445e8573141a)) (q (w 0x18c422f81a3115e 0xbc25784a106ca 0x57e09c815f027e 0x18f422a81f5069d) (w 0x4e409f88af0ee2 0x57c14a83650542 0x7d209fc15f0676 0x22f431283650542))) (q (q (w 0x4ec00885d482bf 0x1fc406680f3115e 0x33407d8424819b 0x15dc2de86250c62) (w 0x12bc09f815f0986 0x22f43118365005e 0x140c623883a819b 0x10fc2f885f70f12)) (q (w 0x15dc30e80cd0832 0x2044255881d117a 0xbc25084af027e 0xb4a066c3650542) (w 0x443e684bb1ac2 0x14c427c883b166e 0x12ac40e84cf02ea 0xa5425084af1022)))) (q (q (q (w 0x11540fa87f081e7 0x3cc14a833b0ee2 0x3340d884af0dae 0xd94017813f0542) (w 0x33620e8cae805f 0xad4305862304a1 0xbc1b286310546 0x624079c02f0616)) (q (w 0x4fe18582208277 0x3742bb85bd005e 0xd9409d88bd115e 0x31d469e413b8272) (w 0x7c445e415f8aba 0x189c33b82cd05ba 0xca41b28771115e 0x24341368d308347))) (q (q (w 0x1a5c643838e83eb 0x7de194817b0a2e 0xb741cd81ab0b29 0x185431080f710ea) (w 0x74c4a8890b0e96 0xca432987cd03a2 0x116c26986fc83f3 0x1da437380db1556)) (q (w 0x192c08b85d90ec2 0x77c55a85cf0d22 0x7e43d9854d16f2 0x5d43dc87a70f6a) (w 0x194c0dd81f70f5e 0xcea0fdc6730652 0x188468c887505ba 0x94627686150c3e)))))) (q (q (q (q (q (w 0x37419d80f70141 0xac67840a182ea 0x1dcc3d882110836 0x24340fa81a30496) (w 0x1e9c3da830b0dee 0x14c426984ed079e 0x5d4299841908be 0x356426387cd0142)) (q (w 0x148c3d684f10f66 0xae0fb87af0f72 0xe6c25d808d0299 0x2e3400f874b039e) (w 0x11e43208443090a 0x1ed41af88af0056 0x13b41e783290ca6 0x13c429884d318e2))) (q (q (w 0x1f34050825102ea 0x1ebc26385230f5a 0x1dba015c7b303ee 0xfb41cd824105ba) (w 0x1d2c045836d029a 0x28401581d103a6 0x1f3427685330832 0x13c429184c70f5a)) (q (w 0x1ebc0ba83290ca6 0x16840fd402b83ee 0x2360fc87b30f72 0xc2c0f98a41080d) (w 0x1ec2050c7a705ba 0x147c3b941a3805e 0x1ce20e8c2270dda 0x8b44dd87af0006)))) (q (q (q (w 0xf6c3d387b5189a 0x1744326866d03de 0x66427741d3962e 0x13e42c087af0876) (w 0x12044218a1109e2 0x107c0b880268333 0x17f40ed83cf0ee6 0x1f342c9840b0e96)) (q (w 0x7c5b3817b09d2 0x9e3d7843b0956 0x23c01382230f35 0x20e435d87310d52) (w 0x13bc09d87b1022e 0x1ed433d858118e2 0xddc32684810f4e 0x66418c831706f6))) (q (q (w 0x23e21d827a804f 0x2c5c278819982f6 0xb243d780030f56 0x6240798cc483ef) (w 0x11e465285950b1e 0xc04185830d07ea 0x111422587ab03a6 0x9c6ac84850c1a)) (q (w 0xc6c18c81f70cf6 0x1eaa013c57f0f6a 0x13e43d780030332 0x9e013884309e2) (w 0x17f2079c48f0671 0x1a5c5dd419993a6 0x14540bd8bb683a7 0x13240cc41f789d2))))) (q (q (q (q (w 0xfd401f833a8333 0x4dc3d8874b01ba 0x2d243e6813b0a8a 0x17f421a8c0309e2) (w 0xfe0fb87a70f6a 0x5ec01f850b011d 0xfc12a87ba807f 0xfe25581f709c2)) (q (w 0xc743cd80270079 0x70416487a70f6a 0xfc3d784f9001e 0x1e8c465403d8c9a) (w 0x1e9c3da8175004e 0x13e400781c10592 0xf4463844b0c9a 0x23201ec03f0f5e))) (q (q (w 0x3f409d87b10056 0x13dc29983f10916 0xf40ba87bb0c6e 0x12ea0e0c03f0f5e) (w 0xcec1cd82bb035a 0x1ec40e78479052a 0x2343a586530142 0x7c19487cd0056)) (q (w 0x1e9c07e81011036 0x47c02486ac8057 0xee4015848b0042 0x31c4298885509a6) (w 0x1eec31b87a70f6a 0xfc3d7803d02ea 0x17ac698402b8382 0x1dcc69b87cd03ea)))) (q (q (q (w 0x1ebc6a7817500ca 0x12601e87bb007e 0x24cc29a84190135 0x223430f847d0986) (w 0x1f3427881750d86 0x12ec10f801308f2 0x1ebc015803d0f76 0x133c296409b807e)) (q (w 0x223430f864b0cda 0x87c04d82bb0602 0x1eec01584f10976 0x26e14a8479007a) (w 0xc240fac1ab0575 0xa5423c809b03ef 0x7e60d682ba8137 0x26c5b3808d0345))) (q (q (w 0x1e9c5458c6b06ea 0x84278863708be 0x47c024811b01ba 0xf401587bb02ea) (w 0x2aca04dc03f0f5e 0x1ab438182751726 0x243406f824b0d46 0x26c37b830b03e6)) (q (w 0xac0e087a70f6a 0x47c02480210236 0xfc3d7803d02ea 0x1ec4050802e8093) (w 0x3f40808329011a 0x5d401584f10092 0x1ebc31b803d0f76 0x20c395402b807e)))))))) (q (q (q (q (q (q (w 0xcc329402f8bd6 0x43c57a8c3d092e 0xb7437b83170a46 0xfc3d786370f76) (w 0xce01587ad08a2 0x134c11687370d9d 0x5d4366833f09b6 0x193418588b7167a)) (q (w 0x12627a853c807b 0xfc3d7803d0065 0xe92019c7b50f4e 0x13b458f403f8a36) (w 0x1eb427685b2811b 0xe04083409b8056 0xac3d6809b007e 0x13942d9403f8066))) (q (q (w 0xcc01587ad007e 0x1ee434c8c6c8057 0x1eba019c4e90056 0xac3dc80330132) (w 0x14540bd81988067 0x2643d784ad0066 0x1ebc34c802b0f72 0xae01587b90132)) (q (w 0x342a019c0511949 0x12442fd403f8606 0x2cf456385bd0dda 0x1ebc34c85570a86) (w 0xc6404c85cf0ba2 0x210c3dc864d162e 0x1ed43d680271692 0x9e01587ab0f4e)))) (q (q (q (w 0x14e2028c5111745 0xf3c640880f0886 0x1e9c3da86f10ad2 0x744326802b0f56) (w 0xc6c18b851100a2 0x1eba028c10f0632 0x2c5c2e880511206 0x155401587ab1086)) (q (w 0xac1b34027804e 0x1a5c2878ba280a3 0x1443d780270f76 0x1ee434a88e28137) (w 0x1ebc04d87ad0006 0x1eac01387bb00a2 0x3d40a740278056 0x1443d7409b8106))) (q (q (w 0x1ee43d6800300a3 0x28601587ab006e 0x1ecc05080d900a1 0x150c06b4027804e) (w 0x1eac06c87af09b2 0x13c45e240518056 0xac3d584d90f5e 0x9c26c87af094a)) (q (w 0x1402050c02b0f56 0xec41ea87410fb2 0x1ed439186e7075e 0xac3d58aab0902) (w 0x19b448e82331a96 0x9c2aa864d0142 0xe02028c0510f66 0xc41d483ad07c2))))) (q (q (q (q (w 0x115c31186190af2 0x22141a740a186d2 0x9c27884590142 0x28601384f114de) (w 0x1ebc01587d90f55 0x1c1206cc0a1094a 0x158439a886d0da2 0x1eac2aa87a70f6a)) (q (w 0x3641f9852b0056 0x1440ba8481003e 0x9c05084a50f5e 0x39c095874a81b3) (w 0x28ac2c1810301c2 0x1e9c3da850710da 0x134240802b0f56 0xac3d585550a56))) (q (q (w 0x12943d7805102ea 0x21b2081c0270142 0x40c29a84d109ae 0x120401387a70f6a) (w 0x14425287af02ea 0x364050802b0f56 0x1eac1f987d880a3 0x28425287af0056)) (q (w 0x1f62028c051004e 0x11142aa8733009a 0x1eac00187af09b2 0x13dc27987ad0056) (w 0x1eb401380030f5e 0x14601587ab00a2 0x1ebc0bd84f11381 0x9c02887b90132)))) (q (q (q (w 0x1462e98a10804f 0x6c402081430575 0x25c425182950e96 0xac3d580dd01d2) (w 0xf445154041804e 0xe7402040a188d2 0x30f424b83970712 0x231422180a1021e)) (q (w 0x14c43d684f109f6 0x1ed43cd8535148e 0x5d401384cf0aaa 0x144a020c02b0f56) (w 0x14c43d383f30616 0x5d401384cf0a6a 0x40e47282ba81b3 0x12ec15081ad06a6))) (q (q (w 0x15a437882470736 0xa542b087351556 0x14d41f980d90946 0x1e9c3da81750a62) (w 0x1eec01384cf0aaa 0x10601587ab0082 0xc3dc869911c5 0x1043d7802b0f56)) (q (w 0xf14275829e81b3 0x1ebc013843b141e 0x9e06c87ad0082 0xc2c54e855b1865) (w 0x1a8c13a404189b2 0x50402380e101b3 0x33142a681df1676 0x1ed42918a6b0f66)))))) (w 0x5d401387b10f4e 0x2643dc802b0f56 0x20f 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,123703179010133),(2,1026874047126208553),(3,66527433515093),(4,8117526754821082808372),(5,2150098844208105591415719610859524),(7,67076719624269),(8,136349576364152),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(16,2147663877),(19,15369306152),(21,14295564328),(22,8781663611061588770958),(23,9408771810685399113780),(25,32039153918680209994088487),(26,990895282853200005),(27,2040039),(29,534854476256143907571915726889),(30,572015433302425653),(31,3959857172),(32,55531847458869),(34,9371954865036054929461),(35,4464575992131244785671),(36,69825498669088),(37,69825498636373),(38,5704917069),(39,314468810276279067181973127244),(40,69825901084719),(41,936856487384727687),(43,125354191757412),(45,16644776003),(46,77077507525141292794757254),(47,140203236565127),(48,14966071381),(55,29319845731931171890626592),(64,15906668685),(70,7859236316688711581841),(71,123709958037664),(75,102266125279367),(76,136900472741928),(77,8117414157132810461236),(78,113260906021007),(79,140204444344510),(80,32039928803547739469381652),(81,876630),(82,1121518367771648213),(83,572014334059495469),(84,15503335559),(85,140202833780944),(86,8523368657785120669832),(87,986405429000274068),(88,1098997070630109317),(89,633897239502416522232036728969),(91,7674566190327542120583),(92,136901815214132),(95,572010484829167648),(98,8302034752147771941024),(99,8187912261),(101,68010121097625910757654649),(102,980480551227337205490674565137),(103,137454054760658),(104,9408830389920846110852),(105,6174498869),(106,490947339595644932),(107,15504023604),(108,27807729028537376932151300),(109,224857241919534),(113,136905574064297),(117,46733271146501),(118,468430990793367584),(119,10000425012),(121,1819524075560075296),(122,10000310324),(124,116556286443604),(125,117107988668468),(129,604171565252566992884712636468),(131,9408807843877243027496),(132,16711876660),(134,1130533264211607716),(138,55528894341140),(139,8188108845),(140,876597),(145,1143994579432841342),(150,14563614787),(152,999903580948439182),(155,123709353992340),(156,15369740501),(157,1876181),(158,1153061707238965300),(159,7248191508),(166,1004423675800354956),(168,53332018634793),(169,1004423673317326988),(172,53332421566496),(174,67798659881706363680014104443079622673),(175,15089828501749435277344),(190,123709823836305),(192,139649050722388),(193,1148548762098589886),(194,9408852910117939150934),(195,2150158273189152981948456065581074),(205,10773348923201055662084),(206,10773348927599370608644),(207,95119098552372),(208,9408938480159857950892),(210,92919806599220),(211,125905424130100),(213,95118829854772),(214,125905692565556),(216,125905155432500),(217,774711505958502453),(219,1026913085091250229),(220,1026915284114505781),(222,8117342099538973917237),(225,722988418703555085364703068164),(227,1040440376916344884),(233,140202833731774),(236,69521647351997886754103337),(237,112710680453255),(238,468430992873914404),(239,468430992873742368),(241,1121517267924459716),(244,5172633488774476053746941877870742),(247,8523710524),(249,3557138464),(250,73751411773999945809436724),(251,9002812843821622140980),(252,73752924452052736723288116),(254,262473513614020486333089488900),(260,30226281779169766232080388),(262,1098998720098902164),(263,9408807865323961450646),(265,262470492148165809932799000625),(266,6376087612),(267,1806001728584532012),(270,53332153114692),(272,59377654865940),(274,12483674284),(276,77077322990143263223316564),(277,269902968788186869195566759980),(279,9187491979584290947217),(283,12819341489),(284,140753461969069),(289,2109578592655568337670221215186950),(292,140202833854677),(294,8191291221915823628433),(299,1008859098793811989),(301,486445941139087396),(302,77380624437267988963786926),(304,9371959417022582866041),(306,138001394286764),(307,8302007718450748768388),(308,2751643665),(309,104465953792135),(314,217709476692000),(317,1013431976244936864),(325,136901949571124),(328,1013430327178879126),(329,990906280989720749),(330,1466420),(332,17181958363),(336,125907236134964),(339,3557064723),(341,103916265316404),(342,134702859493428),(343,101715899752500),(344,66526561099861),(345,846777896022474804),(347,9002857885867223187508),(348,9002839868169239298100),(349,9002857882567748780084),(350,101166680678452),(351,454896551270432809),(352,77077212075461949636354100),(355,999917328065257639),(356,69826371133527),(362,12416524340),(363,16711622708),(365,136901614182452),(366,136351858360373),(367,1153045214430716119),(369,8486515701484524347494),(370,7674638263316085088391),(371,12396648917279309037584),(372,454914143926263849),(373,1098999269854716051),(374,936843840987472014),(375,490925348289355796),(376,1031432077813973052),(377,9187491979584291397839),(378,139654822838461),(379,125909249400884),(380,802221719300356454291347898377),(381,38085074311363111078428713),(382,4026867729),(383,8301823051074750234764),(388,12684992564),(392,140202833830033),(393,104465953898548),(394,140203706269883),(400,17114325164),(401,140754602811564),(405,9408839364679943987252),(408,936857587298738309),(410,14905541226987667136544),(413,14295408692),(416,80273342496835),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(426,140202162692303),(427,123709555261636),(429,1459212463857246212),(430,1459221259950268420),(437,65289853040595266313822249),(440,2576128482901322207637952239026180),(441,8523489359),(444,53330340814865),(446,1468220762757849094),(447,1468229558850871302),(448,119861197504711),(454,8302021238598835273780),(456,1008919579920130144),(457,15101239429),(458,1035945575865442438),(460,314473646016469030443825070146),(461,12685000756),(463,846764700742025268),(474,4095636594410358423596),(476,15053020595190753755202),(478,112709740839044),(480,222855202075917003446466691076),(481,113809252466820),(482,123709890871429),(483,125900591636533),(484,120406322233476),(485,722988418740655753939327975428),(486,846777896357896244),(489,57181383303245),(494,1153052361793077445),(495,828760198038167605),(499,104465551245351),(501,262470492258846274375257702404),(508,1117016417478754424),(509,117112150016204),(511,5922721126019523290836145675747332),(512,38387453479846891496267846),(513,140754200338616),(516,7969952763744539287593),(520,2576128493479902843706461279911942),(521,5050847385201799496739667350822953),(522,50583239294995),(526,53331481591825),(528,8449613206687674122437),(529,963886875000094773),(531,932341890627543176),(532,1026874047126478889),(533,8265145765950108827744),(535,77380661366789332052598982),(537,1148538314254712982),(539,5704687652),(542,1013431976379072662),(547,954845043612090420),(551,25389877416324768745963524),(558,117109330845748),(562,16712114228),(566,10773132750418941878293),(567,1026944425064693846),(571,990910679573102740),(572,16443416628),(573,633902075390189448031935037644),(575,9261364524272049627284),(582,125898712326164),(585,9445854484106793640086),(593,16443547700),(603,468430990793498671),(605,140199410892852),(606,884795),(607,77380661366792630117466204),(608,32040297616812779986280454),(609,959382182504931380),(610,9003029042996780089491),(613,9408771827179080302737),(627,1013429224444977192),(631,7896161319035788394536),(642,544994385696464934),(646,8412710711890688999622),(652,9445881521099062771887),(654,6174449684),(655,122057334636689),(659,3959857188),(663,140754602877100),(667,136901815468084),(670,53332622925856),(676,1098979474215698484),(679,136900204724276),(681,15436906723),(683,17181909044),(684,846777894210412596),(686,15089828501748629897236),(688,53332018831392),(690,13503588686185123004494),(692,1010191112280821755587106193452),(693,314468810054886609800927920188),(694,140751247114413),(696,9002839868169843277876),(699,129757741613220),(701,101166815035444),(702,8449437545956878884916),(705,14429610036),(706,3689691127350883926025),(707,95118494408840),(710,9150521906049252991096),(712,604183654732187160241427783732),(713,8302021240249244057760),(714,1098981674178478132),(715,959367887646474292),(724,140202162454580),(725,572024229798330447),(728,140752589643984),(730,1013430876867526816),(731,125906430828596),(732,572024229798355023),(733,557139516457641663908730273844),(737,1639361395613409321),(742,1031425481684066356),(754,1031425480744665140),(756,140203236565167),(757,140199611998260),(758,1144045712428351662),(766,981897982156013608),(772,1098981674514153524),(791,104464947265588),(793,846777895082942516),(794,125906699231284),(796,1098981675520647220),(797,38085074311360362433593388),(798,125909249073204),(799,127006345076788),(802,2150183033198975198640224734445572),(810,101166211055668),(811,13429680096205456506924),(815,139654822838458),(817,8707894648065815584913),(818,117657878691926),(826,17614380564840006845011535748560961580),(827,140199679279254),(828,1130504671607119966),(830,77077138351539348116217908),(832,572013232198762549),(833,8449622213886458642565),(834,141304090280127),(836,1148541614534819985),(839,314468810054909127799064772668),(846,140754602909886),(847,46732801212424),(848,1769950940997263366),(849,1787965337157812228),(850,140752589668557),(851,1751958533056086060),(852,1823994134176776196),(853,140204444647639),(854,1842008532686258180),(855,136904298913844),(856,8818579599613415014568),(857,136904567431383),(858,1040384846008320041),(859,3837314625581896466439),(860,12483698833),(862,1153061709051338968),(864,1153045214162190541),(866,1639377341283475500),(867,468400752277233669),(868,3173137230899041058820),(869,7181320242),(870,69827176136751),(873,3219749),(874,3252517),(877,3350821),(879,122602056753184),(880,1117016417612955768),(883,1769972931565568044),(884,1787960941393371154),(885,1783483730447679532),(886,368657),(887,1819512527466643500),(888,1842030525603495980),(890,468429889805295621),(891,6510067765),(893,14352044320389790793794),(895,140203236532443),(896,140752857964720),(897,4649056922773817245740),(898,6107603012),(900,127008023158934),(901,3252549),(902,1148554259388268664),(906,140202833838225),(907,32040297760945562395926534),(908,3318087),(910,14942340130748496445506),(911,53332153114644),(913,32947139744644019507281964),(917,932341890627543180),(920,3318097),(922,6174384160),(923,8523309088),(927,140203236565190),(929,14610298739071461736514),(930,140203236565158),(932,80273342496875),(934,1026900988382969956),(935,954843394345042004),(936,544994935452770372),(939,1143994578694602878),(943,963850593599782998),(946,1035908187637710950),(949,1008886589873487968),(951,127005942448278),(963,2662693),(966,140204444647637),(970,1013428127618597000),(973,69825498677335),(975,1153045214430666912),(976,140203236565207),(977,572010484829118496),(980,3837377668281373466665),(991,136904298914002),(998,1745043),(1002,2150098844208105591415721020260358),(1004,6510256208),(1008,1117012568181407864),(1014,1153052361860325581),(1016,1116972980930379896),(1018,1148519071996018838),(1024,95119098388615),(1037,1842020080779714564),(1042,7248240693),(1052,1819524075560099884),(1057,8523595838),(1058,51682885672982),(1059,779213455983067284),(1060,6778691661),(1061,105015374389413),(1062,17282012711237326575327518455906025508),(1064,46733271195701),(1066,53332622811168),(1070,67076719550524),(1073,123709488226454),(1076,495453140528439366),(1078,311992929939422362203222278210),(1079,140754200305877),(1080,1153061707843354796),(1081,140200081932438),(1082,140200082030742),(1086,118210855846020),(1090,122060287959175),(1091,8486529217774857560160),(1093,262470492037476332793191841836),(1094,1148555358832640172),(1095,67102983902946036691419280),(1100,454896551270359060),(1101,105015844151461),(1102,986405427121127564),(1103,118761551667347),(1105,47834460618772),(1106,1013428677844189334),(1108,382843355748802580),(1109,1144045712428294318),(1111,1022438075987951764),(1112,118761551667348),(1114,130855843242033),(1115,8523579452),(1116,8523579445),(1121,118761551667336),(1124,4685950432362250092604),(1126,743151116342337574),(1132,140204176105638),(1136,1153052361793077452),(1137,140754200338657),(1145,3837377660034230853670),(1147,11878760480),(1148,6174711861),(1153,6510329941),(1154,9445804942310728138925),(1156,1062970472298815621),(1157,140204578291884),(1158,3557163040),(1160,10805075984),(1163,120411020517526),(1166,8523710556),(1168,6509723656),(1171,1148539963320828054),(1172,1121526064957112516),(1173,4686022489958167199788),(1174,10133700628),(1175,3020234784),(1176,53329065590801),(1177,121510330744965),(1186,140203236311206),(1188,15101255893),(1189,50583239688252),(1190,7674683292164526555269),(1192,1148555359436914878),(1196,8707709976289488437393),(1200,8301732974134400450693),(1202,104465954029703),(1203,468430992672546863),(1205,53332153114677),(1207,140204511707358),(1208,115458788458643),(1209,6510256181),(1211,140203706245310),(1212,122602056810528),(1213,53330475032593),(1214,47834460635158),(1217,136905573966008),(1218,1031448573777313925),(1219,29139809861637),(1220,572010485164728352),(1221,50581561843732),(1222,549493036112060435),(1226,47831507435527),(1227,572013783364026447),(1230,17181909205),(1232,134702926594214),(1236,55531041890345),(1239,15369609380),(1240,140200082030758),(1241,1819512527466668073),(1242,16711852216),(1243,136903627808952),(1244,936844940499099784),(1245,6510051376),(1249,118761685827731),(1250,1153061709118447806),(1251,4021845122763840700453),(1253,314470321470415540720478142508),(1254,123709555245192),(1262,1126004373065261234),(1264,122060220498065),(1268,828760198038495367),(1269,1040432680938946695),(1273,140753327890608),(1277,495453140528439334),(1279,9408956494009484279928),(1280,8301827554674377588872),(1281,8117414159882596286597),(1284,6494006103054195196039),(1286,134155788370125),(1287,15101255887),(1288,8523726910),(1289,1040455223477338247),(1292,125355601207437),(1293,16711950520),(1297,1026917481862799460),(1298,532369834048249402894339637383),(1302,140754602934444),(1305,752158315597078564),(1307,127004733988935),(1310,6510067760),(1311,1148548762098712766),(1314,53332421550148),(1315,572010485097603104),(1316,4501460462632102674469),(1319,127008492937429),(1322,140203035205839),(1324,1117015317564457080),(1326,936845490254913669),(1327,1116977928732704888),(1328,140754602934447),(1329,1144032512986611838),(1330,53332018855968),(1332,876636),(1334,118761685926023),(1338,55531511849020),(1340,1117010915222388856),(1341,69827176046639),(1342,17593662578695),(1343,77379960255384546129690686),(1347,32039854998555396720312336),(1349,25389877416323669033009156),(1351,1071983716719779985),(1352,7231862348606625349765),(1353,896317492863058052),(1354,31435871780664538833403927),(1356,32038858743756181790359570),(1357,8191322758108934307848),(1358,7248511029),(1359,15503999151),(1360,123706870472837),(1362,3837386691973973352455),(1363,11678351515),(1364,46731995906053),(1365,753723),(1370,3837386691975785865248),(1371,1148544913472413846),(1372,7563957791725995540620),(1374,7674638256168252833927),(1375,118210252128422),(1376,8523702366),(1377,8523595835),(1378,120897083408414749952999442),(1380,1121517267924459668),(1381,17614035677211874224287235610173915140),(1383,69822209974304),(1384,108864805675144),(1385,572024229395554336),(1386,468400752277372945),(1387,136354073288824),(1391,9445881514501657575622),(1393,122408425186410819356295234),(1395,15503843494),(1397,1004420928631717972),(1398,468430991934496847),(1399,140204444410069),(1400,7969961829224419688456),(1401,53332622876704),(1402,140202162454706),(1404,97868280283286),(1408,118761014304901),(1409,118761685926095),(1415,118761216065669),(1419,8523726942),(1424,936844940499099788),(1425,127005942497455),(1433,1148538315999994054),(1435,1564844),(1436,140203236540614),(1438,8188166197),(1439,139654822838463),(1441,140754200207544),(1443,1035950524204638342),(1446,123155436830816),(1451,7674638263316085088392),(1453,999903583431557262),(1456,140204444647608),(1458,6457112614906776092808),(1460,972895731307823254),(1462,1013423728363749521),(1464,8486358059002610696360),(1465,55616934057831420054020132),(1466,140204444524728),(1469,136905573982392),(1472,1035953266741813289),(1473,1035925232349929606),(1475,123616465476733269268643844),(1477,1153061707440644256),(1478,262474421489161483201370275844),(1479,5704802357),(1484,6510256195),(1485,6509740052),(1487,8818579613909079687364),(1489,1153045214564942039),(1490,120960776315013),(1493,127005137092758),(1495,140203236540623),(1496,4161085457),(1497,69825498636355),(1504,1153061708313141438),(1508,129757741752484),(1509,14227628085),(1510,972895731106570390),(1512,123153825849411),(1514,53329065574417),(1521,136905574064343),(1526,15101255815),(1527,1013431976446238880),(1528,1153045214564941984),(1531,77380661308244735987212496),(1536,130857387614374),(1539,3557179428),(1540,923334691372802184),(1543,8412724196295184293984),(1552,122060287959238),(1555,74961813071869564577718292),(1558,88859885128367218314510342),(1561,53332018757692),(1565,17114652897),(1566,122060220809414),(1575,999893686014886030),(1576,101166815166614),(1579,1116968032187777040),(1580,436900846203306001),(1582,2751627281),(1583,4464575992129231691817),(1584,468430988847120391),(1589,5839044627),(1591,3099395315890183536646),(1592,6308945939),(1594,47831507533831),(1596,9003033546046249164948),(1598,127005539819670),(1599,29140413947945),(1602,981897982155816976),(1603,1153045214564819104),(1606,69826371084375),(1607,9408875429213171417238),(1608,1116975730447720568),(1609,7248502869),(1610,2576128491667288936085707345477676),(1611,138001461330070),(1615,130855843766437),(1619,1008926177124515936),(1621,122060287959187),(1632,136904567349432),(1634,1035953269896061033),(1635,441403896880578610),(1638,140753462198417),(1640,8486511172590022500448),(1645,69824827506767),(1647,1013430876934627488),(1648,124807321944214),(1649,9371981942711529709673),(1652,139648111247486),(1653,124809201172684),(1655,47830903455763),(1656,262473816140686350512724017158),(1657,8214690355266556165292224770646037),(1658,14905541226988136923168),(1660,69822142816288),(1667,32988905766931),(1668,1040424431178752087),(1672,6510067772),(1675,9224371956932157210771),(1677,69825095983126),(1678,468396902644326405),(1679,257522056647699677509469937670),(1686,122601385541654),(1692,5152286701149666038394332898271368),(1694,1842008535035191302),(1698,8043730788922128744582),(1702,468430990323638319),(1703,17114554581),(1704,118761216049287),(1705,104465551376519),(1706,47832312840211),(1707,14631444613),(1708,56631157776391),(1711,127006345150599),(1713,9445881521098123059351),(1715,17114800341),(1723,779210706197250184),(1725,123314344747336098625716290),(1733,2150170653798176453410861072367660),(1736,140202162405542),(1740,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752905 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8c41c82131479 0x14d442487351556 0x5d429884fb148e 0x9c3d887a70f6a) (w 0x1eac26c802b0f56 0x1364083412b8056 0xac3d5812b0f76 0x138c0628c20820f)) (q (w 0x1444062c17b0b6a 0x50621d812b894a 0x10ba083c1070f5e 0x11ea0a1c3810bc2) (w 0x17f401b869914aa 0x11ec284853e8333 0x68e21d83bf09c6 0x1b04013802b0331))) (q (q (w 0x9c273843b0346 0xc3dc8699006e 0x41c3d6802b0f56 0x192c030896e8333) (w 0x157c3dd86690bb6 0xac44248463009e 0x1ee42778cc50b42 0x6643d7809909b2)) (q (w 0x1ed408387ad088a 0xac3d580270f62 0xae4c38370804f 0x9c03b80710fe1) (w 0x174427f8400809f 0x73c57c406186e6 0x1cf426f40718222 0x41e31a80268133)))) (q (q (q (w 0x4820ccc10505a5 0x29ec56741a380d6 0x1c741dc80f301b6 0x19340bb841d0092) (w 0x36e10380268093 0x12ea079c1a7004d 0x5de4dc85eb16ae 0x69e30a8621056d)) (q (w 0x9a0e0c5a5000d 0x64412d41d18406 0x80e290842a83f7 0x5ac0b3809114bd) (w 0x8461fe83b4840f 0xa5416581c50735 0x2440ea421385aa 0x148c4f0816b0432))) (q (q (w 0x96455c42198652 0x2627680090126 0x20c111c0790169 0x24cc0a9422d8126) (w 0xa5464741538a4a 0x8cc16a88748467 0x243fc4233852a 0x201c6688087000e)) (q (w 0x18bc10c881d194e 0x19dc219828b0996 0xa54119877f0652 0x260ba817102de) (w 0x2e0c0ea80930445 0x8665a680830216 0x7d2111c5eb0459 0x11e411184bb0736))))) (q (q (q (q (w 0x207466880070ff2 0xa5410c82cb05ae 0x201c5a680f50652 0x84c1e641f5821e) (w 0x2d3419481f505aa 0x185430441f58efe 0x12ec34b819f138a 0xb5410982cb038a)) (q (w 0x163210cc329052a 0x1ac42f5800305ae 0x11045e084e90452 0x1d7c34b81d30e2a) (w 0x8641948295003a 0x1a9434e80148433 0x86428b869703a6 0xca4087810b020a))) (q (q (w 0x5c40ba800903ea 0x7d661d800982de 0xbc4a68439194d 0x2544160865b02aa) (w 0x1c3fc8d4f02a6 0x2d340418c0f01ea 0x5d43bf881d100e 0x35c01b816f02e2)) (q (w 0x7d4194863f021e 0x1e4548402f8012 0x3d404d81ab07c6 0x214653839f0ed6) (w 0x5c40ba877f0996 0x31f421984bb0736 0xa540fa83291abe 0xbe004802f02de)))) (q (q (q (w 0x1df43c480030ef5 0x6ae232854882a7 0x42c3328003088d 0x111c001875e83eb) (w 0x42c4f480b68433 0xc24042839f0e9e 0x512111c295057a 0x516041855912c2)) (q (w 0x8a60a28b210735 0x414223874f0106 0x88c59b83130216 0x2cdc11483128447) (w 0x8a607a82bd0106 0x1d7c02ac055016d 0x2cdc1cd80850c66 0x199418982cf0af6))) (q (q (w 0xa5411180030452 0x18dc0b781530882 0x84c2dd422382e2 0xcec2cb82b7064a) (w 0xa5411184e908f2 0xaf4549843c8427 0x14442c18313166e 0x84e14a8213021e)) (q (w 0x2892111c1750efd 0x2140ba876b050a 0x160c1898b37057a 0x88c0b78295021e) (w 0x3342114c21302e2 0x1dac003880113d6 0xe6c15e87f90c66 0xc4c2bd8b370b2e)))))) (q (q (q (q (q (w 0xdd40e3422d852a 0x1c4be8887181e 0x9642c880b4838f 0x11e42cb845d0126) (w 0x2cdc16581c70ff2 0x3d42be82bd0106 0xa5411680fd169a 0x88c1148175100e)) (q (w 0x2d60b7821302e2 0x1dac29b889b1411 0x3d4077839b010a 0xb3c2bd8b37063e) (w 0xa5440e828b0356 0x88c05a816f02ea 0x2d9416541ab82e2 0x20c59b839b0062))) (q (q (w 0x3d42b882b70572 0x5d440e8b4d08ca 0xa540b882230356 0xbfa018c0b502de) (w 0x420d5c0930106 0x5120e3c1ab1436 0x2cfc5b8414581ea 0xdc23280e30c52)) (q (w 0x441e4834f06a2 0x42c14a839b028a 0x2d401881c7020a 0x1e220a2c16f005e) (w 0x5140e3c1711436 0x71a0a2c031016a 0x1520e3c031016a 0x38c20181d51432)))) (q (q (q (w 0xe6c29b84410d32 0xdc23282cf0af6 0x514018816f052a 0x21c05b40e3838e) (w 0x2cdc28f826b0dc2 0x2de220809105da 0xe6c15e86330fe1 0x2dc1898325166e)) (q (w 0xc40a281c701c6 0x1d42018c16f016a 0x125a05ac5bf018e 0x12945f789171a8a) (w 0x160c2888bed10c6 0x26a063c16f021e 0x38e103851f0612 0xe6c04d80550fe1))) (q (q (w 0x38c37080871642 0xa541698b6d07f2 0xfe40a540558882 0xa14176872b02b6) (w 0xc9459b839b010a 0x4402a40e38882 0x1b8202ac0e30136 0x93404982ff010e)) (q (w 0x56e220839b028b 0x71e0088b5b1299 0xfe43708b6d012a 0x522103c44109d6) (w 0x154109c12501de 0x1e24071815b040e 0x7d4048816280ab 0x26c0a4833b0432))))) (q (q (q (q (w 0x4d455e40e38426 0x6209ac33b0432 0x11f20adc10b16da 0xd3c001874f08f2) (w 0x21c0ad875f0696 0x49c35c8135029e 0x26c22080e30252 0x4d40a540e38426)) (q (w 0x2cdc0428285029e 0x110404d821301c6 0x6c1a7862881c7 0x21c00c8ceb05ea) (w 0xbfc0d585150a16 0xe6c59b824d0126 0x110414a82ad0612 0x5a41618164826b))) (q (q (w 0x56c4a6834c82cb 0x59459b8125024e 0x32c04a802d05da 0x284442185cf09e2) (w 0x984326866d065e 0x133c27184eb09d2 0x154220813501c6 0x5bc01882d702e2)) (q (w 0x23a016c02f018e 0xe3464240558a2a 0x740a3808b0072 0xcec274810b02aa) (w 0x58416940398f9a 0xa5404e8039011e 0x58c192839a8073 0x4dc642408b8292)))) (q (q (q (w 0x13a40b7808b0252 0x72045c1710676 0xe4045810b0726 0xb40a987cd00aa) (w 0x5c401882d702de 0x16f4666402d818e 0x210c2e7832f03de 0x5c4111869b162e)) (q (w 0xb5c016802f103e 0xe4201cc1750062 0x29fc15788470872 0x247419785bd048a) (w 0x1cac184864d116e 0x1560b78285010a 0x24400c843905d9 0x26c0a5876b0252))) (q (q (w 0xa143958055099e 0x160c4f08309010a 0x88c01c84f10d36 0xbc40f816f02e2) (w 0x5d401882d7005a 0x5944dc8aa680ab 0x10b404a806305da 0x2bc0c48ca703da)) (q (w 0xc041998595011a 0x1fe434784790676 0x154403800709fe 0x9c0b7803909e2) (w 0x1f6c0b8822305aa 0x2074017881f1032 0x5d401882d7005a 0x303c06b8cd0805f))))))) (q (q (q (q (q (q (w 0x5d4016881d005e 0xb601882d705aa 0x14f2017c69717ed 0x34240134031842a) (w 0x15619d84468073 0x1992045c50f0309 0x1444101408d821e 0x2760b88222811f)) (q (w 0x25c2057c17903b5 0x16b439140c7820a 0x15e02b8a2281c7 0xfaa09ac5ad0455) (w 0x193436641478686 0x2ce22080b282ab 0x1820adc1790cf9 0x1534023406186ee))) (q (q (w 0xee01d836a808f 0x69a0b2c2950fe9 0x188430a857104ca 0x616140802682d3) (w 0x9a0d5c283004d 0xb64013419f833e 0x7b6143802683b7 0x9a0fac27d004d)) (q (w 0x1dc013407d80fa 0x1d603a802680ef 0x9a0d2c1a5004d 0x714013420385aa) (w 0x7360e68026838b 0x9a0e5c1cb004d 0x1ec01341a98352 0x7c60f8802680f7)))) (q (q (q (w 0x9a0e4c1c9004d 0x7fc013420785b6 0x816102802683ff 0x752013c201004d) (w 0x75c0da41d583ae 0x6ce0eb81b2836b 0xa220dbc1d7036d 0x75c03f420183ae)) (q (w 0x75e0eb82dc80ff 0x23a10cc91d0ead 0xd3461e84f11206 0xd5a047c3bd069e) (w 0x23c3a74223894a 0x3cc2bc408f8276 0x4ec3a742298946 0x15e411f81b28457))) (q (q (w 0x1672116c62b1252 0xd3457842338396 0xd3c54d423f869e 0x1d3c57984f1069a) (w 0xe9c1d180630942 0x88c65385350832 0xd341de83c30792 0x1f456842458696)) (q (w 0xea4031823e84a3 0x91426c874f0942 0x329c128801d02e6 0xef41a6834b0446) (w 0x15e2111c3c30792 0x7c44da423f8c62 0x77c33a41f18fe2 0x1d3459c87650b42))))) (q (q (q (q (w 0x13cc02a847d0272 0x1cd4298853509ee 0x1d241a081751556 0x11e422f834d06a2) (w 0x1dac1a5834f0986 0x9c431d41398fe2 0x7460389bb1a22 0x6e40db822704a2)) (q (w 0x6241a587490276 0xc2c339876b069a 0x169c09d874c836f 0x86639f82188373) (w 0x9164d4808f0e99 0xd442ed834d0b31 0x91411142518eae 0x2bbc45c8756848b))) (q (q (w 0x1d3c1a581e3099e 0x1cb41734253848a 0xd6c637870b00da 0x293c3b28c5f18c2) (w 0x16fc333853109e2 0x1d341b5803b0322 0x6e44c3813b0942 0x94c3f882450e9e)) (q (w 0x1daa01dc1750446 0x9143a7803b1292 0x33c46ac892a8077 0x55466d8c9501c6) (w 0x5ec3cf86970eae 0x19841ed8611051a 0x4fc15282a90462 0x13a423b80dd0a3a)))) (q (q (q (w 0xd2c3a483410616 0x33d2129c03b0ebe 0x94a12ac1710dda 0x184435b42538956) (w 0x26d212dc2a31a3e 0x12bc1b5426583b6 0x8b43a685a304e3 0xd2c01b876504ca)) (q (w 0x9d2116c30b06a2 0x1aa435189b30b86 0x261c3ae87d501be 0x57e185815f18ea) (w 0x9d413c84db02b9 0x1a8435186ad0de6 0xc467880e501be 0x1bdc12581750616))) (q (q (w 0x11c128876482bb 0x57c11f874d02ba 0x6dc37b81f30496 0x1fc401e890d0eae) (w 0x1d241a08175045a 0x94c3b583510696 0x286a0dbc03b0ebe 0x25cc3b5822d83b6)) (q (w 0x1daa11fc1b70e9e 0xec3af800312d6 0x2ca129c1b70e9e 0x2e7c1d180b3968e) (w 0x1a6421d84b1075a 0x25cc62e876b003a 0x94c3f88037047e 0xec0db874f01d2)))))) (q (q (q (q (q (w 0x2cc03f401d8696 0x81c1d68b9f0746 0xd2c50d843b0962 0x120434c8037003a) (w 0x2d8405f87568077 0x5d400e846505ae 0x2d0a01dc03b0ed6 0x7401d874f05ae)) (q (w 0x14dc0ea81f080ff 0x197c17a82cb043e 0xd3c1e486290d0a 0xa5416b807f0d26) (w 0xdc1a8803b0e9e 0xee00e87f108ca 0x74232820716f5 0x1fe3f8803b0ebe))) (q (q (w 0x2ce01d808f0ebd 0x2cc00286af0ed5 0x1fc401d875f00fe 0xd34452403b803a) (w 0x1fe252811f01fa 0x18c1a5843b0f29 0x74016407f80fe 0x854037407f80fe)) (q (w 0x12037c53507e6 0x742408223011e 0x36203fc07f0ed6 0x862047c04703be) (w 0x16942de8765069a 0xd2c25182290ae6 0x1364003801d06a2 0x1d7c01d80030ed6)))) (q (q (q (w 0x12c12840b380fe 0x2cc3a685a10eca 0xec00380030ed6 0x8ca059c07f0ebe) (w 0x16843b280bf869a 0x1d3c01d83510372 0xd4405f40d98166 0x51e0a383ca817f)) (q (w 0x11b4011802d0241 0xb463741b7803a 0x40db81dd05f2 0x1bec36c8707028e) (w 0x743a483410e3a 0x2d42a680a70166 0x2fc3b280610c9a 0xec03f875f01b2))) (q (q (w 0x210c6388a988003 0x323427e86130ba6 0x193405380010896 0x1d942a6801d0e92) (w 0x1fc3af80d9017e 0x29e25583568003 0x43ab834d0272 0xec31b801d0696)) (q (w 0x2cc3a7807f0ebe 0x29541ca80a68003 0x18dc00e834b0272 0x1fc3af80b30e9e) (w 0x29e3ab82510076 0x32542258c711589 0x153403080b50e3a 0x2fe10b86ef0c9a))))) (q (q (q (q (w 0x1d3c1a584ab04cd 0x1e8c2b240d98166 0x2fc06c876b09f2 0x1cdc08b86f10ed2) (w 0x1d241a0802d19f2 0xec03f875f003a 0x1d34053864d0002 0x4059822a8003)) (q (w 0x7b40bf8a008003 0xf5c1ae407f8106 0x1f3400040a788ce 0xca4107888e817f) (w 0xaea06cc10f0cee 0x1974266413988f2 0x3d40fb412f825e 0x1aa20a3c6210c2a))) (q (q (w 0x125a0dbcd99082a 0xd8452c849d072e 0x15dc1b48a790aee 0x7760d580da8373) (w 0x7c60d581f50449 0xbca0fac4d91539 0x14443fb41f7894e 0x85604881d4840f)) (q (w 0x66a10bc1ef1025 0xa3429382a50052 0xa636986e7060e 0x86607b80f10001) (w 0x34210fc9331749 0xd5410f8b3309ca 0x88e2d3840881a3 0x17fa06cc52301b1)))) (q (q (q (w 0x7342cf422983e2 0x21f45b441cd8716 0x15440d489848457 0x2b61c380ac8353) (w 0xbb2119c1db0c8d 0x8120b0cb3702c2 0x8fe16882cf1096 0xea128c1c50449)) (q (w 0x21d4439829d0392 0x49c04b803a84a7 0x25e0b3816b024a 0x89c0c5827316e5) (w 0x99e07985e48317 0x121a102c1cb0409 0x38a13ac48907ee 0x2cdc189427d87b6))) (q (q (w 0xa060d2819f169a 0x72403a823f03a1 0xb2c11b81fe847f 0x14618d80508507) (w 0x21a458b89671b15 0x19342a689cb0cfe 0x17040ca8566850f 0xa2609d8886832b)) (q (w 0x18120e6c5db0399 0x43214bc5c70356 0x6be2e581af06de 0x5400d80190039) (w 0x143c0e9868d0cb2 0x6400a8000803b 0x24c10a40158036 0x72408886548033)))))))) (q (q (q (q (q (q (q (w 0x1b543ac401b8406 0x10cc00a41118336 0x80c2d4420f841e 0x39c04780d4842b) (w 0x3563828c9301c2 0x41c14181c50735 0xa7e25c8cc68507 0x52088c1110d89)) (q (w 0x1a5c0e982a38d3a 0xab604a801483a7 0x15b2157c5e1097d 0x1e1c0cd41ab8356) (w 0x1374118856306ba 0x4fc07582a91152 0x66e074830b11f2 0x1c0a118c43b0b69))) (q (q (w 0x11c1e042b1807e 0x2aac2938111138e 0x1c0c328828d097a 0x92c15880df01ca) (w 0x1bdc48681f30062 0x1f4c24086730616 0x4fa018c7ff02ea 0x149a158c03f01c6)) (q (w 0x39438186510222 0x1bcc13c841d0562 0x26ec19c824b0052 0xa6185817503e6) (w 0x66c3fe80310ff1 0xc5c275801c8063 0x5bc18586970672 0x10ec34b802f1716)))) (q (q (q (w 0x208200ec031094a 0x2a42018c041078e 0x11c0ae404186d2 0x5d448681f30052) (w 0x1f4c3ff86730ff2 0x740cd87f70ffa 0xa946a68702803b 0x6ac5164111807e)) (q (w 0x145c194869703a6 0xdf4616401d803a 0x8520d5c54d008e 0x3544364215803a) (w 0xfcc02687350142 0x67c0ee404d95e6 0x46c03180fd02ca 0x1f6206ac2030242))) (q (q (w 0x201c0ba84d9009a 0x854405880d0fae 0x40a026c0070ce6 0x15dc2ba83530c4a) (w 0x5f2081c5bd0946 0x50c00a4165899e 0x2e8c25284eb09c6 0xa0a0a1c50f0d2e)) (q (w 0x5f6101829501e6 0x12ec00a85e10471 0x145c53086a50b62 0x7402686970876) (w 0x252c1a982f0809b 0xc844ee888c83bb 0x3740d382b3033e 0x1bc1f983010142))))) (q (q (q (q (w 0x29a45798a6509e2 0x5f444384d91732 0x7414a8203005a 0x22c09e406f809a) (w 0x1a5c0798297135e 0xb8c2d088090876 0x13410a806f0006 0x2954065404d803a)) (q (w 0x145c34b85b10d4a 0xeac2fc868a80df 0x6941ba85cf01b6 0x163c4fd816900c6) (w 0x6ec0e2811f0002 0xb2c07e810b020a 0x18dc259832910ea 0x3742a68203052a))) (q (q (w 0xb43fd85a101aa 0x10ec037408b82fa 0x1ff410a817d0116 0x40a00ec01d009a) (w 0x72c600404d8602 0x2f2037c01d0bb6 0x22e0bc8085030a 0xa5410181cb1361)) (q (w 0x3560cd801d0197 0x57451f81011a59 0xc2c19c81f3062e 0x1fec1ba8175121a) (w 0x72c3a289450b36 0x176c3fc87d30ffe 0x35403787f7003a 0x2b7c0f8890480df)))) (q (q (q (w 0x176c28b831510e2 0x7403786970dfe 0x75200ec01d0196 0x194442e406f8126) (w 0x189c0f440d5860e 0x2bd4087862110e6 0x3d450182ba81b7 0x128c18481f88207)) (q (w 0x6c403c8040827b 0x1be03781628083 0x9120b1c7a11029 0x17c2f4890b035e) (w 0x6ec479405f92a2 0x254402f8c97102a 0x95c0c5811080bf 0x49402f881703ae))) (q (q (w 0xcfc0b78167041e 0xc2c18b86730c6e 0x43c291801d1032 0x2adc40b405f92e6) (w 0x148c087805f0b4a 0x205202fc973003a 0x3a42d388a3091a 0x25cc02f8807000e)) (q (w 0x1b6c1ff405f803a 0xfcc3818569049e 0x2bcc2aa830d0ac2 0x26ec0ba8aa914ca) (w 0x2aac5cc80a30852 0x4c409e416989b2 0x91c0ea84bb00b2 0x1c0c291810f1b22)))))) (q (q (q (q (q (w 0x1ad4214830d060a 0x28c14a802d067e 0x7418b86730902 0x1c0b4417d80be) (w 0xa820b4c01d0ce6 0x91c25d821d06a6 0x2e04405882b0e06 0x61600e85a50ce6)) (q (w 0x87438f85610411 0x61435a8aa918ea 0xc3418281690b4e 0x740be802d067e) (w 0x35c40a416980be 0xb920bec5a7102e 0x75421f86b902f2 0x7ac0368ab70efe))) (q (q (w 0x61610d81bb0a46 0x12ea0bec5a502f9 0x43c6c88247030a 0x5f400388070e06) (w 0xb419f830d060a 0x17c0b48819052a 0x38a02fc01d0ce6 0x195c619416987b2)) (q (w 0x1a940e9418589b2 0x1a5c18b85170317 0xc2c016405f80be 0x17e02f833d066e) (w 0x3540fa81691865 0x137415840d58616 0x155406a825711f2 0x7402f827304de)))) (q (q (q (w 0x297404880b281ab 0x160c0bc89e105da 0x15841734091887e 0x1cc43aa81850666) (w 0x136455586ef0d4e 0x9b429180908167 0x9cc05980918efe 0x7413b855504de)) (q (w 0x1c05180d500be 0x5a6003842881ab 0xba40c2c4610551 0x205418581d90322) (w 0x24613b80908337 0x5a40cd805f003a 0x10a206ac0d5003a 0x9bc13980b30aaa))) (q (q (w 0x28c06a880704ee 0x35602f801d000e 0x9dc13782730165 0x169c40b882b0337) (w 0x17c00e80d50b4a 0x2cc2aa816881ab 0x28c13b826f04e6 0x2ce00e805f000e)) (q (w 0x1ea20b1c55502c5 0xc2c0c882e9030a 0x17c0b188150122 0x2cc40380d5003a) (w 0xf1c06b4091800e 0x208c0cd40b381aa 0x17c04885a70166 0x10dc0be40b3803a))))) (q (q (q (q (w 0x7404881e10166 0x2ce0a1809180be 0x321c26782af0029 0x110434b826d17e2) (w 0x2cc0a9831102fe 0x17c00e82770c6e 0x17e04885170122 0xa741638a5d10f9)) (q (w 0x43c57a887302f2 0xde4136877b087e 0x18dc18581d7121a 0x24602f8175003a) (w 0x1b1c06081bf0d91 0x3174036893103d6 0x6b44d740b384ee 0x43c4f08179041e))) (q (q (w 0x17c3e980b30ef6 0x24400e8481000a 0x17c3fe87f90652 0x24602f867315d6) (w 0x24bc059c26f02bd 0xc2c060c1751376 0x1fdc3e987ff01ab 0x17c00e80910ff2)) (q (w 0x152c17b87fa8287 0x91c4b381df0976 0x58e039800082bf 0x10fc195817714ba) (w 0x1dec0b4c26d02f2 0x1c0c1828379067e 0x50c004892f02be 0x1fe43fe87ff0ce6)))) (q (q (q (w 0xcf20afc05f003a 0x1dec0a1800902d2 0x743fc815f12f6 0x3474543415f80be) (w 0x31d4638855d0d5a 0x21542698aed0772 0x50c00485310a66 0x1f4c3ff815f09e2)) (q (w 0x17c3fb87fd0ff2 0x36a004c01d0122 0x18dc19c831703ae 0x5d400e80090616) (w 0x1fdc35a805f0ff2 0x17c00e87f90012 0x36e0c8825a8123 0x1ffc0f980b31219))) (q (q (w 0x7404880b38fa6 0x17c3fc817500be 0x51c54f81a08123 0x187c02a80c70002) (w 0x25bc6af8a3f0c2a 0x176c04882950652 0x72048c05f0012 0x1fdc0ba805f0166)) (q (w 0x17c04887f90a46 0x31e35a801c8167 0x9dc62e86f51515 0x56c2f58a8e8287) (w 0x31d463881430ef6 0x31c1948d5f00aa 0xb43fd8531099e 0x13c405980d7052a))))))) (q (q (q (q (q (q (w 0x1fe400e87d30122 0x2602f80090bb6 0x24634b83290315 0x2600485170012) (w 0x1f4c3ff80d501ad 0x169c3fd87a10fee 0x7400485a50ffa 0x1fb400a40b380be)) (q (w 0x31e2ed86970dfe 0xe0c06380b30ff1 0x169c3fe87fb0e7e 0x17c00e80090b4a) (w 0x7648481b28013 0x34443e889f0701 0x12541aa84a1043e 0x17e00484510942))) (q (q (w 0x2ce10581351049 0x2ea02fc52300bd 0x31e0bc8c09055a 0x10b400a40d183da) (w 0x3560f68c09018e 0x2541768521189d 0x50e0bc810f085a 0x51e63f82bf01c5)) (q (w 0xb44113829b04a1 0x5e406a415b859a 0x315c068878881ab 0x1f3401d40d195ae) (w 0x133c2508ba514da 0xee26c880308a2 0x2bd20afc1db136d 0x5a60ed8b610c36)))) (q (q (q (w 0x56e18b815b1071 0x8cc087861b07bd 0xee01d84a903b6 0x2cdc112829b0599) (w 0x1724455822882ff 0xc9418f8b370862 0x2f3448b82cd002a 0x43c30c861b0932)) (q (w 0x12a401b81db0466 0x1f3411541858ce6 0x200c2508ba514f2 0x2c0c28d80148317) (w 0x114405281e306be 0x358c24941a18952 0x1aac34986150c92 0xe620d3c4a90a46))) (q (q (w 0xa4c00e41af8c9a 0x1fec1b089af0b8a 0x148400a8431035e 0x243200ec7d309e2) (w 0xe04580877b04ee 0x2214655849b0002 0x20140878917003a 0x12a40d080f9034e)) (q (w 0x136c269818b02ea 0x76267803b09b2 0xee40a85210841 0x120401d86b308dd) (w 0x78c56480dd1132 0xb7a01dc30b014a 0x10d436040a58d32 0x7dc34c80a5002a))))) (q (q (q (q (w 0x3e63fc84a7014b 0x57c07c403b8076 0xee00e84cf0076 0x32ac14e8161157d) (w 0x2bc59081d50002 0x5e400a80871602 0x43c48b843f0286 0x95c62e877f006e)) (q (w 0x50e0c280f98952 0x3e40a18169103d 0x29201dc01d0076 0xee01d84a7099e) (w 0x296267817b0461 0x7601d801d103a 0xb3a017c43b005d 0x139400a403b8392))) (q (q (w 0x87c00040f989da 0x11443e68a6d1606 0x25cc40141438942 0x520afc81d0286) (w 0x58625288630522 0x20ea0b4c8f91005 0x127c274802f116e 0x5a4185815f003a)) (q (w 0x13141c0402f803a 0xa1428f415f853a 0xc601887fc82d3 0x270c175889f02bd) (w 0x154c53680b10002 0xdc09d84510c5a 0x18643df40b18952 0x22e4402415f97c6)))) (q (q (q (w 0x1fe20c2c0b112e6 0x2c40af818b91f2 0x69c017801d030a 0x640b5401d805e) (w 0x185423f4019858a 0x2ae21d80aa805f 0x1fa058c17314f9 0x13e0828011009e)) (q (w 0x147a0afc1910561 0x72c5d541738a16 0x206c0128466830b 0x1114074869f0236) (w 0x9647c84dd0772 0x8ec1ac810d104d 0x52c2338d170482 0x16341d081250526))) (q (q (w 0x2141428d770e56 0x3a407e881b0a3e 0x150426e83b9088a 0x5c43c488f9099e) (w 0x5ec13d8803004a 0x13e440e843b09e2 0x7440884fd09fe 0x59a086c7ef1066)) (q (w 0x1fc0948b370022 0x5c43c480d10116 0x47403184fd004a 0x200c07484ff021a) (w 0x10ec278817b04f6 0x7440884f9103a 0x1a8a094c7ef1066 0x4a4033806b1a0e)))))) (q (q (q (q (q (w 0x23e43a1810d023a 0x5ec13d880301d2 0x13e427f881d0876 0x13c440888330fde) (w 0x332086c01d0616 0x1ae2066c0690d46 0x1e240bc858d124e 0x3f408080ff019a)) (q (w 0x1fbc3e681210236 0x2b5c0ba84f11066 0x20ec4b988031a9e 0x33600e8811021a) (w 0x4761dc84db14e9 0x20cc3f7811f1036 0x13dc27981750616 0x200c09d88271022))) (q (q (w 0x334072801d12e6 0x19469e811c8253 0x1e2447b80c680cb 0x334094806300ca) (w 0x4ec6a7882715ae 0x13cc27b89731006 0x204441987ef02ea 0x43441d801d0616)) (q (w 0x20ec2788090818f 0x31e063881d021a 0x33621f81ed0b19 0x1fbc41d84110ded) (w 0x5d408d81011066 0x209c00e88110616 0x4364b988030276 0x46c07f803f1595)))) (q (q (q (w 0x454034830b02ea 0x3443f788331242 0x74408810d1a9e 0x25cc401813b104e) (w 0xa6c35c858c822b 0x75c62e88750f12 0x4346a78ad7022a 0x46c40180fd0f9a)) (q (w 0x952086c17512e6 0xc2c03481158d52 0x344045817280d3 0x1dba08ec7890876) (w 0x1a8c0ea86eb044e 0x75c03582d1016e 0x1a43c489b9023a 0x3f4080812100c6))) (q (q (w 0x20cc3f7811b19de 0x5ec00e88110876 0xc6c18b810d103a 0x20ec18583390632) (w 0x315c027811c80d3 0xe4c05f404f8f12 0xa4c33c8d16817f 0x35dc2c6872b0742)) (q (w 0x147c2a08085050a 0x200c47c84cf0876 0x75c0bd80b7017e 0x1a40b88789009e) (w 0x20ec086881d018e 0x309c2e28662823b 0x23e4267811d0dc2 0xc2c05b80bf1006))))) (q (q (q (q (w 0x75c3c4817b0876 0x20740348171009e 0x2114401404f821a 0x13c07e810b017e) (w 0x74408810d103a 0x145c048404f818e 0x13c086881d00d3 0xe601c882e809f)) (q (w 0xe4048cb8d0915 0x14f406f80e51066 0x74408883b10aa 0xe602780c702ea) (w 0x1e2401c81010229 0x39441987ef019a 0x20ec18587cd01be 0x3a4401801d1022))) (q (q (w 0x31d43544039809e 0x1bdc01c81171072 0x20cc3f781750c9a 0x4ec41380df01ca) (w 0x20ec02780e91006 0x9ea01cc01d1022 0x10ec09b817b0dc2 0x200c06e8039103a)) (q (w 0x20ba01cc04f01d2 0xdd41bb88af1672 0xfbc3f0848b06be 0x2dc032811e816f) (w 0x20cc3f78531099e 0x5d4063853d01ba 0x4ec413801d1022 0x200c6a780d10616)))) (q (q (q (w 0x19601c804f01d2 0x1f841f788550771 0xee205bc8330fde 0x206c05b83cf18b2) (w 0x20cc3f780d100ca 0x5d4063853d01ca 0x200c6a7801d1022 0x19601c804f01d2)) (q (w 0xa140bf8c910379 0x5e43e6858d04fe 0xe46a78ad701ba 0x19429884cf03ae) (w 0x31c02780e91006 0xbf43c440b782ea 0x1961858065016e 0x251446c8c790b35))) (q (q (w 0x92205bc5db0396 0x19440e813713fe 0x37407488030072 0xc9469c4039809e) (w 0xa642f98976809f 0x1ec03a800080cb 0x2fe085800080eb 0x2012063c5930029)) (q (w 0x108c4034045808a 0xc60188816819b 0x94c068c1050001 0x2fa086c2530216) (w 0x24b40ad4115820a 0x136c269871d0672 0x19340ba85b90616 0x35208ec30b116e))))))))) (q (q (q (q (q (q (q (q (w 0x5e403b8083113a 0x10c3af82550efa 0x134c38e83b91a7a 0x16e43e6830b09b6) (w 0x76c08e80dd0c9a 0xe401b880b0fee 0x22dc00e87d7101a 0x1a6443740778616)) (q (w 0x1dc08ec8070107 0x1de00e87f70072 0x1fdc03b8d671025 0x202203bc039003a) (w 0x743fb81298276 0x29740b180ba8297 0x168c20940bb82f2 0x1fdc01b880b0296))) (q (q (w 0x7401c830b00ee 0x7401c87f7023a 0xe411680cc80ef 0x47603b845f003a) (w 0x1a6447188991011 0x3a408e830b019a 0xe400e807708be 0x39406f809080ef)) (q (w 0xb3407e811b0123 0x1bdc29e8855062e 0x4760ba87ff09f2 0x541ca8363074d) (w 0x355c04f801300f6 0xdc14c8329021a 0x474402814b83b6 0x18b43fe84b10ff2)))) (q (q (q (w 0x76c32486430c36 0xe403b8037003a 0x20644cb8024823b 0x117c01b80310fb6) (w 0x135401c8973088a 0x286c03b811d11f2 0x207a0b1c03903b6 0x25cc00e814b8296)) (q (w 0x286c0b18039023a 0x9720b1c03903b6 0x1f40f689b9084e 0x5bc01b809d087e) (w 0xe40ed86731436 0x286c0a5416382c6 0x4744b981db02c6 0xc208ec039003a))) (q (q (w 0x2e6a0a5c03704ca 0x262426d853d0122 0x99401c409189f2 0xa7400f800082c7) (w 0x8fc0ad82cd0d52 0x24407e80ff0202 0xc5c0b187ff0fa6 0x1dc0ed89730dee)) (q (w 0xe408e86990296 0x13540308024803f 0x206413287f90316 0x1a640a5801f0fb6) (w 0x7e03b8039023a 0x22c4dc8b4d02fd 0x7b421f807d14ba 0x7c0b78175013a))))) (q (q (q (q (w 0xe40ed811d0d32 0x25cc1328804803f 0x1a4c34c801f103e 0x20a200fc039023a) (w 0x10c00040258276 0x133c41c8ba50d52 0x14c419c81170f9a 0x5d427c82a7130e)) (q (w 0x644185864d102e 0x4ec4ce88210d32 0xdc3f1882b095e 0x10e03b8039003e) (w 0x22e07f81010055 0x24208ec1550fa9 0x10c00f81750116 0x13e45d98ac100ee))) (q (q (w 0x20c40a408b80ee 0xc2c13840838276 0x20c00f80918b46 0x10e01c808b0086) (w 0x35543e987ff0055 0x5d40218af318ea 0xae03b801f09f2 0x12c447186c108f5)) (q (w 0xdc3fc843b0d32 0xac02186730072 0x12c40bd822e8107 0xdc01887830117) (w 0x133c62e80430072 0x20c074830b1316 0x13fc2d54031803e 0xc2c0c782a88087)))) (q (q (q (w 0x135426e86448297 0x52c074830b1316 0xc2c32680431132 0x20c018801f01d2) (w 0x22c3c2403180ee 0x262c26780311032 0xac00f803918ba 0xae041830b01d2)) (q (w 0xa141ca83310365 0x1c0405789af06c2 0xca404f8299002a 0x1a4c00f8037003a) (w 0x1ff200ec43f0072 0xc601b88311ace 0x7c40280910049 0x9601c802b0062))) (q (q (w 0x10e2d18c751a3d 0x20e01c8d670049 0x8d430e85190401 0x1c044d78a0d0b8a) (w 0x10c400f862b003a 0xa64194809f002a 0x1fea00ec0390d26 0x541e7801d0086)) (q (w 0xc41948299013e 0xe401286930056 0x1dc00f81750616 0x12c435e40258106) (w 0x20143fc86930063 0xac01c80250106 0x1a644718828804b 0xe400f881f1132)))))) (q (q (q (q (q (w 0x25cc18580e90056 0x7440a402b804a 0x3a400f80311132 0x1a4c01289730616) (w 0xe5200ec0390056 0xaa200fc3a31aa2 0x162a012c85103fa 0xb2a015c5890066)) (q (w 0x33cc3ad4031838a 0xce41285c307b6 0xe6418805f1015 0x2062021c187138d) (w 0x2d3203bc5af0592 0x45c5d588150352 0x1fe441c81cb044e 0x1a0401e8cf3102e))) (q (q (w 0xc2c45b83db0232 0x207a041c64d167a 0xb8a045c80700be 0x24600e88310156) (w 0x34c26980430165 0x10e1468527104a 0x27e406805f106d 0x2be3eb805f0fe5)) (q (w 0x2ce18782ef0441 0x52e414805f1011 0x1f4a06ac07d01a9 0x270c5c78075015a) (w 0x1f8c02d87d7070e 0x60a02dc01d0c6e 0x2da0adcbaf0bce 0x2b9c0e680f90432)))) (q (q (q (w 0x2cdc55f40b78396 0x2b403d8a6282c7 0x6aa03dc7090942 0xdf2056c54d156a) (w 0x1c640158c2d0ba2 0xae37386dd0dde 0x46401e8bb300b5 0x33405b881280b7)) (q (w 0x17c03d8804819b 0x14a401c8973019a 0x201202fc05b003a 0x2c43c1407b8012) (w 0xa40ae80d50202 0x1ec3f188311a9e 0xc2c4dd811912d6 0x2c600e817503e6))) (q (q (w 0x72c3e68075004d 0x56c6a78014819b 0x62406680b082bb 0x92c13687030a4e) (w 0x1bdc08c89bb03e6 0x25ac03d830b02ea 0x16e00e805b00be 0xf45e581430fad)) (q (w 0x2ad4021405f8232 0x2f240a585a10a9a 0x37c26d81890b7a 0xfc0698527104a) (w 0x10e00e807b015e 0x1b7401485a10159 0x10c37786e70e32 0x26ec0f9824b00be))))) (q (q (q (q (w 0x5d44b986f70232 0x10e00e805b0616 0x14a45d980770079 0x2c626d8d7a815b) (w 0x33627b8aed0a65 0x206c3068aa5023d 0x2c45c68d3d170e 0x37c07284db09a6)) (q (w 0x16840144167819a 0x7408c817502ce 0xd1c1a486128053 0xfc06986510052) (w 0x7cc1258703051a 0x5d437b81191376 0x16c02180ad0616 0xfec06780148053))) (q (q (w 0x12ac09b8cdf005e 0xdfa017c17b09d2 0x112c68d84850202 0xba021c3b309fa) (w 0x3440c2405b81ba 0x89c03e80a900fe 0x33cc12a88390ef6 0x16c5e587fd0d02)) (q (w 0x22dc0f783db0232 0x1f600e80030616 0x1c6c39e804309bd 0x1f401f80b30de2) (w 0xf6c0aa81190006 0x7418588b703de 0x1f607480828087 0x32543088cdb1255)))) (q (q (q (w 0xc6403e80b3054a 0x193408c87db0d02 0x22dc0f783db02aa 0x242021c0430616) (w 0x3c403a80011426 0x1ec255802f01ee 0x1f600e84810006 0x2203fc0d50139)) (q (w 0x1f440b881f016e 0x10e014801d0086 0x12d412a80d50ef5 0x16c5e5856b19e6) (w 0x7bc1ed80610232 0x74001830b116e 0x13f46ac800a80fb 0x34616400b876e))) (q (q (w 0x1684005888b171a 0x183c14781970dba 0xa9415486e701c6 0x14408c803f0166) (w 0x22dc0f783db00c2 0x1dfa005c01d0616 0x33cc25a825501aa 0x3a403e87db0ad6)) (q (w 0x7bc03083db0016 0x2e08c830b116e 0xc006c05b00f5 0x13c4097403f803a) (w 0x9c242801503e2 0x7242388375070a 0x446189cd0756 0xe4c078843b00ea))))))) (q (q (q (q (q (q (w 0x18440c4802f0956 0x147415282a9099e 0xc2c001807b007e 0xf6c04c4027803a) (w 0xa344128d3d053e 0x274565808f008e 0x39406f8d4f01aa 0x117c08c87db0616)) (q (w 0x4ec40a854d032a 0x15fc40f80090512 0xa4021800b004e 0x353c03f403f803a) (w 0x65401f81110672 0x4ec14488150a9a 0x2c013881f0012 0x7408c80430afe))) (q (q (w 0x582005c30b0052 0x12940bd810f17de 0x16c013c7f7040e 0x1fe201fc00b01d2) (w 0xfc021c8070286 0xfe005802901d2 0x1d421d88c3018d 0xbc0bd80f119be)) (q (w 0x9203ec4ab09d2 0x22a4154856302aa 0x3ac05980a3027e 0x1f401340258616) (w 0x10c01f800b004a 0xfc0058029004a 0x25240558812804b 0x204c052851c80fb)))) (q (q (q (w 0x94045807d0012 0x74014800b007e 0x7411181288017 0x9600584ab1292) (w 0x2cc154815502bd 0xc2c074851d09ba 0x2c01280270053 0x17c0a18806804b)) (q (w 0xfc01487f8807f 0x28c5e5803c8053 0x94005803f0052 0xa6111801c804b) (w 0xac201ec30b0239 0x5541ed805b0166 0xa418588b7167a 0xf2014c4ab0c9a))) (q (q (w 0x15aa01ec9950166 0x44c3088d1b19b6 0xcc01fc335028e 0x5541ed803d19e6) (w 0x193418588b7167a 0xc3ff8bcb0a52 0xfa014c029003a 0x55401983db19e6)) (q (w 0x193418588b7167a 0x2c01480248067 0xf603b803c8053 0x2b407480770065) (w 0x940148bd1007a 0x1a243be40258016 0x10ec4a484ab1026 0x1e2c0b2851c8053))))) (q (q (q (q (w 0x3174014800904c2 0x3a40064029803a 0x2c014801d004a 0x7cc17d400d804a) (w 0xc2c0ba86f71376 0x4ec0a581910a4e 0x2012014c01d013e 0x74014800902a2)) (q (w 0x2c00e800d0116 0x12ac111400d804a 0xa600e800300f6 0xa409d80ab1051) (w 0xa600e800300f6 0x7ec17483db01b5 0x94014800c8067 0x169c01940298016))) (q (q (w 0x302019c30b003a 0x4ec18588150fbe 0xa4006800b0066 0x112005c11908be) (w 0xa4005801d0012 0x662005c025001a 0x97c2f6400d853a 0x9618b83e6803b)) (q (w 0x90a014c3d50269 0x177400a40338016 0x74411b826a807b 0x2c0e4820303fe) (w 0xa540e78d52807f 0x9f40f740458016 0x13448e405b916e 0xa2026c00b03ba)))) (q (q (q (w 0x2b4c298853509ea 0x2c0bc81768053 0x1f631181b880bf 0xbdc19083230545) (w 0x1fe00584a3141a 0x102041c5c712b1 0x1e400040418016 0x2c184407380e6)) (q (w 0x23e00582b880f3 0xc4a048c00b0579 0x2c15b40998016 0x27e00582ba813b) (w 0xe7a052c00b0565 0x2c19d40a98016 0x2ce00580fa815b 0x11e205bc00b08c9))) (q (q (w 0x2c25140c18016 0x33e0058294818f 0x6b2068c00b0339 0x2c0d840d38016) (w 0x36e00582aa81ab 0xa2a06fc00b0a6d 0x2c2a440e38016 0x3a6005839a81cb)) (q (w 0x2e2075c00b0a9d 0x2c2ab40b98016 0x3de005857081e3 0x160a07dc00b0af5) (w 0x2c37441118016 0x4660058a8a8227 0x1208ec00b089d 0x2c2cb40058016)))))) (q (q (q (q (q (w 0x4be00585a88253 0x173209ac00b0b6d 0x2c2f541378016 0x50e00581c2827f) (w 0x18e20a3c00b0975 0x2c31e414b8016 0x35e00580d682a3 0x152084c00b0211)) (q (w 0x2c07740558016 0x55600582d681df 0x26a07ac00b01e9 0x2c079409b8016) (w 0x57e00581a481e7 0xb20b0c00b0425 0x2c101402d8016 0x59e005819e82cb))) (q (q (w 0x99a083c00b020d 0x2c140416f8016 0x4e6005813882e3 0x5f200dc00b0035) (w 0x2c09e41738016 0x40e0058102827b 0x842005c00b0195 0x210c5088305061a)) (q (w 0x3d400040cb9192 0x34c2e3807c82ef 0x50a03ec52f00fe 0x38436d86ad037e) (w 0x354000407f81ce 0x58400040e7813e 0x1ee03d88028287 0x204a0bec08b1039)))) (q (q (q (w 0x2f20c1c8110012 0x2042c08500e6 0x5bc067813701de 0x41c079803f02ca) (w 0xa6014891c817b 0x16e449786f10162 0x19343e985550ff2 0x4ec3fe873719f2)) (q (w 0x3ce05e802d01ae 0x1ec24080a3004e 0x55466040278276 0x2013c027020f) (w 0x14445f686831956 0xa20b7ca0f021e 0xa65cc864d09b2 0x1aa40db8449014d))) (q (q (w 0x5cc63080a79b32 0x35c2aa87db102e 0x2b8c5794185817a 0x3440c28b990ac2) (w 0x1bbc36a870b1552 0x24bc39b8cf90dd6 0x1204051802d0aaa 0x29a0c2c0bd004e)) (q (w 0x5040c240a78aaa 0x1fc2c284b6830b 0x15a40708a450e06 0xfcc050886d147a) (w 0x1f64579819b1556 0x28c2aa84d90ac2 0x120401c85a5015e 0x35c0138185125e))))) (q (q (q (q (w 0x4f201cc02d017a 0x5040be407f81ba 0xe60c284810072 0x1e244f080d30105) (w 0xe405e826d04ee 0x22dc2788301067a 0x9c26c802d0a62 0x62041c039103a)) (q (w 0x14c427880a182f2 0x2f401682770f12 0x20c18b82cd157e 0x9c26c810f019e) (w 0x2be01c881d01ae 0x79c0f5802301a1 0x3860c4804c8047 0x79403680a10f11))) (q (q (w 0xb3405780bd01c2 0x136455f81bb021e 0xc5c06b8027103a 0x1b7c06780390106) (w 0xe4013802d103a 0x9c252816e804f 0x36442918018804f 0x1e240bc812f0652)) (q (w 0x2f406b80cf04ee 0x28f401c80271076 0x4f2041c039103a 0x7540a380590262) (w 0x16605e80d7019e 0x5b406a8133013d 0x1c413180010262 0x31c06c811100b2)))) (q (q (q (w 0x148c0678d91021e 0x4bc6c885230142 0x35c0678083062e 0xe4013883b017a) (w 0x1fe067807e80e3 0x20ec038869700f9 0x27a013c039004e 0x2cda01cc0d501ea)) (q (w 0x9a038c0e3026a 0x70441d4027820e 0x1ec05e80d71062 0x1ffc079407d8276) (w 0x2dd440940838276 0x318405340a182aa 0x1bbc36a870b01a2 0x2aa449787370dd6))) (q (q (w 0x20440c185a519f2 0x4ec3fb802d0aaa 0x35c40587d70146 0x1c2053c0bd004e) (w 0x354026407182aa 0x201c26c8071011a 0x55405084030d32 0x9c09d87f7014e)) (q (w 0x171c08a851e809b 0x2a8427885cf0bfe 0xcb43bd88431422 0x10ec05e826d04ee) (w 0x155401140a18276 0x1540734023817a 0x31c00682d30216 0xc5c01181bb019e)))))))) (q (q (q (q (q (q (w 0xc0436a80a1067a 0x1cdc497805b0dd6 0x1ec2d28cf90106 0x15543ff87fd1006) (w 0x2f406b802d0276 0x24bc01481728047 0x2f40168555000e 0x2072014c04d0046)) (q (w 0x13401180290096 0x12e0bd80968053 0xd8427580530285 0x3172029c17b019e) (w 0x64025815300fe 0x35c09d80530dc2 0x33c169817b004e 0x31c01c4019817a))) (q (q (w 0xa142c64039819e 0x4f45d880ef0f12 0x2f40678317166e 0x6601c801880a7) (w 0x26bc13186e102d5 0xb4c00c80db01d2 0x6621d817b019e 0xe40a9830105f9)) (q (w 0x6400880f50082 0x2f409d843b00a6 0x28343704019804e 0x4d4008804b19c2) (w 0x10ec00c8053026e 0xa400180cf018e 0x2b5a00cc023009a 0x5b2011c32900ca)))) (q (q (q (w 0x17fc09285c50e1a 0x11412c82630002 0xb4c09d80090bc6 0x1c32014c329019e) (w 0x51c02c80d3135e 0x33c169813b0012 0x17458740398652 0x114014804182a2)) (q (w 0x8c19480d70072 0x42014c13b0012 0x8c014810b0082 0x9c259832901ae) (w 0x4ec00c807d0012 0x6403e8069009a 0x4dc0004019809a 0x33c038810b020a))) (q (q (w 0x29200cc01902aa 0xce40b3830100aa 0x3ec166817f062e 0x43c00281650036) (w 0x9e00c802d019e 0x2cc014c15f011d 0x5e402740398182 0x1f34094877d00ea)) (q (w 0x2343268ad30092 0x1f5c00281650072 0x33c33980270fee 0x10c00c802d0146) (w 0x40488b36804f 0x33c0878111059a 0x1400dc01b02ca 0x58a021c0190083))))) (q (q (q (q (w 0x89c139818d1466 0x29242334045819e 0x1a8c08d84490192 0x7ac0f380671b32) (w 0x16f421f86008097 0x9dc196877f03de 0xb4c0dd804b04da 0x2c5c34d83170b9e)) (q (w 0x1bbc375864d1086 0x33c561810f008a 0x2aa40b987db102a 0x64339802d19f2) (w 0x5e404289e0809b 0x9b413b877f087e 0x94025404f8222 0x1bbc375804f067a))) (q (q (w 0x43c022864d0e6e 0x28c067804d09e2 0x2aa40b987db102a 0x10c016801b19f2) (w 0x2072012c019004e 0x9600c80250082 0x29945698049150d 0xb4523864d1092)) (q (w 0x1f5c404880d100e 0x9600c8027004a 0x38a013c0ef02ed 0x2e40b3808d166e) (w 0xc94165404181be 0x33c02080e9038a 0x106002802503b6 0x2b52021c1550049)))) (q (q (q (w 0x2dc5bd404584ee 0x201a012c0250086 0x9600c80250082 0x1060b281c518a1) (w 0x7244b240438252 0x134c543404b82ca 0x2b4c3cd85330092 0x5d40078bd100ee)) (q (w 0x3e326802509f2 0x10a024c4af0211 0x33c0b28039169a 0x112c4264043801e) (w 0x44c0c986f50c26 0x263408d404d8d52 0x18402680ff089a 0x31d40b987db0a9a))) (q (q (w 0x45c67c86eb0dde 0x1cdc40c88150c9a 0x64012800f005a 0x31ac13a837e809f) (w 0x14e63a80ff089a 0x1aa402ac0330345 0x1c6402784c100a6 0x5cc67c8c750dde)) (q (w 0x45c01687370086 0x117c40c87db102a 0x64012800f0c9a 0x6ec54a88428087) (w 0x3f407182cf062e 0x2072027c155019e 0x10e00780430092 0x3f44be8a371421)))))) (q (q (q (w 0x72c16582cf062e 0x1c0b9888702ca 0x33c01280430ff2 0x9a024c019001e) (w 0x5c407580df007e 0x3c024881d02aa 0x2cdc12680e8807f 0x1dfc07b809d087e)) (q (w 0x47c08d806d01ba 0x33c027884509e2 0xb42a68155016e 0x168c01280430ff2) (w 0x207401b8817007e 0x6400788150092 0x10ec23780c4801f 0x64404800f094a))) (q (q (w 0xbe056802e804b 0x4a43e680bf0081 0x1fea01cc0cf0072 0x940078003005e) (w 0x55450d40258032 0x94413800f007f 0x4ac00740258032 0x6da021c00f0876)) (w 0x2124023828709aa 0x144023802a8093 0x193408b87370a9a 0x57))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,123703179010133),(2,125350835830825),(3,66527433515093),(4,17114497145),(5,17114652712),(6,12752044179),(7,1835135),(8,136349576364152),(10,14631420108),(12,229),(13,1761320),(14,1144045712428351665),(15,8486475169087610273988),(16,2147663877),(17,140204377251960),(18,1040484),(19,1220742),(20,9002839868168165433384),(21,2576165633193640812349123945889824),(22,33),(23,1843413),(24,855785096216961064),(25,257516918048725890598200033286),(26,990895282853200005),(27,2040039),(28,14295695400),(29,828760198038478888),(30,131407143452876),(31,2040033),(32,11745280040),(33,1761407),(34,57177356419089),(36,36995676456972866781904271254210214005045786312708),(37,12751790120),(38,303093244386799333505872476227303881678736919965614086),(40,8523669551),(41,12027736551052126978067),(42,2109578592655162495786501986631685),(43,125356137914468),(47,140201692373128),(48,69825901289551),(52,2089185),(55,4665424676533369262663500282511401),(57,9799082121),(60,1548461),(61,136353669955668),(64,15906668685),(69,1008875593884500054),(70,10134519894),(72,12349448325),(76,12752191638),(77,990895282853126277),(79,1098981675118133396),(82,103366442385556),(84,103364831633548),(85,17114603733),(86,1745045),(88,15053020599040051101762),(90,549505681905721421),(91,2040053),(92,16711647365),(93,936845489315389582),(96,2007253),(101,4685950432362250092590),(102,3837386691425358962720),(103,179),(111,16711647396),(114,134152767848596),(116,1548462),(117,16711450772),(118,468430990793367584),(120,2097401),(124,14832804046),(129,9003002003254322397317),(134,1148519068908585000),(137,218256950845458),(139,8188108845),(140,3099350253504691224580),(142,3099350254604404178948),(145,1143994579432841342),(148,117110337847470),(150,14563614787),(156,959370086669648020),(159,17114210449),(160,1843415),(162,5030594717594445920247897218228344),(163,17114185900),(165,134153036562579),(166,1004423675800354956),(170,2039993),(172,53332421566496),(173,140203236384958),(174,1148544912868343998),(175,11074052136),(176,120958896832659),(178,1515560),(179,11611185192),(180,122057670181009),(185,1008872844031688745),(190,1117015861346697302),(192,139649050722388),(193,1117010369560166486),(218,1026915284114505769),(226,11745419304),(227,5030587289954210077348663483547768),(229,15503515688),(237,16711622696),(239,468430992873742368),(247,8523710524),(258,1040432680804614184),(262,1098998720098902164),(267,1144031960344739900),(274,12483674284),(287,101165137190952),(294,8191291221915823628433),(308,2751643665),(314,47834259382294),(323,21103644626026188297274718012517597228),(329,990906280989720749),(369,8486515701484524347494),(374,936843840987472014),(382,4026867729),(444,53330340814865),(482,123709890871429),(489,57181383303245),(494,1153052361793077445),(508,1117016417478754424),(573,633902075390189448031935037644),(608,32040297616812779986280454),(613,9408771827179080302737),(642,544994385696464934),(646,8412710711890688999622),(655,122057334636689),(686,15089828501748629897236),(707,95118494408840),(710,9150521906049252991096),(728,140752589643984),(827,140199679279254),(849,1787965337157812228),(852,1823994134176776196),(867,468400752277233669),(869,7181320242),(879,122602056753184),(885,1783483730447679532),(887,1819512527466643500),(888,1842030525603495980),(890,468429889805295621),(897,4649056922773817245740),(907,32040297760945562395926534),(923,8523309088),(966,140204444647637),(998,1745043),(1052,1819524075560099884),(1057,8523595838),(1093,262470492037476332793191841836),(1112,118761551667348),(1114,130855843242033),(1126,743151116342337574),(1136,1153052361793077452),(1160,10805075984),(1175,3020234784),(1176,53329065590801),(1192,1148555359436914878),(1211,140203706245310),(1212,122602056810528),(1213,53330475032593),(1217,136905573966008),(1232,134702926594214),(1273,140753327890608),(1359,15503999151),(1364,46731995906053),(1365,753723),(1395,15503843494),(1419,8523726942),(1424,936844940499099788),(1425,127005942497455),(1435,1564844),(1456,140204444647608),(1472,1035953266741813289),(1496,4161085457),(1514,53329065574417),(1528,1153045214564941984),(1582,2751627281),(1589,5839044627),(1592,6308945939),(1594,47831507533831),(1598,127005539819670),(1610,2576128491667288936085707345477676),(1615,130855843766437),(1649,9371981942711529709673),(1652,139648111247486),(1660,69822142816288),(1711,127006345150599),(1715,17114800341),(1740,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752905 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2340ab83c50069 0x2b9c16782cb01d2 0xac40581cb1646 0x33c406800f02f6) (w 0x532015c165005a 0x16f404082170602 0x13c458b85cf0bf6 0x3c0bd867317e2)) (q (w 0xf447040358032 0x3c2d8803509d6 0x185c54f40358032 0x49c0818089044a) (w 0x5840a4814f0002 0x22d2000c027019e 0x3a40f7833f0bbe 0xe0c00a403d8602))) (q (q (w 0x14ec27184eb0a1a 0x9c01a803d0002 0x202c06583171abe 0x5ec3fb8aa90092) (w 0x10ec06787d7005e 0xac67c86ef001e 0x1cdc406864d022e 0x64021802d004a)) (q (w 0x18c13682048003 0x3f4016811f067a 0x72c1658317059e 0x202c015c0cf02ca) (w 0x9400085a10b4e 0xfc40840018086 0x600780430002 0x184a01ac02f001d)))) (q (q (q (w 0x1bac2258c710226 0x2d40288287192a 0x1cdc171854d0b42 0x1ffc3e9802d0056) (w 0x12043268117006a 0x94000800f0006 0x2640af8010807b 0x10e0258027014a)) (q (w 0x71400889a10051 0x10c01380e90082 0x9a014c0cf0096 0x24405280110076) (w 0xa459b816700f2 0xa601e8165019e 0x18464a8c710099 0x942d3854d016a))) (q (q (w 0x1bbc37580010c9a 0x14c02a86a28077 0x1bc437584c10e36 0x33e439b803b18ea) (w 0x1ffc3e9802d18ea 0xc3268117006a 0x9401485a7001e 0x8f40da40038002)) (q (w 0x3040a781030272 0x51201dc019015a 0xc9417e87890882 0x13a401d830101d2) (w 0x3c01480cf02f6 0x5a42c6403b8006 0x4604d81610022 0xf607483250499))))) (q (q (q (q (w 0xbb459b81c70a3d 0xf400883f9012a 0x2ec43c4884309e2 0x46007843b02f6) (w 0x40407f8aa90d51 0x46c0338d988083 0x45c41c8041023e 0x4401280010c9a)) (q (w 0x1fbc016803b1006 0xe01480031066 0xf941ee801d13e5 0x10ec23d83bb003e) (w 0x424086730962 0x3c0018699006e 0xc2000c019006a 0xe0b280cf064e))) (q (q (w 0x204a007c1650071 0x2467180070036 0x42bf800f00f6 0x33c094400f8032) (w 0x292008c00302ca 0x43200dc02701d2 0x4007883b02ca 0x4c0af801a803b)) (q (w 0x3c41d8003003a 0x22001c00102ca 0xac00088310022 0x2c417400f8006) (w 0x4001800f1076 0x39411f80268007 0x2e00181db016e 0x33a4013815f01d5)))) (q (q (q (w 0x4001800b0216 0xc0ed80b716c2 0x27c12788cc8007 0xde417083010e06) (w 0x4001827712f6 0x10fc039805e8017 0x460228002801f 0x24c13f843f0175)) (q (w 0x27c00580e90f16 0x5d449787cd015a 0x20a441b80c10b4e 0x640018001019e) (w 0x20ec0aa89828027 0x40c080c10026 0x4c017881e8027 0x1b1c08e40138002))) (q (q (w 0xc5ea893104ee 0x7613480028037 0x1bba00fc78d1039 0x2aac354848301da) (w 0x484058806b0a62 0x141406680330aba 0x5d44978c750b4a 0x64001800501fe)) (q (w 0xd7c2188292804b 0x56c0ae814701f2 0xa619480cf18fa 0x2e0400d800f0f05) (w 0x19dc0dd80250052 0x31d406780fd0f9a 0xc009800502ea 0xf4c29a401b8032)))))) (q (q (q (q (q (w 0x1bc444580b1004b 0x15340ef86130ca2 0xc2d386cb125e 0x1c5c26d80248053) (w 0xc36585a70052 0x1e0409f8056804b 0x30c6358275004a 0x24c40108119089a)) (q (w 0x4c00d81590236 0x64002817518ea 0x132c3bb401b8006 0x2c00a83291222) (w 0x834458892f01fa 0x1f7c09684890b4e 0x6c1a283470fce 0x33c00980c1015a))) (q (q (w 0x640018175000a 0x7437a811c8017 0x3c3bf8c5d04ee 0x31d43ed80130f9a) (w 0x22c016881502e6 0x6400080030016 0x64c0dd81e48017 0x2f5407e811d0cee)) (q (w 0x209c0678c751262 0x3c3c4806d0fde 0x640018d670f9a 0x1f34007878904ee) (w 0x4c6b3800502ea 0x7c00580190006 0x2e00980c10016 0x2e00580ab0025)))) (q (q (q (w 0x2014009c69301e1 0x2e000800b00f6 0x64000800502f9 0x117c00540058006) (w 0x169c00380048037 0x4005883b1052 0x60c0a080190006 0x20a441d85a7000e)) (q (w 0x400d800b0006 0xfa40b040058032 0x2c8407440078152 0x1c0a003c087000e) (w 0xde44bd830503be 0x760008003125e 0x34092810500dd 0xca40078179002e))) (q (q (w 0x743c4400d8006 0xb4419882f001a 0x6400d8009104e 0x1c0c1278010801b) (w 0xc1bc897b060a 0x5e400340118002 0x443c44007801e 0x25dc0ad8015000e)) (q (w 0x24bc419800d0bb6 0x241948023005a 0x2542006c01b0006 0x327c04f861512f2) (w 0xc143818247028e 0x24bc1bc897b0602 0x33c6af802709b2 0x56c00a80070f12))))) (q (q (q (w 0x168c41785db12ee 0xb40118329001a 0x24413881d1066 0x40058003000a) (w 0x1403480190036 0xb42d1801c800b 0x48c2c340078006 0x37c05c814b036a)) (q (w 0x55405b8179007a 0x640018001087e 0xb4003878b0dbe 0x20dc4148831103e) (w 0x40058005006e 0x600280130032 0x803f0009 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  intro h12 h15 h28 h32 h44 h58 h59 h62 h64 h76 h78 h79 h81 h91 h100 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4119,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1038 u116 116),(R u37 Z1974 37),(R u120 Z2909 120)⟩,⟨(R (R Z272 u5 5) u14 14),Z1220,Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z521 12),Z1500,(R Z2404 u15 15),Z3608⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),Z2600,Z3910⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨Z372,Z1288,(R u100 Z2251 100),Z3319⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u91 Z1592 91),(R u79 Z2426 79),Z3665⟩,⟨Z921,(R u100 Z1859 100),Z2649,Z4011⟩⟩,⟨⟨Z87,(R u85 Z1111 85),(R u120 Z2057 120),(R (R Z3099 u116 116) u123 123)⟩,⟨(R u1 Z408 1),(R u91 Z1372 91),(R Z2299 u173 173),Z3415⟩,⟨(R u78 Z716 78),Z1659,Z2483,Z3752⟩,⟨(R Z957 u27 27),(R u101 Z1892 101),(R u62 Z2771 62),Z4039⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2135,(R u62 Z3166 62)⟩,⟨(R u12 Z463 12),(R u21 Z1449 21),Z2356,Z3503⟩,⟨(R u79 Z770 79),(R u100 Z1750 100),Z2557,Z3820⟩,⟨Z1002,(R u101 Z1934 101),(R u120 Z2840 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4125,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨(R u78 Z290 78),(R Z1229 u96 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3258 u123 123)⟩,⟨(R u91 Z554 91),(R u32 Z1511 32),Z2411,Z3633⟩,⟨Z883,(R u100 Z1800 100),(R (R Z2615 u59 59) u179 179),Z3915⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4147,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u120 Z2045 120),(R (R u121 Z2945 121) u123 123)⟩,⟨Z382,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2257 100),Z3325⟩,⟨(R u79 (R u78 Z648 78) 79),(R u91 (R u79 Z1598 79) 91),Z2435,Z3689⟩,⟨Z925,(R (R u100 Z1868 100) u116 116),(R (R Z2670 u36 36) u56 56),Z4021⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R u57 Z2074 57),(R (R Z3103 u116 116) u123 123)⟩,⟨(R u1 Z420 1),(R u91 Z1384 91),(R u101 Z2317 101),Z3427⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1678 1) 37),Z2487,Z3765⟩,⟨(R u91 Z970 91),(R u101 Z1898 101),(R u120 Z2795 120),Z4043⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1171 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z475 12),(R u21 Z1462 21),(R u78 Z2368 78),Z3519⟩,⟨(R u79 Z774 79),(R u100 Z1754 100),(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1940 101),Z2850,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4130,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨(R u79 Z331 79),(R u57 Z1254 57),Z2211,(R Z3263 u123 123)⟩,⟨(R u91 Z558 91),(R u78 Z1532 78),(R u79 Z2415 79),Z3641⟩,⟨Z898,Z1810,(R (R Z2619 u59 59) u179 179),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4153,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2980 121)⟩,⟨Z395,Z1329,(R u100 Z2266 100),Z3353⟩,⟨(R u78 Z698 78),(R u32 Z1614 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3694⟩,⟨Z929,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),Z4026⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),(R u121 Z2093 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z440 65),(R (R u91 Z1392 91) u123 123),Z2330,Z3488⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3793⟩,⟨(R u91 Z980 91),(R u37 Z1906 37),Z2823,Z4049⟩⟩,⟨⟨Z173,(R u32 Z1190 32),Z2152,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u85 Z1478 85),Z2382,Z3525⟩,⟨(R u32 (R u12 Z794 12) 32),Z1758,Z2586,Z3898⟩,⟨Z1017,(R u37 Z1959 37),(R u120 Z2888 120),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),Z2011,(R u121 Z2933 121)⟩,⟨(R u79 Z344 79),(R u121 Z1271 121),(R Z2220 u123 123),(R u120 Z3307 120)⟩,⟨(R u12 Z576 12),(R u32 Z1557 32),Z2420,Z3649⟩,⟨Z904,(R u100 Z1848 100),(R (R Z2641 u116 116) u123 123),Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4161,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1106 85),(R u120 Z2053 120),Z3090⟩,⟨Z403,Z1338,(R u37 Z2281 37),Z3380⟩,⟨(R u78 Z706 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2467,Z3742⟩,⟨(R Z934 u81 81),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z4031⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u65 Z450 65),(R u91 Z1429 91),(R u62 Z2341 62),Z3495⟩,⟨(R u79 Z763 79),Z1732,Z2547,Z3813⟩,⟨Z990,(R u37 Z1911 37),(R Z2830 u56 56),Z4084⟩⟩,⟨⟨(R u100 Z180 100),(R Z1205 u56 56),Z2166,Z3227⟩,⟨(R u78 Z504 78),(R u85 Z1488 85),Z2388,Z3557⟩,⟨(R u79 (R u78 Z805 78) 79),Z1784,(R Z2591 u116 116),Z3905⟩,⟨Z1026,(R u37 Z1970 37),(R u120 Z2905 120),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4121,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u116 116),(R Z1983 u167 167),(R u120 (R Z2910 u116 116) 120)⟩,⟨(R u78 Z284 78),(R u120 Z1221 120),Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),(R u32 Z1501 32),(R Z2406 u15 15),Z3610⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),Z2606,Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u100 Z2042 100),(R u121 Z2942 121)⟩,⟨(R Z374 u136 136),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2252,Z3321⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1595 79),(R u79 Z2427 79),Z3666⟩,⟨Z922,(R (R u100 Z1865 100) u116 116),Z2651,Z4015⟩⟩,⟨⟨Z88,(R u85 Z1112 85),Z2064,(R (R Z3100 u116 116) u123 123)⟩,⟨(R u1 Z414 1),(R u91 Z1373 91),(R u101 Z2304 101),Z3417⟩,⟨(R u78 Z717 78),(R u37 (R u1 Z1666 1) 37),Z2484,Z3754⟩,⟨(R Z962 u27 27),(R u101 Z1894 101),(R Z2776 u56 56),Z4040⟩⟩,⟨⟨Z141,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 Z3167 62)⟩,⟨Z469,(R u21 Z1452 21),(R u78 Z2359 78),Z3505⟩,⟨(R u79 Z771 79),(R u100 Z1751 100),Z2560,Z3821⟩,⟨Z1008,(R u101 Z1936 101),(R u120 Z2841 120),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4126,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1046 21),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨(R u78 Z291 78),Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3259 u123 123)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u62 (R u32 Z1513 32) 62),(R u79 Z2412 79),Z3635⟩,⟨Z894,(R u100 Z1801 100),(R (R Z2616 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),Z2046,(R u121 Z2974 121)⟩,⟨Z385,Z1325,(R u100 Z2260 100),Z3326⟩,⟨(R u78 Z651 78),(R u79 Z1599 79),Z2437,Z3690⟩,⟨Z926,(R (R u100 Z1869 100) u116 116),Z2700,Z4023⟩⟩,⟨⟨(R u1 Z101 1),(R u21 Z1131 21),(R u57 Z2076 57),Z3105⟩,⟨(R u1 Z421 1),(R (R u91 Z1389 91) u123 123),(R u101 Z2320 101),Z3428⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1692 65) 101),Z2488,Z3767⟩,⟨(R u91 Z971 91),(R u101 Z1901 101),Z2798,Z4044⟩⟩,⟨⟨(R u12 Z155 12),Z1180,Z2144,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,(R u21 Z1464 21),(R u78 Z2370 78),Z3521⟩,⟨(R u79 Z775 79),Z1755,(R (R Z2566 u58 58) u178 178),Z3854⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1941 101),Z2852,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z334 79),(R Z1256 u27 27),Z2214,(R u120 Z3295 120)⟩,⟨(R u12 Z566 12),(R u78 Z1543 78),Z2416,Z3642⟩,⟨Z899,Z1811,(R (R Z2620 u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4156,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u100 Z2050 100),(R u121 Z2981 121)⟩,⟨Z396,Z1335,(R Z2272 u76 76),Z3359⟩,⟨(R u78 Z700 78),(R u32 Z1620 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3697⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4027⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1143 21),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨(R u65 Z441 65),(R (R u91 Z1393 91) u123 123),(R u62 Z2332 62),Z3489⟩,⟨(R u79 Z757 79),Z1712,(R Z2537 u81 81),Z3794⟩,⟨(R u91 Z982 91),(R u37 Z1907 37),Z2824,Z4081⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1193 32),Z2156,Z3211⟩,⟨Z495,(R u85 Z1481 85),Z2383,Z3546⟩,⟨(R u12 Z795 12),Z1763,(R Z2588 u116 116),Z3900⟩,⟨Z1018,(R u37 Z1960 37),(R u120 Z2893 120),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),Z2020,(R u121 Z2934 121)⟩,⟨(R u79 Z346 79),(R u121 (R u91 Z1274 91) 121),(R Z2221 u123 123),(R (R Z3313 u96 96) u126 126)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 Z1562 32),(R u79 Z2421 79),Z3651⟩,⟨Z906,(R u100 Z1849 100),(R (R Z2642 u116 116) u123 123),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4166,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2054 100) 120),Z3091⟩,⟨Z404,Z1339,(R u37 Z2284 37),Z3388⟩,⟨(R u78 Z707 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2473,Z3747⟩,⟨Z936,(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z4033⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1157 85),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z455,Z1435,(R u62 Z2343 62),Z3496⟩,⟨(R u79 Z764 79),(R Z1734 u36 36),Z2548,Z3816⟩,⟨Z992,(R u37 Z1913 37),(R u120 Z2837 120),Z4085⟩⟩,⟨⟨(R u100 Z183 100),Z1214,Z2167,Z3231⟩,⟨Z505,(R u85 Z1490 85),Z2390,Z3559⟩,⟨(R u79 (R u78 Z807 78) 79),Z1785,Z2592,Z3907⟩,⟨Z1027,(R u37 Z1971 37),(R u120 (R Z2906 u116 116) 120),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1040 u116 116),(R u101 Z1985 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨(R u78 Z287 78),(R u120 Z1224 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3241⟩,⟨(R u91 (R u79 Z550 79) 91),(R u62 (R u32 Z1504 32) 62),(R Z2408 u15 15),Z3613⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),Z2610,Z3912⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2943 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2254 100),Z3322⟩,⟨(R u79 (R u78 Z645 78) 79),(R u91 (R u79 Z1596 79) 91),(R u79 Z2428 79),Z3668⟩,⟨Z923,(R u100 Z1866 100),Z2656,Z4017⟩⟩,⟨⟨(R u1 Z90 1),Z1128,(R u57 Z2067 57),(R Z3101 u123 123)⟩,⟨(R u1 Z415 1),(R u91 Z1375 91),(R u101 Z2310 101),Z3420⟩,⟨(R u78 Z718 78),(R u37 (R u1 Z1672 1) 37),Z2485,Z3756⟩,⟨(R u91 Z967 91),(R u101 Z1895 101),(R u120 Z2791 120),Z4041⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u62 Z3168 62)⟩,⟨(R u12 Z473 12),(R u21 Z1456 21),(R u78 Z2362 78),Z3506⟩,⟨(R u79 Z772 79),(R u100 Z1752 100),(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2842 120),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4127,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1048 21),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨(R u78 Z293 78),(R u57 Z1242 57),Z2198,(R Z3260 u123 123)⟩,⟨(R u79 Z556 79),(R u62 (R u32 Z1515 32) 62),Z2413,Z3637⟩,⟨Z896,Z1808,(R Z2617 u179 179),Z3981⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4149,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R u120 Z2047 120),(R u121 Z2975 121)⟩,⟨Z391,Z1327,Z2261,Z3327⟩,⟨(R u79 Z656 79),(R u32 Z1608 32),Z2439,Z3691⟩,⟨Z927,(R (R u100 Z1870 100) u116 116),(R u37 (R u21 Z2710 21) 37),Z4024⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),(R u57 Z2080 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z434 65),(R (R u91 Z1390 91) u123 123),Z2325,Z3441⟩,⟨(R u78 Z722 78),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3769⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126),Z4045⟩⟩,⟨⟨(R u12 Z158 12),Z1182,Z2147,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z484 u14 14),(R Z1470 u157 157),(R u78 Z2373 78),Z3522⟩,⟨(R u79 Z776 79),Z1756,(R (R Z2567 u58 58) u178 178),Z3866⟩,⟨(R (R Z1015 u28 28) u148 148),Z1957,Z2858,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨(R u79 Z335 79),(R u121 (R u91 Z1265 91) 121),(R Z2217 u123 123),Z3296⟩,⟨(R u12 Z567 12),(R (R Z1548 u96 96) u126 126),(R u79 Z2417 79),Z3644⟩,⟨Z901,Z1817,Z2636,Z3995⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4157,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R u120 Z2051 120),(R u121 Z2982 121)⟩,⟨Z400,Z1336,Z2276,Z3372⟩,⟨(R u78 Z702 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3703⟩,⟨(R Z932 u81 81),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z4028⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1144 21),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨(R u65 Z443 65),(R u91 Z1422 91),(R u62 Z2335 62),Z3491⟩,⟨(R u79 Z761 79),Z1729,Z2541,Z3810⟩,⟨(R Z985 u81 81),(R u37 Z1908 37),(R Z2827 u56 56),Z4082⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1196 32),Z2164,Z3225⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2385,Z3553⟩,⟨(R u32 (R u12 Z796 12) 32),Z1765,(R Z2589 u116 116),Z3901⟩,⟨Z1020,(R u37 Z1961 37),(R u120 Z2894 120),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4138,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1064 85),Z2026,(R u121 Z2939 121)⟩,⟨(R Z349 u69 69),(R u121 (R u91 Z1277 91) 121),(R Z2222 u123 123),Z3317⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),(R u79 Z2424 79),Z3661⟩,⟨Z908,(R u100 Z1853 100),(R (R Z2644 u116 116) u123 123),Z4003⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1108 85),(R u100 Z2055 100),Z3094⟩,⟨Z405,Z1340,(R u37 Z2287 37),Z3390⟩,⟨(R u78 Z712 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2474,Z3749⟩,⟨Z943,(R u101 Z1890 101),Z2753,Z4036⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1158 85),Z2112,(R u121 Z3150 121)⟩,⟨Z459,(R (R Z1446 u76 76) u96 96),(R u62 Z2346 62),Z3500⟩,⟨(R u79 Z767 79),(R Z1735 u36 36),Z2551,Z3817⟩,⟨Z995,(R u101 Z1932 101),(R u120 Z2838 120),Z4086⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1215 120),Z2168,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1493 85),Z2394,Z3560⟩,⟨(R u79 Z812 79),(R Z1787 u36 36),(R Z2593 u116 116),Z3908⟩,⟨Z1032,(R u37 Z1972 37),(R u120 (R Z2907 u116 116) 120),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4124,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1041 u116 116),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨(R u78 Z288 78),(R u120 Z1227 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨(R u79 Z551 79),(R u62 Z1507 62),Z2409,Z3632⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),Z2613,Z3913⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4145,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R u100 Z2044 100),(R u121 Z2944 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3323⟩,⟨(R u79 (R u78 Z647 78) 79),(R u91 Z1597 91),Z2429,Z3670⟩,⟨Z924,(R (R u100 Z1867 100) u116 116),Z2662,Z4020⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R u57 Z2070 57),(R (R Z3102 u116 116) u123 123)⟩,⟨(R u1 Z417 1),(R u91 Z1381 91),(R u101 Z2316 101),Z3425⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1677 1) 37),Z2486,Z3757⟩,⟨Z969,(R u101 Z1896 101),(R u120 Z2792 120),Z4042⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1170 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u62 Z3178 62)⟩,⟨(R u12 Z474 12),(R u21 Z1458 21),Z2366,Z3517⟩,⟨(R u79 Z773 79),(R u100 Z1753 100),(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1939 101),Z2849,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4128,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1049 21),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),Z2201,(R Z3262 u123 123)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u62 Z1518 62),Z2414,Z3639⟩,⟨Z897,Z1809,(R (R Z2618 u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u100 Z2048 100),(R u121 Z2976 121)⟩,⟨Z392,Z1328,(R u100 Z2263 100),Z3328⟩,⟨(R u79 Z660 79),(R u32 Z1609 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3692⟩,⟨Z928,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z4025⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1140 21),Z2086,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z437 65),(R (R u91 Z1391 91) u123 123),Z2329,Z3449⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1703 65) 101),Z2511,Z3773⟩,⟨(R u91 Z979 91),Z1905,Z2806,Z4047⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1187 32),Z2148,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),(R Z2376 u126 126),Z3524⟩,⟨Z777,Z1757,Z2574,Z3868⟩,⟨Z1016,Z1958,(R u120 Z2887 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2932 121)⟩,⟨(R u79 Z343 79),(R u121 Z1268 121),(R Z2219 u123 123),(R u120 Z3298 120)⟩,⟨(R u12 Z570 12),Z1553,(R u79 Z2418 79),Z3645⟩,⟨Z903,(R u100 Z1846 100),Z2639,Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),Z2052,Z3052⟩,⟨Z401,Z1337,(R u37 Z2278 37),Z3375⟩,⟨(R u78 Z705 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2462,Z3706⟩,⟨(R Z933 u81 81),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z118 65),(R Z1154 u151 151),(R u121 Z2102 121),(R u57 Z3124 57)⟩,⟨(R u65 Z447 65),(R u91 Z1424 91),Z2340,Z3493⟩,⟨(R u79 Z762 79),Z1730,Z2544,Z3811⟩,⟨Z989,(R u37 Z1910 37),(R Z2829 u56 56),Z4083⟩⟩,⟨⟨Z179,(R u32 Z1199 32),Z2165,Z3226⟩,⟨(R u78 Z503 78),(R u85 Z1487 85),Z2387,Z3555⟩,⟨(R u32 Z797 32),Z1782,(R Z2590 u116 116),Z3904⟩,⟨Z1021,(R u37 Z1969 37),(R u120 Z2899 120),Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R u85 Z1066 85),(R (R Z2032 u36 36) u56 56),(R u121 Z2940 121)⟩,⟨Z353,(R u121 Z1280 121),Z2250,Z3318⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),Z2425,Z3663⟩,⟨Z920,(R u100 Z1855 100),(R (R Z2645 u116 116) u123 123),Z4006⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1109 85),(R u120 (R u100 Z2056 100) 120),Z3097⟩,⟨Z406,(R u91 Z1369 91),(R u37 Z2290 37),Z3412⟩,⟨(R u78 Z714 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2482,Z3750⟩,⟨Z946,(R u101 Z1891 101),(R u62 Z2770 62),Z4037⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1159 85),Z2117,(R Z3155 u126 126)⟩,⟨(R u12 Z462 12),Z1447,(R Z2351 u14 14),Z3501⟩,⟨(R u79 Z769 79),(R u100 Z1749 100),Z2553,Z3818⟩,⟨Z1001,(R u101 Z1933 101),(R u120 Z2839 120),Z4087⟩⟩,⟨⟨(R Z188 u76 76),(R u120 Z1218 120),Z2169,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z516 12),Z1496,Z2399,Z3561⟩,⟨(R u78 Z818 78),(R Z1788 u36 36),Z2594,Z3909⟩,⟨(R Z1037 u116 116),(R u37 Z1973 37),(R u120 (R Z2908 u116 116) 120),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
