import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2510461 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766697) (lf 136903762043033) (lf 3318163)) (node (lf 26939175837705) (lf 12953559221) (lf 55531981545509) (lf 3211631)) (node (lf 18143888236565) (lf 5839118407) (lf 13429720636300764741676) (lf 14228455508)) (node (lf 92919941079177) (lf 16040730831) (lf 2039929) (lf 126459138850916))) (node (node (lf 2483101701) (lf 1482931) (lf 1810525) (lf 3227941)) (node (lf 29138736029715) (lf 17114341567) (lf 495453140528185382) (lf 117657408552976)) (node (lf 18143888220177) (lf 5436383241) (lf 69826438291535) (lf 12080472116)) (node (lf 1532079) (lf 14027432081) (lf 16846266557) (lf 17047576702))) (node (node (lf 2617319431) (lf 103366241173652) (lf 1827035) (lf 3277107)) (node (lf 99516071190675) (lf 35738289045536) (lf 8121032807) (lf 126454038577176)) (node (lf 811043) (lf 1695939) (lf 1974385) (lf 14227767363)) (node (lf 11611185293) (lf 51132995510293) (lf 69826371108926) (lf 11611185293))) (node (node (lf 84122371432583) (lf 16845873339) (lf 14832836817) (lf 3211601)) (node (lf 13745439023113) (lf 1728707) (lf 1117020816129425576) (lf 876572)) (node (lf 1026915284316102788) (lf 15906513101) (lf 9445818464106941382832) (lf 17047249022)) (node (lf 16040452263) (lf 51682885648454) (lf 17249067201) (lf 16040452263)))) (node (node (node (lf 548871) (lf 132504104607917) (lf 16711884953) (lf 3244301)) (node (lf 7674638256168252850316) (lf 1564735) (lf 486445941139210276) (lf 3342703)) (node (lf 33537319477261) (lf 56630687948871) (lf 16175177933) (lf 1376363)) (node (lf 792726454291169416) (lf 16040845519) (lf 16712007896) (lf 136354743648356))) (node (node (lf 4630814725) (lf 1466515) (lf 1810651) (lf 3227943)) (node (lf 46732801122323) (lf 1564847) (lf 131407143297191) (lf 136349106503696)) (node (lf 10805780625) (lf 57179973926920) (lf 140203907735783) (lf 139650057355316)) (node (lf 1417261) (lf 5839167571) (lf 140754267504828) (lf 1417261))) (node (node (lf 4765048839) (lf 12752142502) (lf 17114587343) (lf 3350935)) (node (lf 117108257235077) (lf 1153027620231151792) (lf 8121098345) (lf 136349643374616)) (node (lf 55528894275589) (lf 1925339) (lf 62129856716849) (lf 15301640259)) (node (lf 3288719399) (lf 50583239688212) (lf 140204578824383) (lf 3288719399))) (node (node (lf 92919001325701) (lf 1548349) (lf 1153043565163249872) (lf 3293533)) (node (lf 13745371906056) (lf 6778626117) (lf 909419) (lf 17046683676)) (node (lf 1324114368157466630) (lf 1695823) (lf 1007667) (lf 14227955796)) (node (lf 8781505959783715618958) (lf 122610110881991) (lf 2105585) (lf 8781505959783715618958)))) (node (node (node (lf 1204357) (lf 132503030800529) (lf 6241869907) (lf 3211543)) (node (lf 1543675923) (lf 12953575611) (lf 1044961022799544484) (lf 83572547584016)) (node (lf 2213753419977885646860) (lf 118211393151111) (lf 130307497500845) (lf 17047027838)) (node (lf 1044931881915957384) (lf 5436465169) (lf 8523833403) (lf 131956831289446))) (node (node (lf 13221568645) (lf 29140480991253) (lf 14832804045) (lf 3195179)) (node (lf 29138736029701) (lf 1581121) (lf 1071984270166769830) (lf 11275534360)) (node (lf 1319057) (lf 745549) (lf 140203907735727) (lf 117660629778496)) (node (lf 4094009381) (lf 5839151123) (lf 2089087) (lf 4094009381))) (node (node (lf 13356032135) (lf 12752142502) (lf 140202699579599) (lf 3293511)) (node (lf 954846693886673028) (lf 1153027620096835744) (lf 136905372803303) (lf 12080021532)) (node (lf 95119098552453) (lf 6241787981) (lf 508967238012370992) (lf 876611)) (node (lf 7449468967) (lf 990910679573217428) (lf 1153061708313116862) (lf 7449468967))) (node (node (lf 112161729912964) (lf 35738221977645) (lf 1153043564894748832) (lf 3342687)) (node (lf 118757994471572) (lf 55531042021381) (lf 1958123) (lf 548899)) (node (lf 11342766215) (lf 6375989319) (lf 67076786634802) (lf 139652204838996)) (node (lf 62126769446957) (lf 118761685926086) (lf 17249018049) (lf 62126769446957)))) (node (node (node (lf 1597587) (lf 1466419) (lf 14967087323) (lf 3244315)) (node (lf 14161191059) (lf 1581247) (lf 61029808136231) (lf 105562780467216)) (node (lf 122058542678170) (lf 1035941177349128326) (lf 69826572574823) (lf 116560312827956)) (node (lf 876591) (lf 12396716465226540220432) (lf 17114816731) (lf 16108052592))) (node (node (lf 13221666949) (lf 29140413874196) (lf 1576312102422495310) (lf 3326251)) (node (lf 46731190509573) (lf 35738221944865) (lf 66527500755045) (lf 13087473688)) (node (lf 12953329809) (lf 1695949) (lf 131407143362735) (lf 15772155968)) (node (lf 11879686309) (lf 14698602707) (lf 69826438225983) (lf 11879686309))) (node (node (lf 1677795335) (lf 8254906427) (lf 14967087321) (lf 3244363)) (node (lf 1252013892092182534) (lf 680003) (lf 132506789388457) (lf 14227767324)) (node (lf 125905424130181) (lf 7315628109) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 12819243183) (lf 52232641470535) (lf 2105599) (lf 12819243183))) (node (node (lf 13892722831) (lf 11658630518499585654812) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1270064576834265106) (lf 125908377182341) (lf 62129722662989) (lf 12080971828)) (node (lf 127005338427527) (lf 7449731087) (lf 1859795) (lf 15772336214)) (node (lf 132503030849705) (lf 136903762043093) (lf 3227907) (lf 132503030849705))))) (node (node (node (node (lf 155653) (lf 97318390276241) (lf 16711885013) (lf 3326211)) (node (lf 44533509398537) (lf 12953559213) (lf 486445941139456068) (lf 3244399)) (node (lf 33537319477275) (lf 6912860231) (lf 16175177957) (lf 14362673238)) (node (lf 97318121824393) (lf 14966972615) (lf 140754200363224) (lf 15301697636))) (node (node (lf 4630585349) (lf 12550840499) (lf 51133398294557) (lf 3309861)) (node (lf 46730922074131) (lf 1564859) (lf 131407277777095) (lf 125353990062096)) (node (lf 35736342732825) (lf 57179973926980) (lf 69826438291503) (lf 15772057652)) (node (lf 1925295) (lf 16174948497) (lf 17248788669) (lf 136355548954736))) (node (node (lf 4764803079) (lf 99517749035156) (lf 14967038159) (lf 3309875)) (node (lf 117108257235091) (lf 35738154827808) (lf 66528037642341) (lf 10201423896)) (node (lf 1351717) (lf 1794255) (lf 62129856946257) (lf 14228676692)) (node (lf 15906218149) (lf 50583239802948) (lf 141304358887615) (lf 15906218149))) (node (node (lf 92918464454791) (lf 12819325083) (lf 17248788697) (lf 3293521)) (node (lf 18143619768329) (lf 1859779) (lf 1117024664621449384) (lf 1925148)) (node (lf 1026919682631049348) (lf 14832738501) (lf 9445818463007429755056) (lf 117661971955796)) (node (lf 12819226767) (lf 51682885648406) (lf 17249018097) (lf 12819226767)))) (node (node (node (lf 548883) (lf 132503030833297) (lf 1117012018962530456) (lf 3211535)) (node (lf 7674638256168252850312) (lf 69823350956091) (lf 130307497435301) (lf 3252619)) (node (lf 51131384602653) (lf 56630687883271) (lf 16175177901) (lf 1925288)) (node (lf 1044931881915957412) (lf 16040714383) (lf 140754200363224) (lf 139653278580836))) (node (node (lf 9463472261) (lf 1482805) (lf 14832853205) (lf 3260711)) (node (lf 15944596496389) (lf 17114325167) (lf 1071984270166999238) (lf 139647641436176)) (node (lf 12953329817) (lf 57179973910536) (lf 132507192058063) (lf 12885450816)) (node (lf 3288703013) (lf 6107603027) (lf 140754267373756) (lf 3288703013))) (node (node (lf 11208302727) (lf 1556658) (lf 1827023) (lf 3227973)) (node (lf 117110136316053) (lf 1153027620231151776) (lf 132506789404901) (lf 139648178307096)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 62129722499121) (lf 15302418532)) (node (lf 4228259887) (lf 119311307530389) (lf 1153061709118554334) (lf 4228259887))) (node (node (lf 92919001391241) (lf 35738222026805) (lf 999920078052524192) (lf 3342685)) (node (lf 17593863946248) (lf 6778691653) (lf 876643) (lf 1376291)) (node (lf 11745435815) (lf 5436465223) (lf 811091) (lf 15772319828)) (node (lf 1450033) (lf 122609976631495) (lf 17248952513) (lf 1450033)))) (node (node (node (lf 1597573) (lf 7084346957107568115856) (lf 8255152219) (lf 3277079)) (node (lf 3422740499) (lf 12953575611) (lf 1062975421309026468) (lf 9663905808)) (node (lf 14966841505) (lf 127007486173319) (lf 15906480301) (lf 105565196386356)) (node (lf 1044931881915941000) (lf 7583965261) (lf 2089211) (lf 136354877866086))) (node (node (lf 10000375941) (lf 33538661720085) (lf 1826911) (lf 3244331)) (node (lf 46730922074117) (lf 35738356260913) (lf 1071983720075411622) (lf 98966247473176)) (node (lf 1581217) (lf 647235) (lf 132507191861423) (lf 125357211287616)) (node (lf 3020201997) (lf 14430150867) (lf 69827243663455) (lf 3020201997))) (node (node (lf 891803995215036551) (lf 4228358203) (lf 14967038159) (lf 3342663)) (node (lf 954862087049461892) (lf 1597507) (lf 132506789404841) (lf 12885426204)) (node (lf 125905692598437) (lf 7315529805) (lf 508966138500743216) (lf 1925187)) (node (lf 7449600047) (lf 990909030104334484) (lf 1148555359906676926) (lf 7449600047))) (node (node (lf 1216014781417381894) (lf 35738221977629) (lf 1153042465383121056) (lf 3162467)) (node (lf 118757524668552) (lf 97926681115943859833552900) (lf 1925347) (lf 1597475)) (node (lf 15503532199) (lf 7449731143) (lf 2056419) (lf 125358687682646)) (node (lf 62126769446929) (lf 122060287959238) (lf 3162371) (lf 62126769446929)))) (node (node (node (lf 106662426886276) (lf 3959857203) (lf 16846135515) (lf 3277083)) (node (lf 945853788618653843) (lf 17114341567) (lf 495453140528414790) (lf 9664225296)) (node (lf 122058542678158) (lf 5436399685) (lf 62129856897103) (lf 117659824472116)) (node (lf 10994736881380318609442) (lf 16174948559) (lf 17114816699) (lf 16643981419))) (node (node (lf 13221798021) (lf 32988905898004) (lf 1576329145188302926) (lf 3211569)) (node (lf 46732801187861) (lf 292768064666468384) (lf 7047274597) (lf 116558433779736)) (node (lf 303139) (lf 1679555) (lf 8855513644349823500462) (lf 131954281152576)) (node (lf 12685025453) (lf 14430134419) (lf 69827176546398) (lf 12685025453))) (node (node (lf 1677795333) (lf 4501284810151336230938) (lf 14967054545) (lf 3260747)) (node (lf 1252047976952643590) (lf 811075) (lf 136904835899561) (lf 14362001436)) (node (lf 125906229502117) (lf 3984911095072614285324) (lf 9445818464107210014896) (lf 16643981379)) (node (lf 16040468655) (lf 52232641470487) (lf 17249067201) (lf 16040468655))) (node (node (lf 13892706439) (lf 106115557187765) (lf 15504023779) (lf 3178861)) (node (lf 14698111123) (lf 954875284410613892) (lf 62129722662957) (lf 12886278208)) (node (lf 15503515783) (lf 4058707078566841466894) (lf 1859763) (lf 131955757547606)) (node (lf 106114751783057) (lf 119311441764505) (lf 3252619) (lf 106114751783057))))) (node (node (node (node (lf 548869) (lf 132503030833321) (lf 14564368537) (lf 3350935)) (node (lf 7674566190327676371080) (lf 12685058221) (lf 486445941139456036) (lf 3260783)) (node (lf 33537319477269) (lf 6912925767) (lf 132507057823949) (lf 15302197348)) (node (lf 128104984289447) (lf 16040714439) (lf 17181909224) (lf 15772450916))) (node (node (lf 2483200005) (lf 12148170899) (lf 51132995575837) (lf 3326245)) (node (lf 29139004465171) (lf 17114325179) (lf 131407277777063) (lf 126453501706256)) (node (lf 35736342732817) (lf 43985163288584) (lf 110620845065368920025317422) (lf 131953475846196)) (node (lf 1925307) (lf 1080978823360118928) (lf 15906611389) (lf 139654083887216))) (node (node (lf 2617434119) (lf 846776247694688404) (lf 17114587351) (lf 3277117)) (node (lf 117110136283283) (lf 106115691421873) (lf 7584161893) (lf 15771828248)) (node (lf 29140078338053) (lf 1925327) (lf 62129856946225) (lf 14362001475)) (node (lf 15906349229) (lf 50583239802900) (lf 141304358756543) (lf 15906349229))) (node (node (lf 92919001325703) (lf 16845889723) (lf 17248755921) (lf 3178845)) (node (lf 18143619751945) (lf 1613893) (lf 1925227) (lf 16107044892)) (node (lf 1368103) (lf 15906480325) (lf 1007715) (lf 125358553464916)) (node (lf 16040583343) (lf 47834259308566) (lf 2105593) (lf 16040583343)))) (node (node (node (lf 9518817198302440767492) (lf 106114751733905) (lf 1794139) (lf 3178773)) (node (lf 7674638256168252833928) (lf 69823350956079) (lf 1062977070778040516) (lf 3187075)) (node (lf 33537050976269) (lf 98531217821735768159698950) (lf 15906676941) (lf 16107503728)) (node (lf 8560081976655523119240) (lf 1712209) (lf 2056315) (lf 15435915366))) (node (node (lf 10000343173) (lf 33538661834789) (lf 1810645) (lf 3309863)) (node (lf 29139004497941) (lf 2089151) (lf 1071984270166999206) (lf 10200776728)) (node (lf 1319065) (lf 647245) (lf 132507192058031) (lf 13087801408)) (node (lf 4094042157) (lf 5704933395) (lf 137454792966332) (lf 4094042157))) (node (node (lf 13355786375) (lf 1458342) (lf 2089183) (lf 3342661)) (node (lf 117110136283269) (lf 9445602264933595480224) (lf 136904835916005) (lf 286748)) (node (lf 10773348923200854310916) (lf 1679437) (lf 508967238281003088) (lf 15435874371)) (node (lf 7449485359) (lf 117112149942421) (lf 1153061709118554302) (lf 7449485359))) (node (node (lf 9887797121270329483268) (lf 35738222026781) (lf 1153043565163249824) (lf 3211615)) (node (lf 17593863929864) (lf 5704818693) (lf 1007723) (lf 12080021539)) (node (lf 96218610196615) (lf 6376005711) (lf 811059) (lf 131955623329876)) (node (lf 62126769446959) (lf 999917878962176198) (lf 2105537) (lf 62126769446959)))) (node (node (node (lf 1204359) (lf 8855301943827497320616) (lf 6376087635) (lf 3293463)) (node (lf 3025491222364862709779) (lf 140200686117051) (lf 1062977070777794724) (lf 11275468816)) (node (lf 104464343318670) (lf 127008023044231) (lf 8855504637150434525356) (lf 12080144436)) (node (lf 385069) (lf 5436448785) (lf 2056411) (lf 139653412798566))) (node (node (lf 13221601413) (lf 32988906012708) (lf 69825364451415) (lf 3260715)) (node (lf 46732801155093) (lf 35738356260897) (lf 1908841) (lf 105563317338136)) (node (lf 10805780625) (lf 745551) (lf 140203773452495) (lf 126456722931776)) (node (lf 7315234853) (lf 14698586323) (lf 69827243663423) (lf 7315234853))) (node (node (lf 1122313) (lf 4094124083) (lf 17114587351) (lf 3162443)) (node (lf 47830433718291) (lf 565315) (lf 136904835915945) (lf 548892)) (node (lf 99517145063557) (lf 6241755205) (lf 132507057856721) (lf 1925315)) (node (lf 4058562945784431820814) (lf 990910679573102740) (lf 17249067257) (lf 4058562945784431820814))) (node (node (lf 9731956871) (lf 35738221912093) (lf 1859683) (lf 3228003)) (node (lf 118757994471560) (lf 125908377247941) (lf 2056427) (lf 14227767331)) (node (lf 127004935774343) (lf 5302181903) (lf 2056403) (lf 126458199326806)) (node (lf 11215908654132681342992) (lf 122060220809414) (lf 3187075) (lf 11215908654132681342992)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 16846119067) (lf 3178789)) (node (lf 1220629) (lf 12953575599) (lf 495453140528414758) (lf 13087408144)) (node (lf 122058542629006) (lf 4765294601) (lf 69826572574799) (lf 125356405981236)) (node (lf 1433773) (lf 14027448465) (lf 16846119099) (lf 16644923512))) (node (node (lf 1105927) (lf 103915996881045) (lf 14967070935) (lf 3195187)) (node (lf 46732801122309) (lf 35738289143856) (lf 66528037642343) (lf 117657945423896)) (node (lf 319523) (lf 1794253) (lf 9372026984762365821102) (lf 136352327729216)) (node (lf 15906250925) (lf 8043744303020015894674) (lf 69827176546366) (lf 15906250925))) (node (node (lf 1677860873) (lf 12819341499) (lf 17248805081) (lf 3293515)) (node (lf 1253401) (lf 1614019) (lf 136905372803241) (lf 15301640220)) (node (lf 125906229436549) (lf 14027432133) (lf 8892402629997261095088) (lf 16644595832)) (node (lf 12819226791) (lf 47834326425623) (lf 17249067257) (lf 12819226791))) (node (node (lf 13892968591) (lf 12953559227) (lf 1053968771944571074) (lf 3309933)) (node (lf 14698373275) (lf 1026932878448541828) (lf 62129722466349) (lf 1376323)) (node (lf 1035923583082487942) (lf 14027448519) (lf 1728691) (lf 136353804124246)) (node (lf 132504104607919) (lf 16711885015) (lf 3260675) (lf 132504104607919))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 136903762026649) (lf 3293449)) (node (lf 7674638247921714299016) (lf 864795044787683500) (lf 468429893160960036) (lf 3285391)) (node (lf 51129505521685) (lf 5839052807) (lf 132507057823917) (lf 15436415078)) (node (lf 128104447385737) (lf 13893165199) (lf 17181909208) (lf 131956697071716))) (node (node (lf 4630683653) (lf 1532083) (lf 1567303803656044572) (lf 3211559)) (node (lf 46731190509587) (lf 17114325179) (lf 128108608413863) (lf 15771762704)) (node (lf 35736342700049) (lf 57179302821896) (lf 110621361578709332567638062) (lf 136351522422836)) (node (lf 128655344124076) (lf 1728595) (lf 140754267504860) (lf 139654620758136))) (node (node (lf 4764917767) (lf 103366241058964) (lf 1827031) (lf 3211583)) (node (lf 99516071190661) (lf 141300197744817) (lf 8121032805) (lf 131951596797976)) (node (lf 55528894341157) (lf 1794243) (lf 62129856913457) (lf 14362894422)) (node (lf 1433647) (lf 46734747664404) (lf 140204578824415) (lf 1433647))) (node (node (lf 92918464454789) (lf 9224227824150620029082) (lf 17248755873) (lf 3277149)) (node (lf 17593863946260) (lf 5704884293) (lf 893035) (lf 16643981340)) (node (lf 1324083581831888902) (lf 15906611405) (lf 1007699) (lf 126458065109076)) (node (lf 16040452239) (lf 51682885550102) (lf 17249018049) (lf 16040452239)))) (node (node (node (lf 1106053) (lf 132504104607913) (lf 6376104027) (lf 3162391)) (node (lf 1204243) (lf 1432179870104240174) (lf 1062977070778040484) (lf 3219847)) (node (lf 51131384569877) (lf 127008023109831) (lf 15906676909) (lf 16644374648)) (node (lf 1044928033423917192) (lf 7583965263) (lf 8523833435) (lf 15772467302))) (node (node (lf 11074084997) (lf 33538661834773) (lf 1810637) (lf 3162411)) (node (lf 46731190542357) (lf 17114325167) (lf 1044962122311188646) (lf 10200834072)) (node (lf 12953329809) (lf 630851) (lf 140203907735759) (lf 116561118134336)) (node (lf 7315267629) (lf 6107619411) (lf 140753327849660) (lf 7315267629))) (node (node (lf 13355835527) (lf 1556646) (lf 14967070935) (lf 3211591)) (node (lf 810731505810817156) (lf 1153027620231053472) (lf 128108608659625) (lf 1376284)) (node (lf 99517413531813) (lf 5436448837) (lf 508967238281003056) (lf 15436636262)) (node (lf 4228243495) (lf 990910679573217476) (lf 1153061709118423230) (lf 4228243495))) (node (node (lf 95117487743109) (lf 33539064504349) (lf 1153043565163184288) (lf 3318163)) (node (lf 87971199090824) (lf 6778560517) (lf 1941739) (lf 12885426211)) (node (lf 127005338443943) (lf 7449747535) (lf 679987) (lf 136353669906516)) (node (lf 35737416605713) (lf 122060287959250) (lf 17249018097) (lf 35737416605713)))) (node (node (node (lf 1597575) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 3326231)) (node (lf 10403094675) (lf 12953575599) (lf 1892455) (lf 98965710602256)) (node (lf 122056529363086) (lf 963883583311200390) (lf 1957999) (lf 13087703092)) (node (lf 483373) (lf 7583965201) (lf 2056379) (lf 16107044971))) (node (node (lf 11074183301) (lf 32988906012692) (lf 69825364418639) (lf 3309867)) (node (lf 29139004465157) (lf 35738356162593) (lf 62129454243941) (lf 10201096216)) (node (lf 12953329817) (lf 12175328519692063703106) (lf 140203773452463) (lf 12885778496)) (node (lf 7315365933) (lf 14295916691) (lf 69827243532351) (lf 7315365933))) (node (node (lf 1140924423) (lf 4228341811) (lf 17114587343) (lf 3195211)) (node (lf 47830433718279) (lf 581699) (lf 136905372803301) (lf 1597468)) (node (lf 125906229469349) (lf 7315497029) (lf 132507057660081) (lf 16107044931)) (node (lf 11879702695) (lf 1761367) (lf 17249067249) (lf 11879702695))) (node (node (lf 11745239183) (lf 33538661785629) (lf 6913040483) (lf 3309923)) (node (lf 972865490711117960) (lf 125907840311429) (lf 1941613) (lf 1925155)) (node (lf 15503581351) (lf 7449862223) (lf 2056371) (lf 14362173526)) (node (lf 106114751783081) (lf 14564384981) (lf 3195139) (lf 106114751783081)))) (node (node (node (lf 1409359877) (lf 11289668610479358230546) (lf 9224371956933029675162) (lf 3195173)) (node (lf 15944596496403) (lf 140200686117039) (lf 468430992672604198) (lf 116557896908816)) (node (lf 1318945) (lf 5436399625) (lf 69826572574767) (lf 126455917625396)) (node (lf 1925293) (lf 16174948557) (lf 16846266589) (lf 17046683755))) (node (node (lf 1543577607) (lf 103366241173668) (lf 17114587355) (lf 3227955)) (node (lf 83417800140907063963435012) (lf 35738289143840) (lf 7584161895) (lf 125354526933016)) (node (lf 417827) (lf 1925325) (lf 9372022478413690945710) (lf 139650862661696)) (node (lf 12684992677) (lf 1744981) (lf 69827176415294) (lf 12684992677))) (node (node (lf 9739988966106397196292) (lf 12685107355) (lf 17248805025) (lf 3342667)) (node (lf 18143619768341) (lf 1630403) (lf 1080992019110461608) (lf 15435874332)) (node (lf 810742502202318980) (lf 14832771277) (lf 9445818464107209818288) (lf 17046683715)) (node (lf 11745419407) (lf 52232641372183) (lf 141304358904001) (lf 11745419407))) (node (node (lf 927837190414786694) (lf 12685107381) (lf 1876069) (lf 3342701)) (node (lf 119859250946194) (lf 1630279) (lf 13429734148749316948012) (lf 1597608)) (node (lf 97318121824421) (lf 14966989007) (lf 137454121795762) (lf 139652339056726)) (node (lf 132503030849681) (lf 14564384921) (lf 3293443) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b9a3d4c30507c1 0x88412547ab84e6 0x1ebe1d483e28f5b 0xa5614a829f034d) (w 0x8da14fc5670b7d 0x11441f647b1816a 0x17d430e814c8f67 0x12b23dac00d0be6)) (q (w 0x14642de47b78af6 0x1eee2ba85ca8f73 0xf44281803905f9 0xed42ca85a7079e) (w 0x1efe2b783e28f7b 0x1f062d3857507a1 0xf123e1c5930b4d 0x2b411b47c58752))) (q (q (w 0x3fa3e4c2730f8f 0x18aa3e5c229044e 0x140c38e462b8d0e 0x4b407a47cd8e4a) (w 0xa4c14e81a68f9f 0xa7623b849a8527 0x1cf23e8c0cb07a1 0x179c39f47d38266)) (q (w 0x1a3c32b47d58baa 0x1f662c985aa8faf 0x1f543d385db0e79 0x1f6e156824e8fab) (w 0x1cca3eec2ad0495 0x1f7e37d873d09b6 0x16ea3f0c44707dd 0x1f961f087e38ace)))) (q (q (q (w 0x16a23f3c3a9078d 0x8843ee47e98b26 0x1fb62ec87d88fd7 0x69a3f7c61101b1) (w 0x83c16847f18402 0x1fd628185ae8fe7 0x1972300c6010c29 0x66c19b86370cde)) (q (w 0x1fde0b8824c8c2b 0xdd61ba83790fc9 0x92a1bcc20f0591 0x181431c47f98512) (w 0x5c412746398336 0x1ff62b684868ff7 0xfba3ffc597034d 0x14642e0480188aa))) (q (q (w 0x201611082409007 0x69a30bc6050c2d 0x1d7400d48078372 0x202628485ae8ebb) (w 0x93a405c1730961 0xa940d3480d82d6 0x9142be83d2854b 0x20462ea8584901f)) (q (w 0x1c4a409c2990495 0x15f41f84815826e 0x206627b85ae902f 0xfca40dc1370df5) (w 0x140c2ac481d888e 0x20862be824c903f 0xf1a411c42f08d1 0x18dc0cd48258ade))))) (q (q (q (q (w 0x209e21687ec8c6f 0x20a6096844d08e1 0x158a415c3850a7d 0xf8a416c50b040a) (w 0x15bc11b482f853e 0x20ce2c985ca9063 0x18cc41ac68b0bf1 0xa140d34837801a)) (q (w 0x20d432c483984fe 0x90a41ac337001a 0xbac1e1483b8442 0x20fe286848e907b) (w 0x180a420c4c50645 0x89404d46038c0a 0x18162b584828137 0x90415181bf034d))) (q (q (w 0x210e11087ad0486 0x1674422c2270afd 0xb9424648478772 0x16342df48498786) (w 0x89c0d3484b8512 0x213e2ca857e909b 0x1cca428c0bb0d59 0xb7c18b485385d6)) (q (w 0x166e2cd81a6862f 0x1b4242ac2eb0791 0x17e40064857815e 0x15bc1e245f98bf6) (w 0xbac38e45fb8472 0x216e27b855c90b3 0x21760bb884d0495 0x15fa42fc221047d)))) (q (q (q (w 0x5bc0d3486184ca 0x218e14485bc82df 0x66a432c0b50791 0x38c1934837906e) (w 0x21a60ad885e90cf 0x21ae0a182e50921 0x66a436c569046d 0x196419b46338c66)) (q (w 0x210617588408cb3 0xf22437c0370481 0x7cc1604871815e 0x21d60df824090e7) (w 0x161243bc0b50471 0x2bc37248798bc6 0x215e05a885690f7 0x143c247487d81da))) (q (q (w 0x22062b485be90ff 0x32441c05b01d9 0x166a2f9c5f50be6 0x5cc37d459b89ea) (w 0x22162c985cc8beb 0x174a443c2f90921 0x2c40764889855a 0x22361fc85889117)) (q (w 0x232447c289057d 0x7cc16148918406 0x225610c824a9127 0x225e1db82290afd) (w 0x22a44cc4010b11 0xecc1f7489b80d6 0xcdc3eb866c913b 0x226e108889a8faf)))))) (q (q (q (q (q (w 0x1ba244fc3a907c9 0xdf423548a18176 0x229608f82be9147 0x229e1f2856b0935) (w 0x8fa454c3fd0b0d 0x6f42d485770372 0x22ae03b808a8373 0x161a456c5190b75)) (q (w 0x17c445448af8806 0x21be437885e9163 0xeec1f848b38442 0x22de1cb8696916b) (w 0x127245cc853078d 0x14412648bb88ee 0x22fe1c2853c917b 0x5f2460c47b0959))) (q (q (w 0x15f4410824b03ba 0x231602580f49187 0x31c07b802f0485 0x231e2b2849a81ef) (w 0xb2c16882090525 0xea442c83c69193 0xe6c22184709197 0xfc4253824c919b)) (q (w 0x3d401680f0919f 0x162e268858a91a3 0xb2c16882070525 0x234e03b81e8840f) (w 0x2742d585770481 0x23561e183c70842 0xf9a46bc1770491 0xfdc44e48d9860a)))) (q (q (q (w 0x2376172848691b7 0x3d246fc5030b51 0xc141f248e187fe 0x201e0ec880691c7) (w 0x1242472c04d095d 0x15ec11f48e78062 0x23ae1cb832a91d3 0xfca301c6030019)) (q (w 0x5ec12648ed888a 0x23c618284a091df 0x90a152c2ab0549 0x145c2e642ab82ba) (w 0x1eb40ee824c91e7 0x165c0d381dd8442 0x23de28c855091eb 0x21d412148f9872e))) (q (q (w 0x23ee144824e90eb 0x14642a748fd82ca 0x2406182873491ff 0xaa412781df0235) (w 0x240e0eb824e83bf 0xc14482c477093d 0x210e0ee8842920f 0x1732484c51911e1)) (q (w 0x17c42c3490b8b36 0x243604c857e8be3 0xf4244fc305113d 0x9f40d3490f885a) (w 0x11ec25549118506 0xa5c48182ce9227 0x245614c824e9207 0x124a48bc1bd091d))))) (q (q (q (q (w 0x173a48cc5a70ae6 0xa9e2cd81a7054e 0x14ea29fc4f10a7d 0xb7c18c453b89e2) (w 0x11f6171847c8633 0xbea1dec2e10779 0xb7417e42fb85ba 0x14f6278853c85fb)) (q (w 0x20aa28ac4ef0a29 0x13c445f459b89e2 0x140627385009057 0x5a227fc4e709fd) (w 0x4f40b34169827a 0x59e09f821e827b 0xc3210fc2d505e5 0x4ec0a542f385ae))) (q (q (w 0xc3627485268297 0x11e2292c4e90a49 0x4ec0a6447989d6 0x149e25d8906829b) (w 0x81a0dcc2850371 0xd1c3de412f825e 0xdd621b83748f7b 0x23e245fc4bf1211)) (q (w 0x4ec3da48f9897e 0x17fe2ff800c8f6b 0x322fbc5f70019 0x18bc0cd400d8bfa) (w 0x18be318819a8bfb 0x59a0cdc6350335 0x19040b346318c7e 0x18f631e81668c6b)))) (q (q (q (w 0xcda0b3c64302cd 0x195c19b463f8caa 0x190e32d83368c83 0xcda32ac65d066d) (w 0x19d423c43378cbe 0x196e33c84788caf 0x11e232ec67708f1 0x1a3430744798ce6)) (q (w 0x17f634685fc8c1f 0x11e231fc68d0c7d 0x1a3c30f44798d1a 0x17de34785f68c3f) (w 0x18f2317c68f0c5d 0x1a3c320463d8d1e 0x188634586208c83 0x192a314c68b0c51))) (q (q (w 0x1a2c318464b8d16 0x195e34586568c63 0x3232fc6870d09 0x1a1c0cd400d8d0e) (w 0x190e34386428337 0x1942303c66f0c0d 0x19bc33146518cde 0x19a633786688cc7)) (q (w 0x19522ffc66f0bfd 0x192431246558cde 0x19263aa801a8c4b 0x6a1a0c3410035) (w 0xb7400d42e185c2 0x19be379801a85bb 0x6a169c2d30035 0xb8c00d42df85be))))))) (q (q (q (q (q (q (w 0xcee19d801a85c7 0x6a1a3c3470035 0x1d2c00d46738dfe 0x19de3a1801a8ceb) (w 0x6a33cc72d0035 0x1d6400d46858ec2 0x1a2e3a3801a8d0f 0x6a346c74f0035)) (q (w 0x1c5c00d468f8d72 0x1a7634e801a8d73 0xd2a00dc6d70035 0x4c1a540198032) (w 0x5e00b834a8027 0x19721a5c1410cb5 0x50423c465b8282 0x5060a0865688f3))) (q (q (w 0x1ef232bc85d049d 0x15b411c465d867a 0x87410d88368daf 0x5c00c875c8de7) (w 0x12ba37fc79d0026 0x814143471782e6 0x16bc2d385630b2e 0x1562396c4d90a06)) (q (w 0x16aa3a1c505073e 0x1d2e28a8747838a 0xf441ea83650aea 0x92a3a7c42d0f82) (w 0x9cc1614755854a 0x1d8605d83c68eb3 0x139c0d783570c29 0x1c7a3dec485090e)))) (q (q (q (w 0xc1c2fc4837860a 0x21761f183e70762 0x241e39285190e3d 0x90a48dc2eb0f15) (w 0x131c3c5491d82aa 0x24862638764923f 0x248e25c84c30f21 0x11a23a5c74b0b4d)) (q (w 0x131c38e49258736 0x24a60b984ac924f 0x7ec14bc297059d 0xf4a0fdc2071222) (w 0x145c2de420785ca 0x24ae2b9858d0966 0x20d61d683ab1069 0x15ac1238143090d))) (q (q (w 0x24b61e483c3013a 0x1ffa497c825046d 0x1ffe2d785ab037a 0x582498c5930b9d) (w 0x8fc12080370386 0x24ce2d785ab0aee 0x153a49ac4f9066d 0x184a49bc4e709d2)) (q (w 0x140249cc0db001a 0x204a33ec6550cfa 0x2741e348138442 0x24f62cb85aa9277) (w 0x176c22a82a11261 0x24fe01d82fc8543 0x17fa4a0c4330b7d 0x146424d4943813e))))) (q (q (q (q (w 0x19e24a3c477128b 0x252600980170032 0x1e8400980170d09 0x253621083c49297) (w 0x16f24a7c4f70a99 0x17024a8c1cb039a 0x13fa4a9c1cb039a 0x19ee273863f0cf6)) (q (w 0x13fa4aac2ff0651 0xaa446944ff835e 0x255e156893091a7 0x18ca4acc4eb0909) (w 0x256e12b86318c62 0x22ea4aec047093d 0x12124afc1cd0392 0xddc24d496188ee))) (q (q (w 0xa04402496386e2 0x2576022895c92cb 0x217a4b3c4770905 0xd6433d49698502) (w 0x9142bb85aa92d7 0x13fc31c867e92db 0x13a42dd44ff89ce 0x16442df496f89da)) (q (w 0x176c39d49718516 0x17ac3d249738bae 0x25724b9c9730e7e 0xecc1e9497588ee) (w 0x25e627b85a692ef 0x25624bdc36f0b75 0xec16e495989ce 0x25fe062867492fb)))) (q (q (q (w 0x16fa4c0c17b04a1 0x1ce44a449838512 0x261634185249293 0x120a4c3c2c10e55) (w 0x16f24c4c4e709d6 0x142c3f4498b8b22 0x145c431498d850a 0x1f662eb87d8931f)) (q (w 0x12b24c8c6890a49 0x1a2a4c9c52d02ee 0x1de400c8013002e 0x26561d583c28d17) (w 0x8240fe82951215 0xbbc193490b8bbe 0x26661748336932f 0x25f24cdc5950dfd))) (q (q (w 0x4c17e499d802e 0x1e8400c894a933f 0x8240fe81a69297 0x8264c6829483fb) (w 0x26361fa8579095d 0x11f24d0c0c505bd 0x79429d447d89e6 0x26961dd82e09347)) (q (w 0x269e28484310f85 0x14f246bc2a911ad 0x16407549a98702 0x26b607f811c9357) (w 0xbf24d7c95f0581 0xb5419149b186ca 0x16417949b385ae 0xc0c19149b58646)))))) (q (q (q (q (q (w 0x26d64da832a936f 0x126a4dcc0550319 0x19e21b7c36f06d6 0xb0a031c06300ce) (w 0x5ac12449bb83de 0x52e0da814a937b 0x362200c4010b0d 0x1c24dfc00d0c26)) (q (w 0xae044808b0056 0x46408b81e300fd 0x1732038c3430882 0x17942c340898a76) (w 0x27062ee858683c7 0x78a4e1c5e90b4d 0x10b41ea49c58812 0x272628185a6938f))) (q (q (w 0xb442d781bd042d 0x24440fe8296842f 0x242a464c8c904fa 0xbac193490b8a52) (w 0x110c02683189397 0x1f824e6c3ef07e2 0x12c47247e187fe 0x273e05d86ce91cb)) (q (w 0x2746126804b01e5 0x274e38284c30e19 0x23224eac5db1109 0x20841f848c98bd6) (w 0xfbc1c1831893af 0x276e260870693b3 0x16b243ac87502c1 0x1fc08d49dd8a1e)))) (q (q (q (w 0x141c0ad848e80ff 0x2786264870c93bf 0x16124f1c47b091d 0xecc1f844d789ae) (w 0x334062867293cb 0x135e2f184d693cf 0x16ea438c2eb10e1 0x35c30149e98a3a)) (q (w 0x196419b885d01aa 0xc041ba837a93d7 0x188432c43758a3a 0x27b6175848686f7) (w 0x5f2475c05d11d5 0x10b42d749ef83ae 0x27ce17583c693e3 0xf1a09cc13903f5))) (q (q (w 0x12dc24241fb8c0a 0x10541e249f588ee 0x17434d49f7881e 0xb5c1c683a3064a) (w 0x2bc36a432585aa 0x27e616a82d9078e 0x27ee1e7803907a1 0x1d024fec0ad01cd)) (q (w 0x14c42e849ff878e 0x280e0f3811a9403 0x281616a82d9078d 0x281650280bb0da9) (w 0x1d223e8c4050fa1 0xe8c2374a07898e 0x55c1234a098bd2 0x228e22188a29417))))) (q (q (q (q (w 0x2ec506c273046d 0x284624583d2941f 0x1b52509c6210299 0x27e435b47c98f92) (w 0x285613982be93f3 0x2bc50bc05d01d9 0x286e1ce84709433 0xb2a50ec1330595)) (q (w 0xe0c1f84a1f8256 0x25041f7438387de 0x4a403580ee9283 0x288626685828253) (w 0x1622188c31107e5 0x140c2474a2387fa 0xb6416b83e0944b 0x28a62198468944f))) (q (q (w 0x28ae281850905f9 0x268e2e589a30b9d 0x16aa516c0650321 0x15d41f74a2f8aea) (w 0x17b409b846c9463 0x28d623d84909467 0x28de16a82d7064d 0x166621f8599083d)) (q (w 0x28e61bf83810ba1 0xd841e785750b4d 0xe5c2a84a3b86ba 0xee41f74a3d83e6) (w 0x290626e8878947f 0xb4a521c5330ab5 0x120a169c06500d2 0x291616d82d50972)))) (q (q (q (w 0x201a4ffc0cb13fd 0x644126824f044e 0x1d3437e8173031e 0x1bf2403c7530982) (w 0x8a41264a4785a6 0x1bf40b982d31493 0x291a169c4c10e9a 0x2741e387410186)) (q (w 0xb6416a812d01e2 0x2744ff4a478f9e 0x1bf24ffc2d505b2 0x13dc2a94a4b899e) (w 0x10245234a4d8b5a 0x29460b986fc949f 0x294e096809d01dd 0xb6451b8055078e))) (q (q (w 0xb4c4034a5585aa 0x291c202874114aa 0xb4e5258a4f0eb6 0x47c09b8289130d) (w 0x1fd2403c0ef049e 0x181c31649878bd2 0x14041813d00be 0x5940e888070012)) (q (w 0x127c24d89b3013a 0xb5c51b8055078e 0x37416d82d505b2 0x10143a040058982) (w 0xb4c3a68a47000a 0x14204875a800b 0x10844bc4005948e 0x8c42b8405f8906)))))))) (q (q (q (q (q (q (q (w 0x1346268887885a7 0x27143ad8005140d 0x28dc04189b28c0f 0x1cac34d86d50eb2) (w 0x20e08f8137026a 0x28dc34dc05501e9 0x92a403c6070106 0x24ec07748798afa)) (q (w 0x131c51b808300aa 0xb5416c84050e82 0x143a489c50eb6 0x10b41e74083900e) (w 0x10b42ec87c2900f 0x121c0a182429277 0x1d2416d82d513fe 0x20c38a8221000a))) (q (q (w 0x20e0b9824c800b 0x124bcc0cb0485 0x4b407840058c0e 0xc401c80f28c0f) (w 0x12c02689d681e7 0x27fe10c823693af 0x10842d64a078496 0x55c0608242946f)) (q (w 0x172e22285ca948f 0x251616d82d71289 0x5cc3a684c1093d 0x292e16d82d702ca) (w 0xb5c527c4c10935 0x8643e44a5585b6 0x292c00286b704a2 0xe64331862c8f93)))) (q (q (q (w 0x2514291805d027a 0x295424f89b3064e 0x2419982d70982 0x1adc19782db05aa) (w 0x141c415432f800a 0x133c25684af091e 0x54c197874d08f6 0xaa4151875f034e)) (q (w 0x1bf452587c9055a 0x134c3ab432f8ea6 0x5cc0f5854b031a 0xccc3ac86d48667) (w 0x120c02a80e30286 0x131c4d98327090e 0x1adc16d82d505ae 0xb641f286fd000a))) (q (q (w 0x96415f40e385ae 0x86c11b857101be 0x4f4313862f04d6 0x126c24381d1028e) (w 0x38c3a684b9120a 0xb5c1f2832f0e92 0x243a886f105b2 0x1435b82db05aa)) (q (w 0x22243af40e38e8a 0x145c219858d0b66 0xafc12a863084b3 0x2c3a886f112b6) (w 0x18d4315813c84ab 0x2c0048255032e 0x9642b8886703a2 0xb6416b849b093e))))) (q (q (q (q (w 0x1435b82db05aa 0xb5c1f283e10982 0x26071874505b2 0x1c54005c2210499) (w 0x243a68a5101c6 0x55c41d400987ee 0x1d0400289f881c7 0x292c48a40098012)) (q (w 0x26004872b0dfa 0x5c00980190ced 0xc544d241978ed6 0x14f212ac3f307de) (w 0x88c11f425983b6 0x7dc3f8432f82ae 0x152e01d815e8667 0x4f2315c48d037e))) (q (q (w 0x18c624d849f03a2 0x180a31ac47b0e2d 0x1a3a331c0a9017a 0x1b1400980170032) (w 0xedc062809a8de3 0x20e44ee81a68137 0x3fa3a4c2a90546 0x13243c8426384c6)) (q (w 0xa9444247c98982 0x71412e81a68fe3 0x8da433c5ab0b4e 0x98c08b46f38de6) (w 0x87401489be84c7 0x256e1e082370476 0x19c0a882030319 0x26961ff83f282a3)))) (q (q (q (w 0x18d2288c5110925 0x284c3194635899e 0x79c1c5853a9367 0x27e606382aa937f) (w 0x19bc23e82651219 0x53c0b88173034e 0x93437582210dee 0x20e411f82411166)) (q (w 0x243611086f70552 0x8fc48681570dd5 0x88437b82a91072 0x33448e423f8f5a) (w 0x243609180e68dd7 0x24760b582a9049d 0xf8a460c1771181 0x14542d447e38fc6))) (q (q (w 0x14a44424515885e 0x294613485ac9497 0x270252ac36505f5 0x234412a4a5787fa) (w 0x9ec1974a59825a 0x296e09080ec84f7 0x29762568385062d 0x1b3252fc06501dd)) (q (w 0x1bb409d8239015a 0x1c5a530c13f047e 0x298e4728a5d94ba 0x1b32532c2270491) (w 0x4ec09f82390176 0x8d2533c23f0dda 0x29a637786cd04e6 0xf12535c2691031)))))) (q (q (q (q (q (w 0x14c44884a6d816a 0x10b4517890e8a63 0xdfc2394a2f880a 0x5c09b8a3314df) (w 0x201c13983650dde 0x15d42ca866f0d9a 0x27c42d580c90186 0x1bb437b8269145e)) (q (w 0x8d42168405047e 0x299c37a813b027e 0x19be357823f0dda 0x4ec09f85ed14d1) (w 0x4ee337823f0dda 0x4ea09fc58f0ae1 0x6ec109413b94c2 0x8fe01d82fa8427))) (q (q (w 0x19be284839f0ac5 0x1abe1d983f7121d 0x196a002c0050d6d 0xb6c0a0465b85b6) (w 0xd2e16d834a8283 0x292a16dc2db08f1 0x12e448244798bae 0x1b3625c88ba8d6f)) (q (w 0x28ea376c4b912e9 0xc9400246ef86be 0x1976215865c864b 0x258237ac4b7128d) (w 0x139c33e46f78972 0x8262ef82088cfb 0xdd209cc5ed0271 0x8945234375886e)))) (q (q (q (w 0xdd61c783748bbf 0x250a482c14f12d1 0x28424a1c13b0156 0x16ac2d7896d0aea) (w 0x258600c899c928f 0x20d42c782d3078d 0x6d401080410cf6 0x1adc191832706a6)) (q (w 0x11dc24184870dea 0x15c2169c13b0972 0x52411c467b8696 0x25d62ec883292db) (w 0x8fa4cec3650b5d 0x3541f24a1186c6 0x11b2517c3050762 0x147c2dd4a3b8816))) (q (q (w 0x51c2b486f3148f 0x292e09d823b046e 0x11dc530c3050935 0x81e1d3820694cf) (w 0x16ba534c3e10646 0x1282538c50b050a 0xc1c28c83e5008a 0xcdc32a86030cb6)) (q (w 0x29ce09d856b06ea 0x34e00a800f01a5 0x29d6320866d0875 0x120a53bc75f0f3e) (w 0x29e62b582e909f2 0x2fa4d0c0cd1341 0x2fe09d85f30c1a 0x1836065887512f1))))) (q (q (q (q (w 0x21d626484c70f0d 0x1a720b6c16d0311 0x1a9c00b80130032 0x29be537846c8d3b) (w 0x29ee0e481d10aa1 0x201a4f4c56713d1 0x6bc33e4a7d87ee 0x26ea53fc54d0aa2)) (q (w 0x13ec30a49bb824e 0x4ec243848506ae 0x163c21a85ba9503 0x10d421b86149507) (w 0x131c1914a858276 0x1ec610d87b0950f 0x2a261d0839d0025 0x169a545c5d912ad))) (q (q (w 0xf4a546c74b0a1e 0x178c2c14a8f8af2 0x1ef609d87bc9523 0x322f9c13b0be5) (w 0x4ec2fb400d8276 0x20d609d88348bef 0x17e2301c13b0c05 0x4ec2ff45f98276)) (q (w 0x18de09d86368bff 0x18ca31cc13b0c71 0x4ec2fe46338276 0x18be09d862e8bfb) (w 0x21720cdc13b0335 0x4ec49c485d8276 0x185609d86149273 0x27aa27fc13b09fd)))) (q (q (q (w 0x4ec4ad49eb8276 0x1bce09d86f292b7 0x26ca331c13b0cc5 0xfec3be413b8276) (w 0x101c35e49b38d92 0x6421fcc9b307f2 0x120a203c06502e2 0x1ac35249b385d2)) (q (w 0x17fc31b4a938d82 0x17fc316813c952b 0x2a66048895d152f 0x12b254dc7b70499) (w 0x2a7623d8173099e 0x69a54fc53f0ab9 0x15dc2cb824d02d6 0x18cc314813c9543))) (q (q (w 0x2a9621b85c09547 0xcda553c3fd03c5 0xeec1f74aa98c06 0x26761b1899c9557) (w 0x62a298c53113a9 0x169a556c191005e 0x2b436c4aaf8aee 0x12c2559c0b51563)) (q (w 0xc641f94ab582de 0xc041f04ab784aa 0x17dc3f74ab9886e 0x6740d082868fdf) (w 0x840d586f28343 0x39c076823b01ae 0x2af60a382349577 0x5d60ba8315095d))))))) (q (q (q (q (q (q (w 0x213205fc091017d 0x1d56127875502d6 0x12ca426c2e71551 0x13d42d44abf82e6) (w 0x8fc2474ac189de 0x13cc277833f091a 0x2b1602683169587 0x2b02563c4950f09)) (q (w 0x12aa162c2c7058a 0x13c4163c4ad00a2 0x22f42594ac989e6 0x2b2e27984f102f6) (w 0x1922566c1850e15 0x21bc120857f0132 0x1c2a567c4f309ea 0xc5c2594ad182e6))) (q (q (w 0x3d4032870a95a7 0x2b5e278888495ab 0x2b6611b80ad0dc5 0x2b6e27882c513a9) (w 0x83434e81eb11f1 0x1e8419f8349068a 0x1c2c107879915b6 0xcfe1828322841b)) (q (w 0x2b6e27784f50b4d 0x123256ec2811581 0x123a56fc48f0a96 0x5cc3c74ae182fe) (w 0x13cc27884ad041a 0x836385820d0f1e 0x8343858185049d 0xbac563420d858a)))) (q (q (q (w 0x1832162c4ef05ca 0x9a4560460d8442 0x13cc2788928958f 0x2b8e13986e29253) (w 0x2b8c3914ae5857a 0x29f61d98a7c95cf 0x2104191876b05ca 0x10b41d989fa95d3)) (q (w 0x2bb641083ee95d7 0x2d41758ae3125d 0xffc391876b0d8a 0x20c576822107ee) (w 0x1e140b9820d0e72 0x2bbe38584f1153a 0x8841448ae50e45 0xc5c5658ae5849e))) (q (q (w 0x13c40b984b315de 0x1ce40f584f3068a 0x2b1a565c70b041a 0x16fc3d082bd0b8a) (w 0x1ce40f5824f0512 0x159c5658433041a 0x2b2c17f843307c2 0x171618a877900a2)) (q (w 0x5cc4948ae5119d 0x171418b83e907d6 0x83439c81eb068a 0x2afa1f4cacb0e16) (w 0x1c2c1f5c4f309e2 0x29821f4c3e90b8b 0x233e28c87b90aca 0x1b8a46ec8dd07a5))))) (q (q (q (q (w 0x2b1e3628abf8246 0x1ce2565c2190491 0x174a571c20d15c6 0x2b9627884f5088a) (w 0xaf2577c0750631 0x1ce40f58ae311f6 0x11342e94ae3841a 0x2bce110824895e3)) (q (w 0x2b8e571800b0e45 0x47c09188e10d89 0xb0410687390dc6 0x13c427a85ca91c3) (w 0x2bd614f87a88b97 0x2bde27882891109 0x5f257cc82107e9 0x2792025c04b0306))) (q (q (w 0x2b820bec17d00a2 0x2b8c27984ef030a 0x2b863c2870b0307 0x1e3c57181650a4e) (w 0x111c1f64afb87d2 0xecc1a281710632 0xfa457183f702fa 0x5f657d87790346)) (q (w 0x12521f6c0510631 0x1de257dc18502fe 0xfb45708527103a 0x5941f4878f068a) (w 0x60c3c24afd95c6 0xfa4260878e95ff 0x7ac3ac86e29603 0x1de2581c20d0e72)))) (q (q (q (w 0x1c8a582c3ff060a 0x2c0c1448b078f5a 0x1b1409381eb0582 0x1a9c57e86b7160a) (w 0x22ec28c87990422 0x2c04571816515fe 0xfa43c7820d0e72 0x11144d24afd8e16)) (q (w 0x1adc17f83050ef2 0x1e3c571816515c2 0x2b8657e87a107d2 0x102c572828911c1) (w 0x68c571804b03d6 0x1e840be83e90b02 0x83439c8ae115fa 0xc1447687788097))) (q (q (w 0x5941a286b707da 0x1e841f4878f15c6 0x2b0a025c04b15fa 0x2b34025878502fa) (w 0xff41de404b95c6 0x20ec2bf83cb0132 0xd2427a85890442 0x12c3ce817f09e6)) (q (w 0x1e120becae3030a 0x1e3c0c1c1830a4e 0x68e571816507d2 0x1e7457181851131) (w 0x60c3bc420d8096 0x5941f4878f041a 0x2194391418395c6 0x22343b582c502fa)))))) (q (q (q (q (q (w 0x1e74571818502fe 0x8360c186c50096 0x10842d68269125d 0x2d427784f5041a) (w 0x60c362817d0e46 0x5fc446876b058a 0x12c3ce8ae3030a 0x12c0d187788097)) (q (w 0xbac3f3404b8e16 0x16120bfc0b502fb 0x50c0c541838bca 0x68e2ff862c830b) (w 0x1464533420d8c62 0xd260a1823a858b 0x27021dec3050de9 0x13541a289a308b2))) (q (q (w 0x13bc2d3818309ba 0x22a43bc43cb89ea 0x12d41e587a1058a 0x136c3c284d50f1e) (w 0xf2e0c184dd0f32 0xbf21f4c0b5125d 0xf2a22cc57d0dd6 0x18521e5c70b0bca)) (q (w 0x2b622c4c4fb09f2 0xa6416746b784d2 0x21960a184929077 0x25b20afc03702bd) (w 0x52c241488d8162 0xbac497414b890e 0x10d41f04899816a 0x24e2454c305075e)))) (q (q (q (w 0xf7c31848e1843a 0xcda476c4770dda 0x17a43cc49a3886e 0x1dac53e87789383) (w 0xca417282eb060a 0xe8c353805d0656 0x10842d34ac3871a 0x1e3c5618784959b)) (q (w 0x157c25a84d309b2 0x1e6438589c10ab6 0x1b1402584ef09e2 0x2b0e145898a9383) (w 0xdae1b589e907c1 0x13c427a82ad15e1 0x35406b860295b3 0x1e3c17f83ea95c3))) (q (q (w 0xebc4568ae387c2 0x2bc638589c10b1e 0x1e3c27c8a9d0f09 0x6dc28c851d0c2a) (w 0x139427885530aa2 0x2bf638589c10ea6 0x185257fc2750dc5 0x2bf41b58aff0726)) (q (w 0x13945788ac70586 0xa2c14689c10ea6 0x12f4494878e86d7 0x1e741b58929896a) (w 0xdae38589c10796 0x1e8457bc5d915ed 0x1464571436b86d6 0x1c2c4e085c1053e))))) (q (q (q (q (w 0x2b6656c87a09603 0x2b6a1b5c36b1602 0x2b341e24adb885a 0x2b6c3b583a9016a) (w 0x1ce42f68add0e46 0x13bc27a836b159b 0xbfc574436b8d8a 0xcc43c7850107d6)) (q (w 0x154c2a88afd0a32 0x18e433f870b1382 0xd4c2804ae989ca 0x1e3c28c88ff0d9a) (w 0x2ba447d816502e6 0xb0c57f86390cfe 0x1c2c4e084e5158e 0x2b943d0828b051a))) (q (q (w 0x1b361e5879d0512 0x27041e589290f39 0x1b3636689298e16 0x12c16488950d6d) (w 0x2b7439186b78d8a 0xa2436687390bda 0x1b1455f82c08d9b 0x108413485ae912b)) (q (w 0xa7c44083c5046e 0x1e84391876b016a 0x17b42e58add15b6 0x1de436688950e72) (w 0xdae36284ef06d6 0x159406b8aa30939 0x225628c88ad0fc6 0xf841ba8a790c29)))) (q (q (q (w 0xfac54e82ff0f0a 0xa2c57888950f1e 0x27043a984e509e2 0x1e8449486c50e16) (w 0x225457143eb95ee 0x27042728971053e 0x2b64362870b1252 0x27040f881ed07d6)) (q (w 0x1b1427784f5159a 0xfc5258a1287d7 0x39c076823b0046 0x1d4c27280b507d2) (w 0x236c3b589c10d8a 0x18cc22387ad0e46 0xacc57b87a10516 0x7c42728289056e))) (q (q (w 0x1e1244ac9c103da 0x1e3c30a8a9d1366 0x163c28c851d0a8a 0x16fc2e089710aca) (w 0x1c2c3a984e509e2 0x24a44e081ed03e2 0x172e2ec85ca8a8b 0x172c3d088950a89)) (q (w 0x17b414486b68a8b 0xd540d68614912b 0x163c2c882370a3a 0x22042e083c7078a) (w 0x254c44a829f0b7e 0x2b6c391876b016a 0x151439c85ed15ba 0xfac3bc85cb0f42))))))))) (q (q (q (q (q (q (q (q (w 0x1b143a984e506d6 0x5cc127436b9382 0x151655f82be87d7 0x1f9a44ac1f10579) (w 0x13243ce492985ca 0x2bc37149538796 0x1ce42f682ce9367 0x1b14025811f0246)) (q (w 0x35c01186029427 0x292e07380ed01aa 0xcdc33384271426 0x139421b84350c86) (w 0xd54362836b0ea6 0x1e842ec8ad69427 0x284e36289b31426 0x2bfc13681ed1509))) (q (q (w 0x1ce409182bf0582 0x190c3338299084e 0x1b143a984e5086e 0x2afe144836b1382) (w 0x222627884f51111 0x1f141aa8abf1425 0x10d436289b30fce 0xdac21988890f42)) (q (w 0x2afe1ac854c9427 0x2b6c2f68ac70e71 0x17e406b89aa959b 0x139455d80b10142) (w 0x13bc2d682690ea6 0x18cc58384f5085a 0xa2c56682c303e2 0x27042728289051a)))) (q (q (q (w 0x10cc44487a10d8a 0x13bc2d6826906d6 0x17b439c84f5085a 0x86c12d488995b6) (w 0x22242a2425b8b22 0x16b42f682690e72 0x284c3b5842d15b6 0x151636284ef09ea)) (q (w 0x20ea444c1ed0c6d 0x47c56387390bda 0xa437949ab8096 0x7c4391892f0476) (w 0x1b3414687ad0566 0x27043a984e50512 0x1b144d985cb0f42 0x8843fb8ace8567))) (q (q (w 0xacc15f826915ce 0x39c076803f0e16 0x1ada159c6c51366 0x17b456e87230532) (w 0x1de44d582b30e72 0x236c3b542b38a8a 0x10cc2a287790566 0xd442a942b386d6)) (q (w 0xdb41b8832286d7 0xa3414586368a8b 0x1ade14487ac8b97 0x59456889090f1d) (w 0x1ee2362c221049a 0x49415f46cd918e 0xe8c13486a70f43 0x1e642f4855f1582))))) (q (q (q (q (w 0x12c27784f10d8a 0x1922353c6b70dc6 0xeec09680f7118a 0x1de41ff857f049a) (w 0x13cc27a87390d4e 0x2b7207bc2210566 0x28da07bc0f70bda 0x67c04e87c5050e)) (q (w 0x69627781a509ea 0x15940b288fb0f71 0x2c14279ca610942 0x1e3a27ac2b30a32) (w 0xd1418b84f50b8a 0x6943b5434587ae 0x234407886490186 0x69607b82b3068a))) (q (q (w 0x2984293849905a5 0x1e3c23b8ab905d6 0x1dac26987850752 0x156c56d870b09b2) (w 0x13bc27284f10bd2 0x3dc391804b0ea6 0x622169c3cb0f3a 0x2b24267806502c6)) (q (w 0x13d43c7870b02f6 0x3dc159804b033e 0xacc0d28ad5001e 0xaca07bc2d30f32) (w 0x3de07b8163825a 0x275c32480990fc1 0x58c07a88d101e2 0x3dc3bc82b307fe)))) (q (q (q (w 0x3de1b9833681e3 0xacc09b804b1075 0x1282078c0f10bda 0x67e127816382ca) (w 0x254c078c0f115b1 0x1e642f4855a834b 0x12c27784f1034a 0x1272025c0f1096a)) (q (w 0x146445680f18aca 0x73c0e9849c834b 0xb4e01882fa8567 0x22721a2c2eb1259) (w 0xdb42a843cb87f6 0x49c43944e586ee 0x13c62268a8a89df 0x13d616081050579))) (q (q (w 0xf922e2c5d91261 0x192657086030616 0x109a353c4130ae1 0x109a333c6430cce) (w 0xf8457089f70cd6 0xf1c1aa82d507ca 0x109a35bc3a9078a 0x2bc3674335866a)) (q (w 0x1b8e278873e8d8b 0x25944b4803701a1 0x19941b8863e8e17 0xd544fb84270d6e) (w 0x1ade1d483c5078e 0x1c8e14085ed1265 0x1ce62d6858d0b75 0x3b43a9c1230d9d)))))) (q (q (q (q (q (w 0xea41e383e1063a 0xf9418e80e88ed7 0x2b844d187108ef3 0x48c076802309e2) (w 0x1dac4fb87790d9e 0xf1c1aa87090dfa 0xf1a3b5c3a9078a 0x1bea3bcc3a90ef2)) (q (w 0x180a3b5c76b1026 0x19ca3c2c337060e 0x1b143b5478f82ba 0x1e6627887288ed7) (w 0x19123cec2730475 0x8ea0cdc2790336 0xc0419b42798216 0x59e2ff81668c8b))) (q (q (w 0x191616b8ae10c89 0x20ee13881470475 0x16fc2e0841301ed 0x1b3a07bc5ff0b96) (w 0xd5438486450846 0xf1c3d783e105da 0xea437c80b5078a 0x48c21348c58ed6)) (q (w 0x2b8433280231116 0x1c4421b83370c7e 0x1bf437d877909e2 0xf141e383550e12) (w 0x2d446289f70752 0x1b3a47dc76b0df2 0xa4445823b0216 0x2d437e8ae10046)))) (q (q (q (w 0x1c442f08a3a9213 0x4cc4848337086e 0x10cc4fb88fb0ef2 0x1bf41eb83bf118a) (w 0xf1c1aa84210e12 0xea437c80b5078a 0x17862c080dd0ed6 0x2aa23b5c43f0de1)) (q (w 0xb42462c2ed0602 0x3da47dc2810bda 0x23f440140f78c06 0x12c47a48fd834a) (w 0x24260bd84ae91eb 0x212e2d5884b0595 0x24ce2c689830495 0x2e421184251551))) (q (q (w 0x13b4275857092a7 0x26ae17383369347 0x16fc1b9858f066d 0xdcc33349b38b82) (w 0x27062df85c10b1e 0x275e02588c90f0d 0x1e2a509c51f0b81 0xc0431f4a3789e2)) (q (w 0x18fe1aa84270cca 0x15c251dc6550cb5 0x12c1524a8b8cb6 0xcd2554c251054b) (w 0x26ac1e14335865a 0x275e4eb87329357 0x246255dc5d712ad 0x17a4560c2690692))))) (q (q (q (q (w 0x1fd2563c503130e 0x2192560c5031582 0x8742d682390ae6 0x144ad80d904d2) (w 0xca2432c2e50842 0x21961ef8865007e 0x231617383071189 0x103c333835906d5)) (q (w 0x17b439f436b89ca 0x294411b4ac98bb2 0xdc406c83e494a3 0x198c00683370c26) (w 0x2a405e80050752 0x2b362f48724801b 0x16ce2d985191515 0x254a545c5730919))) (q (q (w 0x14dc4ba4acf814e 0x11ec265848c95a3 0xa56025829495ab 0xa4a0d3c04b034d) (w 0x12c32b42938096 0x210e02588428caf 0x2442097c04b025d 0x12c41c49118096)) (q (w 0xa9e02582a69073 0x1ffa009c04b0025 0x12c00b47ff8096 0x660258018802f) (w 0x7f24cfc04b133d 0x12c10441fd8096 0x242e025890a8413 0x4e2464c04b1191)))) (q (q (q (w 0x12c3a441398096 0x219e02588668e93 0xcca3f8c04b0fe1 0x12c54443338096) (w 0x258602589609513 0x5ba55ac04b1569 0x12c298416f8096 0x1d5602587548a63)) (q (w 0x1fba025c04b1541 0x1ae2550c0050122 0x15241954ad78026 0x2b6e56783c695b3) (w 0x1b1a56ec5e10d61 0x2144359487b90f6 0x5c56b4ae390ae 0x141c2474ad78032))) (q (q (w 0x1252572c4d902a6 0x2b9e26c81530a0e 0x1d52574c8a10e51 0x2d44284af1855a) (w 0x287614c8a1c90a3 0x19ca104c20906f1 0x8221bcc0130032 0x1452104c2810bb6)) (q (w 0xccc3ff827b0b2e 0x23ec3f981f70372 0xa4419941b98502 0x9ee16882cb03ef) (w 0x9f44888333052d 0x280213dc27b0523 0x145641c8297855e 0x1ee03d82630235))))))) (q (q (q (q (q (q (w 0x28d2131c95d0c61 0x9c431b45db899e 0x1fac38847f384d6 0x23ee0e388388fd7) (w 0x1364500c5030929 0x20e448e87ea946b 0x8843e2809d0482 0x2bde26c848c8fd7)) (q (w 0x1a4a57ecae30f89 0x21ce08f813510e6 0x13c439488a10789 0x1f623f5c3a90fd6) (w 0x176a28ac5d70a2a 0xb9442985d782ae 0x1f6615289bc8bb7 0x1fac450c40f14e9))) (q (q (w 0x22de45b832a937b 0x2bfe17f8635106d 0x2c060fc8205034d 0xf1a581c1f10299) (w 0x10ec1aa86710cc6 0x1cd221dc40f14ea 0x10c21d4a758c6a 0x10ee2a2832b0646)) (q (w 0x69a582c15710bd 0x18c2583c2a90546 0x18d43ca463188ee 0xa4609982909613) (w 0x1cfc5648a1d943a 0x2c362788b0b8e22 0x1e2c09e88fb1609 0x1e5431388ed0942)))) (q (q (q (w 0x35401180830bee 0x3b41b8837701ae 0x48c4de83c701ce 0x8843748425015e) (w 0x1b2c58687110752 0x23b63f584f10ebe 0x2b1c15c836b0f49 0xa43c580ed0476)) (q (w 0x108435b82f10046 0xb9427887eb0ebe 0xbc61d480b5078e 0xaec0d9808100d9) (w 0x94407c82890222 0x17e40b986090c32 0x8ec24d80230f2a 0x8642b6821b01da))) (q (q (w 0xbc4507812304e6 0xddc1f280d701aa 0xf1c1aa89bd06e2 0x2c344768729016a) (w 0x1fac20783a90d96 0x1b6278875f0e22 0x2b24040c13704f5 0x1d7c45042bb8e7e)) (q (w 0x13c43f586e9084a 0x1096154883885e3 0x1e2c0b28b05049e 0xdc41bb829d0942) (w 0x1c4411080830f2a 0x1e92304c4f105e2 0xf045638865129e 0x10ec307891b05ca))))) (q (q (q (q (w 0x1d7c21083350cca 0xf941bb836d01ba 0x182439482f106e2 0xea43f584f100da) (w 0x2574041879486ef 0x283c4ad82190ada 0xf941bb82730ec2 0x182439482f106e2)) (q (w 0xea403680dd0576 0x13c43af87110fd6 0xb24100875480db 0x2f455042018536) (w 0x5cc22b80888577 0x1f743ed89570aee 0x11c15d4089855a 0x6fc2d742f187c2))) (q (q (w 0xf842ed890086ef 0xf840238aa08877 0xc044628ada88af 0x2af22edc4230752) (w 0x8a4041460984e2 0x1866139895a8c1f 0x1ed21bcc01706f1 0x246a332c02904e2)) (q (w 0xf1c17f83051612 0x1d5611080828d6f 0xf0c17285d71235 0xf8438883050f2a) (w 0x1d86278806d0752 0x11dc3b083c1090d 0x1e2c0a187550f2a 0x27411080e30486)))) (q (q (q (w 0x1e523b0c4f10e22 0xb94182891b0bae 0x1b41d483c707c2 0x1d863b084f10e22) (w 0x2ba23dac1ed0581 0x1c5a3b0c4f10ec2 0x1ada3f5c0830af6 0x13c438883e10ec2)) (q (w 0x1be2036c3a900da 0x6e235bc6fb1026 0x5ac0d341b98bda 0x12c149891504ce) (w 0x884482870b012e 0x1adc4b28281077e 0x1d8648e88388e17 0x25c08c4865900a))) (q (q (w 0x53c58387fb0cf2 0x2286110885f10de 0x2872476cb071019 0x240638988fb8bda) (w 0x25c133c267034d 0x1fec127867902d6 0x21bc0a78b070096 0x1d84432822110be)) (q (w 0x253e02a81889237 0x240435b870b1235 0x180c4d5470b8d6e 0x4ac0dc4901959e) (w 0x2402095c70b0d6e 0x1fea053c0b9014e 0x31c33c88a1084a 0x4ac09688650182)))))) (q (q (q (q (q (w 0x6e6219870b0d6e 0xa4450f81f705a1 0x205438981f78bda 0x1c2c35b81b90523) (w 0x109643286b68373 0x2741d4843b078d 0x6e435b812b084a 0x4ae35b870b0522)) (q (w 0x1c140ad8b070f59 0x20e442f41b985d6 0x4b421981df0372 0xea4421809d078e) (w 0xbb442641b995ba 0x1c143a487ac8523 0x1f141e3842105d6 0x210c110809d1266))) (q (q (w 0x6e603683a90372 0x109605180b30c05 0xb0a21dc7550dbd 0x21940dc46b78356) (w 0x1d2614883c68e17 0x1afc36086ed0c61 0x213616a8290902b 0x2c12450c3510645)) (q (w 0x18d435f49018ec2 0xbfc47182eb0d82 0x205248dc3a907ca 0x246c1ef80831202) (w 0x10d432a862d0442 0x205616a806d086e 0x199c40a81231495 0x10d43e28355066e)))) (q (q (q (w 0x2741e382d5086e 0x4ac385806d0752 0x147c2de470b8372 0xcac02a80ee902b) (w 0x4b4333890186a2 0xc9a48dc0dd000a 0x259618383e5007e 0x4b40ef88391009)) (q (w 0x93a4d5c70b0866 0x20e458249bd960e 0x217c0a78b06943f 0x19d441c87fb1497) (w 0x247450f80c70182 0xea404e83c705d6 0x292e41c8a4a943f 0x1c2c0dc8a1f1355))) (q (q (w 0x14942a184888e17 0x15c44d981d30cb6 0x197c19884131506 0xf0c48d832b0c7a) (w 0x184430986170c02 0xbb405c801f004a 0xb5c4b887ef01b2 0x2441f08305008e)) (q (w 0x1b41d48ab90f5e 0x2e6095870b01ba 0x297c03480e30ce9 0x1fbc047812d01de) (w 0xbac02382d701ba 0xf8405c83c705da 0x6e438587af0752 0x1b0205cc1b9143e))))) (q (q (q (q (w 0x254c21d44138eaa 0x11c1e383c30122 0xf8416b87af060a 0x10ee03683a91572) (w 0x2b840b3834b027d 0x35417682eb118a 0x6e418284130876 0xf8402382d712e2)) (q (w 0x4ac38587af0752 0x20e205cc0b900da 0x29c368413f901a 0x10dc21a871512ca) (w 0xea403683c70172 0x1f3423a8af6814f 0x1c7c1cb895d0e4a 0x231404183e50652))) (q (q (w 0x1ae404782290522 0x297c34b805500d2 0xea404e812901de 0xb9421b84350e2a) (w 0x1b409682eb10b2 0x6e605380b90df2 0xe341cb8acd08dd 0x1ae404788c50652)) (q (w 0x297c34b805500d2 0x4b438a812901de 0x18d44158a9c85af 0x29cc4ae871f0697) (w 0xe342378acd0bd2 0x16c4148803f0652 0xbb405c86f90e2a 0x1b41f282eb05ce)))) (q (q (q (w 0x13dc57d44138752 0x7ac101854f137a 0x28f41c68697011a 0x28d439285b314fe) (w 0x1ae40348033006e 0xf94209808f0126 0x108416b80d315fe 0xbac32a81b90f8a)) (q (w 0x4b40ef885905ce 0x1c5409583a9077e 0x10dc21a84330df2 0x29c17280b900da) (w 0x2bfc57083e4806f 0xbb41738859066e 0xdc35987150752 0x1be421a8437014e))) (q (q (w 0x241a01bc0b900da 0x16fa049c517153a 0x93c24382890aca 0x2fc0b9871d004a) (w 0x1c542ed883715fe 0xf8402380b90df2 0xea41e380910786 0x37403680370f5e)) (q (w 0x145c23a84b2804b 0x27ac2c78a830ae2 0xcac41b835102e6 0xcd41f082ff0e2a) (w 0x38421281670cd6 0x9435980b3015e 0x1c541e383c30122 0x11c4b880b90df2)))))))) (q (q (q (q (q (q (q (w 0xdc3d783a907c2 0x2162012c06d0256 0xdc1f0802515fe 0x9605c86f90752) (w 0x274006812d1201 0x941d48965078e 0x3606e806d086a 0xf1a01bc8fb0e69)) (q (w 0x9411583a915c6 0x134c38b400d801a 0x20c48a857b0e76 0xbfc182803702e6) (w 0x2e609681f6814f 0x361d4800d0785 0x1ad205fc1b50469 0xe6c237412b91f6))) (q (q (w 0x153c1cc41678bd2 0xfc09285b90652 0x6cc1f28111057a 0x231407c81b50356) (w 0x87410d814d0522 0xea41398a0f0476 0x190433083c1004a 0xcdc31286430c36)) (q (w 0x1b421b843506aa 0x3e617582ed05aa 0x3bc0698b0700fd 0xe6c1d1832900aa) (w 0x2b9c2f4846f071a 0x1cea03fc12d03be 0x275c03f80d391f6 0xda03fc12d014e)))) (q (q (q (w 0x29e17f83050c6a 0x11409e81cf0b79 0x146453084a10aca 0x29c1f2834b006e) (w 0x214a053c5410b62 0x10cc03f411191f6 0x199c07c8111014e 0x8ac1d483bf05d6)) (q (w 0x189c21082e5004a 0x10dc21a83550c82 0x77c00682d500da 0x67a03fc433025a) (w 0x6044de40a78512 0x1b743728ae7146a 0xd2c549411185ca 0x29cc1cb895d0d46))) (q (q (w 0xf9419481110a82 0x198c09488c500aa 0x27405480bb14a6 0x1b42d883a90f8a) (w 0x77c06e82d5004a 0xbac17382ed025a 0xb5421982e7066e 0x10d421b800d00fe)) (q (w 0x3e4333407f80da 0x4a628f854e8223 0x8c01482791115 0xf04012877915c2) (w 0x10dc21a8355066e 0x3e409582d500da 0x10dc21a83550cce 0x1fc00682d500da))))) (q (q (q (q (w 0x3e41158afc81f3 0x280a03fc07f004a 0x1c5c256882b0552 0x60648882ca81f3) (w 0x1bec0ef82990bda 0xd5408841b3825a 0xb540368437086a 0x4444e783c48223)) (q (w 0x3403f8add0366 0x3601283a90866 0x1fba03fc4d30fd5 0x2d405480bd008e) (w 0x28143d783c707c2 0x2f600680250752 0x9c410e86390cf5 0xa342c7895b0fde))) (q (q (w 0xb541d489c10c7e 0xbb44b8804706aa 0x1862088c30505d6 0x140c54541b385aa) (w 0x2a0a0dcc9c909b2 0x18fc1468ae11322 0xd5416a89c10222 0x6ca0fbc30505da)) (q (w 0x11c1aa84230c8a 0x6d42a941b385da 0x3dc15a82b70476 0x4440fb80d501da) (w 0x2ae418e81b31382 0xb5403682ed0636 0xf8402383550782 0x9400687af0752)))) (q (q (q (w 0x23ec53a88b880db 0xf8417f83c1060a 0x191c14740f78752 0x1b407b41118c5e) (w 0x1eba05ec0bd001a 0xf14536800d05e2 0x2f601280bd0752 0x9403682bb078d)) (q (w 0xea41f080470bc2 0x1b600680bd0f5e 0x23244818911042d 0x1bec09b81390bda) (w 0x108405e8add00da 0x1b415d83c480db 0xf8402385e1004a 0x3405e87af0752))) (q (q (w 0x960fe82cc801b 0x5940b9849d0f19 0x932036c4eb09d2 0x13b42b8806d0432) (w 0x3438484eb0752 0x1b641584ac801b 0x2f637380af0d91 0x2b8a07bc09d1085)) (q (w 0x3407b8727138a 0x4e645e84ae81ef 0x17fa0d9c7a90f25 0xd5433341f781ae) (w 0x3043fb875c842f 0x9e60068221018e 0x2c1c47a880d04cd 0x217c068814f012e)))))) (q (q (q (q (q (w 0x8841df876110de 0x15fa133c86504f2 0x53c23e809911ea 0x22cc42f8b0501a2) (w 0x77442189c51072 0x99c11083bf0eaa 0x9e6562819084cf 0x20ac1c281a7040a)) (q (w 0x13543db871703ca 0x934113857b049e 0x161426d88ca851f 0x99c00687270bca) (w 0x13542c240f781ee 0xa460a9887e84cf 0x1bfa15dc52d0959 0x2022165c39d0742))) (q (q (w 0x110403b86ff1072 0x17a41d1889b0896 0x112c37f42d59412 0xbc6225816685af) (w 0x31c11e816d0eb9 0x1c20b6c0ef0182 0x61c337407181f6 0x30403882430dfe)) (q (w 0x1a4032875d044a 0x4b441c81f902da 0x142437f40718bd2 0x1c42d585af0b2a) (w 0xb5409685e905e2 0x14cc2af4071825a 0x20e42d281f902db 0x31c03d875c830f)))) (q (q (q (w 0x2f41e2407b8182 0xb562f489c8818f 0x123a19ac519118d 0x69a1a8c50309b2) (w 0x20e419788e910fe 0x63e0c7819303ae 0x12b2197c0650d09 0x63a1ccc5bd0a2e)) (q (w 0xe452a418f82ae 0x29821e0c491091e 0x53c0d344138a32 0x108e12082470446) (w 0x161a02fc05f0785 0xe6c0c3443b8812 0x11f626d8584830f 0xd44034806505c5))) (q (q (w 0x55c2ef84d9031e 0x14d629a89748a4b 0xf022a9c1f90ac1 0xca22d2ca0b11d2) (w 0x10bc56b45b380ba 0x8c424345db8852 0x1d722f0c571078e 0x8141148407155a)) (q (w 0x101e0b989bd0106 0x1edc1c28b0104f1 0x5cc041807f044e 0x4a60f6812884f3) (w 0x184e06b805901d1 0x19d2147c173051d 0x26fc2e9461780ca 0x245c0c645d38236))))) (q (q (q (q (w 0x170c3db461982a6 0x13540b98083049e 0x120624083c68b87 0x186e06a80d70e91) (w 0x7cc04188f90f25 0x1ac3ae86a90452 0x11344ab463d80ca 0x2bc40ce80888c7f)) (q (w 0x190e09388928113 0xe843d186458d52 0x29bc22086ff073e 0x374205847308da) (w 0xd2c15482508817 0xe7c239464782e6 0x197e17283e88cb7 0x1e42330c17f01ed))) (q (q (w 0x1b9a26ec4dd09aa 0xea41e386638176 0x19ae07b800d05d6 0x19d628c830509e5) (w 0x77c33dc34b0f26 0x1e8c2ec87a708ba 0x1c2e096800d0bd2 0x1c2c3e788d10c79)) (q (w 0x1cf42ec87a7025a 0x342f487a30bda 0xd2c0f2824e8c7b 0x1ea43c98173153a) (w 0x136420381b28e17 0x18f436441b38e16 0x343358789001a 0xf1417386668c7b)))) (q (q (q (w 0x9c40a6470b878e 0x1cf23b0c2370472 0x5fc31e47798bda 0x18d43c9479181ee) (w 0xea41f288e305fe 0x1f1600687910f12 0x21da3fbc5ff0b95 0x199605a82370cca)) (q (w 0x202606a83a90e91 0x18f405a875b0f8a 0x1e9c21a843701ee 0xb0a3e2c00d0bb2) (w 0x48c312823b1606 0xd5410b833704e6 0x1f1400083c7078a 0x1e8c21b84350f22))) (q (q (w 0xea42ec85e90f4e 0x343bc80b50eb6 0x202210bc0f70c7a 0x19941e3462581ae) (w 0x198407b80b50752 0x3543ad85ed0e7a 0x1996006863d01ae 0x15a432388ad0f25)) (q (w 0x1e243d786650432 0x1e9c2f487a30cc2 0x3431e82170bb2 0x10a421786fe842f) (w 0xb541cf899a8c7b 0x19ec3d1466185e2 0x1e9c3c4846f0cc2 0xe2c08d4661801a))))))) (q (q (q (q (q (q (w 0xe6c4168559160e 0x19821c5c4d90a06 0x10cc1d481df129a 0x34331863f025a) (w 0x19ac364821701ee 0x15cc1a841df801a 0x13c40d9455985aa 0x34364800d0752)) (q (w 0x34335878903be 0x77e28787e88367 0x2262063c421018d 0xaec0d3466184e6) (w 0x2c1c128857b044e 0xe6c1cf89608ccb 0x156439681b90b2a 0x4c4354467b85aa))) (q (q (w 0x102e205875b8c86 0x1e8a3bcc0210475 0xf5c1df867b0816 0x9cc3c482b10456) (w 0x85c1d4894d0dce 0x3407b866b016a 0x23ec39e41b38366 0x179410bc00d0366)) (q (w 0x290421d86c68817 0x3dc20580b50877 0xe4c333466b842e 0x1ebe4e282168f23) (w 0x99c35f82c50d81 0x102c10b87af08fa 0xb1633580f7016a 0x19ae4e282670d81)))) (q (q (q (w 0x85a26ec4dd0b09 0x85a21dc40b0876 0x1d5a3d7c40b09ba 0x186c44f47c59482) (w 0x1f1416283a90f5e 0x10ec21a8437042e 0x10ec3d484dc8877 0x10ee20582170752)) (q (w 0x1e0226ec6750cd5 0x85c23e826702fe 0x13740bfc0f70816 0x186e10b840b0876) (w 0x35406b8a050e91 0x10d426e861b113e 0x85c07b83a9086e 0xb1621d82c50816))) (q (q (w 0xb143d4817f0cd5 0x5fe20582170752 0x11dc2f0858d00bd 0x1e5202fc3a905d6) (w 0x2243ca42c589e2 0x1e2a21dca4104ce 0x17c23e8a410112 0x102c10b80f70876)) (q (w 0x102c50e408982fe 0x161402f87de82ff 0x102c07b858102fe 0x17c133803680bf) (w 0xe2449840378816 0x1c1202fc5930b9a 0x3de2c284cd13e6 0x240c0c0417f8752))))) (q (q (q (q (w 0x179c0c0c2990266 0x20e40ef82a68817 0x1bea0efc931055e 0x1e0a01bc0370816) (w 0x10242f842a793e6 0x1e0c23e87088813 0x2bc370440b93e6 0x1b0c2f383a90816)) (q (w 0xde01b87370812 0x60a204c50b0529 0x267201bc037096a 0xec2a582fb0506) (w 0x140c265848d091e 0x85c387440b88f6 0x1c3a21dc037001a 0x137601b86c90102))) (q (q (w 0x14a423c84090ab5 0x17b426e44099216 0x13764ce82fa88f3 0x14dc4ea452982ba) (w 0x14de29b84ac8a97 0x123c24682810a51 0x1c1423d85030816 0x102e25a89db0e1a)) (q (w 0x140c0ac84dd0919 0x1afa26ec47b06a2 0x12d41df84dd0102 0x173604086c68a53) (w 0x137448f45298a52 0xb42204c4b50812 0x1f24360820f026e 0x1324263840b0a52)))) (q (q (q (w 0x28b418b42d1877e 0x2ad4281837d0d7e 0x244429685610ab6 0x9f4141816f041e) (w 0x1b02294c3d70b9a 0x102c16885290102 0x12d41df84c9098e 0x2062f684790876)) (q (w 0x1e0c2f5852909b9 0x132426387090f2e 0x1e6c3c6800d096a 0x20601b83bf0102) (w 0x237c21085731091 0x32168c5030fea 0x20604084790982 0x12ba21dc1db1181))) (q (q (w 0x1f4c13d447980da 0x2414149824884f7 0x1f2a294c22102e6 0x45608d81150882) (w 0x244414182950a95 0x961498024852b 0x1f9c172894d0371 0xa4c406454b8752)) (q (w 0x178614c83ea8b9b 0x186e3c384bd0f01 0x1c3a335c4211581 0x244213dc03704f6) (w 0x83c26e855b0a5a 0x249c392871f0f9a 0x152c3c044dd896a 0x3425a83d704f2)))))) (q (q (q (q (q (w 0xd2c14885cc8a97 0x152c3e4887508f6 0x12d420584c10b62 0xefc00684c9098e) (w 0x130420584dd016a 0x9ec00684c9098e 0x9ee2f68081077e 0x1e4a2a5c1570b49)) (q (w 0x152c3c484bb0a52 0xefc3878217096a 0xdc3cd827b0502 0x152c29487808b4b) (w 0x132414083bf0816 0x3426084b5098e 0x21d42a5870c8a53 0x132425a85290bd6))) (q (q (w 0x9ec14085a5001a 0x12fc3d1427b877e 0xa6c14a85310f26 0x1e6c38782170402) (w 0x9ec01b87d50f4e 0x10241008794852b 0xa6c10087a48537 0x25cc263840b0982)) (q (w 0xa5400684c904f6 0x5ac0c24201877e 0x9f448883330476 0x137405a820104d2) (w 0x102c26084b50102 0x132413d8973098e 0x2061df8295001a 0x152c3c582090f0d)))) (q (q (q (w 0x25cc20580810502 0x3426484c7096a 0x2061df827b052a 0x616214842f1291) (w 0xbec1ae83630e59 0x11ec1a8848d02b2 0x1cec39987350a06 0x12d426484c70982)) (q (w 0x5bc29b42018df6 0xefc1004209834e 0xdc040873d001a 0x9ee263800c8403) (w 0xa5601b80810e7a 0x123c23d84c10e69 0x1ccc28186fb02ae 0x1cf400684b5052a))) (q (q (w 0x80610080370102 0x80414ac4c90e75 0xdc040873d001a 0x15cc148804a8403) (w 0xa542f482008097 0xdc040873d001a 0x16bc28581a6806f 0x16ac2b985971326)) (q (w 0x142c0dd855a8103 0xa560ff88aa8403 0x7860f081d70ab5 0x15cc2cb8993034d) (w 0xcce26589e28537 0x195a1b1c53b1109 0x15cc56f4409960e 0xd843a5440b8b4e))))) (q (q (q (q (w 0xd8e02f836289bb 0x1daa294c25d050d 0x13c4388405f80be 0x137626e85a68a63) (w 0xdde287837710fd 0x1c1229bc5b90aa1 0x189444f454b82fa 0x10dc21a89c50d62)) (q (w 0xea40bf87070f52 0x273c29886fd0e12 0x14c60f687f282ff 0x5fe37c85e502fd) (w 0x1c3a156c2ad0ba5 0x884375455b82fe 0x173611089f88b4b 0x29e22e9c3f715d5))) (q (q (w 0x17a43374625898a 0xb6616c88348cdf 0x23fa27fc1af09fd 0x143f74675897a) (w 0x1cb62238a588dd7 0x24ca2c4c4e70b11 0x134c13c47498aee 0x61e2f4818684f3)) (q (w 0xdaa03dc34300f5 0x2564540436b926e 0x1e1e2f288ae8ed7 0x1cb23d7c4bb14cd) (w 0x2b44433472d87fe 0x133440847c59262 0x1f2e388817d0e0a 0x217c0ad8b070495)))) (q (q (q (w 0x10cc0ef47cd8442 0x1c1c0be87050f52 0xea43e587110baa 0x59445f41df82fe) (w 0x17561428b070492 0x3da3e5c10b0791 0x92207bc3a90bca 0x17543864249960e)) (q (w 0x1c1c2a584d70f9a 0x5fc0ef822101ee 0x12d4153808881ef 0xea42f2858508fa) (w 0x49c50b40f781ee 0xa9e13986ce83bf 0x94207cc17301f1 0x110416b44d78aee))) (q (q (w 0x1eac4ff825085af 0x5cc23d8291160e 0x1e6c01b81b3096a 0x19ea2a5c0f70f12) (w 0x12fc3d185e9018e 0x5f43c4854b0f26 0x6cc39382b10752 0x3dc3cd80370ab6)) (q (w 0x1e4c20387a2818f 0x5f625a84bb098a 0x101e23d82910811 0x10bc16b838b0dfd) (w 0x1e8c16a85e90852 0x12c2038793097e 0x31c096817d0f12 0xdc2ad81b3096a)))))))))) (q (q (w 0x16b2025c0f70f36 0x31e21082e51516 0x1b9a0bec0f70e1d 0x101e364838b8246) (w 0x6cc25d87550f25 0x12c07b80370f36 0x18f22a5c0f70e1e 0x55c5828559030e)) (q (w 0x12c2a5878902fa 0x6dc2a7417d81ee 0x20e446b87928ab7 0x1c3c0d98b05097e) (w 0x12c11080370f36 0x152c3c4817d0f46 0x4b81ee 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,14563614787),(5,1482918),(6,66527433515093),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,80273342496796),(18,77380144655277889844248736),(21,62871669684270893737582734),(27,5839167552),(37,65976536834068),(47,77380661299228738894102552),(49,7084310912915574169664),(54,628946084066479763372562038950),(56,74962293137641972002136184),(61,614085362506304514288669335672),(63,132506654916777),(64,9445818460808339488956),(65,15503605929),(68,761166618121920597),(73,72543998596404359639982132),(77,117110136324243),(83,495453140528185407),(92,12953395353),(94,1116976278525354005),(95,490925348289396781),(99,8707908163811156926533),(105,131952737648704),(113,125906229469332),(120,554003234286264358),(121,118760477499525),(124,628946084066479763374105501856),(136,3910998008641085620268),(138,104465618436238),(148,4685981960860726730799),(149,92918933618712),(151,140750441906321),(156,8560329705971915210887),(157,32040223829836485148057604),(158,161631296610310),(159,104466289696937),(160,218259904036963),(165,88255422209552704338296836),(166,1315106069726666756),(168,8560068465856640852101),(175,810742502202318997),(177,752161617890566214),(179,1085489570752618656),(180,161635054706694),(182,77380144848943670346776751),(183,1040433780048076967),(186,8560329705974398263431),(191,1121495274536755285),(192,2097345),(193,2040040),(194,121509860868160),(195,8892326052857791291561),(199,1044961019779424392),(203,981901280825409620),(205,32038895677780574146494492),(207,855744409320087622),(208,105565801316527),(209,1328598175166021636),(210,4685981958661636603942),(211,12483674284),(217,74959636293042663605313601),(220,9445818459158333653161),(238,1482927),(239,35735805788177),(240,9445818463007429484711),(241,2040024),(251,122406949266701350246432772),(253,3984965149813551693844),(254,132504104681649),(256,9445818464106941227181),(259,990909025942659141),(260,77077581330138582339649705),(262,257522661627091300586346299396),(265,7084401001952498221200),(267,9150346227178059522133),(271,11953940565911115702276),(287,116561924366501),(292,11946786982),(298,1040453574210543748),(300,1144046262788145329),(301,4685752250888431771674),(305,10847153946333888954391),(307,140754200354985),(316,132506655047849),(317,66527232188501),(327,1144051210053664937),(328,1044961022799356073),(329,12953575596),(330,8892267488468502978696),(331,1153061708514443439),(333,1130536013192290476),(334,495453140528439366),(335,69825297276990),(336,17114521793),(338,17114325164),(339,92363339309109),(341,1031423832416747653),(342,9408965509455546138784),(345,468430992672546863),(349,8892375605650314879142),(354,15436071014),(355,1071984270166999175),(357,1117012568382251128),(360,77380144830940815433572434),(361,116561924366473),(362,137455128584412),(363,136354408792184),(364,32039670540121858879045636),(365,213861857525859),(366,108311694327940),(367,109411205955716),(368,116008275722372),(369,124804368744580),(376,132505916792992),(377,12027736550504854511622),(381,116561924366468),(382,125358017388676),(390,13503584177088541343790),(392,999917878962151559),(395,117661570228358),(396,126457663250566),(402,16174948419),(407,76773025234156882953797758),(409,1085497268072390820),(410,4686026999605779816518),(411,15053020595190753755202),(413,112709740839044),(415,468430991934488644),(416,113809252466820),(418,6936790980428728860757),(419,120406322233476),(420,90713736257556),(421,9372026980363983503529),(424,1085493419445657764),(433,9445881515601101832366),(437,34155991754773702092652572),(439,468430992672694351),(442,69826572378191),(443,9445777926762090168493),(444,119860593524904),(445,10810269458237556883522),(449,118761685926095),(453,1116958682647896089),(460,70126220951315329720467518),(478,572019281996062807),(480,8560320698774942154901),(485,122060220833945),(500,382843355748802585),(501,15503704233),(502,126457663250599),(508,977398225181523992),(512,140754200223897),(515,1116976278525190177),(516,1892524),(517,633896635297792659343919120552),(521,4685981958661636636759),(529,846776247426293908),(530,15089819494548301324294),(541,1044962122512343215),(555,28412966863720976195166212),(556,68916630981380948010377385),(572,76775645027646455489609894),(574,140754200338601),(576,3726688205987186515988),(616,16712081639),(619,16845881510),(622,9445858997602831007953),(626,508963938873499696),(631,508942496181723153),(632,255),(633,38387564232378275183910982),(634,292768063861006357),(639,4132561606655657517102),(640,1639370194458083372),(648,8449626711987856973988),(650,1148550411030593717),(658,1085493416425758873),(659,56631627538470),(660,864796144500637868),(664,122105677222655503727239217),(666,140203236507855),(667,38387564205351728073662512),(669,1080995317645164718),(670,1144046262788145326),(671,1144045712428351662),(674,57180980633668),(681,77380144857964063808151721),(684,1085493419043004580),(685,4169459613796068098093),(708,279807395833728110513388732462),(709,1153058409979633880),(716,1148538865957093530),(717,1144045712428294318),(722,117110136447109),(729,468418346409467921),(737,1157565308678758569),(738,17114579134),(741,14905541226988472623148),(742,125906229338245),(745,14430150789),(747,1040457421158785193),(749,121509860769844),(751,1031423831812808851),(752,15503728809),(760,16711876801),(761,1751936540138848260),(762,127006479278144),(763,1769950938648330244),(764,1787965337157812228),(765,414377898519330836),(766,1751958533056086060),(767,1823994134176776196),(768,3318039),(769,1842008532686258180),(770,486445941139333188),(771,14496768148),(772,454899300049502253),(774,8412674663849263308932),(775,15503532179),(777,47830433693703),(778,262470492037476332793191841836),(779,68915007406661793318207588),(780,70126147164342885991891080),(781,8855473108647326589028),(783,3219749),(784,3252517),(786,62129185644621),(788,3252519),(789,584377824689863841435209760933),(791,1769972931565568044),(792,10847153946334090280966),(793,1783483730447679532),(794,127008962560169),(795,1819512527466643500),(796,1842030525603495980),(799,2097407),(800,14499618272979467206722),(801,508942496047505425),(802,74958714018894319236644889),(803,9372026980363983536297),(804,1012666085185398941849200246788),(805,3252549),(808,3318087),(810,14942340130748496445506),(811,15503704236),(812,14610298737421724516418),(813,9445818454210262966432),(814,1153054010456604885),(815,887255859863134233),(816,3726625144595340828697),(817,1116958683990237205),(818,1085495069048668326),(819,32039965719552235623956508),(820,3318109),(821,77380144817411868233998356),(823,132506722082992),(825,92368775725188),(826,4686017992406793510960),(827,954843394345042004),(828,864771401797632064),(829,77380144817425069018349737),(830,32946918338680239438708780),(834,1143994578694602878),(835,1080944183911415920),(837,981902380337037398),(838,1035908187637710950),(839,684627416702812184),(845,118757994471433),(846,981897982155816976),(851,441403896880578610),(855,14430150804),(859,292766964148117536),(860,810728206269186100),(866,92364681191445),(870,38387564232378275183771710),(875,54429382639636),(881,12885934144),(885,108099036648620036),(886,544992186538844167),(887,1153040266158547149),(888,981897982155882520),(889,2150098844208105591415719610859524),(890,572019281996062790),(891,544994935452770340),(895,1117012568181407864),(901,262470492295757778020496277524),(907,1044962122311188649),(913,1026941674273022120),(918,15503909017),(924,8707854098071546609758),(929,9445818464106941554893),(931,1153058959466922157),(932,16845365342),(933,9445858997602831007948),(935,9445813955008682172564),(937,92363339079705),(938,15503630505),(940,292763116058705949),(941,74959341208192825361399833),(942,1116972980930379896),(944,88255274473445787856699396),(949,18777455061154226417482989511427604516),(956,270245116042616837),(962,2150158273491163044394182490865668),(963,2040021),(967,8449424029661579591814),(968,279806488844215496012227690524),(972,12080627764),(974,292763115253374996),(976,292768064666312721),(980,56631157776466),(981,1116958682648125493),(982,1556661),(983,60480052568151),(984,382838957635182617),(985,9408812373322977894598),(986,508942496181903392),(987,1071984270166614182),(988,572024230469492798),(989,1153061708313116883),(990,17282012711237326575327518455906025508),(991,51682885394454),(992,9445795936212126179476),(993,140754603049180),(994,9445881521098727342300),(995,270245118056046617),(996,131956831363177),(997,3136252770842604445716),(999,14496768136),(1000,990909030104211609),(1003,12950091770787864870978),(1004,1148515773259808937),(1005,2089126),(1006,2089138),(1008,14430126233),(1009,572017632124526614),(1010,572017632124526662),(1011,47834460618772),(1013,127558852591785),(1014,17114562748),(1016,140754603065516),(1017,14905446628856040955950),(1018,1153054011127726268),(1019,2576128482901765028581510140182532),(1020,1458239),(1021,12752068743),(1022,468429891147554852),(1023,1153042463503818926),(1024,140202229817554),(1025,572019281996005438),(1026,12617949332),(1027,118761551708356),(1029,1071984270166769833),(1030,12752117929),(1031,66498779274588898083504276),(1033,1581237),(1034,572024230469156911),(1035,118761685827763),(1036,140752253845613),(1037,92369782513728),(1038,14497276102),(1039,9445818464106941554896),(1040,1728678),(1041,1153043564894748877),(1042,46733808001044),(1043,17114505404),(1044,1153061706836607129),(1045,1144046262788087982),(1046,9445818460806795600041),(1047,572008835561537558),(1048,45633759518740),(1049,140754603065566),(1051,1035926876180766772),(1052,12685058222),(1053,454899300049461268),(1054,55531511914578),(1055,1044961022799618212),(1056,508962288934977606),(1057,1482900),(1058,137454121795771),(1059,124259512541371),(1061,77379369892026792297881694),(1062,32039855016569794759639046),(1063,124259512500402),(1064,83568588398613),(1065,1026926273861558336),(1066,55531511914516),(1067,98961750958101),(1068,1026919676791791668),(1069,8892402627796626964589),(1070,14647138180723541983236),(1071,12617949348),(1072,1017928977325973682),(1073,105011884277870),(1075,1153058958325833902),(1076,125906699329709),(1077,1044961022798503973),(1078,67623992074260),(1079,103366241173637),(1080,454914145603788825),(1081,5940540704604232859676),(1082,131956697145449),(1083,382835108740366361),(1084,1728702),(1085,1080947480969519125),(1086,810694664318558216),(1088,69825297104947),(1089,17593863929861),(1091,8560320698775009263749),(1092,122105677222655503525879852),(1093,238708374114467845),(1094,454892702778204165),(1095,105007723020320),(1096,62870525954606528277348488),(1098,508942496182009901),(1099,137454121820307),(1100,454910295635566617),(1102,122060287959253),(1104,468425493705179204),(1105,8117540288163107889312),(1106,88515048620092),(1107,4058752127208035762198),(1108,69825901322327),(1110,572024230469492830),(1112,16711868609),(1114,118761685827731),(1115,54406975053915478273982472),(1116,8412580035474758303764),(1117,495453140528439334),(1120,1071984270167023791),(1121,126457998540934),(1126,9445818452011172618400),(1127,4685981958661636546622),(1128,118757994471557),(1129,1071953480082833553),(1130,9445579741980743319620),(1131,15503605935),(1132,56631157776406),(1133,14899929301),(1134,544758000333760900843413717028),(1135,1153058959735431356),(1136,25994340330651076257693700),(1137,56630687973398),(1138,1044962122310688903),(1139,8560320698771720708229),(1141,508963937061117969),(1142,11745460393),(1143,15503605895),(1144,495453140528324646),(1145,1153061709118161007),(1147,4685981958661636489264),(1149,1581225),(1150,572019282063188062),(1153,140750441799840),(1155,8855473082259450224692),(1156,1044962122311188615),(1158,292749920375586836),(1159,118761551708308),(1160,12953559214),(1161,1071984270167023814),(1162,1581222),(1164,9445795941160196800676),(1166,1433769),(1168,1026937271394050132),(1169,1080990362527146085),(1170,9445818455310043119823),(1171,1026919679208005684),(1172,108307734503444),(1173,9261305965378909757502),(1174,56826191711672146827321412),(1175,382843355748802580),(1176,140754602934462),(1178,1010193228233142062752431980610),(1180,3173137230899041058820),(1181,17114693845),(1182,140752253845691),(1183,125358017388709),(1184,7969961829219655696446),(1185,14942159953224739758086),(1186,572019282063188035),(1187,77379702055031054783651988),(1188,981897982156210240),(1189,1144034165945630846),(1191,792726454291169289),(1192,69827176046639),(1194,109408386940936),(1196,58830852235300),(1198,468430992672219143),(1199,468430992873758767),(1201,468430992672809039),(1202,468422195505823751),(1203,486445941273698372),(1204,12953493668),(1205,33853944758301934177763372),(1206,454892702778163205),(1207,8523702366),(1208,69825297129531),(1210,17114710238),(1211,990910129817288852),(1212,959366238378950809),(1213,572024229194244175),(1214,108312969494662),(1215,68916630846242718391238756),(1216,127006345150599),(1217,105011884277854),(1218,14610325770565971460142),(1219,132506520879292),(1220,58830852235332),(1221,69826370846779),(1222,8560329703775375245478),(1223,131404458352762),(1225,1085495069049110703),(1226,50583642480708),(1227,468429891281420293),(1228,123314344765348847867699266),(1230,140751247286460),(1231,1026940575633998021),(1232,959376134184804486),(1233,7181320242),(1234,122060220711065),(1235,1153061708514369741),(1236,1144046262788169902),(1238,8191336257911895769230),(1239,31435871794158843363450912),(1240,130307430326404),(1242,807168341448901064183173906457),(1243,468430991464718404),(1244,8560081976655523119113),(1245,292766964148019217),(1249,137455128641756),(1250,2039961),(1251,118761551593620),(1252,1153058959735431388),(1253,468429892288561160),(1254,1035946675981140105),(1255,92364681420821),(1256,972875386315767943),(1257,1080989266169765993),(1260,8486475169637500248198),(1261,126455112474729),(1262,1126025815689494701),(1263,8892375604550803300525),(1264,131952670613609),(1266,118761685950662),(1267,959366237707739270),(1268,572019281391935567),(1270,468429893161099300),(1271,1035925232349929606),(1272,140753327792316),(1273,55531042127892),(1274,508966138433806372),(1275,52232909922324),(1277,990910679573217413),(1278,238708374383042582),(1279,98410317651988),(1280,1085495068914647204),(1282,5704802357),(1283,104457631604756),(1284,1085489570752233617),(1286,292763116192899092),(1287,382841706011574301),(1288,121510263562405),(1289,572019281391763503),(1290,292768064196575261),(1291,17593863929873),(1292,382823562458898449),(1293,9445732883617715323025),(1296,1153058409308528856),(1297,16712007895),(1298,1085495068914892964),(1299,6308945987),(1300,1153042465383120991),(1301,132507057561732),(1303,56630687506451),(1304,138003609223383),(1305,999920078052401305),(1306,1085493417432391844),(1307,15301853284),(1308,1153061706366836926),(1309,262474119626695511910847709250),(1310,508967238012248081),(1311,122060489294039),(1312,16712081577),(1313,77380144848956864486310063),(1314,544994935452770371),(1315,572024230469419055),(1316,1360019),(1317,105015508582569),(1318,75565981140045614954446896),(1319,544996034964373574),(1320,9224435007316671479828),(1321,10268770325),(1323,17114800343),(1325,130618134431408136),(1326,70126220951341720818466950),(1327,761196308224704647),(1328,495453140528414807),(1329,70126220951341720818466953),(1330,12752216230),(1332,544757998046166471821327204422),(1333,140752253198397),(1335,1153042465383112864),(1336,1153054010523426989),(1338,8449500604049652498496),(1339,9371513495230343659596),(1341,508963937866604583),(1342,14430150852),(1345,69826371084375),(1346,2576128491667288936085707345477676),(1347,544991085618315332),(1348,119860794368133),(1350,9445858997602294005933),(1351,1022438075987951764),(1352,136905372795096),(1354,262463237744553761983627837444),(1355,2435177404754204606468),(1356,2109625644048984270390312673910788),(1357,130857454854310),(1358,130857387729065),(1359,5152328797761643523430703074508974),(1361,3910970977696532979718),(1362,572017631654699070),(1363,2040023),(1364,140199679328422),(1365,122060287959187),(1366,1044931881915957381),(1367,140753327849651),(1368,954809304047886357),(1369,116551789518869),(1371,8191327264457878454404),(1372,69824827506767),(1373,17114734814),(1375,4169459613798215843917),(1376,77380144817425069285744660),(1377,69826370871355),(1380,17248010304),(1381,12752044083),(1382,141299324682292),(1385,71939609680763667063554182),(1386,1085497268072390852),(1387,981897982156111924),(1388,4169464117396165238792),(1391,71335183677961894102401192),(1392,15089828501747556081668),(1393,98966247743509),(1394,1085493419445690537),(1395,1085493417432424617),(1398,122060287959206),(1399,1035941177348726927),(1401,12752167078),(1402,572013783833829438),(1404,122060220711078),(1408,132503634845865),(1410,125906699329705),(1411,1564844),(1413,17046683712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510461,get4 s2510461 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510461 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c0c7883f05a5 0x108a07bc47b02ae 0x61c295807b0aa6 0x10a416b86ff0736) (w 0x1e4c0968071085e 0x17a429287890976 0x1e6c01b81b3096a 0x1ee226851480e3)) (q (w 0x12fc3c480f70f25 0x5fa07bc4b5098a 0x1c3c025809d1086 0x5fe36286b082fb) (w 0x1b7a0d9c39d08dd 0x162a169c71f0176 0x1ebc3c145158bc6 0x12d404484e90f1a))) (q (q (w 0x179423e82670306 0x20e4211408982fa 0x12c33187268307 0x1c40be44238112) (w 0x224211804b017a 0x12c07b87a28097 0x5f41df82170846 0xf12025c0890f36)) (q (w 0x12d41d487e7018e 0x1c12038c04b001a 0x12c0068089898e 0x31e15a886c817b) (w 0x9cc3f3886b0475 0x3de00684b50176 0x5f6214844108d9 0xb4441c81e10575)))) (q (q (q (w 0x92a0f0c50308f6 0x18ac19942178af6 0x12d44ed842388f6 0x7844ed45258a06) (w 0x2f42f482d10a4a 0x12c00684b50752 0x2f6025800d13c2 0x12a0f0c0fd083d)) (q (w 0x13043c0427b84f6 0x9e213dc27b05a3 0x9ec13cc0bd07ae 0x28d213dc04b001a) (w 0x9a4172823b0286 0x2f41d48071078e 0x130438f40718a06 0x1c426082d28753))) (q (q (w 0x9e413d804b001a 0x12c00682790752 0x20e449e81a680e3 0xb4626382d084f3) (w 0xb8a169c4c70d7d 0x61c00b80190026 0x10a4217857311be 0x9ec0ab855906a2)) (q (w 0x1c605e80710bd2 0x16aa13dc9230c35 0x89c10443518ae6 0x21d400642098af6) (w 0xd2a292c0710096 0x12f438f454b83ca 0x132439245538e4a 0x3dc03886e48ab3))))) (q (q (q (q (w 0x12c01b852508f6 0x1564025800d0992 0x1f240258071001a 0xde0258071001a) (w 0x149401b89290bad 0x1c443d40f7817a 0x3dc025800d0992 0x1a403282dc81ef)) (q (w 0x175c07b85df031e 0x2f4025800d096a 0x343e480370a4a 0x1c0401bc04b00e2) (w 0x1c610e82388097 0x2f62e58a130c6d 0x20ec11d81490de5 0xdc3c3870081ef))) (q (q (w 0x1d1c3e1418f8e1e 0x5dc56545258b26 0xa0c48882370526 0x5dc0d3458b84d2) (w 0x4a415380f68bab 0x143c386870513a6 0x1bf44f884f70a16 0xa9e27887110e12)) (q (w 0x71415f8aaf0ff1 0x102421682a704d2 0x35c01b87010df6 0xafc29882c0854f) (w 0x16c2ff45318b96 0x6a4388870d0a62 0x1bec20484f10bd2 0x3b415386fd0e12)))) (q (q (q (w 0x1be40c780d701aa 0x1d4c37d418f81ce 0x1e408d418f831e 0x33c1e842a78896) (w 0x16541da889713f6 0x1ffc0bb84d68813 0xa642c582cd0b56 0x1be421685ed059b)) (q (w 0x1ac40c7804b0266 0xafc1448aca831f 0x223c12845df846e 0x18ae12c818c8c37) (w 0x177a0ecc1d9034d 0x7b407b45df82e6 0x99e2f282668c7b 0x12b438b88d71055))) (q (q (w 0x5cc2d583510aee 0xe2e1c585de8cc7 0x15322efc17314b9 0x1eac39346c58726) (w 0x99c393838b04ce 0x1bfe4d484ac8717 0x63c133838b0e79 0x186a1c5c18f0bc2)) (q (w 0x7ac4dc461b8246 0x172a3a3c2c301da 0xd243a3475383e2 0x9cc4ff861a8693) (w 0x11ec0ac88868f9b 0x1b6421680808fa7 0x1f7e21686d88fab 0x1c5c0f287d51055)))))) (q (q (q (q (q (w 0x16ac1a884d7095a 0x18aa1a8c7df02e6 0x8e438b8143070a 0x5cc10c857b0f6e) (w 0x8c36b84868c57 0x130c29885ff0042 0x1b8436a86e90dca 0x15431586470dba)) (q (w 0x9a413883510bd2 0x3b406a80d70692 0x5cc3e6803701ce 0xd4601b83508693) (w 0x298c36bc57310cd 0xa2415e81eb031a 0x50c0b9825111ae 0x9a411b823b0432))) (q (q (w 0x1f343ef83d706a2 0x2a121a8c03702e6 0x2054243848506ae 0x15a42b6822d1102) (w 0x2a945418934890b 0x17e4319851f0252 0x9ac242896d15c2 0x4a606b80d51076)) (q (w 0x35c094863d0579 0x1bfa31ec4c30253 0x7042d6808d0ae6 0x80c0b9818d0386) (w 0x1b9409486dc8383 0x1f3443a86e10daa 0x191c374828902e6 0x70e0b987cd04a2)))) (q (q (q (w 0x15458381c10d25 0x94446b81c301d2 0xdc0b987cd0fbe 0x18ac47285de8387) (w 0x151c094462b8af6 0x1ba437286dd0b7a 0x15407486e10daa 0x15a40a181eb031a)) (q (w 0x9a411b823b057a 0x94432381c30512 0xf5c31581730f9a 0xb8c16f87168253) (w 0xb8e2a58a9c8387 0x49c1a885e90251 0x4a62788349023e 0x20b40ef83a30d2d))) (q (q (w 0xd262f481730cca 0x1d1c11381bf034d 0x1b440d081230c36 0x10b40b9866304d2) (w 0x4c40e041bf89e2 0xa2458384ef0d2e 0x13c40b9825111ae 0x102407f41c18e4a)) (q (w 0x45422f8467023a 0x1c5c41582a903ce 0x15ec11382290f6e 0x3fe278842d02e6) (w 0x3fc30d82690381 0x1b4409180ed00aa 0x10b40b98349037e 0x3fe01b81290e32))))) (q (q (q (q (w 0x1994128898f0401 0x9a411b82190ad2 0x2060b985e90102 0x1b5c036c06d1255) (w 0x121208ec28910ce 0x4a611d82390436 0x2522036c57300d9 0x117420f811700f2)) (q (w 0xbf41e98807012e 0x1a640a88063076e 0x3b408f86d30242 0x6f4289818d00aa) (w 0x1cbc21681730b5a 0x35c3794097806e 0x15a402a881501d2 0x9a40dd8237031a))) (q (q (w 0x50c0a4806d012e 0x130c0d4811d0252 0x235c3998289160e 0x1cac0b9864704a2) (w 0x204315873b0e6e 0x13c401b872f085a 0x3fc38986e307ae 0x16b2036c18f0716)) (q (w 0x1fcc07b40819362 0x7b428f81d4812f 0x80c4a780e881ff 0x45e1448b070c7a) (w 0x1dc03a853d15a5 0x4c408b82a7022a 0x1b9436e81df0d26 0xf5c37086d50dd2)))) (q (q (q (w 0x8e40a1857b02e6 0x133c26980830432 0x45627881730f9a 0xa3408bc2b501ed) (w 0xe2c08a818e823b 0x39c06a81f6822b 0x48611b896d056a 0x9b413a88890581)) (q (w 0x48c128861b0512 0x9b413a86368253 0xafc3a982c282a3 0x5442e580fe837b) (w 0x1cc0b481bd04ea 0x17dc2ff860b0c4e 0x3b406a80d700b6 0xdd43688123121a))) (q (q (w 0x1c54392879903be 0x134c24b81150e42 0xd6a039c06d031e 0x3fe27c82e90726) (w 0x10d41d7858f082d 0xcdc27c86c4822b 0x9dc31b41699506 0x51c37941bf84de)) (q (w 0x5a428f81bf0476 0x35c06a8ae10bfe 0x25b417787fc837f 0x87404a41c18292) (w 0x45419b86030762 0x42c084810301fe 0x1bcc28f8168812b 0x8ec10e81470c06))))))) (q (q (q (q (q (q (w 0x3a402c8095046e 0x1b8c1ba81bf01ce 0x1cec39b872b0da6 0x133c39981c109a6) (w 0x189432c4095896a 0x40e1f1885d075e 0x202084c35d05f9 0x254389408184d2)) (q (w 0x17840c7806d00e6 0x8c243406d831e 0x176422687c48047 0x6543f940738b26) (w 0x17fc04ac531037a 0x28240928690832b 0x75613986ac837f 0x7de13482b91499))) (q (q (w 0x8da100c21b046d 0x93410c823983aa 0x1acc0c786b502e6 0x63c0b9891500da) (w 0x9c435b823a80db 0x11cc37786f0831f 0x10b4099817d14de 0xaf40728ad882fb)) (q (w 0x13dc2448233057e 0x9d617284c513e2 0x24ac07282ff064d 0x9d41348173057e) (w 0x16341e985bd05ca 0x1314216809d0aea 0xd84452846e84eb 0x16ac2d3874b04d2)))) (q (q (q (w 0x9d623f842d04ea 0x1b8436a863902d1 0xa342dc828b098a 0x10dc21980ad04ea) (w 0x1b4c05686090dca 0x16341cc4275815a 0x2c0433742b98ae6 0x12b41e9852b133e)) (q (w 0x15cc2ba85970b2a 0x19921a4c4d3085a 0xd242d585a7038a 0xd4626981730693) (w 0x11fc216809d04ea 0x1b94262848684eb 0x15d41e982e5015a 0x1daa1adc42d013a))) (q (q (w 0x1b9c37286d5098e 0x47c36982bf051a 0x2b41ad84dd08de 0x10b421b84350866) (w 0x8bc118835108fe 0x27413a856d0436 0xc5a117c47f085a 0x6841a54275802e)) (q (w 0x133c23d80f886a3 0xd461a885aa81f3 0x12bc256838504e9 0x16541e9816f05ea) (w 0x133c23d85750b2e 0x11ec267837706a2 0x9d621685b10dba 0xf5c13a867b0db9))))) (q (q (q (q (w 0x10b403680ad013a 0xa1a117c06d045e 0x16ac2d381c514ca 0x1634433427589ae) (w 0x9d414482a90b7e 0x260c26b435182e6 0x10b41a8435b8b1a 0xbfc28b87e486a3)) (q (w 0xd421bbc635153a 0x2b4367422f845e 0xe2e0988a0886a3 0xb721ccc35100d9) (w 0xbe417a80170032 0x6417083d28813 0x105e00b8013133e 0xdc36c822f0731))) (q (q (w 0x1c5a117c06d015a 0xca417282ff151e 0xb94547445f8656 0xf418385df064e) (w 0x117c1c983370c06 0x37c0ca446787ae 0x65605080b101ae 0x1b841bb81030db9)) (q (w 0xba43c244858daa 0xc9a261c32b0652 0xc1c1f28207840e 0x130c1c983370c06) (w 0x47c07280f90dba 0x28405885b1013a 0x2b436a86e50dc2 0x3ac02c85fe81cb)))) (q (q (q (w 0x10cc21a80e5012a 0xdd42648195090a 0x1b4c37086e50daa 0x2b43ef80a10162) (w 0xdcc4c240e5806e 0x6561f387e310ba 0x1b9a072c0e500d9 0xe6403680e5015a)) (q (w 0x1b401b8ab081cb 0x39611785e901ca 0x1b407285e106a1 0x43407f871c81cb) (w 0x6f432c80f9021e 0x1a5c4a185f90262 0x1c842d8805d00b2 0x2ac04f81230e2a))) (q (q (w 0x2664193422f8e4a 0x133c1ef8ae10e3a 0x10d4117846701d6 0x1c54390809d0866) (w 0x1c94055809f0246 0x9d42898b06845f 0xd6c1bb874b0b4e 0x5cc2648375045e)) (q (w 0xdc38c842d0e26 0x1b437c87250da2 0xd2213ac0e50e4e 0x10b40b9867b09a6) (w 0x1b404e82750df2 0x9d601b80e50e32 0x5a40de851f02a1 0x40c06b8ae11286)))))) (q (q (q (q (q (w 0xdd411783770e3a 0x1c9438a87210992 0x48c01b8719085a 0x1b436886f90156) (w 0x8be07287270e26 0x9d411785411599 0x23ec37c422f81ca 0xa7a072c0e5045e)) (q (w 0x6543f183e303a6 0x8be13380e4832b 0x17942018a210e9d 0x8be117839884cf) (w 0x99e201851504cd 0x39404e80370e32 0x1ba2072c22f00da 0x10b4039422f89e2))) (q (q (w 0x2b407286e900e7 0x2b401b86d900da 0x1cc394427580da 0x9d401b871901ca) (w 0x9d612f828681cb 0xed420f85ab151a 0xe841ce86f10b2a 0xf821a4c42d08de)) (q (w 0x217401f8307040e 0xd3419b86590c06 0x10cc22584410de2 0x212103c6c3000a) (w 0x21617e80350062 0x2141e9857d0105 0x1e4358808581f2 0x81c19c835b873a)))) (q (q (q (w 0x2940838101022a 0x13243598375016e 0x1b2c21686c90d8e 0x494348806d013a) (w 0xdc35d811f0d5a 0x22440d3437381ca 0xbf403b80350062 0x119435880f9010a)) (q (w 0x107c48783d301fa 0xd63788595076a 0xdc35d842d040e 0x16e42c4854e810b) (w 0x3f6146828b056e 0x7c40f6825b0c6d 0x96e080810509ea 0x87c11a856f12c9))) (q (q (w 0x172c07e854f036a 0x192c12d82b70b72 0xcdc32a86590c06 0x141b98085069a) (w 0x81c1a481050d86 0x2940838101022a 0x13243598375016e 0x1b2c21686c90d8e)) (q (w 0x494348806d013a 0x1aec08f82b10d5a 0xd2042c0e5006e 0x1aec216820706b6) (w 0x182410f4035806e 0xfc1f083270ade 0x172c325885d060e 0x195432c860304b6))))) (q (q (q (q (w 0x21401a834d066e 0xac409286910692 0x81c08f86c3000a 0x2940838101022a) (w 0x1acc1ba86ad016e 0x10b436486c70992 0x39401b86bb0d96 0x1ac201ac06d013a)) (q (w 0x3f635a808591f6 0x29a201ac0e5006a 0x1afa080c5b90a92 0x2a0c0b4820701f2) (w 0x1a4431c81310202 0x7b4183828b0d62 0x17fc15f81f303e2 0x2dc05282730eb2))) (q (q (w 0xdd42648005013a 0x1b2c36186c7012a 0x1b2421680350d5a 0x1b435980370d76) (w 0xd607280fd01ca 0x117a04ac11f037d 0x134c2ff805780ae 0xe340f786b10c6e)) (q (w 0x14504846f0d22 0x3e62f4842d0d86 0x134c2ff839500ad 0x7bc35886370c2a) (w 0xa2c07c81310d22 0x25415f82c3051a 0x10b43618005040e 0x65202bc0370d76)))) (q (q (q (w 0x1421a83af08ae 0x29a42b3897a812b 0x15c21b83011572 0x15e01b86bb085a) (w 0x131c35f867b0d61 0x294139809500ae 0x27424b86ad016e 0xdc35d842d00da)) (q (w 0x150407286b30d92 0xb3a02bc2b10bd2 0x169c14185570526 0xe7c37885950b56) (w 0x4cc17885e908de 0x14b42af4095885a 0x27c42cb891103fa 0x116c37885091386))) (q (q (w 0x5f417880950882 0x10b402b86b50266 0x17a407280370d76 0xd607286cb006a) (w 0x27401b82670d75 0xd6072806d006a 0xdc07280730d75 0xa244394035806a)) (q (w 0x1b3c03287fb01ea 0x20a00dc01b0dca 0x201a02bc2370432 0xbfc1da832305ca) (w 0xe740bd8053002e 0x19cc03080750742 0x101406480c30d2a 0x10b4219846b071a)))))))) (q (q (q (q (q (q (q (w 0x49408f84c9080a 0x1c44523862e80a7 0x3640a286110e12 0x1efc1f083070dd6) (w 0x15a411d80dd00a6 0x8dc10e821b0ade 0x19ca029c273013a 0x14c15f82891302)) (q (w 0x30c04e82370432 0x15c38782730192 0x15c386809d04e6 0x274202801b04e6) (w 0x6e01a80c90186 0x1a52029c4050c0d 0x14c01a405783e6 0x20411b401b8036))) (q (q (w 0x201c10c857705c6 0x5cc410824d049e 0x32404e8405085a 0x240c488884a80a7) (w 0x4dc51985ed0866 0x1022036c6850cf2 0xae449584e30626 0x11ec4d840818b2a)) (q (w 0xa24040857f0b5a 0x1bea040c17b04a2 0x2042bb85ab0bda 0x162c37d4081885a) (w 0xb3439f40818102 0x20440340959592 0x14c04e80951042 0x30c064806d02f6)))) (q (q (q (w 0x14c40d842d080a 0x2742029c0350036 0x3cc0364081880a 0xedc2be842d0102) (w 0x14c20289c7121e 0x22da00dc01b006a 0xb943e7805500c2 0x1c9c2648821100e)) (q (w 0x1ae40bd84050e4a 0x14e01a80c30192 0x243c1db80f30d71 0x274401a8405138e) (w 0x1014029890f0afa 0x201a00dc01b006a 0x4c00c82e105ba 0x29bc32e839f002e))) (q (q (w 0x17a4202842d08e6 0x6c030c12d00a7 0xa4c32b401b806a 0x165c285802480db) (w 0x6a012c5ab0b5e 0x9cc36c40818f0e 0x1a433b4095806e 0x8dc04e8a5f01de)) (q (w 0x1c0430780830432 0xd40408719012a 0x2e43804083806e 0x20401a80830e5e) (w 0x20e01a812d006e 0xcfa04ac0c30d0d 0x132c21140a5871a 0xabc43340b78a06))))) (q (q (q (q (w 0x285c34a40d98b26 0x6e42ca840881cb 0x29c458340f39392 0x1d2c1b283d481f3) (w 0x14a07ec5930f86 0x184c3794101826e 0x8ec0e38147020b 0x4cc01282691222)) (q (w 0x1c2437e80ad0382 0x2745604025898e 0x57c1e9410787a6 0x7f40b641158926) (w 0x582099c27d1222 0xa04110896910de 0x271c01d897882bf 0x32c20282210c1a))) (q (q (w 0x142449f824282c3 0x243c3e089c70afa 0x290c0d34169885a 0x15cc2cb82911602) (w 0x1b020b6c4d90a06 0x704082417d8f5e 0x105a082c23b028e 0x65632e87c10a12)) (q (w 0x166412f8297034d 0x24c20dcc3b5087e 0x149415286f1087e 0x18421686cb134e) (w 0x14940dc87ec837f 0x6406741b9885a 0x269c0dc8013082e 0x107a0dcc0dd085a)))) (q (q (q (w 0x16ac285844104ea 0x10b42ca83b51386 0x145c3d787948383 0x7f6337855f09a6) (w 0xe7c4e185971602 0x1e2c0e0894b0a12 0x6e60df842d0372 0x652103c42d00f5)) (q (w 0x65621684050196 0x27411e894f01d9 0x16940b582fd07a6 0xcf42ca83b50b56) (w 0x7f211ac1f9085a 0x8d44a58509073e 0x1ba40ca86cb0246 0x7e4103878b0e7e))) (q (q (w 0x6562168a7104f2 0x134c28b87af0e69 0x2c040fec66f0abe 0x14241cf89c30b2e) (w 0x1ccc21681c11292 0x2c1c3fd86788383 0x110420f80fb0b4a 0x10b45388595076a)) (q (w 0x14241cf81fc81f7 0x7e439980fb1292 0x10b40e08a7104f2 0x112406c85d081f7) (w 0x7f636580d98a5e 0x174206cc0d90e7d 0x14bc29284490a52 0x77a103c42d0fda)))))) (q (q (q (q (q (w 0x4c437486ab015a 0x81c394844b02ce 0x1840fe842d01b2 0x11644e340d9885a) (w 0x10b420287d10196 0x192420a885c83fb 0x1a24341864115c2 0xbbc174830d0d02)) (q (w 0xc142418a2f053a 0x1d7c365879508ee 0x134c03d878b0f3e 0x157c2b084f7096a) (w 0x9e40e381f90a66 0x29c41cd83690a82 0xce421680d903fa 0x36650b869880f7))) (q (q (w 0x47c3698131015a 0x18435a844b02ce 0xa1a0fec42d0e26 0x270c2d5825f0a16) (w 0x10b42ca83b5083e 0x3ce0b680f2840f 0x10b420280cb01f9 0x8d6170880681fb)) (q (w 0xed42cc87d104e9 0x14a2121c42d0fda 0xe0451c87bb0fa2 0x96e224840508d2) (w 0x14e40bc83130965 0x1374202882882f3 0x1b8a133c42d0b26 0x14ec2e842758b62)))) (q (q (q (w 0x1c1a13ec1a10a52 0xd8a14bc70d097e 0x1fb429285290342 0x112429a42af885a) (w 0xae65388278856f 0x15bc166c6091545 0x6740ff802a859f 0x13fc11886f68057)) (q (w 0x4ca118c2c301ee 0xb9420484b5014a 0x2dc08a840b0e0e 0x15d42ca82830502) (w 0x140c4e487f50ae6 0x246411e83d2814b 0x4ce0ff81a6822b 0x16544f3817906f1))) (q (q (w 0x11ec2d5894704f2 0x146c184829c847b 0xba64b7879e84f3 0xf9a015c0770055) (w 0x1ea4182856b04c6 0x2c4050860285df 0xa143ec883885fb 0x31434743078442)) (q (w 0x93c40681710306 0xf6424d43098b4a 0x524011430d8ad6 0xa2409f40239116) (w 0x50c172880e827f 0x16b427b86f70906 0x2c1c3fd431388ee 0xd2601a86c0867f))))) (q (q (q (q (w 0x12321adc4c70e65 0x1f321b0c36106ba 0x23b415c4373815a 0x25fc0c1437794e2) (w 0x5c62d2816b02e2 0x1b021c0c4c10f29 0x1d442fe43998982 0x35c0a6861d0be6)) (q (w 0x8ec0e5821b043a 0xafc11b80e7031e 0xf5613980ad0586 0xf541efc77901d9) (w 0x1bea1eac273015a 0x1bea080c6b10202 0x15d446e40a5814a 0x11dc12383130286))) (q (q (w 0x1c1401286ce8627 0x10b437d86f9014a 0x1f02012c1010bd2 0x25e44e381690916) (w 0x17a421680cb080a 0x57c37d41018442 0x9421685e914e2 0x962f4842d014a)) (q (w 0x1bf413483510209 0x149c0e886f90e12 0x922052c7050f5e 0x27c42d5850b0aee) (w 0x1c142938165014a 0x17a421687070d62 0x1a52052c9db00c2 0xc9c178805d0262)))) (q (q (q (w 0xc1408382e50812 0x17a438386b10df2 0x10b416a85950aea 0x2964ed8061014a) (w 0x234c1c685b30d29 0x27418941058ac2 0xb0c34a826903be 0x59408281eb03fe)) (q (w 0x1ebc29381230a2e 0x1c1436782b9060a 0x9421687070d62 0x276c05281010bd2) (w 0x157a012c58109c2 0x2c1c26b853303ae 0x10241cd8a710572 0xb542ba8595022a))) (q (q (w 0x2940128503130e 0x201a012c5e9085a 0xc8c3d482e5074e 0x11cc236838d0866) (w 0xc142168137080a 0x96c1218948814b 0x24ec3f685250a1a 0x14642794101885a)) (q (w 0xc1438684f10e22 0x11aa012c02513c2 0x943834105826a 0x176407e82ae804b) (w 0x40608086b481fb 0x41e2f481fd0381 0x5f208ac3bd0e7d 0x23ec01241378a32))))))) (q (q (q (q (q (q (w 0x1f415481e882bf 0x41c15c81f901f6 0x1ebc293851702ca 0x1ccc21685e9004a) (w 0x16e446c407d82be 0x8742fb40fb8f5e 0x16dc09e85710c4e 0x9d408a41078566)) (q (w 0x1f40af87330e76 0x17a403d81be80fb 0x17a403d8194822b 0x1d2c19c827c82d3) (w 0x17643f68525089a 0x5f20cac42d0b26 0x98c07d417d8a2e 0x1aca0dfc477060a))) (q (q (w 0xc2437687a9059e 0xa2414580fb0b72 0x70629185270d86 0x1bc20e8c5e9040d) (w 0x17a4178846f073e 0x47c0ea82be83d3 0xac411581d103d2 0x3e418441e9885a)) (q (w 0x7060e087ae81f3 0x70457a843303d1 0x17a421680f90d66 0x9408a80610d7e) (w 0xcba07cc07d0562 0x181c46880f50186 0x3f408ac405025a 0x3e403e82b1004a)))) (q (q (q (w 0x14940be87f081fb 0x3f435f86cb0bb2 0xef434340fd885a 0x234407a80c300ca) (w 0x5f6202812d0c0e 0x234407a80c30c2d 0x10140be812d0c0e 0x16240f8867482fb)) (q (w 0x22ec541830b1546 0xa2c28c86f504f2 0x4dc36341c1851a 0x3e407e817d0d7e) (w 0x15a416640f9804a 0x22ec14e85bb0616 0xb3a07ec28d0516 0x12641f383e10dda))) (q (q (w 0x2a8c058883a826f 0xa74186830b020e 0xa2c23b85b91176 0x3140c1417d851a) (w 0x35454a41e9901a 0x20bc29186090dda 0x7f62e089711102 0x7f20ffc1231429)) (q (w 0x292a0fec881111a 0x8ac0dc42078552 0x5a43cc85e900f6 0x1ee012807d0562) (w 0x1efc1d886090fed 0xd5c118416987c6 0x51c06f84870dee 0x15c42e587f3012e))))) (q (q (q (q (w 0x5a406a83dd0bfe 0x16d409b849f0616 0xa2c23b896f01fa 0x16e43d74097851a) (w 0x8c058811c81bf 0x25bc04bc0970002 0x289a06fc47701be 0x2619280091452)) (q (w 0x7f206fc54101be 0x2a6407540fd92de 0x476093805d03be 0x8cc2b883db01cd) (w 0x16ac3de858d045a 0xafc4af826904d6 0x1a7209bc4770582 0x59c237839f03a2))) (q (q (w 0x4dc08f81271412 0x3f42198437086a 0x8ac2f4842d0562 0x10b42f4800901be) (w 0x6fc37681a281bf 0x265a07dca2f01f6 0xc1407d80fd80b6 0x10b42f4800901f7)) (q (w 0x4740138326824f 0x1a5c013c05d03be 0x149c29184330716 0x11dc41b87af15ea) (w 0x217c0a187bc823b 0xb0415f826904da 0xe2c01386930246 0x148c2908433086a)))) (q (q (q (w 0xc143d78af50a4e 0x10b42f48009023a 0x1ec06f812708ee 0x8da013c0f900fa) (w 0x18bc2fb82710162 0xbbc06b856f0c4e 0x37e51788d90f52 0x35c55182711375)) (q (w 0xe2c45384a10d46 0xc1406f84330b72 0xa2c3c185e90012 0x7fc36e4009851a) (w 0x9c1bb871d0012 0x9421685e900f6 0x26168807d01f2 0x22ec14e830b152d))) (q (q (w 0x35c18583e6804f 0x8c058811680f7 0x87405081208047 0x37c011802681bf) (w 0xa74185813d0c5a 0x9e23b82b31176 0x37e1828a2f0419 0x1e9401385d911e5)) (q (w 0x652013c2890f2e 0x2403e81178562 0x11dc06f411d8456 0xebc3128a7681bf) (w 0x35c185807b07ca 0x1ec01180de80f7 0xacc13c811d0f3e 0x1f4004827b08ee)))))) (q (q (q (q (q (w 0x164c013402381f2 0x2413d80230f4a 0x24ea011c07d01f2 0x9e3af8a4509ee) (w 0x10b43f683070f31 0x1fec0f4868480f7 0x8c03d87290b4a 0x8e01280270512)) (q (w 0x8ac0ff81170dd1 0x8c03e80f90012 0xafc091822e804f 0x1ee21687ed04d2) (w 0x3140a7833f0d09 0xafc134880510be 0x1ca42d286e90246 0x94011802700f6))) (q (q (w 0x8e51b807d01f2 0x11dc3cb817d012d 0x5241ec8106804f 0x22ec4ac896f0616) (w 0x9c28c81c10dea 0x25143ab402788ee 0x9c0ff86e480f7 0x3ea013c3bd00f6)) (q (w 0xcfc343409780f6 0x201442f80c5029e 0x1b9409182bf04d2 0xef406fc7250b4a) (w 0xf52013c027012e 0x9c36e80978246 0x3e4004827b0046 0x229a07dc02500fa)))) (q (q (q (w 0x93a083c0d70616 0x3ec38e8171040e 0x2413d8023004e 0x26012807d01f2) (w 0x8e21680f305a9 0x1b2a013c8fb0201 0x2b24013873f0172 0x90c20489c6804f)) (q (w 0x1fb42ec840504b6 0x1f649d850f085a 0x32400b84090469 0x1f412d82430186) (w 0x10b43f685d9080a 0x1f649d850f0a1a 0x143403e805f0b9d 0xa942c9893b0bb2))) (q (q (w 0x17e158893b0a1e 0x9c02f81150d95 0x8a013c0250012 0x17b405240238bd2) (w 0x29628c819e80bf 0x8c182805f0e76 0xa2409580250012 0x1cea05cc025004e)) (q (w 0x2401188cf00be 0x233c363405f804a 0x9401180b900be 0x25202fc0270012) (w 0x294202860711a2 0x25614483050ff6 0x11ac1c6869b0651 0x10b41828af50866))))) (q (q (q (q (w 0x9c0968095080a 0x25601280090046 0x7c432084fd0ce9 0x11409e8aa30c4e) (w 0xc141ba88a70942 0xa3414585191506 0x29842b287b9014b 0x25436186c70a32)) (q (w 0x24012805f0046 0x9e2608027000a 0x146453084eb0149 0x23ec371405f919e) (w 0xe4c02d8328812b 0x4f431386410bee 0x159427585bd039e 0x41c5418a610942))) (q (q (w 0x1ec069851906ea 0x8c1828a2f012a 0x1f240128009004e 0x25601280090046) (w 0x25423f8097045d 0x1b92052c009004e 0x1ec23f809700be 0x9c405f86748173)) (q (w 0x2e405240bf83e2 0x25401280090046 0x4fc15f40a5804e 0x8bc0918b0504d2) (w 0x1fec34340b98f32 0xa242d280e3018a 0x1ec02f80df0e4a 0x2401180a50172)))) (q (q (q (w 0x1f240138095004a 0x2601280090046 0x1a32013c5d904cd 0x3d446880c300ca) (w 0x1014012812d0c0e 0xb1202fc0090d82 0x35c07b40958012 0x2b413989fd051a)) (q (w 0x1e3436f812303fe 0x57c39a80950e9a 0x256004805f0f02 0x1964087810d01fd) (w 0x17fc2fc8435037a 0x7c04f80590206 0x7e091890d01d6 0x3140a7833f0d19))) (q (q (w 0x247441c818310be 0x254052c71f0b4a 0x1b7a04ac009004a 0x57c39a847f012e) (w 0x294004809500be 0x6a012c009004a 0xd42c08061004e 0x1ac40b0801b804a)) (q (w 0x17e11088d6804f 0x10b401285e90572 0x1c8c37d40958036 0x1c4204bc01b085a) (w 0x220c2ff407380e6 0xa343da40a59286 0x35405281bd02a2 0x1b3c091801f01ae))))))))) (q (q (q (q (q (q (q (q (w 0x1c24382870d06ea 0x1ce0398024803f 0x294110817b0251 0xf4091890d01aa) (w 0x1c244f3870d0d9e 0x7c039403d813a 0x1bf404b8095004e 0x6c3aa8024803f)) (q (w 0x5cc579401b803e 0x16b42458244803f 0x942788080804f 0x1434287823c80e7) (w 0x1bec2f682810b5e 0x9400d8073085a 0x25e17c8492812b 0x9401a807d0101))) (q (q (w 0x5e441c407d8036 0xbe4204802705ba 0x15d42be83b7076a 0x101406587d1138e) (w 0x186a013c42d08f6 0x1ac4367822102ee 0x9a4012801b004e 0x254158807d1072)) (q (w 0x25e0ae80968103 0x211444b898105c1 0x8840d385970546 0x9400d847b00be) (w 0x91c0ad815d00bf 0x254158807d0102 0xa1402f40818036 0x17e158807d019a)))) (q (q (q (w 0xac403e80270d61 0x9e00d8095004a 0x261c01386fd0079 0x1f4216808100be) (w 0x9400d80950562 0x1edc0ed818c804f 0xb740b781a711ca 0x1ca01ec2250446)) (q (w 0x17e00d802701c6 0x123c03ec5a10afd 0xa440ab85d7007a 0xf34582847b099e) (w 0x133c2eb87d300be 0x9400d802700e6 0x178c2f5873c8037 0x9e00d870e804b))) (q (q (w 0x6c01ec7870e1d 0xa44152893080bf 0x111423d84cf0bb2 0x13542e1858480e7) (w 0x25652b879e8103 0x1cc38440a58eee 0x1ddc3cf878d0f06 0x29f4175876880e7)) (q (w 0x1cc3bb898905ca 0x294263879a8173 0x93a039c0b900e6 0x59457c40a587da) (w 0x13a424d849d05fe 0x1cc22284c109d6 0x1e6a039c7770f3e 0x1ce3bb8073012a))))) (q (q (q (q (w 0x25612781730e11 0xfb41a183871359 0x93c21983f5012a 0x92c11382290afa) (w 0x13b443185b105d2 0xeec4e6409589d2 0x1ddc04a80728173 0x256295891280e7)) (q (w 0xfd2064c31907e9 0x13a452740cb874e 0x20c41e240d389d6 0xfc4229831881ab) (w 0xd0c32e83a481af 0x38e3b780df867a 0x38c01b8a3f0ef9 0x10a4236813108d2))) (q (q (w 0xbac25d896681c7 0xe942aa8a9081e7 0x10a42d3833d0686 0x4c423480e30b2a) (w 0x130a071c42908da 0x27c05583290602 0x1743b2892101da 0x1a7c3a083a505aa)) (q (w 0x6c3b486d90d76 0xcf42068343006e 0x27e1c684290b2a 0x174490895507e5) (w 0xb5435d869f0ec6 0xcf41a183a501be 0x38c04f838d0b2a 0x11b408f812d0262)))) (q (q (q (w 0x1af2055c42908d2 0x28fc35086db1432 0x47c09680e3013e 0x11a423681310156) (w 0x6c398409f8852 0x16c47040ab8e5e 0x39c0768237007e 0x38e47d870281bf)) (q (w 0x3de42c81fb0e39 0x3e638c80370e35 0x3ee01b801b0e01 0x3fe00d80370ced) (w 0x243a07dc0fb0e05 0xecc1fb85d3019e 0x40e17589668203 0x1812086c0370e05))) (q (q (w 0x9a42d783c709ee 0x1754259410f87d2 0x394358411588f6 0x4760868700822f) (w 0x4863458037032d 0x286a093c5ed0301 0x10f404f41298886 0x4de22285c48257)) (q (w 0x56424880310319 0x15d42c689408063 0x104021849e827f 0x1402020c6ed01d6) (w 0x18fa075c6390cfe 0xef43b641478bba 0x1d9414787671482 0x1c040a3877107ae)))))) (q (q (q (q (q (w 0xce41ae8a9e828f 0x1c6c00d80f88293 0x55e281833282a3 0x10e20afc3551141) (w 0x11144ba41618fae 0xecc06b83ca82cf 0xdbc4db40d787f6 0x5be286849282d3)) (q (w 0x5c605483ad0789 0x1d720bcc37d0631 0x18ec0fa40ff81fe 0x19c421c417d8c5e) (w 0x206424141818c72 0x6562b581838842 0x111c17082df07e9 0x67e1ff881c832f))) (q (q (w 0x5820d1c44707e9 0x17fa0dcc393071e 0x1a2a051c0a30166 0xcec1a08197006e) (w 0x100c40340b3868e 0x2cc33b82e105ba 0x12ac0b984e28167 0x2cc07f41bd8966)) (q (w 0xd0419d81970d16 0x107400c40b3868e 0x3fe23d830f0afe 0x209204fc5d9013d) (w 0x26ba0dfca0f0176 0x2520e0c4770566 0x14142464095861e 0x7a609186e883a3)))) (q (q (q (w 0x1e420fac34f043d 0xb9433541fb871e 0x28fa0fec3c7078a 0x17bc2344207887a) (w 0x6ac11d420d8736 0x111c55b421f835a 0xdfc1af8ad68447 0x15f43f042258832)) (q (w 0xbfc40b8250845b 0x8c624e849b02ca 0x3e2007c00f019d 0x27d207ccaa70f0e) (w 0x6ae27d86750356 0x17e2119c0f90e4d 0xfca11ac05b00b2 0x5441be822508c2))) (q (q (w 0x1b32112c2330bb6 0x114c56b42338a32 0x124551423d889e 0x25626580948487) (w 0xc8c195804305e5 0x11ec2678174848f 0x11c4112846c82eb 0x96e1d987e0844b)) (q (w 0x1222131c4d90ab9 0xecc48741b18362 0x33c00a822284cf 0x96c1e783390072) (w 0x33e1d9843104ce 0x2272007c015001d 0x33e1fb80cf047a 0x20ca11ec2f912ed))))) (q (q (q (q (w 0x164c2e7886703ca 0x99e11a865884b7 0x14f2136c3f907a1 0x133c148427583ca) (w 0x6ec0ec427988f6 0x58c12841bb84ba 0xfbc1f9857d05fe 0x9ee00d874083b3)) (q (w 0x230413ec1e504a1 0x974120428b82ee 0x26604c87ad0442 0x2642bf82650f59) (w 0xf0204cc22108f6 0x123c0e28245018a 0x11ec0bb81a702b6 0x2e00580990442))) (q (q (w 0x56c24781c50489 0x5741e082aa8133 0x56c1e08098838b 0x4e2120c22108f6) (w 0x4e6110847b02f6 0x2c09c81c30ce5 0x4e6110847b038a 0xed420481d1002d)) (q (w 0xc5c12882650afe 0x277c0d382210952 0x14ac09c847b1326 0x124444382dc838b) (w 0x57431a867283a3 0x714257817b03a2 0x71609c847b0016 0x5ec16f815d03a1)))) (q (q (q (w 0x2c23d84ad0956 0x574059425d8272 0xf3424841d183a2 0xa942bf815b0132) (w 0xa2c128882b0b92 0x11ec0e8817b095e 0x97409c800b0442 0x74204cc25d038a)) (q (w 0x242209cc47b0016 0x9fc12241c5862a 0xe616e803912fa 0x69c01c878f0921) (w 0x12bc31a81770482 0x71409c800b0442 0x1f201cc47b0132 0xbdc12280130772))) (q (q (w 0x574248848f0782 0x4e4005822105be 0xe4187847b038a 0xee4427400b8132) (w 0x4c17b816e8073 0x29240cb407d82ba 0x88423d803900fa 0xc3c18a800b094e)) (q (w 0x2c26787008133 0x5be00687028273 0x74626784cd0e1d 0x2c26784b502de) (w 0x2a04cc1390132 0x56c124413983a2 0x1334013416f8442 0x1c0c04c800b099e))))))) (q (q (q (q (q (q (w 0x4a013c00b099e 0x8f404b841b06ce 0x14340b7849283a3 0xb7c04d80ff05ea) (w 0xecc4d0857f03a2 0x2640138315061e 0x2c110847b094e 0xbd421883d2804f)) (q (w 0x114c00c40998766 0x26c1fa841d0132 0x8841d9857f004e 0x167c04b409988f6) (w 0x171c13a4097847a 0xfd425982510712 0x33404b409b82f6 0x65c0628098812f))) (q (q (w 0xecc2bf809b012e 0x2c265822108f6 0xa141224097804e 0x5dc13e409982b6) (w 0x9c11081a7022a 0x133c00d87028137 0x144204bc00b012e 0x48c36d40c582b6)) (q (w 0x25e04b8138819b 0x1eb4149828110d1 0x173447780b281ff 0x30642180c10442) (w 0x64142899d0189 0x165c22e84430136 0xeec45a857f07ea 0x9c04b811d0072)))) (q (q (q (w 0x11ec110800b099e 0x12cc13a82508137 0xe403e80b302f6 0x133c0138097023a) (w 0x11ec110800b0996 0x118c2d640c58136 0x143c58341158b52 0x14e41288839022a)) (q (w 0xfd42ba8221094a 0x474062844307e6 0x2c2678027012e 0x1e41ce80868273) (w 0x1ac40ef869480f3 0xcc01680790df6 0x143c1228215013a 0x20e4059811502ba))) (q (q (w 0x4e4259817702f6 0x110c1fa83f30aea 0x25c07f80c1023a 0x2c26584cf004e) (w 0x31404d847b0442 0x1f40688098804f 0x9c09b82b7054a 0x30408e80390136)) (q (w 0x88400584cf012e 0x2784387400b88f6 0x1c0c0068700804f 0x1c9c006871a805b) (w 0xdc3be40338e32 0x2b452d40798ede 0x2b54508815680fb 0xeb44f940878a06))))) (q (q (q (q (w 0x187431185f30146 0xcda04bc05900b6 0x103c21282ff02be 0xf0c1e381bd0a8a) (w 0x15942b584750b76 0x216438e80970296 0x16c02c86f9153a 0x96a04cc7150e42)) (q (w 0xe4c0b0409b8bb2 0x1c842e0855109ca 0x13242c783d70e2a 0x3161038a888183) (w 0x30428b8a9d0df1 0x13d41b540c18e3a 0x154418d83c70786 0x1c7c48388030466))) (q (q (w 0x159c2a087150182 0x30626480cf0e32 0x1dc2d6825f034d 0x46c08c85db0352) (w 0x111c09882a70cfa 0x1a5c27b8393071e 0x16d451e854f0aa2 0x163438a80c10512)) (q (w 0x1532060c4c90b1e 0x346196838f01d6 0xb9c1c98abf0785 0x1be404980d10c2a) (w 0x163c06081f103da 0x1c5439085670b22 0x1c7406787190a82 0x2624b80088127)))) (q (q (q (w 0x27a060c44711b5 0x4c4153409f887e 0x3fe26389ca81a3 0x104a075c4e701d5) (w 0xd940a44119897e 0x1c605080708273 0x43a020c4b90081 0x4c059410f816a)) (q (w 0x268c51d85708293 0x5600a80c882b7 0x32639780370e61 0x27c20aec2ff033d) (w 0x134111415f8bd2 0xffc09688d101ea 0x6c3b3404d833e 0x27dc0b0416f806e))) (q (q (w 0xe74221846a82ef 0x2600486d882f7 0x6f619481f5064d 0x1f720e8c5191479) (w 0xeb442641f18aee 0x7d61e483c50756 0x8561ff83bb1001 0xf244f9835905b1)) (q (w 0x48c368422385d6 0x4ce1058132847b 0xd2120c44708d1 0xc435c424581ba) (w 0x5d432381db0452 0x11ec54e834b099e 0x4c4045424982e6 0x9640f3838d00aa)))))) (q (q (q (q (q (w 0xc3c415884101fe 0x1c6407c872705fe 0x27ca045c725019e 0x22c22380cb10ae) (w 0x33c38c88eb0d2e 0x156439282450e36 0xfd2045c0f90e4e 0x3da0f3c4b30af2)) (q (w 0x3fc04c854310ae 0x111c0f382ff1082 0x33c38c871d02e6 0x3e439385590e4a) (w 0x92438e88590116 0x91438d80cf0e32 0x216c241408b8e52 0x19941028a87071a))) (q (q (w 0xbfc0b984ad08ea 0x216407c8727124e 0x1c6423f84d31016 0xc5403f4099819e) (w 0x83c5248aad0d72 0x263203fc4d302e6 0x1c9c07f82ff088e 0x172a07bc71901f2)) (q (w 0x15ac2de89f30146 0x21640a540a38aca 0x16404b80a3124e 0x19940d480f700b6) (w 0x1c8423f80990a2e 0x5cc06787190e2a 0x1c9c03f871309a6 0x2184128407f81f2)))) (q (q (q (w 0x1ae40d383bb0452 0xaec0ab815902a6 0x1fc38e847b02ea 0x1c6c0b9808b09a6) (w 0x1fe37c8729048a 0x22e18784431349 0x54403f872d0d65 0x5cc3ed80f90e4e)) (q (w 0x25c2b5814a80ff 0x26607689f300b6 0x2a8a03fc07f0df1 0x762020c8bb0082) (w 0x1ca448382330512 0x67c2ba82ff055a 0xffc3f08447025a 0x3e439384bd0a82))) (q (q (w 0xfd2051c07f0e3e 0x28c01940f790f2 0x1fc38f83bf097a 0x892051c0f90e4e) (w 0x1c941ff812d0bd2 0x3e41df80330146 0x3e41df8033088e 0x1fc07c87270752)) (q (w 0x1c9c03f83a88147 0x115455d41d981f2 0x764019872903cf 0x77a112c0f9077e) (w 0x344122c69715c6 0x4c412242498d66 0x92418c804f0236 0x1acc03f887907ea))))) (q (q (q (q (w 0x76401984470146 0x1be2027c0f9077e 0xc9c172885915ce 0x141c131424580ba) (w 0x3fc04b814a8493 0x1c7442c847701fa 0x3e439387150492 0x1a5c1d1820b0df2)) (q (w 0xfd417f859b048a 0x3e41df80330e3e 0x10844e140978b62 0x1c74081883d09ee) (w 0xe9c2bc86f915ca 0xaa458380970aea 0x1fc38f8447009e 0x76401980a30d66))) (q (q (w 0x13e11280f9077e 0x58a04bc3830149 0x21f41e38251063a 0x24c3dc8ae30512) (w 0xcc2be83a7120e 0x13c2a98725077e 0x1acc03f871f0f32 0x24e07c87270146)) (q (w 0xa2408d80d115dd 0x29609882ff0466 0x6ac23b81c10081 0xfd456187210126) (w 0x241c51e8697014a 0x1c7c3cc8725088e 0x154c01980a30d66 0xefc393807f009e)))) (q (q (q (w 0x28c359823d01f2 0x1c6406781508067 0xce01980f90e4e 0xce01981270e25) (w 0x21044f982ff0195 0x13e05b87f48083 0xcaa03fc1230131 0x6bc0be409380b6)) (q (w 0xf1a04cc54d0aa2 0x17a440f40a385b2 0x17440dd855e814b 0x1a2c224852f0736) (w 0x140c46f8429085e 0x1a2a065c59305aa 0x208a067c429085e 0x8a412840f98bd2))) (q (q (w 0x3f626781750386 0x1db2081c3351159 0x17ea0a8c01b006e 0xdc3b84163816a) (w 0xdc36c41758efe 0xdc3b3417d8db6 0x204c01941c18eea 0x5be0b787748387)) (q (w 0x7662f283fd0255 0x2040f2882b0fd5 0x5cc54d83eb09aa 0x314235408189aa) (w 0x82e20185f0818b 0x8960408aa70239 0x89402f8aa70e05 0x51c3b1405f8102)))))))) (q (q (q (q (q (q (w 0x14ac18784b08103 0x17e268805e828f 0xd1201ac22b0069 0x65c0904225898a) (w 0x10b400980170032 0x24b40194013885e 0x65e17587008243 0x6600c80170291)) (q (w 0x160a0a4c58f02c1 0x113c0f0423d8bca 0x82c38041e18772 0x10241e7420b806e) (w 0x82c4588702848b 0x9264a885508417 0x11443d983851065 0x1c3c15080fa84bb))) (q (q (w 0x21bc019420b8416 0x82e105871084bf 0x21da131c12b06f1 0x2d42b6856b0902) (w 0x1c1c02f870e84cb 0xde4217865a84eb 0x110c106427d919a 0x3e61cf80f8841b)) (q (w 0x2bb41f980511185 0x1eb4019427f87de 0x92628f82488503 0x1da2142c5370581) (w 0x6d433a428f8036 0x48c056818e836b 0x53e0a780328523 0xca0aac1550065)))) (q (q (q (w 0x8ac14342218442 0xa4e42f8032850f 0xca14ec8d50065 0x77401942a19072) (w 0x68611581a083bb 0xca151c7550065 0x8ac56f4187830e 0x2de11580b6854b)) (q (w 0x20a153c22b0a51 0x7c01940838456 0xaae1158348803f 0x402157c2b90065) (w 0x8ac00741018456 0x2e0058032801f 0xca027c22b009d 0x15bc43b4033844a))) (q (q (w 0x17403e4225878e 0x91203ec6a100bb 0x29f2115c3f70766 0x57e0af85d31456) (w 0x9161eb81270155 0x49c39780c10155 0x1a6406881848157 0x15441c6839708de)) (q (w 0x92a159c73b0992 0x61215bc1a7044e 0x15f455783f5070e 0xacc15b850b0496) (w 0xace06484470236 0xae610c857714a1 0x17d439a81770349 0x1ad405a82b904a2))))) (q (q (q (q (w 0x3440c2846b07fe 0xe3c1a983970d32 0x153c2a884f7071a 0xacc2f4873b0992) (w 0xa04223872b006e 0x1ad20c2c3bf0192 0x4b4098885101b2 0x49c1408185023e)) (q (w 0x72c0e781d30156 0xa240e38199051a 0xe0c10384088157 0x3661d983f714fa) (w 0x111c2e983f704a9 0x96401880fc830b 0x11ec2678a9d05c6 0x150c431403182e6))) (q (q (w 0x13dc15c804104a2 0xf2424185670842 0x132405a82651172 0x214c399805f0e7a) (w 0x6240dd825e81fb 0xa8a031c06302aa 0x1bec0b9803101fa 0x61439785b1088e)) (q (w 0x18c00f40318e76 0x4437d822102e6 0xeec0e282e08023 0xa8c1fa84e30af2) (w 0x214c47586990022 0x1cbc26484470016 0x17c39e873b030a 0x3f2008c031061e)))) (q (q (q (w 0x4437d85f514ea 0x1cbc24b8031061e 0x4639d8447030a 0xb7c0a988e70c31) (w 0x7e23d82290412 0x2aa2018c38f04cd 0xc200fc01f04f2 0x3fc1d683ab0c4a)) (q (w 0x7c39988b90082 0x1cac4c682ff062a 0xa8c05a84470e6e 0x17c39e81850e5e) (w 0xfd42518166803f 0x7c26788b9074e 0x1bec2fa82a3016a 0x61439780110e7e))) (q (q (w 0x1df2008c73b088e 0x38c398401f938a 0xecc04e890e8063 0x30407d404187ee) (w 0x2fc110403d807a 0xa2402482511546 0x40c0b281cf0ad2 0x6944b888ad0b82)) (q (w 0x12628c8709097a 0x12438783fd0461 0x170414488ad0aca 0x1c0401b87030a32) (w 0x9ac1004049807a 0x49c02486fa80c7 0x12624b8541052e 0x157a05fc03d0239)))))) (q (q (q (q (q (w 0xfd4028817913de 0xa2428b844704a2 0x15d42c685bf0b76 0x140c2f489c3155e) (w 0x1243868497017e 0x14609386fa8093 0x4742ec844504b5 0x3ee38880bf807a)) (q (w 0x2d40ef40498092 0xad411a80ec81fb 0x163c2b885bf043a 0xf1207fc0b50756) (w 0x3fc30a842713d2 0x9cc05a86330282 0x25c413880bd0cd2 0x40e1468a1281ff))) (q (q (w 0xcb417383931369 0x9c405e865101fe 0x2f60818971001a 0x8dc10c87f91101) (w 0x2d409386fb017a 0x11fc37e87090016 0x1c3c01e87010d62 0x2fc388870700be)) (q (w 0x1c1c02f870d004e 0x17a423740bd8092 0x13c0ed82ae81ff 0xd842f4866f014a) (w 0xbec027c47b0996 0x140c0ab8ad50076 0x12438380bd007a 0x17a402782628077)))) (q (q (q (w 0xdc381809507fe 0x124383803d0e02 0x14740ad404f8076 0x2562d687390b1a) (w 0x25430a82691129 0x1704440829f0a3a 0x129c1b040958206 0x111c096824f08d6)) (q (w 0x22c1bc847b0512 0x252052c3ff040e 0x67a04ac5bf0b1e 0xd342868095014a) (w 0x1c44103837912e2 0x1c2405f83ff0116 0xec386847f0dfa 0x1c3c0278027005a))) (q (q (w 0xf4024870700be 0xa0c4ee402d8df6 0xb4105806d0e92 0xde2016c0490e0e) (w 0x143c28681a7108e 0xc3c460803b88f6 0x892024c47b0956 0x2aac1ff86b1016a)) (q (w 0xb940a1897d0016 0x10cc024848d091e 0xb1c01e8701005a 0x2dc4c3404988f6) (w 0xb940a18224809f 0x1b605a848d091e 0x1b427b81b90a99 0x1bf438480b513ee))))) (q (w 0xa92045c03d0e02 0xe340ce854d09ee 0x4d40bd846b0a7a 0x49c37d8a3d0d2a) (w 0x9c04586b107fe 0x10cc05f804f0e1a 0x17c23d83d7005a 0x9e00580490a2e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,544992185599819804),(5,15504023604),(6,66527433515093),(7,83572884037685),(8,8855477605104892772377),(9,14832845006),(10,8486502191235264528531),(11,119860593524871),(12,14631420108),(13,14295179351),(15,117658012811350),(17,132506520821929),(18,141303418388544),(19,8560329707624001626280),(21,8892267504412428337297),(22,125908846706782),(24,14362001472),(25,6936484734004196188212),(26,127003794268213),(27,712789),(28,124259512541362),(29,71637378239371358407868584),(30,1745064),(32,14430150677),(37,14228455511),(38,14430093465),(40,1376320),(41,132505446645913),(43,756683909819277361),(46,29139004497937),(47,2040039),(48,16174981273),(49,35738087759892),(54,71335183677961887726084121),(56,29139474259987),(57,876630),(60,136353804877944),(61,1080933736537448515),(62,7895855029176586444825),(63,17282012679044236019173386179534069780),(64,1121521665903853652),(65,139653479587893),(66,12953255960),(67,1085494519159038164),(68,125355600846953),(73,468418346275250181),(75,8486475169637500248254),(76,2292184664061653044444680373518352),(77,17114579164),(79,17114554584),(81,262468980880201815603684622340),(83,495453140528185407),(85,69827109052463),(89,9798992004),(92,1035946675980624009),(96,1761493),(98,67103500528900079149523077),(99,4538191810746502094868),(100,117661972824128),(101,9445881516150790733910),(102,963817603619627033),(103,121510397853782),(104,13893091473),(105,66527634972742),(106,414377898989232148),(107,1035946126090641542),(108,15369691349),(111,25994340362177373765050388),(113,14362878038),(114,756683904383131668),(117,4021840609816753848364),(120,554003234286264358),(121,59380540940373),(123,122060220711102),(124,132506051084493),(125,14765326462),(126,382841706011369489),(127,1085489570752626848),(128,968391028074758197),(130,8191345279406278123665),(131,4058752127208035393543),(132,125358352932996),(134,14362673237),(135,633891794871571182980719616025),(136,3910998008641085620268),(138,137454792941756),(139,756688309945892884),(140,572019281996038231),(144,56823350899569048402034740),(147,193),(148,9445705861470195286161),(149,140752186966231),(151,140750441906321),(153,132503634845841),(155,17114521790),(156,628946386297930151885222052014),(157,32040223829836485148057604),(158,161631296610310),(159,1130522268155240510),(163,8892375605649576943782),(164,314473948358577372546760015938),(165,88255422209552704338296836),(166,1315106069726666756),(167,95119098552372),(168,131949516423255),(171,132506655170724),(174,14429659207),(175,132505581297852),(176,32040039506532928642973762),(177,414377898519330841),(179,17114710231),(180,468430992672677956),(182,9445863501752281194665),(183,126458199482470),(184,50583239565331),(186,139652339761278),(187,262472003489939295253937274900),(190,14363033628),(191,92369177976853),(192,262472003637517751442032934956),(193,77378188899537875133767748),(195,8892326052857791193140),(199,292763115857379348),(202,77378188899537874798141508),(203,116559507660869),(205,32038895677780574146494492),(208,105565801275445),(209,14430126278),(211,12483674284),(213,4686017992406457950253),(216,3984965149812410785837),(217,9445732885816738578577),(218,38387859393793699971702821),(222,97926828761958441661038596),(223,382843356084346909),(224,126458200227942),(225,1581108),(226,1044962122311327879),(232,4685981958661636366353),(234,684582881582293016),(236,16711901399),(238,1433652),(240,1126020867820282043),(241,2040024),(243,17114734807),(244,1143983578947002393),(248,2089211),(250,3911124121526621863942),(251,619036514732201521058603835425),(253,34156065532741149415456796),(254,77380144817350844600459284),(255,292768064196550681),(259,14698610903),(262,9187564037178329325775),(265,7084401001952498221200),(266,140202162200723),(267,1859774),(271,29140346839060),(273,269902968825057839341090422788),(277,8449599697538193727694),(278,14429872281),(279,1032220),(281,4685981958661636407358),(282,1787965337627672585),(284,5608102961523896549396),(286,16712007896),(287,116561924366501),(288,1153042465383178448),(289,3911029531088892821543),(290,66526292639808),(291,98531291680774055686422596),(292,4686022496006152257583),(298,1040453574210543748),(301,140754602934492),(302,9445881502405955829967),(303,103366039478324),(306,454917993894682649),(310,66498779337617298539855896),(314,11275272294),(317,66526292639811),(318,77380144767883275637424288),(319,1035949974583173288),(320,1556532),(322,314470925970241356379577516064),(323,864795044787617845),(325,1044962122512351407),(327,66527634841684),(328,292763115857354777),(329,12617809972),(330,8892267488468502978696),(333,1130536013192290476),(334,9445579689203983745076),(336,12685000756),(339,864796144500572213),(341,684603224292237336),(342,9408965509455546138784),(347,12752109740),(357,1117012568382251128),(361,1026904286045216792),(362,137455128584412),(363,136354408792184),(365,213861857525859),(375,1324115471964553303),(376,132505916792992),(381,116561924366468),(382,15089733919008555704326),(392,999917878962151559),(429,1026926276277772352),(433,9445881515601101832366),(441,747633275828412441),(444,119860593524904),(445,10810269458237556883522),(448,1144040757646008425),(449,118761685926095),(453,132506051117201),(460,1035911485299957784),(478,572019281996062807),(495,2213847997219260760069),(500,382843355748802585),(508,977398225181523992),(512,140754200223897),(515,1116976278525190177),(541,1044962122512343215),(572,76775645027646455489609894),(574,140754200338601),(622,9445858997602831007953),(626,508963938873499696),(632,255),(658,140754602918061),(671,1144045712428351662),(674,57180980633668),(685,4169459613796068098093),(708,279807395833728110513388732462),(741,14905541226988472623148),(745,14430150789),(764,1787965337157812228),(766,1751958533056086060),(768,3318039),(769,1842008532686258180),(771,14496768148),(783,3219749),(784,3252517),(786,62129185644621),(788,3252519),(791,1769972931565568044),(792,10847153946334090280966),(793,1783483730447679532),(795,1819512527466643500),(801,508942496047505425),(802,74958714018894319236644889),(810,14942340130748496445506),(815,887255859863134233),(816,3726625144595340828697),(819,32039965719552235623956508),(820,3318109),(823,132506722082992),(825,92368775725188),(837,981902380337037398),(851,441403896880578610),(855,14430150804),(885,108099036648620036),(886,544992186538844167),(889,2150098844208105591415719610859524),(901,262470492295757778020496277524),(918,15503909017),(929,9445818464106941554893),(941,74959341208192825361399833),(944,88255274473445787856699396),(963,2040021),(974,292763115253374996),(976,292768064666312721),(981,1116958682648125493),(984,382838957635182617),(988,572024230469492798),(995,270245118056046617),(997,3136252770842604445716),(999,14496768136),(1007,14831747100),(1018,1153054011127726268),(1025,572019281996005438),(1034,572024230469156911),(1043,17114505404),(1055,1044961022799618212),(1058,137454121795771),(1064,83568588398613),(1065,1026926273861558336),(1066,55531511914516),(1080,454914145603788825),(1100,454910295635566617),(1105,8117540288163107889312),(1107,4058752127208035762198),(1108,69825901322327),(1116,8412580035474758303764),(1117,495453140528439334),(1135,1153058959735431356),(1137,56630687973398),(1139,8560320698771720708229),(1143,15503605895),(1144,495453140528324646),(1147,4685981958661636489264),(1150,572019282063188062),(1159,118761551708308),(1160,12953559214),(1170,9445818455310043119823),(1175,382843355748802580),(1180,3173137230899041058820),(1192,69827176046639),(1198,468430992672219143),(1201,468430992672809039),(1205,33853944758301934177763372),(1219,132506520879292),(1221,69826370846779),(1225,1085495069049110703),(1226,50583642480708),(1234,122060220711065),(1240,130307430326404),(1249,137455128641756),(1252,1153058959735431388),(1255,92364681420821),(1257,1080989266169765993),(1260,8486475169637500248198),(1266,118761685950662),(1268,572019281391935567),(1270,468429893161099300),(1273,55531042127892),(1275,52232909922324),(1278,238708374383042582),(1280,1085495068914647204),(1282,5704802357),(1283,104457631604756),(1286,292763116192899092),(1287,382841706011574301),(1291,17593863929873),(1297,16712007895),(1298,1085495068914892964),(1304,138003609223383),(1310,508967238012248081),(1312,16712081577),(1316,1360019),(1321,10268770325),(1328,495453140528414807),(1333,140752253198397),(1341,508963937866604583),(1342,14430150852),(1350,9445858997602294005933),(1358,130857387729065),(1361,3910970977696532979718),(1363,2040023),(1367,140753327849651),(1369,116551789518869),(1376,77380144817425069285744660),(1377,69826370871355),(1398,122060287959206),(1408,132503634845865),(1411,1564844),(1413,17046683712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510461 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xffc15e813f03ed 0x28f414286b10b72 0x1a5402b80fd072e 0x952024c03d0e02) (w 0x13e1ff8135018a 0x15e1f984a715d9 0x4542fe81c70075 0x9a4138826b0c3a)) (q (w 0x15dc00e82370ec2 0x292412686730432 0x1c2418a830f094e 0x1b3a00ec00b08fe) (w 0x15f4125828903fe 0x2d402b801d07ea 0x3ec024804f0d62 0x2c21984cb0e1a))) (q (q (w 0x1c0401384b5005a 0x3da005c6fb007a 0x10cc14c824f094e 0x2e013802d0016) (w 0x15442a681af0c5d 0x58421c83930cda 0x9e1ff8104803b 0xf5c37e87090039)) (q (w 0x5fa00ec519097e 0xe341cb8695004e 0x1c0401689f70866 0x6bc075403b807a) (w 0xec2a880498a9a 0x146425f801d0662 0x2c383847f005a 0xe3c02484e4803b)))) (q (q (q (w 0xb423f801d065a 0x2c3838519097e 0x70c4e78236803b 0x262c37d825304ae) (w 0x146401e87011586 0x29ec07840498e0e 0x582027c5190492 0x13c1b683930076)) (q (w 0x12fc1eb86fd0e12 0x2c024801d0e0e 0x2ec06a400b805a 0x283c2b781fc803b) (w 0xe2c072403b8176 0xffc358817f0246 0x49c37d86cf1462 0x1c34016843305aa))) (q (q (w 0x2e01e87010016 0xb64a881c901e1 0x1c04086800b01f5 0xf4025400b807a) (w 0x3b401f81f48093 0x1ac40bf812301ce 0x1bec01e87010e12 0x10a41bc8369024e)) (q (w 0x1b3c0058421085e 0x19cc2be825e8097 0xc442ec821504ba 0x1c0a02bc44307fe) (w 0xf43808037134a 0x22c187827e8117 0xde4221804b07fe 0xdc381842f0852))))) (q (q (q (q (w 0x2e005803d0e02 0x5341d582e706f5 0x58c1e283c90052 0x12dc13a4029816a) (w 0x1c34005870513a6 0x265420785ba8097 0x15440f685890b1e 0x180a045cac30a9a)) (q (w 0x84111814b0152 0x187c23a89ed0906 0x91c32786530956 0x22c28b85190e0e) (w 0xcac191804305fe 0xf438086fd0e12 0x2c38284c507ae 0x22e22380268043))) (q (q (w 0x9f204ac1b70361 0x12ec13a40a58256 0x22600587050112 0x1c0c00584df1445) (w 0x45a054c05f0092 0x29408f812d0262 0x17bc024870307fa 0x10040bf40b78152)) (q (w 0xf438085ef016e 0x2a605480490e06 0x29203fc0af00fd 0x1fc35883ff025a) (w 0x22409386fb037e 0x2c38286fd032e 0x1c0c367803d0e02 0x4a044c5e90092)))) (q (q (q (w 0x79412d82a100ae 0x59c09b85d9013e 0x1fc35883ff088a 0x2240258197037e) (w 0x1c0400587050d9e 0x12438186fd007a 0x10842d1803280af 0x1a5409a80270252)) (q (w 0x110c010838d072e 0xffc271870d06d2 0x65c0df807f0d62 0x1c1436780890096) (w 0x1bf401e87010016 0x15c38880490e06 0x10a400940278152 0x28f428e80208027))) (q (q (w 0x1c340248703072e 0x2c2718705032e 0x1c44044804b007a 0xc8a010c0a900ae) (w 0x1ac4024870302ba 0x12c0cb81bf00fe 0x2c38286cf0112 0xce37e803d0e02)) (q (w 0x1a54019838d0115 0x1ac401380130042 0x1bf40cb81bf00fe 0xf4380800b0e0a) (w 0x12c02487030d9e 0x27a2005c0510112 0xda400c40218a8a 0x1084217842903ea)))))) (q (q (q (q (q (w 0xce22581b2804f 0xf655988510d75 0xa72024c2eb0d7d 0x12e1758121032a) (w 0x157a028c2eb021d 0x6842d540578a12 0x2a03fc59306c6 0x2904005408982a6)) (q (w 0x27e26c800a8117 0x2a052c1730015 0xdc350406b80d6 0x77415040a98d3e) (w 0x53c5838280816f 0x2f605b800b0526 0x1e1c3b988990ec5 0x7c35e85e508fa))) (q (q (w 0x9a405e800b0b02 0x4bc03e86da817f 0x2f42c0801f0d7a 0x9a03ec5e7017e) (w 0x2d407680590eee 0x17942c384030ec6 0x160400f86bd017a 0x1d8c17584bf021e)) (q (w 0x11f43b985870806 0x1af405e800b0bca 0x17c3ba8581003e 0x1cc4066808b0ef6) (w 0x160400f86bd00fa 0x17e54e800a804f 0x1cc402980cd0d79 0x75c128407d81c6)))) (q (q (q (w 0x157c26c81330426 0xbc4345839f0e86 0x16fc2dd82890a2e 0x2abc2c685950b2e) (w 0x32c3bf85031392 0xa82045c0e30bd2 0x7ac2af803b0a66 0x33c36d839b0586)) (q (w 0x17a428180e30e62 0x10cc04540bf84d2 0xbc4345839f01fe 0x2fc045c9c90b2a) (w 0x2a05fc5e90ec6 0x22a011c0bf0046 0x74150408b8bd2 0xe6c09286a10056))) (q (q (w 0x108421780cf0db6 0x8c03e87630116 0x7613480e30e62 0x2bc38180d5030d) (w 0x1084134812d0d7a 0x10b43b186db019e 0x19bc345401d803a 0x1c0c0b684d91602)) (q (w 0x744e485950b2e 0x5b4005401d8bd2 0x744c388df019e 0x134c005401d8bd2) (w 0x283c2b789f28047 0x14c3b180bb0ee6 0x2dc025402b803a 0x1843b185e9098e))))) (q (q (q (q (w 0x7e00f801d0ee6 0x4b400f802b0db5 0xae0c9800a803f 0x2a025c0650015) (w 0x12f4006405389b6 0x1e9c1c0800c80c3 0x10c4215801680cb 0x1f6129898a802f)) (q (w 0x131c3bd801d0ee5 0x2ac40a401d8992 0xa440e586f28117 0x39c161803f057e) (w 0xfe056827301da 0x2de25f84c90f25 0x2a05fc01b02e9 0x88c07940c5831a))) (q (q (w 0x9cc09180de8197 0x39601b827a819f 0x782075c037051d 0xdc00440f18b3a) (w 0xce09880328013 0xb200ac3bb0029 0x80c005402d839a 0x3ee102800a81ef)) (q (w 0x2a07ec20f0015 0x8440054103899e 0x4360fc800a820b 0x2a034c0690015) (w 0x5ac005406780ce 0x4560ac800a821f 0x2a08bc18b0015 0x47607e800b8322)))) (q (q (q (w 0x2ca08fc0a5049d 0x32a017c02f1492 0x19c04640cb8606 0xfa033c06f01ee) (w 0xfe056827307be 0x4340d3406f8246 0xff4106408d81f6 0x43632681bc81ef)) (q (w 0x702090c01b0d75 0x4a61eb80350036 0x25e1d9809713c9 0x3a2097c06b01e9) (w 0x283a021c043008e 0x27644f240478432 0x2c113808c8267 0xecc099400b849a))) (q (q (w 0x146405382328267 0x1c05086f2814f 0x4de01189928143 0x1234512866f047d) (w 0x27241308573011a 0x4fe04f85030fea 0x1cd20a0c4431249 0x49c397414b824e)) (q (w 0x2b04134865e829f 0x25aa0a9c0b50fea 0xf241d58169012a 0x22e423b889901e6) (w 0x2d40a9873310a6 0x256260872b0a82 0x35413b88710051 0x22424740af815e))))))) (q (q (q (q (q (q (w 0x1a405940f38a1e 0x15b43b0404b8096 0x556260816e82a7 0x1b620acc4110d4d) (w 0x7c4156415b807e 0x7ea0aec12d089a 0x5864f983c90756 0x1b1a008c0110d69)) (q (w 0xfec04b41638992 0x7141cc4097823e 0xc84051411f896a 0x2c524804a8147) (w 0x1d82005c023014a 0x2442048c5f90122 0x31c2e04165821e 0x2c1c50340c78b76))) (q (q (w 0x66a0b3c1a904e2 0x27c500416980fa 0x8ec3c482e50286 0x5ae05a8899125e) (w 0xfbc04b811301e9 0x25e1d980c30096 0x1612007c00f0265 0x2c1c15b411380a6)) (q (w 0x5660ac84268267 0x93c079810f0265 0x239c062410f842e 0x11e4059843b022a) (w 0x294081847b038a 0x136451804c818b 0x3e409581410031 0x108422380f98bd2)))) (q (q (q (w 0xfdc0b5876e8257 0x1b9c36482730256 0xb2c322412b954e 0x9cc103875b08d6) (w 0x108422386e70d92 0x506553812b0f46 0x3c42d58a8d050d 0x11bc1d082cb0b2a)) (q (w 0x19c09940f18262 0x1dc03a80150166 0xafc144811b01a2 0xa2c23c40158262) (w 0x314081847b0452 0x3c42328015014a 0x9cc2d882b10f12 0x190c35486610dce))) (q (q (w 0x9cc0a083f70ede 0x111c37386c9080e 0x2a9c09587a30842 0x5404d87a6802b) (w 0x565538421088e 0x132033c135025d 0xffc1f983ff025a 0x5600a8421088e)) (q (w 0x54026c1270e79 0x10f4221822a802b 0x1de176809280eb 0x111c2348a3109b9) (w 0xff42f2823d00a6 0x902029c0150842 0x17bc0ec8019073e 0x541fe805301ee))))) (q (q (q (q (w 0x21543c440158842 0x93c0b282c880a7 0x1dba04dc2990127 0x2b400a80d50182) (w 0x13437382730d92 0x10b403a80f8818b 0x30c025407587ee 0x23dc0ae87a68187)) (q (w 0x1340f980b70f26 0xffc03386a9072e 0x31439687a3018a 0x5c04b826c81a3) (w 0x31406e83f90766 0x3741fc838307ae 0x31406b83b307ae 0x1a409c82fa802f))) (q (q (w 0x3ec044802b092a 0x27c08782a9160e 0x2ec3b780530a06 0x34400b81e70ede) (w 0x2c00a80c50dce 0xff4005c0d1018a 0x1b9a005c00b03c6 0x15b43d586c90f8e)) (q (w 0x2dc18285190936 0x1e9c01a8793009a 0x13c4005877d0f46 0x3f40128092802b) (w 0x5e39e8299002a 0xa5429f805705ad 0xe8c01981050716 0x3b435480550262)))) (q (q (q (w 0x101c05684f100ba 0x10b436480170dce 0xd400a85e900f2 0x3d200ac00b0efa) (w 0x101409686070186 0xdc00a876f002f 0x9a00ac00b0efa 0x202012c0150016)) (q (w 0xdc2f281130f0e 0x2e01280150016 0x1b7200ac1ad0ab5 0xca2012c6df00be) (w 0x1ba2013c0590086 0x1f2c1f4402b807e 0xdcc36d4033815a 0x10e0088734806b))) (q (q (w 0x1361c783930145 0x562021c1270085 0x187431182db0cd2 0xf1c4f98355029a) (w 0x87403883ad02e2 0x132403b80271272 0x132013c0b50016 0x63c013805900b6)) (q (w 0xfc05a80e701da 0x304021803f0db2 0x153427b806c804f 0x1b7428b847b0206) (w 0x2c26482eb004a 0xbfc0d1404d8dbe 0x1341e38323074e 0x2d4091800b0992)))))) (q (q (q (q (q (w 0x9428b80c6809b 0x9609180b50dd2 0x5dc01282eb02c1 0x2d4026838f0726) (w 0x9c02181230db2 0xdcc36a40258182 0x1d3405281270022 0xfc36d4011804a)) (q (w 0x38c3988745004b 0x440718731019a 0x23c080401180e6 0x3b402c805b1272) (w 0x242013c0ad13fa 0x8d409e821d1176 0x18cc0cd86210c52 0x37c02c805b00fa))) (q (q (w 0x2c26480ed01ce 0x9c02080438a32 0x5402080de804f 0x146400584c9004e) (w 0xe4c0a48802804f 0x13c055808b071e 0x56c0a7404d8992 0x2a8c18f84a0809f)) (q (w 0x10c137803f0132 0x132406f8a170a32 0x5400580ed00b2 0x9c02780b501be) (w 0x146400584c9009a 0x87c0da823a804f 0x54020803f8016 0x10628c800b0992)))) (q (q (q (w 0x9c07180250e61 0x4400584c900f6 0xecc007890e804b 0x4ec11d402787ee) (w 0xe3c04c40438f62 0x10c085807d0052 0x53c01982ed05d6 0x132402e8123004e)) (q (w 0x2c0268519092e 0x86c08885bc8053 0x14640b482370ad2 0x126c121849c8067) (w 0x8dc15a87b88087 0x2b0c021856d0aca 0x146426480290066 0x53a014c00b009a))) (q (q (w 0x1abc36c40338d5e 0xa404e80b5015a 0x104559803e8053 0x2c2648029002a) (w 0x33439840298a32 0x132403d802901c6 0x4601280110016 0x2c2a00ac015007d)) (q (w 0x1cfa012c75f0056 0x44012812703d2 0x5628c80148023 0x42012c0330061) (w 0x4a4008c4f100e6 0xf5c05f40298016 0x22c03e8aa28057 0x41c2b68565046e))))) (q (q (q (q (w 0x146408c801511e2 0x132407580290056 0x432019c00b0022 0x41c45382fd01c2) (w 0xa41828519077a 0x4400680e50056 0xcc058800b0992 0x1bc372401189e2)) (q (w 0x1e5c3ab81270e76 0x14e400c40118022 0x17c01c883f08f2 0x50c052847b0206) (w 0x13c411b823b0432 0x1b0409386b503aa 0x8433340198022 0x18941d581bf0792))) (q (q (w 0x6435f89f305d6 0x1b1c3618163000a 0x1aec00584f10d96 0x4409386b50182) (w 0x4435e80c1007a 0x10a00cc0110556 0x14642b4856d0116 0x2b0c36180150472)) (q (w 0x14640b180850d6a 0x1b1c00584f10d96 0x1afc06c86bb10a2 0x8600880190d7a) (w 0x6ac23b804d0085 0x21435a8ac30042 0x14640b186c3000a 0x1b1c00584f10d96)))) (q (q (q (w 0x482010c0190022 0x4400c86c700c2 0x60a008c0210016 0x214c39983c904ca) (w 0x17ac04d4019829e 0x15ec477402181fa 0x47408b802f038a 0xa6052802301fa)) (q (w 0x49c05680cf0e69 0x62015c74d0dbe 0x214c05a83e904d2 0x14436e4019829e) (w 0x17a409f85e90db2 0x4c09f801906e6 0x2940a380290bd2 0xac06080110046))) (q (q (w 0x6401a80308033 0x52a00cc02b014a 0xae3a686df00de 0x270c2b185970119) (w 0x174c03a89b10212 0x742f48a7d085a 0x4fa017c00b096a 0x1b72019c5e9010e)) (q (w 0x294014835b06e6 0x2c263801d0066 0x64008802b005e 0x66005812900e6) (w 0x4c3698369015d 0x1cac00580950842 0x941fb800e803b 0x17a4093801d029e)))))))) (q (q (q (q (q (w 0x125c00880730062 0x54c4ae400f8032 0x3a406d80010dda 0x188400584c1046a) (w 0x760af86d88003 0x1d8413486310196 0xc003821d0142 0x180431086290002)) (q (w 0x130400886370c66 0x2c007801900de 0x258c385801c8003 0x15942b3858f04d2) (w 0x2ac2e085bd057a 0x442608523005a 0x3c00c807300de 0x18c03980010016))) (q (q (w 0x1cc03786db001e 0x60078167001e 0x28143a280c10e81 0x30436c40018002) (w 0x405680b50db6 0xe278879e8003 0x4001806f045d 0x13c43af4003801e)) (q (w 0x912000c0010006 0xe00584c1001a 0x34c001806f0011 0x4072800b060a) (w 0x120a000c00b0032 0xbac2b5892f14d6 0x1aec01986bf13e6 0x42f480130182)))) (q (q (q (w 0x4401180a5028e 0x2112001c0010d82 0xa6c0d380b30776 0x47c0ab80f3022a) (w 0xb4c23d81370046 0x1af4008800b0006 0x1af2001c0010d82 0xc04e80010d5e)) (q (w 0x41558003007a 0x401086b48007 0x125c01340078022 0xec02440098006) (w 0x1ab40008011037e 0x4400486bb0bd2 0x1e00380010d7a 0x1304003800d0241))) (q (q (w 0x6000800b0006 0x1fa001c0eb0eed 0x13c43b84007854e 0x3600f80308013) (w 0x92a007c72d0001 0x1e82008c289045a 0x1a9400886df04e6 0x4600083ff00ce)) (q (w 0x5c3b180470499 0xc405286db0002 0x3c00840138eea 0x3c00940118026) (w 0x20c007c0110296 0x6c00540118b62 0x4400d80088027 0x5bc005800f006e))))) (q (q (q (q (w 0x125c00783d70016 0x209c29280068013 0x24006842d0bb2 0x49c00980010efe) (w 0x1dec0e886a0800f 0x1c006840500ce 0x4c3ba84c10002 0x4c018800b0012)) (q (w 0x16040328770800f 0x2c004800709e2 0xafc0f785ca801f 0x1f7c13981250586) (w 0x18b4177843301fe 0xe341ca83910caa 0x15403583290152 0x22a400180dd000a))) (q (q (w 0x13040538151025a 0x240b78037060a 0x2c064800f0002 0x5145514011800e) (w 0x238c29180450dd6 0x15bc10e8a61093e 0x3743ce8a0d0ada 0x18c18284c10002)) (q (w 0x3bc04e817d0016 0x3c000812d0022 0x324001800902de 0x53a001c00b000e) (w 0x1c00182b1006e 0x27dc00a81808007 0x29c47e8a5306e2 0x1d8c06e8005009a)))) (q (q (w 0x1dec28c8ac30eee 0x1ac0058001001a 0x1dec28c8a3d0152 0x1dfc3ba8001001a) (w 0x2400384f10006 0xc4005800902aa 0x2e402540038006 0x1f3c00180010012)) (w 0xc00083ff0002 0x17a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h62 h64 h75 h78 h79 h81 h91 h92 h100 h112 h122 h123 h126 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510461 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1219,Z2259,Z3326⟩,⟨Z365,(R u126 Z1539 126),Z2551,Z3820⟩,⟨Z672,(R u36 Z1770 36),(R Z2778 u62 62),(R Z4023 u20 20)⟩,⟨Z1018,(R u101 Z1987 101),Z3052,Z4141⟩⟩,⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1265 91) 121),Z2329,Z3491⟩,⟨Z462,(R u79 Z1589 79),(R (R Z2619 u59 59) u179 179),Z3908⟩,⟨Z788,(R u36 Z1831 36),Z2823,Z4044⟩,⟨(R u85 Z1066 85),(R u112 Z2052 112),(R u126 Z3193 126),Z4161⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1337 u92 92) u122 122),(R u112 (R u79 Z2412 79) 112),Z3559⟩,⟨Z488,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u36 Z2655 36),Z3933⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),Z2859,Z4081⟩,⟨(R u85 Z1108 85),Z2135,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩⟩,⟨⟨Z172,(R u85 Z1482 85),(R u112 Z2472 112),Z3690⟩,⟨Z567,(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),(R Z3955 u78 78)⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z2910,Z4102⟩,⟨(R u85 Z1168 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u112 Z3300 112),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1223,(R u112 Z2268 112),Z3375⟩,⟨Z403,Z1553,(R (R Z2567 u58 58) u178 178),Z3825⟩,⟨Z685,Z1782,(R u126 Z2793 126),(R Z4028 u20 20)⟩,⟨(R Z1036 u92 92),(R u101 Z1998 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4145⟩⟩,⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1277 91) 121),(R u126 (R u112 Z2358 112) 126),Z3501⟩,⟨Z469,(R u91 (R u79 Z1596 79) 91),Z2639,Z3915⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2837,Z4049⟩,⟨Z1076,(R u57 Z2067 57),(R u126 (R Z3206 u122 122) 126),Z1076⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u112 Z2416 112),Z3613⟩,⟨Z500,(R Z1654 u92 92),(R u36 Z2664 36),Z3937⟩,⟨Z903,(R u101 Z1901 101),Z2869,Z4087⟩,⟨(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3252,(R u21 Z1130 21)⟩⟩,⟨⟨Z181,Z1500,(R u112 Z2482 112),Z3747⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1724 36),(R u37 (R u21 Z2716 21) 37),(R Z3960 u78 78)⟩,⟨(R (R Z960 u20 20) u27 27),Z1958,(R u57 Z2925 57),Z4118⟩,⟨Z1180,Z2201,(R u126 (R u112 Z3304 112) 126),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1227,(R u37 Z2281 37),Z3424⟩,⟨(R u1 Z408 1),(R u91 Z1580 91),(R Z2591 u122 122),Z3895⟩,⟨(R Z692 u142 142),Z1809,Z2798,(R Z4033 u20 20)⟩,⟨(R Z1040 u92 92),(R u36 Z2018 36),(R u57 Z3118 57),Z4150⟩⟩,⟨⟨(R u65 Z65 65),Z1296,(R u126 Z2372 126),Z3519⟩,⟨Z473,Z1606,(R Z2645 u123 123),(R Z3922 u20 20)⟩,⟨(R u112 (R u79 Z812 79) 112),(R u37 Z1875 37),Z2841,Z4069⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),Z3211,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2425,Z3649⟩,⟨(R Z507 u78 78),(R Z1658 u92 92),Z2678,(R Z3944 u78 78)⟩,⟨Z921,(R u37 Z1907 37),(R (R Z2884 u64 64) u184 184),Z4091⟩,⟨(R u21 Z1142 21),(R Z2166 u122 122),(R Z3262 u123 123),(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1511,(R u112 Z2486 112),Z3757⟩,⟨(R (R Z614 u75 75) u92 92),Z1732,(R u101 (R u85 Z2742 85) 101),Z3989⟩,⟨(R u91 Z970 91),(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4123⟩,⟨Z1197,(R (R Z2220 u75 75) u123 123),(R u112 Z3309 112),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,(R u101 Z2304 101),Z3445⟩,⟨(R u65 Z441 65),(R u91 (R u79 Z1585 79) 91),Z2613,Z3903⟩,⟨(R u79 (R Z773 u75 75) 79),(R Z1814 u100 100),Z2811,Z4039⟩,⟨(R u21 Z1052 21),(R Z2035 u48 48),(R u121 Z3143 121),Z4155⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2404 u15 15) u48 48),Z3525⟩,⟨Z477,Z1620,Z2649,Z3927⟩,⟨(R u112 Z823 112),(R u101 Z1889 101),Z2851,Z4074⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3231,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1462 21),(R u112 Z2462 112),Z3665⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 (R u1 Z1677 1) 37),Z2686,(R Z3950 u78 78)⟩,⟨Z925,(R u37 Z1913 37),Z2906,Z4096⟩,⟨(R u85 Z1157 85),Z2181,(R u126 (R u112 Z3293 112) 126),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1524 u62 62),Z2511,Z3774⟩,⟨(R (R Z644 u5 5) u15 15),Z1758,Z2765,(R Z4017 u20 20)⟩,⟨Z981,(R u37 Z1974 37),(R u121 Z2942 121),Z4128⟩,⟨Z1215,Z2252,Z3321,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1220,(R u112 Z2261 112),Z3327⟩,⟨Z372,(R u126 Z1541 126),(R (R Z2562 u58 58) u178 178),Z3821⟩,⟨Z674,(R u36 Z1771 36),(R u126 Z2790 126),(R Z4024 u20 20)⟩,⟨Z1021,(R u101 Z1995 101),(R (R Z3099 u122 122) u123 123),Z4142⟩⟩,⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2336,Z3495⟩,⟨Z463,(R u91 (R u79 Z1591 79) 91),Z2626,Z3910⟩,⟨Z789,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2824,Z4045⟩,⟨(R u85 Z1068 85),(R u112 Z2057 112),(R u126 Z3200 126),Z4162⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1338 u92 92) u122 122),(R u112 Z2413 112),Z3560⟩,⟨Z489,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2658,Z3934⟩,⟨Z883,(R u101 Z1895 101),Z2862,Z4082⟩,⟨(R u85 Z1109 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3246,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R u85 Z1487 85),(R u112 Z2473 112),Z3694⟩,⟨Z570,(R u101 (R u65 Z1704 65) 101),(R Z2699 u100 100),(R Z3956 u78 78)⟩,⟨(R Z934 u81 81),(R u101 Z1936 101),Z2911,Z4114⟩,⟨(R u85 Z1169 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u126 Z3301 126),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1224,(R Z2273 u100 100),Z3384⟩,⟨Z404,Z1557,Z2586,Z3854⟩,⟨Z687,Z1785,(R u126 Z2794 126),(R Z4029 u20 20)⟩,⟨(R Z1037 u92 92),(R u101 Z2000 101),(R (R Z3104 u92 92) u122 122),Z4147⟩⟩,⟨⟨(R u65 Z62 65),Z1288,(R u126 Z2361 126),Z3503⟩,⟨Z470,(R u91 Z1597 91),(R Z2641 u123 123),Z3917⟩,⟨(R u79 Z809 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2838,Z4065⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u126 (R Z3207 u122 122) 126),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R u112 (R u79 Z2417 79) 112),Z3635⟩,⟨Z501,(R Z1655 u92 92),Z2674,Z3939⟩,⟨(R Z904 u20 20),(R u101 (R Z1904 u69 69) 101),Z2875,Z4088⟩,⟨(R u21 Z1131 21),Z2147,(R Z3258 u123 123),(R u21 Z1131 21)⟩⟩,⟨⟨Z184,Z1501,(R u112 Z2483 112),Z3749⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1726 36),(R u37 (R u21 Z2719 21) 37),(R Z3981 u20 20)⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),(R u57 Z2926 57),Z4119⟩,⟨Z1182,Z2207,(R u126 Z3305 126),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1229,(R u37 Z2284 37),Z3427⟩,⟨(R u1 Z420 1),(R u79 Z1582 79),(R Z2592 u122 122),(R Z3896 u78 78)⟩,⟨(R u79 Z760 79),Z1810,(R u126 Z2799 126),Z4035⟩,⟨(R Z1041 u92 92),(R u36 Z2023 36),(R u126 (R u121 Z3132 121) 126),Z4151⟩⟩,⟨⟨(R u65 Z66 65),Z1305,Z2382,Z3521⟩,⟨Z474,Z1608,(R Z2646 u123 123),Z3923⟩,⟨(R u112 (R u79 Z813 79) 112),(R u37 Z1878 37),Z2842,Z4071⟩,⟨(R u21 Z1082 21),(R u121 Z2093 121),Z3225,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z139 u75 75),(R u21 Z1449 21),(R u79 Z2426 79),Z3651⟩,⟨(R Z510 u78 78),Z1659,Z2680,(R Z3946 u78 78)⟩,⟨Z922,(R u37 Z1908 37),(R (R Z2885 u64 64) u184 184),Z4092⟩,⟨(R u21 Z1144 21),(R Z2168 u122 122),(R Z3263 u123 123),(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1512,(R u112 Z2487 112),Z3765⟩,⟨(R (R Z615 u75 75) u92 92),Z1737,(R u101 (R u85 Z2745 85) 101),Z3990⟩,⟨(R u91 Z971 91),(R u37 Z1970 37),(R u121 Z2939 121),Z4125⟩,⟨Z1202,(R (R Z2221 u75 75) u123 123),Z3317,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u57 Z1242 57),(R u101 Z2310 101),Z3446⟩,⟨(R Z455 u75 75),(R u91 Z1586 91),(R (R Z2615 u59 59) u179 179),Z3904⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z1819 36),Z2812,Z4040⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2045 112),(R u121 Z3144 121),Z4156⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2406 u15 15) u48 48),Z3546⟩,⟨Z478,(R (R Z1627 u28 28) u160 160),(R u36 Z2650 36),Z3929⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2855,Z4075⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1470 u157 157),(R u112 Z2466 112),Z3666⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 (R u1 Z1678 1) 37),Z2688,(R Z3951 u78 78)⟩,⟨Z927,(R Z1931 u166 166),Z2907,Z4097⟩,⟨(R u85 Z1159 85),Z2183,(R u126 Z3294 126),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1527,(R u121 Z2516 121),Z3810⟩,⟨(R u79 Z657 79),(R Z1760 u100 100),Z2766,(R Z4019 u20 20)⟩,⟨(R u91 Z982 91),(R Z1983 u167 167),(R u121 Z2943 121),Z4129⟩,⟨Z1216,Z2253,Z3322,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1221,(R u112 Z2262 112),Z3328⟩,⟨Z401,(R u126 Z1544 126),(R (R Z2563 u58 58) u178 178),Z3822⟩,⟨Z683,(R u36 Z1773 36),Z2791,(R Z4026 u20 20)⟩,⟨Z1022,(R u101 Z1996 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4143⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2347,Z3496⟩,⟨Z465,(R u91 Z1592 91),Z2627,Z3911⟩,⟨Z791,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2829,Z4046⟩,⟨(R u85 Z1073 85),(R Z2060 u100 100),(R u126 Z3204 126),Z4164⟩⟩,⟨⟨(R u1 Z102 1),(R Z1339 u122 122),(R u112 Z2414 112),Z3602⟩,⟨Z495,Z1634,(R u36 Z2659 36),Z3935⟩,⟨Z900,(R u101 Z1896 101),Z2863,Z4083⟩,⟨(R u85 Z1111 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3247,(R u85 Z1111 85)⟩⟩,⟨⟨Z175,(R u85 Z1488 85),(R u112 Z2478 112),Z3742⟩,⟨Z576,Z1712,Z2700,(R Z3957 u78 78)⟩,⟨Z936,(R u101 Z1937 101),(R u57 Z2923 57),Z4116⟩,⟨(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u126 (R u112 Z3302 112) 126),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1225,Z2276,Z3412⟩,⟨Z405,Z1562,(R Z2588 u122 122),Z3866⟩,⟨Z688,Z1791,(R u126 Z2796 126),(R Z4030 u20 20)⟩,⟨Z1038,Z2011,Z3105,Z4148⟩⟩,⟨⟨(R u65 Z63 65),Z1293,(R u126 (R u112 Z2367 112) 126),Z3505⟩,⟨Z471,(R u91 (R u79 Z1598 79) 91),(R Z2642 u123 123),(R Z3918 u78 78)⟩,⟨(R u112 (R u79 Z810 79) 112),(R u37 Z1873 37),Z2839,Z4066⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u126 (R Z3209 u122 122) 126),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R u112 (R u79 Z2418 79) 112),Z3641⟩,⟨Z505,Z1656,Z2675,(R Z3941 u78 78)⟩,⟨(R Z906 u20 20),Z1905,(R (R Z2880 u64 64) u184 184),Z4089⟩,⟨(R u21 Z1133 21),Z2152,(R Z3259 u123 123),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1503,(R u112 Z2484 112),Z3752⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1727 36),(R u37 (R u21 Z2720 21) 37),Z3983⟩,⟨Z968,(R u37 Z1960 37),(R u57 Z2927 57),Z4120⟩,⟨Z1191,(R Z2217 u123 123),(R u126 (R u112 Z3306 112) 126),Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1230,(R u37 Z2287 37),Z3428⟩,⟨(R Z429 u137 137),Z1583,(R Z2593 u122 122),(R Z3900 u20 20)⟩,⟨(R u79 (R Z771 u75 75) 79),Z1811,Z2802,Z4036⟩,⟨(R u21 Z1044 21),(R u36 Z2024 36),(R u126 (R u121 Z3137 121) 126),Z4153⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3522⟩,⟨Z475,Z1609,Z2647,Z3925⟩,⟨(R u112 Z821 112),(R u37 Z1879 37),Z2849,Z4072⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),Z3226,(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R u21 Z1452 21),(R u79 Z2427 79),Z3661⟩,⟨Z516,(R u37 (R u1 Z1666 1) 37),Z2682,(R Z3947 u78 78)⟩,⟨Z923,(R u37 Z1910 37),Z2897,Z4094⟩,⟨(R Z1154 u151 151),(R Z2169 u122 122),(R u126 Z3291 126),(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z331 79),Z1514,Z2488,Z3769⟩,⟨(R (R Z616 u75 75) u92 92),Z1755,(R u101 (R u85 Z2746 85) 101),Z3995⟩,⟨Z972,(R u37 Z1971 37),(R u121 Z2940 121),Z4126⟩,⟨(R Z1203 u20 20),(R (R Z2222 u75 75) u123 123),Z3318,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),(R u101 Z2322 101),Z3488⟩,⟨Z459,(R u79 Z1587 79),(R (R Z2616 u59 59) u179 179),Z3905⟩,⟨(R u79 (R Z776 u75 75) 79),(R u36 Z1822 36),Z2814,Z4042⟩,⟨(R u85 Z1060 85),(R u112 Z2046 112),(R u121 Z3150 121),Z4157⟩⟩,⟨⟨Z88,Z1331,(R u112 Z2409 112),Z3555⟩,⟨Z479,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2652,Z3930⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2856,Z4076⟩,⟨(R u85 Z1106 85),Z2112,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1475 85),(R u112 Z2467 112),Z3668⟩,⟨Z565,(R u101 (R u65 Z1692 65) 101),Z2691,(R Z3953 u78 78)⟩,⟨Z929,(R u101 Z1932 101),Z2908,Z4098⟩,⟨(R u85 Z1166 85),Z2185,(R u112 Z3296 112),(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u126 Z1530 126),(R Z2537 u81 81),Z3816⟩,⟨(R u79 Z660 79),(R Z1761 u100 100),Z2769,(R Z4020 u20 20)⟩,⟨(R Z985 u81 81),(R u101 Z1985 101),(R u121 Z2944 121),Z4130⟩,⟨Z1217,(R u112 Z2255 112),Z3323,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,Z2265,Z3357⟩,⟨Z402,(R Z1547 u78 78),(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨Z684,(R u36 Z1774 36),Z2792,(R Z4027 u20 20)⟩,⟨Z1031,(R u101 Z1997 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4144⟩⟩,⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1274 91) 121),(R (R Z2353 u48 48) u62 62),Z3500⟩,⟨Z466,(R u79 Z1595 79),Z2630,Z3913⟩,⟨Z794,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2830,Z4047⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2064,(R u126 (R Z3205 u122 122) 126),Z4166⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1340 u92 92) u122 122),(R u112 (R u79 Z2415 79) 112),Z3608⟩,⟨Z499,Z1641,(R u36 Z2661 36),Z3936⟩,⟨Z901,(R u101 Z1898 101),Z2866,Z4084⟩,⟨Z1129,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3251,Z1129⟩⟩,⟨⟨Z179,Z1496,(R u112 Z2480 112),Z3746⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1723 36),(R u37 (R u21 Z2710 21) 37),(R Z3958 u78 78)⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1939 101),(R u57 Z2924 57),Z4117⟩,⟨(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 Z3303 126),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1226,(R u37 Z2278 37),Z3422⟩,⟨Z406,(R (R Z1574 u15 15) u27 27),(R Z2589 u122 122),Z3868⟩,⟨Z690,Z1808,(R u126 Z2797 126),(R Z4031 u20 20)⟩,⟨(R Z1039 u92 92),(R u36 Z2017 36),(R u57 Z3117 57),Z4149⟩⟩,⟨⟨(R u65 Z64 65),Z1294,(R u126 (R u112 Z2369 112) 126),Z3517⟩,⟨Z472,(R u79 Z1599 79),(R Z2644 u123 123),Z3920⟩,⟨(R u79 Z811 79),(R u37 Z1874 37),Z2840,Z4068⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u126 (R Z3210 u122 122) 126),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R u79 Z2421 79),Z3644⟩,⟨(R Z506 u78 78),(R Z1657 u92 92),Z2677,(R (R Z3943 u20 20) u78 78)⟩,⟨Z920,(R u37 Z1906 37),(R (R Z2881 u64 64) u184 184),Z4090⟩,⟨(R u21 Z1140 21),(R Z2164 u122 122),(R Z3260 u123 123),(R u21 Z1140 21)⟩⟩,⟨⟨Z285,Z1506,(R u112 Z2485 112),Z3756⟩,⟨(R (R Z612 u75 75) u92 92),(R u36 Z1728 36),(R u101 (R u85 Z2736 85) 101),Z3987⟩,⟨Z969,(R u37 Z1961 37),(R u57 Z2928 57),Z4121⟩,⟨Z1196,(R (R Z2219 u75 75) u123 123),(R u112 Z3307 112),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1231,(R Z2299 u173 173),Z3430⟩,⟨(R u65 Z437 65),(R u91 Z1584 91),Z2594,Z3901⟩,⟨(R u79 (R Z772 u75 75) 79),(R Z1813 u100 100),Z2806,Z4037⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),(R u126 (R u121 Z3138 121) 126),Z4154⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2399,Z3524⟩,⟨Z476,Z1614,Z2648,Z3926⟩,⟨(R u112 Z822 112),(R u37 (R Z1888 u5 5) 37),Z2850,Z4073⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),Z3227,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1458 21),(R u79 Z2428 79),Z3663⟩,⟨Z521,(R u37 (R u1 Z1672 1) 37),Z2684,(R Z3948 u78 78)⟩,⟨Z924,(R u37 Z1911 37),Z2901,Z4095⟩,⟨(R u85 Z1156 85),Z2170,(R u126 Z3292 126),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1517,(R u57 Z2490 57),Z3773⟩,⟨(R Z617 u92 92),Z1757,Z2753,Z4006⟩,⟨(R u91 Z980 91),(R u37 Z1972 37),(R u121 Z2941 121),Z4127⟩,⟨Z1213,(R u112 Z2250 112),Z3319,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1256 u27 27),Z2325,Z3489⟩,⟨Z460,Z1588,(R (R Z2618 u59 59) u179 179),Z3907⟩,⟨Z777,(R u36 Z1825 36),Z2815,Z4043⟩,⟨(R u85 Z1064 85),(R u112 Z2051 112),(R u126 Z3192 126),Z4160⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1336 u92 92) u122 122),(R u112 Z2411 112),Z3557⟩,⟨Z480,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u36 Z2653 36),Z3932⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),Z2858,Z4078⟩,⟨(R u85 Z1107 85),Z2117,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1481 85),(R u112 Z2471 112),Z3670⟩,⟨Z566,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100),(R Z3954 u78 78)⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),Z2909,Z4101⟩,⟨(R u85 Z1167 85),Z2188,Z3299,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u126 Z1533 126),Z2541,Z3817⟩,⟨(R (R Z669 u69 69) u78 78),Z1765,(R Z2777 u62 62),(R Z4021 u20 20)⟩,⟨Z1016,(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4132⟩,⟨Z1218,(R u112 Z2256 112),Z3325,Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
