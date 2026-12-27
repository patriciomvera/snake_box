import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 286739) (lf 1925293) (lf 1695823) (lf 2023635)) (node (lf 13490266249) (lf 12148170899) (lf 121510330671253) (lf 17249050873)) (node (lf 14295670933) (lf 16980091037) (lf 139103053717661) (lf 9664225296)) (node (lf 1843361) (lf 7822338331541218279556) (lf 128108608413863) (lf 109963242962996))) (node (node (lf 2483200005) (lf 11879686285) (lf 16040845519) (lf 141303956300009)) (node (lf 113811198713999) (lf 846776247694688404) (lf 1794139) (lf 3195173)) (node (lf 87970997764232) (lf 139650796044462) (lf 15101321435) (lf 109961632350236)) (node (lf 99517413531813) (lf 1646665) (lf 893035) (lf 15436636262))) (node (node (lf 4764803079) (lf 4058562945784431820814) (lf 123709085573321) (lf 2072701)) (node (lf 1812127763) (lf 4228358203) (lf 1810525) (lf 3227973)) (node (lf 51129237069837) (lf 17248493729) (lf 53332622835744) (lf 1597603)) (node (lf 96218610196615) (lf 1044949476249747592) (lf 1957999) (lf 138551887888456))) (node (node (lf 40134925950983) (lf 3288703017) (lf 1745107) (lf 69827176546366)) (node (lf 29139004465157) (lf 68723570810925) (lf 105180088500219139439820828) (lf 3228003)) (node (lf 6375858199) (lf 1859779) (lf 15906709669) (lf 17046683683)) (node (lf 26391030824968) (lf 7315529805) (lf 7449976913) (lf 15772467302)))) (node (node (node (lf 1335429) (lf 1532067) (lf 6375989319) (lf 2056371)) (node (lf 95117487743109) (lf 33538661720085) (lf 990909030104334484) (lf 3162371)) (node (lf 7822230220957683957892) (lf 139100905906333) (lf 9298167940976811344028) (lf 123154966773776)) (node (lf 319523) (lf 12027628456416746422278) (lf 9076843046387410583718) (lf 12080472116))) (node (node (lf 10000343173) (lf 15906218149) (lf 53331750412361) (lf 2056315)) (node (lf 1187857) (lf 3355754518) (lf 6376087635) (lf 3309863)) (node (lf 101165808386184) (lf 12819308721) (lf 140202833862863) (lf 10469859356)) (node (lf 11342749829) (lf 43985364631620) (lf 1941739) (lf 16643981379))) (node (node (lf 9597689991) (lf 16040468655) (lf 114912724066449) (lf 68727664902236)) (node (lf 10403094675) (lf 12819341499) (lf 68725718605909) (lf 3342663)) (node (lf 103914654638235) (lf 1153025970829459616) (lf 123709890896033) (lf 14228414548)) (node (lf 783718705347707014) (lf 1679555) (lf 8523735119) (lf 14227955796))) (node (node (lf 9731907719) (lf 11879702673) (lf 1728659) (lf 141304358887647)) (node (lf 10182981046450943836164) (lf 11658900734477227884572) (lf 123709890977949) (lf 3309933)) (node (lf 2214830097) (lf 11953832472922519257092) (lf 129757943185572) (lf 13087604776)) (node (lf 101716705222821) (lf 3984911095072614285324) (lf 7382859824) (lf 16643981419)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 4058707078566841466894) (lf 1126035161941164210)) (node (lf 112710479093893) (lf 270245118056103956) (lf 14966907031) (lf 3260675)) (node (lf 1237139) (lf 8523341883) (lf 1826911) (lf 138548129792016)) (node (lf 1368227) (lf 15503794375) (lf 15638257865) (lf 139650057355316))) (node (node (lf 11074117765) (lf 3288719399) (lf 53331750412305) (lf 8523833435)) (node (lf 6493974569610265067656) (lf 1515701) (lf 16846135515) (lf 3260715)) (node (lf 120407060603027) (lf 17248542881) (lf 1843297) (lf 139648446742556)) (node (lf 6641602578041397330052) (lf 114912455614661) (lf 1941613) (lf 17046683715))) (node (node (lf 10134610055) (lf 12819226767) (lf 941365585509941392) (lf 141304224768189)) (node (lf 12013723795) (lf 12550824091) (lf 68725987057749) (lf 3260747)) (node (lf 8117414157133615939732) (lf 1597507) (lf 9445746397716005126304) (lf 15436374118)) (node (lf 1384489) (lf 1794255) (lf 110621361574202983892762670) (lf 139652204838996))) (node (node (lf 9731907717) (lf 797232803100295312) (lf 51132995624981) (lf 9445881521099733975230)) (node (lf 99516339626131) (lf 103916399665309) (lf 123709890928845) (lf 3252619)) (node (lf 10805813393) (lf 112713432342661) (lf 1892455) (lf 126455112319016)) (node (lf 8560118009301034123428) (lf 14027432077) (lf 1007699) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 14027448463) (lf 17114783975)) (node (lf 918828892453707908) (lf 103915996881045) (lf 135254830104726) (lf 3178761)) (node (lf 10805764233) (lf 1040447) (lf 6510338127) (lf 92369446043676)) (node (lf 29140078370853) (lf 13893165191) (lf 16712016041) (lf 14228676692))) (node (node (lf 13221798021) (lf 3154436111) (lf 6510223433) (lf 16980598971)) (node (lf 7674638256168252833928) (lf 1515689) (lf 14967070875) (lf 3277117)) (node (lf 119859250954395) (lf 17248526513) (lf 53332622934096) (lf 12080930868)) (node (lf 6912548903) (lf 128106595147913) (lf 13429788191944845393964) (lf 126457259802696))) (node (node (lf 13355901063) (lf 1450033) (lf 1728595) (lf 1139548160517701820)) (node (lf 1220629) (lf 33539064504349) (lf 68725987057693) (lf 3178845)) (node (lf 2214780943) (lf 811075) (lf 13060772241828601151522) (lf 1925283)) (node (lf 216195324652584968) (lf 1053962173398220994) (lf 140203773255855) (lf 136354475212896))) (node (node (lf 110512261111941) (lf 3557187603) (lf 50583239802900) (lf 141304359002337)) (node (lf 12147990677) (lf 12685058205) (lf 123709890863261) (lf 9663963152)) (node (lf 123705863938193) (lf 14295867589) (lf 60480052543558) (lf 138549740404776)) (node (lf 10994736881380318609442) (lf 15906611405) (lf 679987) (lf 139654889193596))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 5436465223) (lf 2023603)) (node (lf 7379454313395251101828) (lf 12550824083) (lf 120960574963908) (lf 17249050849)) (node (lf 117108525670533) (lf 103915996946589) (lf 139103053652125) (lf 13087408144)) (node (lf 15100813457) (lf 1630279) (lf 9076870068535266394310) (lf 116560312827956))) (node (node (lf 4630683653) (lf 15906250925) (lf 14966972559) (lf 140754200477928)) (node (lf 113259362508934) (lf 846777897163456660) (lf 6376104027) (lf 3227941)) (node (lf 101165808402580) (lf 12819341489) (lf 140202833862875) (lf 116558702215196)) (node (lf 11611218085) (lf 44535120453701) (lf 909419) (lf 1925187))) (node (node (lf 2617434119) (lf 11879702695) (lf 114912858284177) (lf 68727732019261)) (node (lf 3422740499) (lf 4094124083) (lf 53332555817045) (lf 3293509)) (node (lf 33537319477269) (lf 17248428193) (lf 53332488618016) (lf 13422362659)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 8523735143) (lf 139651399532616))) (node (node (lf 40134925950981) (lf 3288702993) (lf 14698586323) (lf 69827176415294)) (node (lf 46731190509573) (lf 68723570810909) (lf 105181121531399715726917660) (lf 3309923)) (node (lf 423372451980984334) (lf 1613893) (lf 15637979301) (lf 17046986878)) (node (lf 97318121824421) (lf 6241755205) (lf 7449976881) (lf 136354877866086)))) (node (node (node (lf 1597573) (lf 1925307) (lf 7449731143) (lf 1859795)) (node (lf 112709673787525) (lf 32988906012708) (lf 120960574849172) (lf 3187075)) (node (lf 1237015) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 126453501706256)) (node (lf 417827) (lf 12027736546106338197510) (lf 9076870068535266164902) (lf 15772057652))) (node (node (lf 11074084997) (lf 15906349229) (lf 5436465225) (lf 8523849851)) (node (lf 44533509529617) (lf 4161060886) (lf 4501428942933745877018) (lf 3162411)) (node (lf 3959660571) (lf 17248542905) (lf 17114587355) (lf 15771861020)) (node (lf 99517413499013) (lf 40136872591368) (lf 1958123) (lf 16644595832))) (node (node (lf 10134560903) (lf 12819226791) (lf 123709085556881) (lf 68727664902204)) (node (lf 12013707411) (lf 12685107355) (lf 51133398294557) (lf 3162443)) (node (lf 121506572181645) (lf 1153025970829394080) (lf 1153045214564942032) (lf 15033172003)) (node (lf 1035923583082487970) (lf 1794253) (lf 8523735087) (lf 15772319828))) (node (node (lf 11342520455) (lf 11879686313) (lf 14698569875) (lf 141304358756543)) (node (lf 10537312403) (lf 12685107381) (lf 139103053766869) (lf 3342701)) (node (lf 6509830173) (lf 11953868503918561476612) (lf 127558517031076) (lf 109962437656616)) (node (lf 97318121808009) (lf 14027432133) (lf 7382630448) (lf 16644923512)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 14027448519) (lf 17114800375)) (node (lf 774704907479523460) (lf 32988905898004) (lf 16577519767) (lf 3293443)) (node (lf 1237127) (lf 8523341883) (lf 69825498701915) (lf 139647641436176)) (node (lf 1466531) (lf 13490512007) (lf 15638257833) (lf 13422362691))) (node (node (lf 13221601413) (lf 4228259887) (lf 53331750395977) (lf 8523833403)) (node (lf 7674566190327676371080) (lf 16711622837) (lf 14832853147) (lf 3309867)) (node (lf 120409073885339) (lf 12685090993) (lf 53332690051105) (lf 11274616867)) (node (lf 1368103) (lf 110514274869385) (lf 8389501005) (lf 17047249022))) (node (node (lf 11208351879) (lf 16040583343) (lf 1008921229322190992) (lf 1153060609606910172)) (node (lf 12013756563) (lf 16845856923) (lf 53332555767837) (lf 3293515)) (node (lf 8117414157133615939724) (lf 565315) (lf 1153045214564843680) (lf 876579)) (node (lf 22542605918217) (lf 1925327) (lf 140203773452495) (lf 126458870415456))) (node (node (lf 110510650499205) (lf 1466419) (lf 46734814781461) (lf 9445881521099197104318)) (node (lf 117108525670547) (lf 139100906021045) (lf 139103322218709) (lf 3187075)) (node (lf 1319069) (lf 14295834821) (lf 61029808365607) (lf 11275165736)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 1007667) (lf 17047576702)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 14966972615) (lf 2089207)) (node (lf 1171471) (lf 846777897163571364) (lf 135254024700054) (lf 3178773)) (node (lf 10805747849) (lf 8523341871) (lf 8523620447) (lf 98966515908636)) (node (lf 29139809902597) (lf 127007486173319) (lf 15638012073) (lf 15033172035))) (node (node (lf 7231862348606289805445) (lf 7449468967) (lf 53331750363153) (lf 17114816731)) (node (lf 1204243) (lf 16711622825) (lf 14698569883) (lf 3326269)) (node (lf 981886983818403986) (lf 17248526497) (lf 436900847076114464) (lf 548899)) (node (lf 6912598055) (lf 1044949476249747652) (lf 16980484301) (lf 13422649416))) (node (node (lf 13356032135) (lf 26941189333009) (lf 6107603027) (lf 1153060608667254972)) (node (lf 29139004465171) (lf 68723570860085) (lf 68725718556749) (lf 3277149)) (node (lf 4228128791) (lf 1614019) (lf 1892579) (lf 16644333688)) (node (lf 26391030841380) (lf 1679437) (lf 1144045712696983758) (lf 138553498501216))) (node (node (lf 11342585993) (lf 483379) (lf 46734747664404) (lf 17249067261)) (node (lf 14295474325) (lf 16980091061) (lf 139103322218653) (lf 10939924496)) (node (lf 15100813469) (lf 117111747289221) (lf 60480052543526) (lf 139649252048936)) (node (lf 1433773) (lf 14832738445) (lf 67076786634802) (lf 1433773))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 6376005711) (lf 2056419)) (node (lf 42333143965709) (lf 837768498751226002) (lf 120960574963860) (lf 17249018081)) (node (lf 117110136348821) (lf 139100905971885) (lf 9298167940976811344076) (lf 109960827043856)) (node (lf 1335331) (lf 56630151028807) (lf 9076870068535266394278) (lf 123157382692916))) (node (node (lf 4630814725) (lf 12684992677) (lf 16040714383) (lf 140754200477880)) (node (lf 113261375783055) (lf 4161159206) (lf 6241869907) (lf 3309861)) (node (lf 101165137297544) (lf 12819341473) (lf 15101321423) (lf 123155772080156)) (node (lf 99517145063557) (lf 40136939708425) (lf 876643) (lf 1597547))) (node (node (lf 4764917767) (lf 12819243183) (lf 123709085573265) (lf 68727731888189)) (node (lf 5570224147) (lf 8254890043) (lf 68725987057755) (lf 3211591)) (node (lf 51129505521685) (lf 855787295642878112) (lf 123710025212113) (lf 13423108168)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 7449927759) (lf 123159530176596))) (node (node (lf 40134926016521) (lf 3288670225) (lf 14295916691) (lf 69826371108926)) (node (lf 46732801187861) (lf 68723570745373) (lf 123709890978005) (lf 3342691)) (node (lf 423372451980951566) (lf 46734412161093) (lf 15906414757) (lf 98967321215016)) (node (lf 97318121824393) (lf 7315497029) (lf 7315529777) (lf 138553901154406)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 5302181903) (lf 1859763)) (node (lf 95118293082253) (lf 32988906012692) (lf 14967005383) (lf 3227907)) (node (lf 188435) (lf 1564735) (lf 9298154428528259072156) (lf 15771762704)) (node (lf 811043) (lf 13893181639) (lf 9076870067985174806694) (lf 136351522422836))) (node (node (lf 13221568645) (lf 15906218125) (lf 44535523123217) (lf 8389615707)) (node (lf 2951623176328392572936) (lf 34088216215574) (lf 14967087323) (lf 3195179)) (node (lf 10404369013426366930962) (lf 12819243169) (lf 17114587343) (lf 136349911810076)) (node (lf 12148121765) (lf 43985364631560) (lf 1925347) (lf 16912449603))) (node (node (lf 11208302727) (lf 11745419407) (lf 123709085524113) (lf 68727664771132)) (node (lf 14161191059) (lf 12819325083) (lf 68725718605853) (lf 3195211)) (node (lf 6936696433977169445004) (lf 1153025970560958624) (lf 1013431976714698912) (lf 15033720928)) (node (lf 1035920284480454790) (lf 1925325) (lf 69826438291535) (lf 136353669906516))) (node (node (lf 13490004103) (lf 11879686289) (lf 1744981) (lf 9445881521099734106334)) (node (lf 12147925139) (lf 12685107357) (lf 121510733455517) (lf 3285391)) (node (lf 6509830161) (lf 117111747322053) (lf 129757540286628) (lf 116559507521576)) (node (lf 128105521225897) (lf 14832771277) (lf 7248412720) (lf 16912449643)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 14966989007) (lf 16712130791)) (node (lf 918828891648401540) (lf 103915996995749) (lf 135254830104774) (lf 3326211)) (node (lf 10805764245) (lf 516143) (lf 6510338139) (lf 10469269532)) (node (lf 1859747) (lf 127007083520135) (lf 128108608430249) (lf 13423370312))) (node (node (lf 11074183301) (lf 7449485359) (lf 5436448841) (lf 17114833147)) (node (lf 7674638256168252850316) (lf 12416622761) (lf 14967070931) (lf 3326251)) (node (lf 102265051635858) (lf 17248526521) (lf 53332689952801) (lf 11275624488)) (node (lf 3154452519) (lf 128107132035271) (lf 8389500973) (lf 116561655005256))) (node (node (lf 13355835527) (lf 16040452239) (lf 1008921229322158224) (lf 1153060609606910140)) (node (lf 14161240211) (lf 9224227824150620029082) (lf 68725987057741) (lf 3342667)) (node (lf 8117414157133615890572) (lf 581699) (lf 1153045214430625952) (lf 1925155)) (node (lf 26940786663433) (lf 1794243) (lf 140203773452463) (lf 15033262176))) (node (node (lf 11342520453) (lf 434227) (lf 51132995510293) (lf 9445881518900173848766)) (node (lf 117110136283283) (lf 139100906021021) (lf 123709890928797) (lf 3219847)) (node (lf 15100813469) (lf 117111478853765) (lf 56631493189671) (lf 15771959336)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 811091) (lf 138555109113976)))) (node (node (node (lf 2483101701) (lf 11879686309) (lf 16040714439) (lf 2023655)) (node (lf 96216999387271) (lf 846777897163571348) (lf 135254830006422) (lf 3326235)) (node (lf 12416360585) (lf 17114325179) (lf 8523604059) (lf 10469531676)) (node (lf 10773096719422698307588) (lf 15503777927) (lf 1117020816129196200) (lf 15033983072))) (node (node (lf 1105927) (lf 4228243471) (lf 5436416017) (lf 17114816699)) (node (lf 1543675923) (lf 2039993) (lf 16846119067) (lf 3350935)) (node (lf 119859250946194) (lf 12416589985) (lf 53332622934048) (lf 1597475)) (node (lf 6912532487) (lf 936859236700815496) (lf 16980484269) (lf 15772221512))) (node (node (lf 7305658333200028598407) (lf 3288719401) (lf 5704933395) (lf 2089087)) (node (lf 46731190509587) (lf 68723570860061) (lf 51132995575837) (lf 3318163)) (node (lf 6375612439) (lf 1630403) (lf 15906660517) (lf 16912449571)) (node (lf 22542538801160) (lf 5436448837) (lf 1076488969238724782) (lf 139653010145376))) (node (node (lf 13490069641) (lf 417811) (lf 50583239688212) (lf 17249067257)) (node (lf 12147925125) (lf 12684992669) (lf 139103053717709) (lf 92368640737296)) (node (lf 1319057) (lf 13758931077) (lf 56631426072614) (lf 12080144436)) (node (lf 1417379) (lf 15906480269) (lf 2056439) (lf 1417379))))) (node (node (node (node (lf 1204357) (lf 1925295) (lf 7449747535) (lf 2056403)) (node (lf 86321394720901) (lf 1482805) (lf 117112082825364) (lf 1157564759124410592)) (node (lf 117110136283269) (lf 139100905971869) (lf 8265136760400524181660) (lf 116557896908816)) (node (lf 303139) (lf 56629748359175) (lf 8781695141208057757862) (lf 126455917625396))) (node (node (lf 9463472261) (lf 11611185293) (lf 1712209) (lf 136905708339384)) (node (lf 113261375774854) (lf 4161159190) (lf 8255152219) (lf 3211559)) (node (lf 101165808402568) (lf 17248542909) (lf 17114603743) (lf 126454307012636)) (node (lf 12148088997) (lf 44535120437257) (lf 1007723) (lf 1925315))) (node (node (lf 4765048839) (lf 11879702671) (lf 123709085556937) (lf 68726792364093)) (node (lf 10134659219) (lf 4501284810151336230938) (lf 53332555816989) (lf 3227975)) (node (lf 51131384602653) (lf 1153025970829459632) (lf 141302345474257) (lf 14227767331)) (node (lf 127005338427527) (lf 1695949) (lf 7449927727) (lf 126458065109076))) (node (node (lf 9740205138888510980100) (lf 11879702697) (lf 1794259) (lf 572024230268092478)) (node (lf 46732801122309) (lf 11658617006051033448476) (lf 139103322218715) (lf 3178861)) (node (lf 1318945) (lf 46734143692805) (lf 129757943185604) (lf 11274838056)) (node (lf 128104984289447) (lf 7315628109) (lf 7382859856) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 1417261) (lf 7449862223) (lf 1728691)) (node (lf 112710479126669) (lf 29140413874196) (lf 14161600663) (lf 3252619)) (node (lf 188423) (lf 516155) (lf 9298167940976408625308) (lf 136349106503696)) (node (lf 1351843) (lf 127007486189767) (lf 16712016103) (lf 138550545711156))) (node (node (lf 10000375941) (lf 1433647) (lf 6510223439) (lf 8389615675)) (node (lf 114910844559497) (lf 12416622761) (lf 14832853203) (lf 3244331)) (node (lf 102814874558611) (lf 17248542897) (lf 1144037465621479630) (lf 138548935098396)) (node (lf 12148056197) (lf 43985364615176) (lf 2056427) (lf 16913031292))) (node (node (lf 13355786375) (lf 16040452263) (lf 1008921229322191048) (lf 68726725247036)) (node (lf 10403111059) (lf 16845889723) (lf 53332555767885) (lf 3244363)) (node (lf 8117288054694580748428) (lf 1153024871049330848) (lf 1153045214564941984) (lf 15435874339)) (node (lf 1035923583015338118) (lf 1695939) (lf 69826438291503) (lf 138552693194836))) (node (node (lf 110512261111943) (lf 11879653521) (lf 51132995625029) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 16980091067) (lf 139103053766813) (lf 3309935)) (node (lf 53328528777233) (lf 13758963909) (lf 129757942939812) (lf 123156577386536)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 1007715) (lf 16913358972)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 16040730831) (lf 2040055)) (node (lf 918828892453732493) (lf 99517816152213) (lf 122059885166742) (lf 3350935)) (node (lf 12416376981) (lf 8523341871) (lf 69825498701903) (lf 10940022812)) (node (lf 1351717) (lf 15503843527) (lf 16712016073) (lf 14227767363))) (node (node (lf 13221666949) (lf 4228243495) (lf 6510223437) (lf 16980599003)) (node (lf 7674638256168252850312) (lf 16711622837) (lf 16846151899) (lf 3178813)) (node (lf 119857237680274) (lf 12685025441) (lf 53332555735073) (lf 12080021539)) (node (lf 2751782919) (lf 114912455614601) (lf 7315497005) (lf 123158724870216))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 1008921229187940496) (lf 1153060609606779068)) (node (lf 7748434236364146507923) (lf 1548349) (lf 53332555702301) (lf 3277139)) (node (lf 4228128795) (lf 680003) (lf 1859683) (lf 1335403)) (node (lf 26940786647049) (lf 1925339) (lf 131407143362735) (lf 15772418144))) (node (node (lf 13490004101) (lf 3959857203) (lf 50583239802948) (lf 9408965512754617893054)) (node (lf 10537312389) (lf 12685058221) (lf 139103322218701) (lf 85771570872336)) (node (lf 10805813393) (lf 13490495621) (lf 61029808136231) (lf 136350717116456)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 811059) (lf 139654620758136)))) (node (node (node (lf 4630585349) (lf 12685025453) (lf 13893165199) (lf 2039929)) (node (lf 113809185431687) (lf 828761849185206420) (lf 1108007568218308758) (lf 3178789)) (node (lf 828750302433935496) (lf 17114325167) (lf 8523604047) (lf 13087506460)) (node (lf 10773132750418740527108) (lf 8486430125394151096454) (lf 1925227) (lf 15435874371))) (node (node (lf 1543577607) (lf 7449600047) (lf 6510223377) (lf 9372081034554964132026)) (node (lf 5570207763) (lf 1531963) (lf 9224371956933029675162) (lf 3178821)) (node (lf 1286173) (lf 17248493745) (lf 436900847076114464) (lf 1335363)) (node (lf 88859811084653856798556166) (lf 1044945627757707400) (lf 1135037413930401964) (lf 136352864600136))) (node (node (lf 1122313) (lf 26941055115281) (lf 12470404363979179180050) (lf 69827176546398)) (node (lf 46732801122323) (lf 33538661785629) (lf 68725718556701) (lf 3195235)) (node (lf 6375858209) (lf 1728707) (lf 15906709701) (lf 16912769148)) (node (lf 26391030841352) (lf 6241787981) (lf 1144045712696787118) (lf 15435915366))) (node (node (lf 110512261177481) (lf 12550840499) (lf 117112149942421) (lf 17249067233)) (node (lf 14295408773) (lf 16980091053) (lf 121510330736797) (lf 98965710602256)) (node (lf 15100813457) (lf 14295801989) (lf 60480052314150) (lf 13087703092)) (node (lf 1532077) (lf 8707854109071898083468) (lf 2023651) (lf 1532077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc643fdc62b0cc5 0x19242f884768ffb 0xc7418f820c8fff 0x20062f88662863b) (w 0xa72401c67f0aa9 0x1252402c2f90562 0xaa2403c61b0a5a 0x1ff2404c57d0bee)) (q (w 0x6d4152480b8a36 0x1abc0ce81f9062e 0x1a34345868f0d3e 0x19b2406c0030d12) (w 0x4f2407c6010c0e 0x20460a781550596 0x198c409c5f3054d 0x205e13a82a6902b))) (q (q (w 0x126240cc6350ca5 0x18ac326481b8c36 0x125c300849c903b 0x1276292838d092f) (w 0x207e34086850fb5 0x195a410c5fd0ca5 0x1212411c6350cf6 0x1a043fc48258202)) (q (w 0xae43bb48278cfa 0xbec4114777857a 0x20ae33f854e9053 0x1fda416c39300b9) (w 0x209e41387f50cf6 0x126a417c3910b11 0xdb424148318722 0x20d631a86549067)))) (q (q (q (w 0x1c8a41bc393092d 0xa7241cc71b0202 0x9ac106483b8c06 0x8f411c82a4907b) (w 0x8f61b6848a8473 0x1d9241fc275051d 0x1d92420c76d0202 0x1b4a421c2b10572)) (q (w 0x7e41e286b30dba 0x211e30b8624908b 0x5a424c2810539 0x1a5c35a484b8726) (w 0x3ec09046b583f2 0x213e0b98126909b 0x47a428c4610909 0xc741a3485381d6))) (q (q (w 0x83242ac2fb0342 0x3ec3c148578c72 0x121241cc83901f2 0xfac1e048598a02) (w 0x874106485b877e 0x1d6c3d5801690bb 0x217e0c087848f57 0x1f12425c35d1095)) (q (w 0x6043a648618302 0x63c0c881f290c7 0x219e290883690cb 0xa6a434c6310cc5) (w 0x17e423d486b8c1e 0x1ace35981f890db 0x1992309c6130c49 0x4c425f486f8b86))))) (q (q (q (q (w 0x3e4094446b88d6 0xc041a7487182e6 0x13fc11e487382e6 0x21d61b98486847b) (w 0x49a43bc07d0241 0xdfc243487980fa 0x21f61f7856690f7 0x21fe12582430689)) (q (w 0x4a2440c67d0fa1 0xd8c1d4488381ee 0x221e31a866c910b 0x1abc444c6f10d19) (w 0x7440e4488b8006 0x8a42df488d8322 0x832447c5670ad6 0x1b3a179c2f3060a))) (q (q (w 0x22261e280031112 0x159a448c2750515 0x146c2a048938b62 0x225e2dd8566912b) (w 0xa9244cc5bb0ad1 0x6b414d489b84ea 0xbd4184820c913b 0x93612680a685eb)) (q (w 0x35a184c6970d29 0x6440e446958502 0x1a2c35f83688d2f 0x227e1e286cb0d7f) (w 0x1922078c0f11091 0x18dc30848a18c56 0x134c07284789147 0x9d418c82a4914b)))) (q (q (q (w 0x18ac4498648914f 0x22a621c85429127 0x1502455c63d0419 0x1a3400148ad887e) (w 0x17e423c468d8d1e 0x70c106468f851e 0x22c621c83ac915f 0xea2445c88b03f1)) (q (w 0x1abc0fc48b38872 0x22d62fb82a48d5f 0x22de23c85f10c91 0x832367c6cf0789) (w 0xbc410648b985d6 0x17c432642f18606 0xa3a45dc4770607 0x34c14248bd90da))) (q (q (w 0x10e421f8704917f 0x230e04381549183 0x198a462c5bd0ad1 0x133c23b48c78be6) (w 0x1a2c34480029193 0x1cbc26984788d17 0x233617c872e9197 0x1a2600186bf0d11)) (q (w 0x14f235fc2d70689 0x16bc45548cf89a6 0x2346288853c9157 0xaa2469c6350cdd) (w 0x130424248d584ea 0x15aa46cc0d911af 0x23405a48db86fe 0x237e08582a891bb)))))) (q (q (q (q (q (w 0xa32470c4390f85 0xdcc24148e385c6 0x185415e862691cb 0x23c22745818b02) (w 0x239e0b880b1016e 0x23a617180e50519 0x11e2475c05f0759 0x5ac29e48ed81b2)) (q (w 0x23c6230849891df 0xb4e16982d10c21 0x23ce2da82e10c95 0x22e247ac0810251) (w 0x6bc14f48b985ee 0x23e6209854c91ef 0x193247dc461090d 0x23fe17188fd89be))) (q (q (w 0xd341a482691171 0x19542b0829a9203 0xd242de831c9207 0x241631a82fb0caa) (w 0xd241a7826d0639 0x182410e829a920f 0x11e2484c2230caa 0x170c32f490b89be)) (q (w 0x243e2ea820c921b 0xd24124821f04e1 0x1a14423421f869a 0x244e29284949223) (w 0x245623385210929 0x245e1a7821d0545 0x2466326862b0fed 0x246e17d87ef1171)))) (q (q (q (w 0xbb617682fd0419 0x55217ec41d0bbd 0x173c422491d844e 0x6e42bf491f8b9a) (w 0x248e02681269243 0x3f4094802b053d 0x249e2f78578924b 0x24a627b84470aa9)) (q (w 0x153a495c62b0cbd 0x220a496c52109d2 0xe0c2c6492f80ee 0x49c01481229263) (w 0x18542c786269267 0x24de07c82a2926b 0xd3249cc43d075d 0xac151493b8486))) (q (q (w 0x16c42b6493d8052 0x92c02b81c8927f 0x25062e187c68393 0x162242ec24510b9) (w 0x9fc42e4943809e 0x25161a7829d0546 0x24aa4a3c101090d 0x14342a649498b86)) (q (w 0x2536306829a9297 0x16324a7c60d053d 0x11844a349518c3a 0x25561f7855492a7) (w 0xa4abc3fd0131 0x148424b43098612 0x256e293849692b3 0xd224aec065075d))))) (q (q (q (q (w 0x1c4a4afc2d7061a 0x6bc151496184ca 0x25961ca83c092c7 0x17a24b3c5271035) (w 0x170433b45e98b86 0x16c4314865892d3 0x25b6114865a92d7 0x2c24b7c2650e0d)) (q (w 0x1c124b8c04d00a6 0x13cc242497384ca 0xbfc177820c92eb 0x7ec102830a92ef) (w 0x25e62e0858c8617 0x19824bdc02d090d 0x16cc44f497d8c56 0x2606302856c92ff))) (q (q (w 0x16a432a49838ca6 0xd2414e89450c12 0x17f433a494585f6 0x14c12646738ce6) (w 0x7260c881c880a7 0x72a0e6c1910399 0x64c14241cb8322 0xa162d7863e849b)) (q (w 0x17722edc5ab0bb5 0xd741cf45dd8b56 0xe061ad8380873f 0x177a0e7c191039d) (w 0x16a42df45df8b56 0x6c60c781b08b7f 0x189a168c2d1117d 0x63c42e463f8c2e)))) (q (q (q (w 0xbf62d582fc8ceb 0x16e2402c0f91009 0x6240df45b98b42 0x117e1ab845e837f) (w 0xda21b5c35306d5 0xd541c4436986a6 0xe2e1aa838a8713 0x15622e8c5a30ba1)) (q (w 0x61c0ce45598b4a 0x67e0c3819e833b 0x242242ec2b110e1 0x16844bf4305860a) (w 0x22fe2d1891e90e3 0x203242ac18f10a9 0x1a4c001480d830e 0xe34880028d27))) (q (q (w 0x7e2348c6ab03f1 0x1ac40fc46ab8d5a 0x1ab636583c483f3 0xf12358c6cd0789) (w 0x1b4c1e246cb8da2 0xf1636a83c48d9b 0x156222fc6d708bd 0x1b942ac46d18dc2)) (q (w 0x1b5636f85588da7 0x1a422acc6e30ab1 0x1bcc35646918de6 0x1a8637a86a08d5b) (w 0x1ac2355c6f50d55 0x1bd436a46b18dea 0x1a8e37886a28dab 0x1b1a360c6f10d81))))))) (q (q (q (q (q (q (w 0x1bc436846c78de2 0xe37680028da3 0x1b2a0fcc6ed03f1 0x1b7436146cb8dda) (w 0x1a4e36e86928d87 0x1a72366c6dd0d99 0x1af435d469d8d7a 0x1af63d380168d77)) (q (w 0x5a1e7c3cf002d 0xd6c00b435f86be 0x1b5e39e801686b7 0x5a36ec7a5002d) (w 0xd7400b435186a2 0xd861b0801686bb 0x5a1e4c3c9002d 0x1da400b43d587aa))) (q (q (w 0x1b863ca80168dbf 0x5a371c799002d 0x1ecc00b46e58f5e 0x1bc63d080168ddb) (w 0x5a379c79d002d 0x1c0c00b46f58efe 0x5e38f80168e07 0xf6200ac01507b1)) (q (w 0x2c1ec471f8e82 0x4600883d88017 0x1af21ecc7590e3d 0x64c16846bd8eb2) (w 0x1b5e0c286d685a3 0xd4236ec7570db9 0x6541b043518e7e 0x1b4e0c686d286c3)))) (q (q (q (w 0x1b522acc18d0ab1 0x63436846d5831a 0x1b7e39a86de8da3 0x1b8a370c7450dc1) (w 0x1d7c37246e38e92 0x1bb63b186ec8dcb 0x1bca378c7510de1 0x1ce437a46f38e9a)) (q (w 0x1bee37d87028deb 0x21c200bc717002d 0xabc42a470386a6 0x1cf633d89048e3f) (w 0x222a3a0c93f0c9d 0x66c13cc27904ee 0x1eaa3b4c293051a 0x1fac0058011002a))) (q (q (w 0x1e561bb83c28eff 0x148e29185290021 0xa7a3ccc2750519 0x1e860d3879d8502) (w 0x1e9607780ff0dbd 0x17b23d3c5c30f0d 0xc7c1a647af887a 0x2156085849a8f67)) (q (w 0x2c2438c4270171 0xa6a445c24504a2 0x116c4444905806a 0x10e41d7488988ba) (w 0x247e288849e9213 0x215a436c86d0519 0x215e32d86570446 0x83249fc6350ce1))))) (q (q (q (q (w 0xd124bfc26d04d2 0x144c4344985861a 0x10bc21b83c490d3 0x2626303849a930f) (w 0x131c4c5c5150a79 0x6240c381da898f 0x263e26183c4931b 0x16e24c8c3910b19)) (q (w 0x11e2374c6cd0dd2 0x36423d499388b6 0x130c289853c932b 0x266630d893e932f) (w 0x11e24c5c4c31315 0x14ac3bf499b9002 0x267e02f81e0933b 0x15f24d0c6390cad))) (q (q (w 0x146c33249a38372 0xe3440349a58632 0x20ce27e8832934f 0x25ae2f3896b0cbd) (w 0x12624d4c5f30549 0x4437649ab8216 0x2e24d6c7f30016 0x24fa4d7c08700e6)) (q (w 0x16c42f349b18cf6 0x26d621b85429367 0x179a4dbc3130cc5 0x17ea4dcc5a10b46) (w 0x170c2f3447388e6 0x54e09e81529377 0x1fb24dec4d10a85 0x26fe2d085a70c96)))) (q (q (q (w 0x1ab4173c6b705cd 0x270e06c84849383 0x19224e2c30d0695 0xc5415549c78b4e) (w 0x272e317864c9393 0x186c33b49cd85ba 0x8cc11a8660939f 0xd5c1a9847693a3)) (q (w 0x275633d883493a7 0x8cc11889a913a1 0x18741c884949353 0x27662fb857c93af) (w 0x271a4edc2330549 0x61c0ee49c78b42 0x84c32749dd8312 0x2786022857c93bf))) (q (q (w 0x27824f1c2fb1199 0xc3415249e18086 0x279e17d883493cb 0x27a62d385a30cbd) (w 0x192a4f5c3910b05 0xe41ad49ed8426 0x27c601081dc93df 0x20c24efc21513bd)) (q (w 0x1d7c48d49f388c2 0x63c4f7491b85f6 0x27d6085849693df 0x27de0858511092d) (w 0x142a4fcc6330cc1 0xd724fdc48707e6 0xf843ff49fd802a 0x1b1c36749ff87ba)))))) (q (q (q (q (q (w 0x280e07a88749403 0x11da502c36d0779 0x6e40ee4a0788b6 0x275e23089d69413) (w 0x127a505c51b0ff1 0xd8c1d54a0d88d2 0x145c28986cc941f 0x145c28986ce9423)) (q (w 0x1fcc00a89ac9427 0x28561c18854935b 0x1fca50bc413089d 0xa6a50cc5af0cda) (w 0x286250dc193031e 0x10ec3834a198b56 0x287e304829e943b 0x28860828107002d))) (q (q (w 0x27f2511c2f90545 0x150a4fec38d0726 0x3d45104a25930e 0x64c45183d89443) (w 0x1a5a513c36106ba 0x28a62c48583049e 0x28ae1e0802d0775 0x76a482c9050539)) (q (w 0x94c2ee4a2d8372 0x28c64cc8887145f 0xdc4519c4490779 0x11a41af407380e6) (w 0x28de0478154946b 0x125251cc9d30f2d 0x11c1c44a3b8706 0x28fe0de82a8947b)))) (q (q (q (w 0x1e4a520c3830751 0x290e1aa83530752 0x1252522c5190a81 0x10741cf4a478a56) (w 0x292e067813c9493 0x1422526c4390a71 0x154a284c50f0796 0x52c04c450f8882)) (q (w 0x2dc110802f07f6 0x3f4094414b8166 0x245a1fdc0770443 0x245e33f831d05ee) (w 0xe7a527c6831289 0x126c2928a51809e 0x1344a14a538932 0x184e33e86129287))) (q (q (w 0x14f24bcc9790cc9 0x19ec4694a5589b2 0x296621c854094af 0x3dc52dc0710251) (w 0x297e340862494bb 0x189a530c0f702a9 0x106c1cf4a638b2e 0x185c234849b0932)) (q (w 0x299e03886de94cb 0x29a62e283850af1 0x49a535c7fb0ef1 0x29be0348a6d8226) (w 0x29c6091804b0251 0xe4094833b0545 0x15942444a73805a 0xa74304860f0cb2))))) (q (q (q (q (w 0x160c2c0858494eb 0x29de230849a8b03 0x41e08380f50dbd 0x18542c7855b0b01) (w 0x1a0634088468b03 0x120a53cc5c90cbd 0xbdc44e4a7b88c2 0x29f6279865a913b)) (q (w 0x29fe0c4818b0549 0xd3c1a482cd0ce9 0x1ec431587ac859b 0x153c540c67f0d06) (w 0x2a1606784989507 0x2a1e24180370909 0x27ba544c4d113a5 0x2a2e151829d0502))) (q (q (w 0x188a064c0c906a1 0xd544594a8d8b2e 0x2a243cb48b386a6 0x16062e08580951f) (w 0xa32548c4df13a5 0x3224e1c2751386 0x270c3cb40c981fe 0xb5c180871d114a)) (q (w 0x32424249c386ae 0x2a560b688ac9527 0xd44043851b0e02 0x3640b9813102aa) (w 0x1e5c452847b0e3a 0x270c41187b11526 0x12cc25d835306ae 0x6bc1a849c38f5a)))) (q (q (q (w 0x2a5e14e82a30502 0x2a5c07680fd06a1 0x270c3be82b105f6 0x18ac3d849c38f5a) (w 0x2a245498796952f 0x270e25d84b31386 0xd641ab8a830bf5 0x270c3cd818104ea)) (q (w 0xea2549c4b90966 0x153a54cc35306aa 0x60454dc4b30972 0x2014548871c953b) (w 0xd641ab85fb04e6 0x1eb441287970c56 0x2a7433f86830f62 0x270c3cd8a930efa))) (q (q (w 0x1e4a25dc4b30976 0x1f438049c39166 0x174c1c785829523 0x69c151438f8c32) (w 0x149447c4a93856a 0x2a76048881091f3 0x1e8c1a881370016 0x2a860ba8136953f)) (q (w 0xeaa551c61d13d5 0xd4c1aa8aa580be 0x2a8406a8a84954f 0x2a16293861b0aa6) (w 0x2a8600a800b06a1 0x2aa63cb84c113a5 0x47a555c3770779 0x10ec380817d154a)))))))) (q (q (q (q (q (q (q (w 0xac41a983551532 0xb2c17c813a9533 0xac4064835112c6 0x20141658138954b) (w 0x2a94069829d155b 0x1ec2069c0c90562 0x14f4288851b1036 0x48c0b381810f36)) (q (w 0xfe42b74aa58982 0x126c00a83b30772 0x2abe3d1861b134e 0x35606780d51549) (w 0x4da552caa70f25 0x10ec1d74ab182e6 0x1e4c09b84f50f36 0x17c03880770e02))) (q (q (w 0x3541a88ab10252 0x12ec55480c906a6 0x48403b8aa481ab 0xeaa559c3511562) (w 0x2a5a55ac35306aa 0x140400a87ad134e 0x2a5e23087a309fe 0x27f455bc61d0935)) (q (w 0x1eb40dc84fd0f3e 0x1ec418c862b1136 0x4e40ff81b1155e 0x11843b387a30e7e) (w 0xd642fd8a97000e 0x1e4c1ab877d04ea 0x2ad254bc05f156a 0x121c1b9879300ca)))) (q (q (q (w 0x2a5c090817d0e02 0xd4406784610ece 0x34c064848706fe 0xae425d8aa908c2) (w 0xc0432d40d381aa 0x326064885081ab 0x4a2380c0810249 0x2a5e1a88ab100ee)) (q (w 0x1c74554c4d31471 0x1e5c0c081730f36 0x33c54b8aa4955f 0x163254bc1230252) (w 0xc641cb87b10ba6 0x156c067861d153e 0xaa40d981b90f3e 0x20c254fc10b054e))) (q (q (w 0xd544d148318c3a 0x149c5414aa586b2 0x2ad618086569507 0x11a45594ab98cf6) (w 0x1e7c2ad861d0c22 0x17ec3148a9f154a 0x1df4168876704ea 0xd5c54b82b10572)) (q (w 0x34c0648aaf06b2 0x3243cb89950976 0x326069835306ae 0x122c1f584151541) (w 0x1e8c0c085550a9e 0xb3616682a281a7 0x1e5a25dc5911451 0xbfc32a4a9788f6))))) (q (q (q (q (w 0xc341534a9f8c6a 0x16f62de8a9e9567 0x48254fc6a30339 0x2aee07b8155004e) (w 0x126a55ec4450aa5 0x48a55fc4990836 0x185c24c4ac18302 0xace159829c9587)) (q (w 0x47a562c2bd108d 0xfcc2434ac780f6 0x27ec2424ac9890a 0x2b2e1cb880693f7) (w 0x188a566c2750bf5 0x2a943cf458f8b1e 0x16424c46238ece 0xb4c09e4059892a))) (q (q (w 0xe661cc849685a7 0x1e7e00684fb026d 0x185c52fc2bd14bd 0x185c2308058954b) (w 0x2b4620a8010959f 0x163a569c0570935 0x28bc338458f8c2a 0xdcc2b346158cda)) (q (w 0x20ce2308832945f 0x4ee31c84bd0275 0x118442cc0fb10b1 0xd5c4ca812095ab) (w 0x125c25c8ab106a6 0x22cc3c9839300da 0x4da56bc113001a 0x341c984970972)))) (q (q (q (w 0x1e5c56a89c315b3 0x49256dc11315ae 0x2b321a0c1210682 0x2ac256ec35906ae) (w 0x40441281230966 0x2a3c56fc2b108c2 0x1eb43158add0efa 0x1ec4089800d15b6)) (q (w 0x44c42c8ad8951f 0x3ec1a0485988c2 0x206c02784b9026e 0x44c00684610936) (w 0x2b5c3cb4ad98c36 0x3245478ad915af 0x134c55a871c951f 0x1eb431a89d30982))) (q (q (w 0x213409b49d39512 0x206c02784b91562 0x274c3cb84610936 0x2136089800d0c36) (w 0x18ac3d688591385 0x3456f877d15ba 0x2b5c42687b10226 0x14f2426ca8f0192)) (q (w 0x4f242cc4c102ce 0x12f60068639097a 0x15542a783f515a1 0x181c32b49c38ca6) (w 0xc0425e865693a7 0x195a25ec68309f6 0x4ec34181350596 0x12cc3cf4135801a)))))) (q (q (q (q (q (w 0x16209ac4bd026a 0x32209dc5fd0c0e 0x4d6426879b026a 0x153a25ec9550cb5) (w 0x1c723cfc6830302 0x9d414680fb05c6 0xac423d877d0f2e 0xd5c090812701b2)) (q (w 0x25560c0811306a6 0x2552547c27511c5 0x2a3c38e4955954e 0x36408080fb0efa) (w 0x153c2238522956b 0x44c09045239006 0x1b40c08ab515a3 0x148a55ac9550f26))) (q (q (w 0x110400845238cfe 0x2a6c29184f9150a 0x148e0c087a30cfe 0x148c3d8862b15b9) (w 0x1e4c036885d0efa 0xac4084452392aa 0x44c542c1270242 0x1e4c0368ab50a46)) (q (w 0x14006818112aa 0x255628887fc8a47 0xef254dc4470a99 0x25f255ac44706de) (w 0x2b6618c8ad78b86 0x13d626084f51471 0x1e6c09a85230f59 0x35a064c0c9109a)))) (q (q (q (w 0x444076828108d2 0x12744338010826b 0x1e8c0088aa08a47 0xe660898398909b) (w 0x44c1c98ab50a45 0x166c311452380da 0x1e8c29146238b22 0x28e611685be90cf)) (q (w 0x2a8651c86230add 0x110455ac6230785 0x181427384be95b7 0x6bc01d856b1542) (w 0x119c290835101fa 0x2b6c42680c9026a 0x2ad225fc62310ce 0xd4225fc4bf088e))) (q (q (w 0x12fc1bb8aa1826a 0x21d225fc8670192 0x1dc5504ab588ca 0x12fe0648867097e) (w 0x4a2433c55b0ad5 0x1e4c1588181154e 0x40454b44bf897e 0xd4c1ab84bf01b2)) (q (w 0xd4c1ab8994897f 0x148442649958f2e 0x153c2aa83f1082a 0x2b7431587b10cfe) (w 0x5440a783010f5a 0x12fc4ca877d0192 0x39423d414f89ea 0x53a27ac35306ae))))) (q (q (q (q (w 0x1e5c27a871d02f6 0x19ca0a7c4bf0efa 0x2a0a4cac415082e 0x270c0694a838302) (w 0x122c4ba84630302 0x195c16b828d01b2 0x2a0c3d8862b0f5a 0x2b7431482750f46)) (q (w 0x270e0c0855481a7 0x2b740a78a8101a5 0x290a069c4bf0efa 0x154a521c4270882) (w 0x14a40c08a431502 0x1eb4426862b0f62 0x34c27984e509e2 0x12fc3be814f15ba))) (q (q (w 0x53e03b8aaa81a7 0xfbc24186070ca5 0xc6415344bf87d6 0x2a0603b83bc9487) (w 0x23a2541c1810aa5 0x6e44534a9784ea 0x2a8611585be914f 0x23fa553c46700b1)) (q (w 0x11a44184aab8c56 0x2b7e08582a695b7 0x1502570c0d90f31 0x188c1df4ae38a22) (w 0x3fc07783cf00da 0x1e4c1c6837310ea 0x34c3cd873f1166 0x13f4275884d08c2)))) (q (q (q (w 0x2b962308874909b 0x125c03684150779 0x4441a84ae78226 0x3fc43d43518226) (w 0x186c24c835115d3 0x18ac3d8851108c2 0x2a441e147b195ba 0x1ec429c8427087e)) (q (w 0x22cc3c9862306e6 0x1eb426080d30f36 0xd4454c4623909a 0x1e6c43a837f0f26) (w 0x254c230810101a6 0x12521a8c6230efa 0x11dc3cb4623873e 0xd4c1ab84c106a2))) (q (q (w 0x5cc07c815086a3 0x34c459879a8f63 0x2a4623088e4909b 0x1eb4544879706a2) (w 0x21343c980d30f36 0x1e6c2368aa8909b 0x4044284a8981a6 0x2abc18081509533)) (q (w 0x13d438e847b01b2 0x1e5c064835306ae 0x1e6c45987931522 0x13d61a8884d01a6) (w 0xbec3d88a890e39 0x1e4c54887970192 0x2134069879b1166 0x32627a877d06a2))))))) (q (q (q (q (q (q (w 0x2ad2069c4670931 0x1b4093435181de 0x1444213855089eb 0x1c7627984828aa3) (w 0x14ba3c9c101053d 0x3b414f484d8796 0x144446748b3834e 0x2aa604081269513)) (q (w 0x6c2557c5270cd9 0x543714ab5844e 0x2b763e580110016 0x2bae07680fd0dc5) (w 0x125c24c839d1469 0x3dc3714a358c3a 0x9242ef4aed81d6 0x69c13f829a95df))) (q (q (w 0x20f6133883c95e3 0x1612579c6190b05 0x128c1e24af58c3a 0x18744f94af787ce) (w 0xc4418b884493e7 0x2bee01c81b095f3 0x2bf606f80e70611 0x4257fc4d11175)) (q (w 0x832580c441088e 0x195c329822b0592 0x841848af68593 0xa2c326828d0c96) (w 0xd401481ee95ef 0x9e613c828c9607 0x291e30d8467148d 0x2c1621d816d0a81)))) (q (q (q (w 0xb8414582190c9d 0x1d43d086d6960f 0x170c2bd4b0980d6 0x3b407e86d69617) (w 0x2c3e5728746961b 0x2c2e0c681891615 0xaa2588c60f053d 0x20f2589c18b0312)) (q (w 0x5436b4b1595e2 0x2c660058b178022 0xd1a58dc1011525 0xac44c6825905f6) (w 0xd1a4c6ca7f061a 0x263439982fb162a 0x1d540c28a7f061a 0x11a436b498d8562))) (q (q (w 0x263633d898c962b 0x29fa4f5c55b13d5 0x26343b08b1d8632 0x2c7e1f283a8931b) (w 0x211a590c6cb08bd 0xfd41c04b23856e 0x2c9e303849e964b 0x150a594c1a70e65)) (q (w 0x70c45c4b2b89b2 0x2a4c0d38b0903e6 0xac43aa81850b26 0x1be2596c39d161a) (w 0x17c032811f02fa 0x62415489dd0216 0x1ccc37cc2b10316 0xe743a18b0d165a))))) (q (q (q (q (w 0x21541544b2d8722 0x293242ac18b0312 0x2cb442a4b2f89a2 0x1ff43b048558c3a) (w 0x1d7424a85110a4e 0x2c345844b2d931a 0x2cc621080109613 0x44c036849710b6)) (q (w 0x93c45c829d161a 0x1d540c285830b12 0x182c30782b10c3a 0x16441c8885508ce) (w 0xa7c37c8b289667 0x201438a890b01b2 0x1d0c4c6875d0562 0x116423087471666))) (q (q (w 0x280a37cc8550c1e 0xbac578446588ca 0x2040fb4855855e 0x20f40d382af0b36) (w 0x280e3aa818510aa 0x144421c84d90a71 0xe0c59686770e96 0x624585857d0ec2)) (q (w 0x1d3c4c6875d031a 0x182430787150df2 0x2a4c14f82f90c06 0xabc0e0824f161a) (w 0x2ca65018743034e 0x2c26157806b1611 0x2c240f7824b1651 0x215441e82af034e)))) (q (q (q (w 0x14e2594c755030a 0x15f43a585110746 0x137c596849f08fa 0x180c30787470e2a) (w 0x16c06c810101f2 0x73c549829b00ae 0x2c240f78b291172 0x69c157818d0312)) (q (w 0x1d540c28855107a 0x1be43a7898d0eba 0x4920c2ca030e86 0x23420e7c9dd00be) (w 0x49c24b874b02ce 0x11f41d287430a46 0x3e43a3871509be 0x73c06c8101161a))) (q (q (w 0x27742be805f0706 0x1d540c48b130216 0x1ccc4c6875d031a 0xac437c874f030a) (w 0x73e2528b20830b 0x1c521d1c45b0bf5 0x36407d829105c6 0x61439b81870316)) (q (w 0xa4443a87428523 0x1be6035811e894b 0x61439b8187107d 0x26d626789b4931b) (w 0xb5c38a84fb0cad 0x62c147828b01ca 0x280e0c28737030e 0x274e27989d312e9)))))) (q (q (q (q (q (w 0x1e7c584c4150aa9 0x1c741fa80110302 0x3bc30386370dae 0x274c53e865701fe) (w 0x274e279875505ae 0x2c5a2ccc5990c4d 0x13ec0ba85211576 0x1d409446278eaa)) (q (w 0x2c62586c2b914fb 0x1dc1df4b178eaa 0x44456d4b1986ee 0x216c2338b3095b7) (w 0x44c4a18831092e 0x160c58c8adb0dae 0x1d5430e855b0722 0x291c58587608daf))) (q (q (w 0xf0442d84150022 0x44c1c9806d092e 0x1d5636b874f0eaa 0xe0c58c8b150935) (w 0x1d540c681890afa 0x1d3c58587610c36 0x62c0c488df0dae 0x62c0c488de8daf)) (q (w 0x149425e86268eab 0x1c5424c84fb02ea 0x280c07285fd0c0e 0xb5c14789d30e8e) (w 0x61439b81870516 0x11d40e746278316 0xea42fd85c907c6 0x14441c1865f0a72)))) (q (q (q (w 0x18d424c849b0ec2 0x62c2fe86070c52 0x1d4c39d818d0002 0xe0c47540018872) (w 0x14440b384970242 0x195c26085390a86 0x189c3a584390002 0xa3c14580d905ae)) (q (w 0x1cdc0c3818b0eaa 0x1b5c3a18001830a 0x189e02f81dc839f 0xd2a01cc0390701) (w 0xc3416b825902e6 0x42c887428daf 0x14b458b4001839e 0x20d433683f90a56))) (q (q (w 0x15ec16b85c10cae 0x61c0c581890516 0x186c0c28737031a 0x1d3c58587610c6a) (w 0x13dc25e40018002 0x6000875c831b 0x7640e7c6d714fd 0x48c02f82b90e66)) (q (w 0x61c0c487550242 0x4171871502f6 0x12920ecc1850e6e 0xa2a252c74708c2) (w 0x61c0c58a7f12be 0x12f60b981850e6e 0xae439981cf03b5 0x61c0c4828b097a))))) (q (q (q (q (w 0x61439b88e90e2a 0xeba0c4c0010316 0x5cc1b1812100be 0x10e41718715090e) (w 0x1d54252828b0522 0x61439b81870316 0x6243a384610002 0xa2c06c81d88003)) (q (w 0x1cdc0c3818b131a 0x6000874b030a 0x626589815b14fd 0x1d743a584d11152) (w 0x1d8433d8000839f 0x19fc00041d9963a 0x1d0c04083408523 0x3643aa8641039e))) (q (q (w 0x41488187107e 0x2c743b081850e6e 0x73c0ec875c839f 0xa3c06c8b0f039f) (w 0x61439b818b030e 0x206c2888a5883b3 0x1d0c589810b0312 0x2c743b0874b03b2)) (q (w 0xa440e7874708c2 0xd020c4cb1d0ec2 0x3644ee805f0eaa 0x6243998001051e) (w 0x61c0c287370316 0x6161ac85588003 0x1b4a0c3c3590da1 0xd6436a418986b2)))) (q (q (q (w 0x73e1fe8a388317 0x16f20ecc4611585 0x40457542918cf6 0xd661f684be8683) (w 0x22ca252c2f90f61 0x3453244bd856a 0x156633d871e897f 0x28c22dec5a10dd1)) (q (w 0xdc53946578c36 0x115c1e384548da3 0x161c2ff858a88ab 0x12f614084bc88af) (w 0x27fa2c3c2b10da1 0x263c23b458b89b6 0x10a4030888915fa 0x39c1d483ab0866))) (q (q (w 0x133c1e246d18002 0x434446d38986 0x19e633c88868d13 0x196a36ac1b90551) (w 0x3d43d046d787ea 0xb0416182a481eb 0x8cc45a857a8dd3 0x19ec06a4233846a)) (q (w 0x1c7e2fa84788e2b 0x1cce08981110dd9 0x1cde00680050211 0x1cee30d8467093d) (w 0x1a241e284c908ed 0x17423a1c0010612 0x8440cf45d18476 0x1d2e07e8a5a8e8f))))))))) (q (q (q (q (q (q (q (q (w 0x1d3e08880ed0245 0x150a3a9c1810251 0x93c0f747558876 0x1d860e7803a8ebb) (w 0x253c17d837f0ada 0x40403a81a50546 0x142c24447b18562 0x12261e483d506b6)) (q (w 0x7ba459c16b14b1 0x1ac41e820d0382 0xa044fd848907ae 0x69c14f81930c1e) (w 0xbdc17d82eb05f2 0x1ec415881011636 0x5ac0b686f68913 0x16342d5890e8f63))) (q (q (w 0x25fc38248b58c32 0x237e21c843f0f7a 0x4400580150df5 0x2c242a748eb8e1a) (w 0x11f41b38888921f 0x432385b308f2 0x8c411d85ea92bf 0x26362f88a788463)) (q (w 0x179c2f582150b79 0x117e254845e8b7b 0x263e02b805b092d 0x274e025804f092d) (w 0x245630e83911229 0x2a4eec8130cc1 0x14f24ffc44b088a 0x22fa501c54107be)))) (q (q (q (w 0x43b448bf8002 0x1a2e000868a8ed3 0x2222001c0010005 0x418448898002) (w 0x1a36000868c8613 0x1aca349c0010d25 0x435a46b38002 0x1abe00086ae8d6b)) (q (w 0x1aaa348c0010d21 0x40fc46ab8002 0x2116000884483f3 0x9e2518c00115f1) (w 0x457b42798002 0x60008afc9473 0x1eaa52dc4291089 0x6fa532c0eb01ee))) (q (q (w 0x14ba354c6930d52 0x16444f54a73895a 0x29e634986b293d7 0x7ba53fc5930b09) (w 0x10ec3884ac380f6 0x41e24aeb8f82 0x1a66345869895ef 0x6760ce86930d49)) (q (w 0x1bca57cc4390bd5 0x1f5c00a800b0022 0x2c2618483c495fb 0x134423e82890605) (w 0xaa42fb857a9617 0xc5c44d4b0f8372 0xfcc36b4b138376 0x8b411581548daf))))) (q (q (q (q (w 0x22be0c888ae8457 0x2c5608989d30241 0x44c4c789d31059 0x1ab436c84e0962f) (w 0x28d41cf849689c3 0xa34010819c8db3 0x224058419d8516 0xfea58cc07112fe)) (q (w 0x8ec44d4b1b8562 0x1324518884512fa 0x2c7617082db09b6 0x18740e2839d0b11) (w 0x11e421488889643 0x2ca61b283670a86 0x2862596c22d012d 0x2c4d68b318c36))) (q (q (w 0x2cd61b28b089667 0xe0401680370251 0xdd407f848a966f 0x24c60d989309673) (w 0x2a8a59dc0950299 0x16b42d58b3d8b22 0x16a42d78654967f 0x1fec29387f29683)) (q (w 0x11445a1c5530a22 0x15a25a2c3d3079a 0x2d1201cc5670072 0x1fbc59f832d061a) (w 0x2cfe19783231682 0x16b42d483cd0071 0x124433683208073 0x16bc09381c90b1a)))) (q (q (q (w 0x16b410582070b56 0x2d1e0858126968b 0x2d0c057861d1689 0x2d043f78b3f04de) (w 0xcbc1968329061a 0xb6c42240af8646 0x167c2e5881d0a26 0x286259fc40f0f46)) (q (w 0x144459f87f30c32 0x13442d985b50a72 0x2cfc5a087ee967f 0x96446f8af90bda) (w 0xc8c197820b0eb2 0xf341e98afd0f7a 0x16ac0578b3d07ae 0x144452640af8b5a))) (q (q (w 0x42c4f984990f7a 0x118430e8275054e 0x40c07986bc967b 0x6cc2c6839d090a) (w 0x130426c872b1136 0x16ac30e8461167a 0x2bc3e5830d0b5a 0xf5c1e683d315fa)) (q (w 0xcbc1918b410fde 0x2cf64b3832081e7 0x2cf259fc2e30e55 0x82c103824d01a2) (w 0x16bc30e84610c22 0x1f2c07982870b5a 0x6cc44d40af815e 0x29061b18a4081e7)))))) (q (q (q (q (q (w 0x74c08f80d9107d 0x9d4153889b0216 0x16c2c14b3d80be 0x27bc2b18b438b0a) (w 0x180c3078281090e 0x16b42d582a3053a 0x16b42d58b428ac7 0xc340d982a493df)) (q (w 0x180c139839d0b1a 0xa6a5a1c5ad0b56 0x79c3ba81db032e 0x2d163c582590366) (w 0x27bc5a2839d0b19 0x1af24f7c5ad0b56 0x241414e8611019a 0xca44f785ad0b5e))) (q (q (w 0x336057878b0646 0x81c06686190641 0x61c36740cd8416 0x27be5a180cc920b) (w 0xc8c110c93d0441 0x33414089ef0d7a 0xca419680af0f16 0x33607e8962815f)) (q (w 0x77a4f7c1b90549 0x1ac3ba8b438372 0x1af4089812700be 0xca412c80cd0e9e) (w 0x2bc3f08323065a 0x27be13a89ee819b 0x42c40b4b45861a 0x1dd403581271693)))) (q (q (q (w 0xcb4194830d168a 0x3343c580af0fc2 0x3ac59f828c815f 0xa9c085812301b2) (w 0xc3413a8b410fde 0xc8c197832d0652 0x2bc35e80cd0f16 0x49c0638128815f)) (q (w 0x24cc0858ab28647 0x9d40578329065a 0x150a057c0cd0f16 0x10fc2a140cd82da) (w 0x2ace28d8afc8653 0x28be2d685a9145d 0x5bc59fc4d30a85 0x2d2e28d8538968b))) (q (q (w 0x2c2e2688b0b08ed 0xc8c09381130d79 0x16741bb805f169b 0x18425a7c5710c3e) (w 0x2cdc080847f049a 0x165c31081290646 0x15a42b68b4f0fd6 0x76c0ef819700be)) (q (w 0x16a41e6820b0b5e 0x24aa126c7750b5a 0x6e4126447f8a36 0xd0c19f877504b2) (w 0x165e30b8a62849b 0x185c56784610c45 0x11fe2e1847e8c43 0x1fcc311c61b0cdd))))) (q (q (q (q (w 0x16ac2d7847f0fd7 0xc04283865288ff 0x14c423f87ef1682 0x16a41eb83cd0b5e) (w 0x298e072879888ff 0xc0417d872b0f16 0x18ac3f54acf85ae 0x16ac2d784c10c9a)) (q (w 0x2cde3f7834905ae 0x188e2d585af0c45 0x18ac2f585510cbd 0x2cdc31187f30b86) (w 0x60c1a48acf0fde 0x11fe3e5847f0fae 0x197c21385110aa5 0x1fcc2e1862b0bd6))) (q (q (w 0x144c51845518c46 0x197c2d985b5085e 0x18ac56b85e90bd6 0x1fac3d1859f0b86) (w 0x2d043f7855115fa 0x96423f833d0666 0xf4c1e685ab0b5e 0x80413880af07ae)) (q (w 0x167223fc24d040e 0x16a42b4856d06e6 0x65c51645518b5a 0x15c412c847f0aa2) (w 0x16d4422447f8eea 0x28b60dc88d48fd7 0x93623f824d1589 0x2d3223fc0ef0d79)))) (q (q (q (w 0x1d4a567c12901fe 0x7a42b44b3781fe 0x9342d685a903da 0x246c33d8b4083d3) (w 0x2d320f6c2070fde 0x1ef42cd80810f2a 0x14440b68a590f2b 0x16ac2d7861b0cee)) (q (w 0x23ac311867f15fa 0x114c1e683d707a6 0x9bc31183430cfe 0x7a412683cd07a6) (w 0x10fc2f54623815e 0x23d25a7c68315fa 0x17ac21e87bd15c2 0xb5c19b891b0f16))) (q (q (w 0x81c2d782590caa 0xf4c13788eb0b52 0x170c0f483cd07ae 0x188c3f9824d0fde) (w 0x9bc4758259169e 0x170c1e683d707a6 0x1fbc12686230fe6 0x2d4621e85ea969f)) (q (w 0x152c2a9817b0a19 0x10fc3eb859b145e 0x24342f58511084e 0x19042e183d7079a) (w 0x23ac31187f30c56 0xf341eb83d304de 0x28be5a78259049a 0x9645178b510f79))))))) (q (q (q (q (q (q (w 0xf5c1e9826f11d6 0x1fcc12685c3079a 0x10f43ca4a2f8c46 0xf4c47585eb084e) (w 0x1fcc2e183cd07ae 0x7a4126826f04b2 0x7a651783430c46 0x2a8a126c6190cdd)) (q (w 0x16ac0f487e10b5a 0x1e5630e85828c47 0x237e105875911bd 0xa8c2b680370701) (w 0x28be2d685a9079a 0x2a8e2d685a90acd 0x1fbc103891b1681 0x15a457d8566969f))) (q (q (w 0x2bee2d685a90402 0xe0c22b81e30ad1 0x188c3de843d0752 0x16a42d58aa306c6) (w 0x23ac0f487e10b5a 0xf341eb83d304de 0x17ea0f1c28715f6 0x203435780c5030e)) (q (w 0x66c03083170622 0x77c15482a50332 0x154a062c27503b6 0x22c421387d712aa) (w 0x2fc2fd4457875a 0x1acc3578693030e 0x20fc14582e105b6 0x6dc22b81d300c6)))) (q (q (q (w 0x1fbc31580c5036a 0xe0c1c887bd1682 0x16ac12c861d0b1a 0x1f843d185ad0b3e) (w 0x9343f982750eea 0x16bc19f833d0666 0x7a43f080af0b56 0xaa402f8b46817f)) (q (w 0x2cf219ec27503be 0x1dd4138817d0632 0x115e05f82070402 0x22c2311c10b1485) (w 0x188c0934aa38706 0xd941d54b4784ea 0x12a422f838b0d9e 0x18cc33185c90bf6))) (q (q (w 0x614364831113f2 0x1a4c1848003101a 0x1c435e40038d1a 0xc05d8b4700d2) (w 0x6640cd85910f7a 0xcf40db845703c2 0x1f843d1859f04b2 0x5f413a80bf03d2)) (q (w 0x8040f1877504e2 0x2b8408f4003840e 0x17b429c805f0c8e 0x1ef424888df1162) (w 0xe0c3f78afd0b22 0x22d452b867f0a22 0x1fcc30c866f0cee 0x964138817d0006))))) (q (q (q (q (w 0x1d642d585af0402 0xf4c1e6820b040e 0x1f8405785ad07ae 0xe05f81e303d2) (w 0x1fcc3f7862b0189 0xcfc199824d1682 0x5f42c887bd067a 0x1dd400181b304e2)) (q (w 0x16ac2d7820104b2 0x2bc3d1859f040e 0xe0f181e90fc2 0xa05fc61914ad) (w 0x7a43f081e30b26 0x3b407e86bc8007 0x1244286854e818b 0x24cc17d82f90672))) (q (q (w 0x6043a7835d0442 0xac41eb83cd0eb2 0x47a0f1c0030f16 0xd740be811101da) (w 0x15b42c981af04e2 0xea402f83630072 0x78c3eb88df075a 0x81c3ac820108da)) (q (w 0xac41c185ad0b52 0xe443de80030f16 0x1fca01cc1e90fc2 0xce440e81e3849a) (w 0x158c26082d71236 0xe43e583411532 0x16bc001878b0562 0x1f8405782070b56)))) (q (q (q (w 0xaf449a403983d2 0x1f841ce80388443 0x15c34b403983d2 0x15c02681248667) (w 0x16342c181e70d2e 0x1f842d682070b56 0x404158803903d2 0x209219ec0030f16)) (q (w 0x246c315864d0982 0x186414e87f305ae 0x40419e86010c06 0x81c001878b0562) (w 0x23f219ec1e90fc2 0x115e16b891b0c56 0x2d3c34185070cb1 0xf5c1e685af0fde))) (q (q (w 0x20c4517445f8b52 0xac422f890b08b2 0x65c103869700ae 0x79c3ba825903b6) (w 0x18742c681b30b06 0x7a43f0833d0f96 0x36401c85ad0b56 0xc3c580f90e56)) (q (w 0xce422b81e288bf 0x16bc07c872b08be 0xc3c580af040e 0x1f2c0f487e10b56) (w 0xcdc15140af867a 0x76c0cb80af023e 0x1a5c02b804d0eea 0x16342c181b303ce)))))) (q (q (q (q (q (w 0xc3c582b10c3a 0x9642d682070b56 0xe01c81e90fc2 0x49201cc0571245) (w 0xd72057c11101de 0x5c409080f701d6 0x16a42d7865283c7 0x7a646382a483cf)) (q (w 0x11fa19ec4610e39 0x186c557445f81fe 0x19a23fc5ab0b5e 0x3ac35e40678d32) (w 0x120624086588953 0x19222b1c6a30d5d 0xa92300c62d0992 0xa6a34cc1b913b2))) (q (q (w 0x294409048df8c06 0x16c56948fd8936 0x27662e388449247 0x2d32557c62b0c95) (w 0x1d3c3a586bd00d2 0xbe43954ad382fa 0x15fc50a82a895c3 0x202c3f94a158372)) (q (w 0x211c34287d70cfa 0x48a340c6810fde 0x146c3f94b4181f6 0x2d360348126968f) (w 0x1f82340c2bd0d01 0x1541cf4b51914e 0x2d5616b828c96a7 0x1caa13bc2770515)))) (q (q (q (w 0x6dc3464b5789a6 0x2d6e1548b598d5e 0x11fa4f5c61d13d5 0x192a23fc7f30cfe) (w 0x21145aec62f05b6 0x79e27981e696bf 0x15b25b0c5cb0d5d 0x8542f34b63834e)) (q (w 0x133c2a14b658bd6 0x16b42d4856c96cf 0x2d8e1b18b6296d3 0x179a355c6ab0d4d) (w 0x2dae2d9864907be 0x2d3a355c6ab037d 0x23da5a7c7ef0d06 0x2dbe35e8b6d84e6))) (q (q (w 0x49c49989d30d79 0x254c228894a96e3 0xd1458d858705f2 0x44c19086bd069a) (w 0x2b4c3a7895516e2 0x2d3c32081810562 0xf4c1e6820b040e 0x252e32e800307ae)) (q (w 0x35634184fb01a9 0x2d3e4a587990f15 0x2d3c16b83210695 0x1f2c06a872b01ca) (w 0x82c103868303ce 0x1e2c32e80030b52 0x78206ac1811296 0x1a4c02f86b31352))))) (q (q (q (q (w 0xa2406f80e70242 0x79e3d1859f01b2 0xedc22880710db1 0x3642a68b150242) (w 0x1d6432687990982 0x125c0c083d3079a 0x4840db8626876f 0x79e06c828903ce)) (q (w 0x1d6407b8a3516a1 0x15ba144c2750c46 0x15b21d9c3b90766 0x65c1d986d9005a) (w 0x16b42d483d30eb2 0x187447843b3892e 0x79c3f087cb0c4f 0xecc0ee883f0372))) (q (q (w 0xa2458a812100be 0x252c3c582750c46 0x48c0758b7083cf 0x1cac0f387750572) (w 0xedc17082db05c6 0x18ac13a89550c46 0x1e2c0c080d50fde 0x31206ac7d71296)) (q (w 0x79e091812700d6 0x1ac03a84bd0d79 0xece409864c8513 0x3563eb80d508fd) (w 0x15ea1dbc43b0e19 0x170c486847f8bde 0x1d6654f86ae897b 0x1f5e11b823f0af5)))) (q (q (q (w 0xd12428c0fb10a1 0xc0b3816f15c2 0x35445682b101aa 0x252e0b588ce915b) (w 0xac44568ad30e19 0x21dc0b6870c9353 0x2d6a54fc16701aa 0x37c187831502b6)) (q (w 0x2b8613a87a30b3e 0x15b41c1805f141d 0x1f2c230849b0242 0x59c2d685a915c2) (w 0x283e06c8a9f0f7a 0x283c30e859d15f5 0x2a7c3c586810eea 0x5f443b4a0f81b2))) (q (q (w 0x10e421f87bd0e1a 0x26a406a8a0f0a82 0x1632507c0d9061a 0x186c33b87e10922) (w 0x188c15487f30372 0x16ac2d7810b0666 0xcce3ba85ad040e 0x65c0cd8199141d)) (q (w 0x9d43cc83330516 0x1dd418689a90f16 0x246c5b18afe9353 0x22b4386817d068a) (w 0x16a410384890f96 0x35429880030b5a 0x22b64d482b9061a 0x283e03d8b050e19)))))))) (q (q (q (q (q (q (q (w 0x2a7c08f8ae18f7a 0x2bee06c80d502ce 0x10ec386817d158d 0x2bec2a087010f7a) (w 0x2b1e06c82b901aa 0x1af40d9807503dd 0x42c08981110552 0xa2c0cb8ac70006)) (q (w 0x26a415c82750f32 0x4d2456c8ad0f16 0x1dc0b986bd0272 0x82c092812300da) (w 0x233a4d4c2b107ae 0x3e43e5872b02de 0x2b4c38689a90202 0x1632563c2b101aa))) (q (q (w 0x6e43f0861d1546 0x3542d685ab0366 0x7b4268864c9547 0xa940f485f30fe6) (w 0x31408f41ed81aa 0x1634386839d02fa 0x1f8402f80650c3a 0x7b40d981b91546)) (q (w 0xac445685ad0b56 0x48a0f6cac70f7a 0x3540808a9910b2 0x21640f687ca90b3) (w 0x3145b741ed8562 0x42c0898111054e 0x1dd415888ad03da 0x5cc467872a83db)))) (q (q (q (w 0x79a563c0d502ce 0x12243e58ac70562 0x1af20f3c0d50a62 0x44c08880c514fa) (w 0x12243e58ac703ce 0x35429882b103da 0xe4445887bc83db 0x74c30e858d0706)) (q (w 0x27bc14581b30fc2 0x16b42d582751136 0x1e2c3ba88ad01aa 0x2b840f74a7d83da) (w 0x3640d981970e02 0x9d43cc889b0516 0x1e2c45680d50006 0x2d2453e82b903da))) (q (q (w 0x7b60f6878b115a 0x6e43f0861d1321 0x22b62d685ab0366 0x19644c8c4c11499) (w 0x1f2c4a5872a949b 0x29f606a810101f2 0x47c02f8aa303b9 0x65c3ba8ac715a7)) (q (w 0x7b416b82b10546 0x29f653e89a90f7a 0xac453e88590f95 0x258c35e41e783ce) (w 0x79c0898111018a 0x79e0f682d70562 0x1adc3f983170d21 0x167c3f782e90cf6))))) (q (q (q (q (w 0xd8c21383bc8d6f 0x1adc2688b0b0a72 0x4fc07586bd0726 0xc341a2811d0696) (w 0x2b1c0f682d70006 0x21660f3878b01aa 0x141c17186590fdd 0xf5c1e685af0e56)) (q (w 0xb5c06a85310b52 0x226c374885892c7 0x258c07b8199115a 0x11b413a80d9051e) (w 0x21660f681e70f16 0xf3442c838116d1 0xa3c4b180f7032e 0x1e2c236827501b2))) (q (q (w 0x1ada42cc1ed03ce 0x84c29e88cf09a2 0xc340ef8a9f0696 0x48444d86e900be) (w 0x7b416b8003115a 0x1e2c06a8ac710b2 0x86c2f646e983ce 0x134c35b826110b3)) (q (w 0xd2c16084390a72 0x7b416b8003061a 0x35459780d5158e 0x11d41d385388d6f) (w 0x163441f83830da2 0x2a8c3f081d30c3a 0x1adc44d89ef0366 0x167c2d586e90f7a)))) (q (q (q (w 0x1e2c06a87a30b5a 0x6c42a843a783ce 0x21d4340820101fe 0xe9c3e584611062) (w 0x15b22a8c1e70eea 0x1cac17187ef0902 0x80407f80fb0362 0xb5c2d685a90b5e)) (q (w 0x16bc52642018f16 0x1212240c0d50b52 0x15443de82011322 0x11840f381ed01aa) (w 0x8063ba83a70f96 0x42c153830d0665 0x1e2c10082750667 0x2d5c29c420183ce))) (q (q (w 0x1c3435e843b01d6 0x65c0f7807b00d6 0xc06c8b03107e 0x283c08f43a781aa) (w 0x6cc55487bd074e 0x2b1c1a2830d1136 0xb5c06a82b90006 0x8040f3878b03da)) (q (w 0x126c30d852e874f 0x5f40528393162e 0x81c3808aa908be 0x35429883d707a6) (w 0x2d022a8c4610572 0x12043f745a982e6 0x1ef42d4872b05c6 0xb5c1d387cb0aa2)))))) (q (q (q (q (q (w 0xae40f3878b03da 0x2b1c1a243a78402 0xb5c00182a7061a 0x42c10082b903da) (w 0x79c3c583a704ea 0x29641ba87bc83cf 0x117c5678167090e 0x1d40f387cb08c2)) (q (w 0xe9c08981110d7a 0x79e06a82010572 0xe442fb857d0fc1 0x22b424b82a50706) (w 0x2d1a0f6c1e70a22 0x11a414086110c36 0x79c06a85ad0b5e 0xe9e307849e8403))) (q (q (w 0x127a240c0f70951 0x180c30786bd009e 0x47c49e829d0402 0x14440b982f901f2) (w 0x150a100c2b103ce 0x3540b3817d076e 0x16ac2d789ce876f 0x2d1c254c1e70a22)) (q (w 0x1af22a8c1e701aa 0x2ca2062c0c51092 0x1e8c2cf847d02d6 0x2b4a2bec0d509a6) (w 0x31401e857d01b2 0x11b45178197035e 0x7b43de83b70562 0x1cac2698551061a)))) (q (q (q (w 0x2cc43f940c581aa 0x15440628457064e 0x144410382010e56 0x2862062c77503ce) (w 0x2cf430e832b0a36 0x27bc3de8aa30fc2 0x144418681ed1136 0x5cc2a880d503ce)) (q (w 0x7b6062878b0eea 0x39422bc9630519 0x1e2c13a81ed0e56 0x2d1a062c46d018a) (w 0x7b63e584611036 0x79c28880d5018a 0xa26144811e818b 0xd140f7830d01e5))) (q (q (w 0xa3441f82d7032e 0x364240806b04ea 0x48c0b982b90006 0xae40b982010f16) (w 0x206c1904201818a 0x81c06c847908b2 0x134c0f385110416 0x80439580d50aa2)) (q (w 0x1ef41db82888aa3 0x31415c85511352 0x354100872b09a6 0x11b413a8456818b) (w 0x1cac062878b01ca 0x144406a81ed0402 0x16cc36740c583ce 0x6dc324827d0d1a))))) (q (q (q (q (w 0x1dd415588130666 0x145408587a30b3e 0x12a418680190a32 0x1fcc33d87ef09a2) (w 0x144406a851b1666 0x44c08886bd03ce 0xf5c1e683d3018a 0x292c240815083db)) (q (w 0x2ccc19883270416 0x44c08886bd0a22 0x12a41eb83cd07a6 0x79c062851b0fe6) (w 0x2dc386420181aa 0x5ac2a18427087e 0x7b403a82010e56 0xc23684d10a0a))) (q (q (w 0xcc410380a70a62 0x2ccc33d87ef0952 0x44c08886bd0a22 0x1fcc1eb83cd07a6) (w 0x31406a81e70a36 0x122c0a6850a8007 0x117c567802d004e 0x19ec19880030f96)) (q (w 0x2ccc25483270656 0x292c35e851b0fe6 0x144406281130222 0xf4c1e6820b03ce) (w 0xe06a853107ae 0x17aa062c0e70d19 0x138a06ac40f080a 0x19320f3c6cb0db6)))) (q (q (q (w 0x80626481ed8c5a 0x81e32c86290cbd 0x772105c2590695 0xa260dc8b430e8e) (w 0x1a22199c2130bd9 0x1ae21a5c01f074a 0x84c0fcc2e903f2 0xede0c68450874b)) (q (w 0x179a1e6c06d0dc9 0xd3a1e9c2610b72 0x17ea1ebc2fb0d06 0x18d455c42c5858a) (w 0x102c1e985ea880b 0x115e00d89f087a7 0x117e00d802103c1 0x12062d385a50bf5))) (q (q (w 0x179a254c55b1169 0xf5a201c4030816 0x26da271c2b10302 0x66c41f45518c66) (w 0x9d40cc880c8afb 0x169e10981da8b3f 0x16ae130825d0d5d 0x16b626d84c90d9d)) (q (w 0xeba13bc2db04ed 0x39c2be45af83a6 0x1a062f986488afb 0x2ad235bc2b10545) (w 0x17c0ef46b98062 0x66416f82928d7b 0x1b4610c81e08d97 0x1c6a36dc6050acd))))))) (q (q (q (q (q (q (w 0xc18e46e98602 0x836001820c863b 0xbd22acc0030ab1 0xc17842f58006) (w 0x1c36001888e85e3 0xbb2395c0031171 0xc39e42ed8006 0x19d600186748e7b)) (q (w 0xbca3a3c00312ed 0xc48042f38006 0x2e001800a8eeb 0x215a3c5c003120d) (w 0xc4bf47a38006 0x4600180108f7b 0x245a00ac0030029 0xc4fe47cb8006))) (q (q (w 0x148e00185228fc3 0xb22166c0030599 0xc41e42c98006 0x1fce0018b008fdf) (w 0x2c6241ec00313fd 0xc45748498006 0x215e13d85fa8007 0x1fb2162c27b0589)) (q (w 0x8640cf488f938e 0x215a456c1db033f 0x60439248578c5e 0x2c37a48af82e6) (w 0x6e42e885bc916b 0x17463f686cd0dde 0xb9a377c03f03bd 0x5437242e78d22)))) (q (q (q (w 0x5400886f08d23 0xbdc18e48b98016 0x241e1a6834f1203 0x9ac395831d0691) (w 0xb9a483c90704ce 0x4445a49178c5e 0x9ac18e48b5802a 0xa7a4b1c349069e)) (q (w 0xfa24bbc193031e 0x9fc3f74085810a 0x286c151829d0ab2 0x5436f43e985f6) (w 0x1fbc1a645598016 0x258c17f82ef063a 0x25fe0c089638cf6 0xf5c4c8c8550fdd))) (q (q (w 0x17ce2f9828a9353 0x1a42433c59310cd 0x1932348c00b0022 0x170433945f38be6) (w 0x27c615c8962936f 0x5a4fec59b077d 0x27fe00580150022 0xda24fec08113f9)) (q (w 0x442ac4a0f87ca 0x54e07581528ab3 0x7da50cc4d30e61 0x69c42a859b0fde) (w 0x26a650d89a8945f 0x7060e0806b03dd 0x227a525c3671669 0x172c330489f86a6))))) (q (q (q (q (w 0xf7e1ef83a8949b 0x15ba53ec2fd0b09 0xdc41de47618ec2 0x25a62888968953f) (w 0x11e2551ca4b08f5 0x16043c34ab589a2 0x23122c0c90d0cbe 0x13a43bf4ab98346)) (q (w 0x249e2e18926958f 0x83249bc307126d 0xbcc578894d118a 0x90e0f981f70486) (w 0x1b92462c1770689 0xa8a567c07500d6 0x90a178c0f905e2 0x2c92121c1a710ca))) (q (q (w 0xde2b58569006e 0x171e2e381bb0af5 0x523f5c5b30fd5 0x1bd2569c4e909f2) (w 0x1982570c92f0646 0x8c43544af18476 0x174c30c867895f7 0x2b1e27c8ac69603)) (q (w 0xda585c4ad0a0d 0x22d2549ca93129a 0x1dfa58bc4e709ee 0x944364b19888e) (w 0x136c2648844964b 0x261616b89848993 0x2ca6137859303ed 0xd3a598c9cd1089)))) (q (q (q (w 0x29e2599c17305da 0x1b6c3294a79837a 0x7e236dc5bb06de 0x3245514b35842e) (w 0x79e21a81e69547 0x167a59ec5c31349 0x9143d1459f8336 0x2d0612c81e08f47)) (q (w 0x19c4148c2910639 0x2d3e4528718968f 0x18d43378421127d 0x18e413f8902927f) (w 0x18e650d8305041a 0x18e2481c3531495 0xbec0c183d704d2 0x18e6365876887af))) (q (q (w 0x20d41a482230639 0x1b2e180817310e6 0x6c23b4c24f0bb9 0x5bc29e4a4b844a) (w 0x2d5e217853896a3 0x7d202bc0570b11 0x2fa5adc8650fde 0x2d8e14887470baa)) (q (w 0x21963a2808110c9 0x2ae43f7800303e1 0x2da62ad8855034e 0x2d6a432c2b910c9) (w 0x2dbe15c80810006 0x1f625b8c2490bb9 0x29f42c44b73967a 0x2dd60068a2894fb)))))) (q (q (q (q (q (w 0x1b825bbc5bb1069 0x2de600a800b0022 0x2a4e15781a71525 0x234a44bc36f112d) (w 0x140c32948d38bba 0x24fc4694b7b8b76 0x27662e289d891a7 0x230a5bec1990515)) (q (w 0x12e409e48c381ee 0xff61fe8b2c96ff 0x1cea576c0fb15d9 0xabc1f4473b8a56) (w 0x22261ab888887d3 0x19a1a9c3530d11 0xd541a540678192 0xd561578a2e8697))) (q (q (w 0x26a2344c2af120d 0x16545b74907855e 0x28be28d8a949353 0x1b2a424c0091091) (w 0x16843f546cb8cf6 0x2cb62c98b688fd7 0x8ca4ecc5a313b1 0x22243a142338376)) (q (w 0x17463d685d08e87 0x29d2078c30701e1 0xc1c08282a30a02 0xd2e020834a820b) (w 0x2122280c2fb120d 0xabc596484982fa 0xf5e34183d6920f 0x20ea4afc5a112bd)))) (q (q (q (w 0x2c2253ac30701f2 0x194a584c43500c6 0x2c241d54b2d87e6 0x18c442243ab8752) (w 0xeae48183aa9613 0x268617989a10419 0x1562503c369140d 0x208a5b4c4eb09fa)) (q (w 0x13dc56e4b6f96c6 0xde42b64b8189ce 0x1e8c1a74b838b76 0xfd424147a38692) (w 0xb6416f86b2970b 0x2e2620b858c970f 0xf64008801506b5 0x122c1bcc37f06f2))) (q (q (w 0x11ae23580149717 0x324345869b01d1 0x17ac2db8b6081d3 0x1b3c2d584350bda) (w 0xc5c0da889a886b 0x1634212805c8b6f 0x3fc379469b8736 0x105c0084b6181de)) (q (w 0x3843494b8d87d6 0x1d1a070cb8701b6 0x2e1e1a6834f0496 0xa6a5c7c291127d) (w 0xc825c8c2af0342 0x2bf25c9c1fb03fe 0x16325cac4eb09fa 0xe6e2eb81c70736))))) (q (q (q (q (w 0x1c222a5c4410a95 0xf641af45d780ca 0x2c062948b00972f 0x117a4bfc2b912fd) (w 0x150a1d2c0e9074a 0x5ac398445f89ae 0x2e6e28888ee9733 0xef2374c2fb0dd1)) (q (w 0x1f41e14b9d80fa 0x2e860dc84bc973f 0x2c3a50dca1b0e71 0x10dc22f4b0f8b86) (w 0x27a64f487f088bf 0x15b42b7855b0b39 0xd8c2d881971747 0x1944ae85ed03c2))) (q (q (w 0x15625d2c3a104ca 0x1e625d3c4490886 0x14e40a2c147028a 0x1d1a0a3ca590872) (w 0x2dc1a7834d04a2 0xae4137807b02fa 0x64456186fa9753 0x4c004800f031e)) (q (w 0x2eae06d87989587 0x2682121c59b0485 0x3a2179c2f312da 0x1ac37940bd817a) (w 0x26861ed86ce92db 0x26e25d6c5270929 0x118443d4baf8872 0x2c00a86dc90f7)))) (q (q (q (w 0x118424a46dd8022 0x16942d1857a9763 0x139c27b86dc8b4b 0x2ece1bc84828dbb) (w 0x3a25acc1b516b1 0x1a3436785ad099a 0x4ac16344cd8192 0x92e125893a8257)) (q (w 0x1842163c4e70f3d 0x152a3cfc193032a 0x1494287454b8a4a 0x24ee00a81088a1f) (w 0x187424a860b0b19 0x19e630d8678976b 0x2ede2098011073d 0x9d40dc83190559))) (q (q (w 0x2c5c4d685591172 0xab608584e709ee 0x9d45168a430fcd 0x170c18c89dc9773) (w 0x27765dc877b0ee2 0x1e443b28b0f0f0d 0x2edc24b810b13ba 0x139c0c086830aa6)) (q (w 0x105c2ee49dd89ee 0x1a0c4cc8679063e 0x604341855313ba 0xab40418a849333) (w 0x149c00880150016 0x13dc0c089990a4a 0x26b24ccc4e709f6 0x125408585271486)))))))))) (q (q (q (w 0xd741af8275150a 0x4400a800b0106 0x13ec27b8181162e 0x290e4cc861d09ce) (w 0x1e44542c3190555 0x42c5da81b311aa 0x2c042a98497082e 0x26645218525072e)) (q (w 0x7824ccc1810d06 0x1944b78983032e 0x1db438383ef07d6 0x243c4e187b515ba) (w 0x1a0c0c0854f0a42 0xfbc1f589829487 0xa2c072819713fe 0xb5c18082750f32))) (w 0x270c341890f076e 0x1a0c0c0854f0a42 0x3b79486 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1040433780048076967),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(27,8560307180278673342613),(28,101166278246535),(41,13825794191),(43,74357498236005667501695111),(44,135254830104711),(51,2656412220204165152772),(57,923348437818286213),(66,32644391690834856225513489),(87,117110337593480),(94,3099179117818564100100),(95,1148557009174192318),(98,119989023840511190087385094),(100,67),(102,53332488618001),(105,135254830178454),(106,6375989296),(112,262463237855265752723526688774),(116,3099179116718851145732),(120,1139511872942481555),(121,11207688245),(122,959367887847760019),(130,1139527816062607517),(131,7859128219301800099880),(149,4501284810151336230941),(154,12147966099),(157,16846143623),(162,51130847731741),(163,436900845800824861),(165,66800826099900788803485832),(167,114362699792517),(169,544759510679549847462585999500),(194,27112816739),(195,26643054691),(196,27381252195),(197,26374619235),(198,9445872500153832145056),(206,163426221028544491710826299398),(207,1315111018065862660),(216,810742502202318980),(223,10847144907794660253702),(224,6789194548878142374023),(228,105014636109975),(229,126455515512999),(230,126455112851590),(231,16913375373),(236,136904097570966),(241,60150036978055297937506438),(243,20605184107796781495951768475314700316),(244,69825297104934),(246,68725651497020),(252,37480611392548597035008028),(256,68725584339004),(259,76473265944723366846775390),(261,1153025970829262897),(262,102266259734690),(271,77380070854788595892617360),(272,2040039),(277,8744747577974843482260),(280,5369094183),(281,6912614447),(284,3355828239),(286,959379434061930644),(289,9334957825989352431752),(293,1153022671422021792),(294,9445881521099197178046),(315,68723436593188),(316,2150098844208105591415719610859524),(322,1144052860663316666),(324,10773362438398051155972),(328,140204712648866),(342,5152358506508939348184827054850199),(345,1121499673456427156),(354,53881573187643),(355,139103322226907),(356,77380587633858430155210914),(358,77378189259869829949776020),(360,12081062043),(361,9076816017641746686098),(371,32038784983802034472189980),(374,103915527094429),(376,6789217066326187851933),(377,77380587498728999716429986),(378,1139514621251829917),(382,139654017376430),(385,68725651431484),(386,9445872477612233072813),(388,1842008532686258180),(389,1135011022027219100),(398,140200551743650),(401,101165808377992),(404,53332488224785),(409,59378997108781),(414,139103322153156),(416,99515802632276),(421,342312608973602825),(424,14295834771),(425,2804229396311381688324),(426,905323042246508680),(428,1153060607123661005),(429,887298196832829572),(430,896305396087570564),(431,950348591616016516),(432,124804368744580),(436,1459208065542299652),(437,1459212463857246212),(444,119861063303365),(448,954875284611965060),(452,1468216364308684806),(453,1468229558850871302),(455,9408884439714182586569),(460,14899863687),(461,9076838540037728886919),(463,1035941177416278150),(465,549493036716564530),(466,168797667967603080935804582264696155029510),(467,1108007567412846742),(469,17614096571487847391850653825233993734),(473,563000535117430806),(475,626465670073278007505677582389),(482,15053020595190753755202),(484,923326993851793540),(486,9298064316948259307644),(487,932334193106534532),(489,110016824737792940866854953),(490,986377388634980484),(491,9335101963717618081937),(492,119860593524899),(495,418877101442646084),(500,1148557005348479124),(509,905324692319240325),(510,130302598054029),(513,7248404551),(514,140204712886429),(538,8032148671855894959514784274792489),(554,123159329702032),(555,22542538678277),(559,53331481591837),(562,117111478722707),(565,75566055071188231870718099),(569,4501446953482488004629),(575,67627347927078),(576,7181320242),(580,123159597981865),(587,14899789974),(590,123708951306390),(594,120958427046042),(596,77077544288009656045191330),(605,74357461319985778050531462),(606,69825901346854),(607,1121522764475449491),(611,53332421115933),(612,2535563671855448907461402672087084),(614,2535563671855190644012429787316228),(624,2150173130585465956269840052797468),(625,139103321890992),(634,905324690909872263),(640,1139534412930949280),(644,1135030266232471708),(647,1153045213558153376),(657,15101141127),(677,1153045214430617801),(680,8523595835),(684,981897982156013608),(689,1319612968828518444),(702,46732801286149),(704,9187289266467459809332),(707,141300466098309),(709,68725181653069),(711,17181909223),(715,16711753912),(716,136905707946153),(719,2576128482901506729126833940480006),(722,7181492262),(723,274744319032999972),(724,117110337675414),(725,1783483730447704105),(726,119688268305299409180672066),(727,2951807851952473432101),(731,69822545518633),(732,1639378441399271468),(734,37480759097117672680816706),(735,138554371571884),(739,6913015855),(744,5111479218490142044981610282295335),(747,8264789916149677891593),(749,139654017630414),(750,131407076245678),(751,139654017433774),(756,69826236964912),(761,563000534983155748),(768,68726725238869),(777,17114800312),(778,77380661420849021262217422),(784,9187514498681738477768),(785,10134478898),(787,127008492920982),(796,2150098844208105591414070947512326),(799,16712007864),(811,9445881522747927675086),(825,1153061708313116862),(826,105015844151461),(828,1148557009174143198),(832,68726725247027),(836,9445881483161414942880),(837,1751936540138848260),(838,1787965337157812228),(839,414377898519330836),(840,1135026966690889852),(841,1823994134176776196),(842,7748447747163028619411),(843,95668787273862),(844,56629546958889),(845,609136323133350497794323972231),(846,3350811),(848,3219749),(849,3252517),(852,252559716987521837668862312452),(853,262474118076930293647676858374),(854,14352044320389790793794),(855,1783483730447679532),(856,14499618272979467206722),(857,1819512527466643500),(858,1842030525603495980),(859,103366241058964),(860,98967322140813),(861,3350845),(862,75319768064038),(863,855785096082620477),(864,3252549),(865,3318085),(867,3252551),(869,1148557005549748381),(870,14942340130748496445506),(871,14610298737421724516418),(872,490918750682685448),(873,123314344747336099095494722),(874,56628204609558),(875,1153060606586691772),(876,67102983947979283514835076),(877,9445872504003129614537),(878,1139534415615606891),(879,756685010740740136),(880,900800198816596040),(881,954843394345042004),(882,1134987379439861884),(884,139100904914972),(886,1143994578694602878),(887,216195324652478471),(888,1035908187637710950),(889,1008886589873487968),(890,810728206269186100),(892,6789163015433138372743),(893,657604719426961424),(896,905324691513852052),(897,37782953658532082641051652),(902,1135034664614461636),(906,1148557009039884445),(910,1139534415078768836),(911,54432000286740),(917,103915996954786),(921,139648111247486),(923,954862087519248519),(925,140202431004822),(926,9408978989464813846688),(928,8338811117012024787004),(929,20771337580030681127413450389388836868),(931,139100905914530),(933,828761847977091205),(935,101167217770643),(937,123707407368328),(938,436899746289025041),(940,32038674249289998237212676),(942,72240106916522971331068040),(944,76170886807767536089759877),(948,131407076245671),(954,77378263046846124922241169),(955,12416122920),(959,1117012568181407864),(965,77380661141591754940874897),(969,959367887847833764),(970,1071984270166999238),(972,4026966036),(974,828761848245551251),(975,137455463973027),(976,828761848581095571),(977,77380587498732848678191264),(978,959359089606967336),(979,1035926878865449012),(981,1116972980930379896),(983,59378527240209),(984,85771571437601),(985,9445881484811152253088),(990,102266460979345),(997,631417429160382261094790725780),(1003,56631426015279),(1008,8043699260975622668420),(1013,37782953658532082238308398),(1015,102266461036706),(1017,1013429776953188487),(1021,69827377741886),(1022,8523849822),(1023,563009333223923780),(1024,69825297276990),(1025,1148541614803255456),(1026,12148162717),(1027,140201827098822),(1028,56629546762262),(1029,8523849825),(1030,21103644531929143014340069997037010948),(1031,1153061708313116883),(1032,66498963579883003948712076),(1033,8254898198),(1034,69825297104918),(1035,4161183766),(1036,1153061709319864540),(1037,140202632429718),(1038,69827377725500),(1039,141303955292256),(1040,1153060609405583580),(1041,140204712886460),(1042,120960574963893),(1043,141295700902008),(1044,140204712886453),(1045,1148541614937571488),(1046,7416338797642285908103),(1047,9076843046387410608294),(1048,127007687516310),(1049,139102516781257),(1050,1153061709319864508),(1051,122059280793735),(1052,81919253839900),(1053,1112492474403037332),(1054,1013429776952729733),(1055,3557064724),(1056,756686656652083240),(1057,12415565864),(1058,262470492037476332793191841836),(1059,17181909176),(1060,837764648178663557),(1061,905332937381265540),(1062,1144037465621381325),(1063,101165607075976),(1064,14765695133),(1065,6789122481387224588424),(1066,12550840489),(1067,68726054076475),(1068,43984559145005),(1069,1044947826982305928),(1070,12147990664),(1071,98966851813428),(1072,116559037857876),(1073,10940063840),(1074,127554691555400),(1075,127006747730084),(1076,69825498669118),(1077,950362887817699492),(1078,382843355748802580),(1079,69825901346878),(1080,6493974569610130817105),(1081,1153060605177233565),(1082,117112082866324),(1083,905311496099233937),(1084,905324690909872273),(1085,14295400581),(1086,1044959372391325892),(1087,846777896760828064),(1088,1157562007659987028),(1089,828750302903599237),(1090,108307264643142),(1091,9445881522749001547998),(1092,32039670540121858879045636),(1093,7047444454062500708488),(1094,95668719894569),(1095,16912310364),(1096,4026966052),(1097,8560307171477681053788),(1098,69825498578976),(1099,1139538264241840329),(1100,1139538264241840292),(1101,4161183782),(1102,101167217918125),(1103,32039854985043498058162180),(1104,69827377856604),(1105,9335160511064878760114),(1106,436895898602479645),(1107,69825901010985),(1108,53332488560672),(1109,1148555905367113890),(1110,88255606456289570089910276),(1111,10805313564),(1112,53331213467656),(1113,53332622778397),(1114,981897982156111924),(1115,563009333223923732),(1116,1035947774888738918),(1117,563000536661000252),(1118,382843355278901268),(1119,314470321470415540720478142508),(1120,109960827248721),(1121,8117414157133615865989),(1122,7010609525906457469073),(1123,69825297104947),(1124,436895898602676292),(1125,76168082578372321199407124),(1126,1135011022093910044),(1127,436900846605959197),(1128,122602056810528),(1129,77380661434359820144066734),(1130,3557081110),(1131,117112082432093),(1132,117112081981461),(1133,1044959372659425413),(1134,62870636653085369849487502),(1135,1112492474403037348),(1136,1144024264971395153),(1137,562979093835128852),(1138,120960574963913),(1139,554659404659050865896937603208),(1140,562996686222671901),(1141,981897982155816976),(1142,81919790981202),(1143,53332622934045),(1144,135254830129302),(1145,68727664451629),(1146,905324691513933972),(1147,828761849185075333),(1148,1013430876330582176),(1149,14295793812),(1150,609136020311595298871066149012),(1151,563017029335293981),(1152,1148522921024987298),(1153,262470492295739760873408970758),(1154,32040297801484556246286402),(1155,1139537711465832610),(1156,53331213451272),(1157,562996688168656916),(1158,69827176489054),(1159,1153045214430617760),(1160,16711950520),(1161,1108009217485824198),(1162,127008694296777),(1163,309522188201282710365987504156),(1164,9372062950879570657340),(1165,103915996954748),(1166,66497856833789775383339156),(1167,1108000970342842463),(1168,60480052314153),(1169,135254024446087),(1170,828761849185173637),(1171,69827243597894),(1172,9445872500153832251552),(1173,69827377872990),(1174,1153045214363123869),(1175,905324690909929605),(1176,9076870067985173766183),(1177,101165808402565),(1178,16711999672),(1179,1139511872942538909),(1180,40136737955848),(1181,539805937797842766861113139332),(1182,846777897163235461),(1183,9445881522749001294014),(1184,1035944471051493460),(1185,9076843046387410083975),(1186,77380587336599412325744788),(1187,117112082825397),(1188,69827377815646),(1189,53332622876701),(1190,1022420481855627428),(1191,1022418282630906004),(1192,1071983720075411622),(1193,14295793845),(1194,14966317181),(1195,1067447680156934276),(1196,123709756588182),(1197,140202833658006),(1198,360328106927792145),(1199,2535571097077574703578763847958534),(1200,1143993478645424169),(1201,9408978989464008540320),(1202,8560329696077853819015),(1203,140202833756310),(1204,9408965512751395758175),(1205,76472675504764283819638864),(1206,8264902533632448561248),(1207,954842291477291049),(1208,6494006103054195196039),(1209,900799095143538729),(1210,1139534415078768788),(1211,101167217795220),(1212,609136323133309965396133789758),(1213,959382179284066437),(1214,69827377872958),(1215,1148557008301269154),(1216,138004548583588),(1217,9445872506202152796324),(1218,828759099197349949),(1219,15053020599039849799746),(1220,138005219688598),(1221,53332421550112),(1222,69825297277007),(1223,14899536007),(1224,99517681967266),(1225,50583642480660),(1226,1153061706366836926),(1227,572010485097603104),(1228,5132006769542524892396766729879696),(1229,4685896383670438576148),(1230,9408956492908831801464),(1231,75319768064036),(1232,14610744602581732540482),(1233,56631426072617),(1234,8523726945),(1235,140201827098825),(1236,1040442027324833961),(1237,135254830104599),(1238,1144034165945630846),(1239,62871559003799854209179781),(1240,1148557009710989502),(1241,15905701968),(1242,53332018831392),(1243,1153061707239112815),(1244,876624),(1245,69826236964944),(1246,563003285440167968),(1247,16912310332),(1248,17614096554156082120650568836170743836),(1249,140752589652176),(1250,1153024870512328767),(1251,8389484636),(1252,3154427926),(1253,68725651243067),(1254,68725651234845),(1255,1148555359906676926),(1256,69827176046639),(1257,14899290247),(1258,140204713017532),(1259,127008492921033),(1260,33551491928950896100589612),(1261,27491079413798),(1262,5152358506508939352696674361704616),(1263,68725651152941),(1264,56631425687559),(1265,103915996545052),(1266,12818202662),(1267,1153061709319864501),(1268,17046528094),(1269,15973802185),(1270,563017030878765101),(1271,56629010014249),(1272,1148557004543115424),(1273,127007888842902),(1274,14899789847),(1275,13288333335),(1276,69826370846779),(1277,76170591758968490734878868),(1278,110514207752361),(1279,981897982155915292),(1280,12064648055249806393410),(1281,53332622811168),(1282,7859249836836194402440),(1283,97926385999568826144456708),(1284,56627600588808),(1285,1144052852139499615),(1286,1108007567412609171),(1287,1459226207484157956),(1288,122408425186410819356295234),(1289,119688342092277903713206338),(1290,9076743900666899349545),(1291,1008921229187940551),(1292,9371648620262064889941),(1293,103366442377268),(1294,7822068058931142991945),(1295,1130504673687797908),(1296,959366236432547868),(1297,828761848245624980),(1298,123314344747335549675126816),(1299,5132058759699407531524040141357188),(1300,74357498236005667501834374),(1301,1044949476249747589),(1302,56628405936150),(1303,8523620369),(1304,314468809833471633322033012780),(1305,7564070402610823307400),(1306,1040453570586132612),(1307,66498484090639526938181777),(1308,170161456337575601869779096912309474443270),(1309,135254830104647),(1310,1468216364308684839),(1311,56628204453895),(1312,109414628065353),(1313,626465670073278007505677582420),(1314,53331683303456),(1315,17114554566),(1316,1076486768202145926),(1317,851279296895164548),(1318,69827176153135),(1319,76472859954220312709824660),(1320,1035941177416278153),(1321,74357424421998978940453001),(1322,563003286043754525),(1323,1148557009711120574),(1324,53332622778400),(1325,17614238560735380151456110419145769004),(1326,828750302903672965),(1327,16980582646),(1328,8117414157133615825029),(1329,46733271146525),(1330,1116979029250982008),(1331,6198763614035793461288),(1332,56631426146377),(1333,9297915687712309362728),(1334,101165808287879),(1335,101165808361607),(1336,101165808386183),(1337,1144037465621504206),(1338,1139546507760279709),(1339,135254226026646),(1340,2150190453584585906418744278794244),(1341,14765695172),(1342,76775866388575340004229286),(1343,9076870067985174569126),(1344,936859236700815493),(1345,140752589668560),(1346,8523137046),(1347,120960574963845),(1348,1004356048922083357),(1349,7268863942938726662278),(1350,140754200477897),(1351,68723033743380),(1352,14765695177),(1353,8560244123286015221929),(1354,6510329873),(1355,68725181423645),(1356,14765695157),(1357,8302034753246612496544),(1358,544759511306622050728527675525),(1359,7674768883100991684741),(1360,138554371571901),(1361,2150158272886847717547753259286534),(1362,2072825),(1363,135254830178439),(1364,905324691513933974),(1365,572025877857476637),(1366,981888634763755675),(1367,69827377856572),(1368,119857573224594),(1369,8265123243004034801759),(1370,563003285440184340),(1371,127007687491734),(1372,1139538264241578153),(1373,8117414157133615906949),(1374,9445746397715132317841),(1375,135254024773782),(1376,123707407384724),(1377,828759099802148880),(1378,2097401),(1379,9150598491985956544632),(1380,117112082899092),(1381,140203236409551),(1382,67076786634805),(1383,1135000024628928636),(1384,87970863448199),(1385,1013431426018943123),(1386,16980287645),(1387,69827377815614),(1388,8523849831),(1389,15503794323),(1390,981901280825409620),(1391,10133946418),(1392,497707513021973672248092966964),(1393,122602056712224),(1394,14295834772),(1395,932355637073444999),(1396,14295908485),(1397,9298059812248247607377),(1398,86321663098964),(1399,139654017433777),(1400,572024227046481959),(1401,9408911461862038323398),(1402,1071984270166999206),(1403,2150158272886700134584118252052486),(1404,60479649685552),(1405,252563948965760251819355848708),(1406,1008926177124515936),(1407,563003285440069692),(1409,6789194545579406041221),(1410,53332622778385),(1411,563000534513369133),(1412,2576170584952838601561957374214188),(1413,8265145769249046364316),(1414,92919471177861),(1416,950360688592978068),(1417,69825901010991),(1418,122056529313927),(1419,9335065932723052249140),(1420,74961702832839809687953528),(1421,110513066606725),(1422,2576175536713549185944262510354485),(1423,490936345016475718),(1424,1044962122310951047),(1425,17181909173),(1426,3136216737647807332357),(1427,1130538761300000918),(1428,8523224517304988606600),(1429,563003285104230429),(1430,9445872513899808006341),(1431,563003286044188745),(1432,20771337597365468528672608820727742493),(1433,9445561724839428112541),(1434,37480611392548597034950684),(1435,1013427026495864965),(1436,120960574890117),(1437,4138077076589425978151056727736452),(1438,8523669601),(1439,436895898468089885),(1440,97309530816520),(1441,56628070391816),(1442,436895898468065297),(1443,77380661434362020241326242),(1444,10133946421),(1445,69825498677328),(1446,828750302433910919),(1447,50780640244861321320243240),(1448,436900847075696657),(1449,1035941177416278159),(1450,103907406004244),(1451,53332622934095),(1452,262463237744544753136515039236),(1453,8560127020898335375496),(1454,68726724976693),(1455,20771378196846996932004104412875571244),(1456,1008923424519667808),(1457,1148557008704086178),(1458,7382630445),(1459,436895898468458528),(1460,9335047913926496157736),(1461,68727664918605),(1462,828761847171686451),(1463,1148557008704340130),(1464,131407076245681),(1465,1117015861414002791),(1466,74357498236005667501834387),(1467,1153061709319610556),(1468,981897982156275784),(1469,1153060609606656157),(1470,270245118056177705),(1471,122608030015634),(1472,9335065932723455115348),(1473,1139534964834541732),(1474,1067474072261771469),(1475,77380587336596663882236064),(1476,74357461319990176701268134),(1477,990911779084812436),(1478,1076480171736342663),(1479,9445881522749001293986),(1480,846776247694762153),(1481,17047216301),(1482,9335061429123894853728),(1483,65894242622850078675615876),(1484,1144000075715584033),(1485,122602056810525),(1486,936859236700815505),(1487,1044949476249731217),(1488,69825901346857),(1489,9150648020036314529956),(1490,9150341709282700238865),(1491,8043721778971679006760),(1492,9445872490805567176849),(1493,32988905840659),(1494,1148553160010907846),(1495,7181443145),(1496,135254830129350),(1497,990911779084845262),(1498,1071983719806976166),(1499,8486484173537817460935)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c2e482191611 0x1ebc33281e10aa2 0x1943a3822f04ca 0x1bfc1ed818d0632) (w 0x1e443b28781116a 0x148429383b70f12 0x26642a7890f0a22 0x266634181810192)) (q (w 0x270c39c88b50896 0x6042a78521121e 0x18744bc4b018d06 0x27bc0f488b90366) (w 0xf641ae83610632 0x4400a8559135a 0x2c041db844b107a 0x243c28885210a4e))) (q (q (w 0x1a0c0c089c30a9e 0x187415643b788da 0xd7c36c84950c36 0x4400a83d906ba) (w 0x13dc2228545107a 0xb6440642ad89ce 0xa9c3cc81b7021a 0x1a3c0cd81991136)) (q (w 0x26b413a80e50632 0x149c36e855913fe 0x60406485530a4a 0x13ec27b84c10d06) (w 0x2ed44ee468f89ce 0xf6420984170cf2 0x151415689990322 0xedc27384f708da)))) (q (q (q (w 0x1a3c2928b16855b 0x1a0c1db82ad0aa6 0x2af44cc42ad8302 0x13cc5c087490a4a) (w 0xede15681810d06 0x541ec835b0679 0x112c41e8add0022 0x290c1ac8450867b)) (q (w 0x153c4878521067a 0x1a0c15683b71386 0x149455e42ad8302 0x76c0dc88b8867b) (w 0x442ac869715ea 0x65c2ae833d15de 0x9fc1eb86550536 0x139c1068271059e))) (q (q (w 0x6343d1873d048a 0x286c12c83050692 0xa1c27182b105f6 0x9c63418181055a) (w 0x222c2258b030131 0xbfc3a38ba9170e 0xd3456188730252 0x2a4137807b069e)) (q (w 0x2a615c81810d06 0x270c27984e71275 0x2a40c0850108a2 0x9c415c826710e6) (w 0x181453f42ad8d06 0x99c1a682530496 0x194c0c082b90d06 0xc8c234882114a6))))) (q (q (q (q (w 0xd641f781090222 0x140415684f71386 0xae4341826710e6 0x1bd2156c18104e2) (w 0x42c08882ff902e 0x1404156812314e2 0x1a0c133834d061a 0xab60c082710572)) (q (w 0x92c1568b031619 0xae40c0868304ce 0x148416342ad84e2 0x2c3a3818c858f) (w 0x260a182c6830012 0x1d1c1f783eb031e 0x1a0c27b818d1386 0x3944cd418d8302))) (q (q (w 0x130427d851113fe 0x1b8c22889c30aa6 0x1bb41ad83190e3a 0x54008897f06be) (w 0xc140c683d9116a 0x140434182c7055a 0x63613880a90302 0xab61868b49092d)) (q (w 0xab43c087af0dfd 0x9641a480a90a02 0x16c413882b9069e 0x6042a984130caa) (w 0xb3c341818d0a4a 0x1d1c1a783490fde 0x60434182710572 0xab618c88168153)))) (q (q (q (w 0x125c08587390ec6 0x99c12581ee860b 0x2a403a8b0d006a 0x44c0888305079e) (w 0x104c20b84970cf2 0x14040c685250aa6 0x1a0c0c082710572 0x20413381ee8153)) (q (w 0x14442e08bb4831b 0x6e446385eb1172 0x23ac15582a704ca 0x42c213844d0632) (w 0xd6c3f08127077a 0xf6400a800b0022 0x22e430e84ba84e3 0x1f447582651686))) (q (q (w 0x6342ac827100be 0xf641b087e10496 0x24a40058011002a 0x604054850f058e) (w 0x254445c418d8d06 0x1a5c138805f1686 0x541b087e10ab2 0xd3c12c800b0022)) (q (w 0x143c49483d90e8e 0x60434182c70152 0xd6c3f085df13fa 0x2c008801507b2) (w 0x143c1638929135a 0x92e34181810152 0x140413388730211 0x9c60c0868311ea)))))) (q (q (q (q (q (w 0x138c17d86750691 0x8140c682710362 0x1c744d6824b03f6 0x541ec835f06b6) (w 0x143c163800b0022 0x60434180a91252 0x92e30d8bac831b 0xaa2138c6230935)) (q (w 0x1bc40dc8ba113ee 0x22d413a82710c3a 0x63415c82b10ab2 0xd7c3f0824b135a) (w 0x2c008801507b2 0x2a428782c71252 0x2622054c6830302 0x12d4297418d8bfa))) (q (q (w 0x1992125c4970936 0x2bca138c5170b92 0x672182c5d3072e 0x108c052419d8b6a) (w 0x121c257850a814b 0xaf43c643598916 0x1bfc03e8780876f 0xfae1708b7c87af)) (q (w 0x108e301860f0929 0x11361ae835f0929 0x12d632789170c91 0x16e225dc43d1749) (w 0x1faa271c6b50dd6 0xd22280c62f0c5a 0x10f4384454585da 0x1d44b6455d8bd6)))) (q (q (q (w 0xabc4c881ee8b73 0x6440ca85888c47 0x22d232ac61d0722 0xf6233cc52d0a56) (w 0x170c378468f89d2 0x2400981fd1352 0x254234bc209001e 0x166236cc1950322)) (q (w 0x11843cf45998c2e 0x1a3e27c868e8dbb 0x13821efc3e307bd 0x18d436e43e387ce) (w 0x153c1f683d887cf 0x164432a44e18aa6 0xf9a36ec7510cab 0x39431c46eb8c36))) (q (q (w 0xdbc2dd856c8c73 0xf6238ec195031e 0x14b41ec473d88ce 0x13e454d47478a56) (w 0x186c06983d8901b 0x37c06248218e8e 0x37c22e8478818b 0x116c3eb8844907b)) (q (w 0x1f5e3ab873f0bea 0x36457688e3002d 0x22e600780090026 0x4c15c86d50dbd) (w 0x1bea36ac00f0012 0x4c02f807b1272 0x1d12463c00f0012 0x10e459548eb95ca))))) (q (q (q (q (w 0x59c0b9874d002e 0x2400981290ea6 0xd8c24348f5801e 0x23d647a8461118e) (w 0x245e30d83e70ebe 0x16a44b384b713f5 0x170408586730cde 0x27bc50a82a9061a)) (q (w 0x4c48b86df0372 0x118413a800f0012 0x245e30d83e711d6 0x206c24d852d073d) (w 0xe8448b86d50216 0xf9c3af88b911d6 0x118413a85710c36 0x3c00980090dc6))) (q (q (w 0x2a40a3874c8dab 0x2a0a0a3c7fd0ebe 0x125c3a6839f0826 0xe840a385110a36) (w 0x26944314917801e 0x245c3a286971552 0x42c15c85a9002e 0xc644f782a70e6a)) (q (w 0x9d42b886d50ec6 0x3c00980090dc6 0x2aa41a181ee8dab 0x1cd408582b90102) (w 0x6440c789ef054e 0x22e4475486384ea 0x186c1f3875f11d7 0x1d1443183190dda)))) (q (q (q (w 0x4c00486e304ea 0xae447a4917801e 0x23d630d83e70ebe 0x27bc0b0815b14b1) (w 0x23d436f81b90552 0x19fc3af874d1172 0x245c13a861b07ce 0x4c00486e30daa)) (q (w 0x2b5c3af43e7801e 0x51c28d874d0152 0x42c15c85a9002e 0xc644f782a70e6a) (w 0x9d448b83e70ec6 0x3c00980090dc6 0x1fac2f341478daa 0x14e40af854287cf))) (q (q (w 0x262c0ab84aa8dab 0x261c3eb862d0a2a 0x2c1c35a86d50b16 0x1d7c3a6815789a2) (w 0xc54376867b0cfe 0x1cfc431830f0632 0x240a382750eae 0x55a255c00f0026)) (q (w 0xc3c13a87570e7e 0x1a3c2a74157862a 0x55c3a6850f0a4e 0x1d7c474871702e6) (w 0xc64376861b11a6 0x9d42b88203061a 0x3c0098009028e 0x5cc08444ab8956))))))) (q (q (q (q (q (q (w 0x42c15c87011552 0x12ac4f782a70e6a 0x51c2368275050e 0x5a255c0130012) (w 0x11e433d887301ca 0x18b425386ed0ebe 0x15d44448acd0c62 0xeb41b383651206)) (q (w 0x7bc21e805f118e 0x1d5c0c8818f1586 0x43c086889b028e 0x1cd415c8275054e) (w 0x2425586e113de 0x221a253c00f0026 0x170430d85758cf6 0x2c1457c86ed0a22))) (q (q (w 0x4c054874d145e 0x257a3ebc00f0012 0x67428083a908e6 0x17ac3d785730aee) (w 0x1bec21e87d70ebe 0x6ec253825904de 0x226c39a810d021e 0x9d439f89ef054e)) (q (w 0x2425586e1028e 0x1a3a239c00f0026 0x153c3398553082e 0x22bc38b867f0a4e) (w 0x9d40ab88e90e9a 0xc64376830d028e 0x24007801308e6 0x1d7c33d88d2828f)))) (q (q (q (w 0xc64376861b028e 0x240098473061a 0x51e2b88203001e 0x6e439a86971349) (w 0x55e18c851b03d2 0x2400988eb0dc5 0xe7a239c275001e 0x12c433644a78826)) (q (w 0x2192255c5dd07b2 0x14322b9c7350b36 0xfb42538a47100a 0x19fc29385530a9e) (w 0xac43c9800f0302 0xc0a2bbc193031e 0x36450d847905ae 0x1a5e26885dd92ee))) (q (q (w 0x1d241d085770e9a 0x63c39c82b10f26 0x11e22bbc75f0326 0x177439c47d78606) (w 0x1d2434b875e8bbb 0x1ce415886978f26 0x218e0c9818f028e 0x153c255c3ed0955)) (q (w 0x19fc29385530a1e 0x1d14431874d0302 0x2b64376861b0aee 0x51c2b882030ebe) (w 0x15de00780130012 0x218e39c82fb1435 0x51c39c82b10aee 0x15de495875e828f))))) (q (q (q (q (w 0x1a5a0abc1570e89 0x63c0c9873910c6 0x11cc2688b568d2f 0x51c28c8473828e) (w 0xcb40f748658d2e 0x42c39a80811552 0x63c18682a713de 0x1d1a196c2750322)) (q (w 0x186c19689b10e3a 0x1d1434b88650ebe 0x3c00981570dda 0x171449041578012) (w 0x9642e285ea865b 0x1a5e0c8818f03de 0x17c34b832d0dbd 0x3c0048013075a))) (q (q (w 0x51c0ab83850852 0x10242f7865e82af 0x17340dc89210af6 0x1d140a38573065b) (w 0x153c25585528ae7 0x1bb433f861b0a4e 0x10042b882030ae6 0x55c3a68181028e)) (q (w 0x12ae00780130012 0x19fc2938a4709c1 0xe7c0ab874d0302 0x51c20084ab0742) (w 0x15da255c571001e 0x1d8c2e680a90a3e 0x51c0ab874d0956 0x1b7c196814682af)))) (q (q (q (w 0x4c00481570572 0x11cc3af432d801e 0x256c410874d0e3a 0x1bb420083830812) (w 0xaa40858745065a 0x6e415886f504ea 0x240ab82b90dbe 0xcb60a38013001e)) (q (w 0xcb4204c5c50afd 0xae436f81b9028e 0x24007801302ae 0xcb41c28408865b) (w 0x55c15c86df0372 0x3c0048013028e 0x19fc2938552828f 0xe5c39e8a2682af))) (q (q (w 0x3c00480130b1a 0x15b2196c1950322 0x51400b44099366 0x2a6424286f515da) (w 0x10e452c85390982 0x4c00486e308c2 0x22142b64473801e 0x13862dd84ab8706)) (q (w 0x1d4430e832d0db2 0x1d8c4b585c30b82 0x1d7c38b83011046 0x14e426084d109a6) (w 0x10e40ca818f08e6 0x1ce451082a088e7 0x136426a884516ba 0x64c325864905ae)))))) (q (q (q (q (q (w 0x1d5c39f818f001e 0xd8c51d83a88543 0x6540c785b10ada 0xa822b9c4610a22) (w 0x10e42b9864b0666 0x11843cf862908e6 0xde420442a18ebe 0x6540c78401081e)) (q (w 0xccc28a82a08667 0x186c230879f0c76 0x179a150c43908e6 0xa842b985ed046a) (w 0xa8630d84730872 0x25f4188831707cd 0x2400986f10b86 0x1d8c3af873f001e))) (q (q (w 0x16fc255858c8667 0xa141e883cb0bbe 0x1184199861d0f3e 0xa843b185130a2e) (w 0x6540c8818f03fa 0x11cc21c82090406 0xcb417e849483fb 0x2e0c28882030c3a)) (q (w 0x11840fe8195031e 0x51c378420388e6 0x2400982030413 0xc444fc4203801e) (w 0x7f43758202850b 0x1634270832c83fb 0x17042e187510c3a 0x208c3b185170b7a)))) (q (q (q (w 0x134438b875f0602 0x130425184cf09a6 0x1cfc0ca8191031e 0x7f43a484730872) (w 0x1c5c40282fe83fb 0x4c36a816b02ba 0x150c00780090326 0xd942d987fe8407)) (q (w 0x11cc21c82028543 0x28041c441fd83fa 0x15ec51e85788407 0x1ce4158886285fb) (w 0x1d140a386dc85ff 0xa1c17f41fd83fa 0xa1c15885dc865b 0x3c00b874909be))) (q (q (w 0xcb43af80090026 0x19342608a98802f 0x18a419682d70ebe 0x5c230861d0f3e) (w 0x4c0048208802f 0x5e00b8209801e 0x63c0c982b10f25 0xa1c1588a1a8327)) (q (w 0xc0c4854017802e 0x3e4511430389be 0x5e00b818f0562 0xcb627884e507b1) (w 0x6540c884131711 0x55c2a7868f0323 0x5ec33f85270c36 0x1bd43af8a970e2e))))) (q (q (q (q (w 0x3c0098009002e 0x2a410481fd0e9a 0x6563a481fd0e9a 0x1d442a781910659) (w 0x19fc0a3818102ae 0x1d3430d8527032a 0x42c156419183fa 0xab64aa88f1032b)) (q (w 0x240c22c8b1d08ed 0x43c08684991472 0x147428f88170216 0x195437087fd0632) (w 0x9d431587570e7e 0x255430e82ad0e92 0x4c004800f0ec6 0x51c05487510ebe))) (q (q (w 0x5c37a81fd0e9a 0x3c00980090322 0x5e30b84948027 0xa820a3c98b1449) (w 0x27d4153419189b6 0x160c12785de83fb 0x187422642ad8b12 0x1fec2888ad70de2)) (q (w 0x2a418c80130dca 0xf541e783c91566 0x6cc0f4432d8026 0x1bc42e0861d0b1a) (w 0xd84196886f0cca 0xcb6009831906ba 0x10fc5bc8b9d0df5 0xd6c1ea84270872)))) (q (q (q (w 0x4c1e483cf06ba 0x1b9420289fe8667 0x14e426084d109a6 0x149c57e83330a22) (w 0xf241e7832d0dda 0x27fa1ecc01307aa 0x13040b5848b15da 0x14441ad85390a82)) (q (w 0x1bb42938afd0666 0xf541e483cf065a 0x12541ec86e30026 0x186c009835f06ba) (w 0x2472196c32d0dda 0x896115856d044a 0x17b44ef82350969 0x162115c6430bce))) (q (q (w 0x60441542358a42 0xeec43e870c8667 0x97c368864a86bf 0x3fc24343d585ca) (w 0x444574836087b3 0x182c2ff849900b2 0x1824328829c86c3 0x10cc26a854287cf)) (q (w 0x11365ac82a88813 0x11ce05c84190161 0x106c1bc417782ee 0x118451a849b095a) (w 0x108424b441b8c3a 0x15c5144421883a 0x13fc276800a80af 0x18741cb89128957)))))))) (q (q (q (q (q (q (q (w 0x136e15a8700896b 0x138617285b50c9d 0x2c32289c4d90ea9 0x5bc2894573806a) (w 0x79e21581e68a27 0xf622bbc52101a5 0x13b424243d986ea 0x177617d8aa08aff)) (q (w 0x190e01a80cb06b9 0x150a325c9350fc9 0x1aca328c4d10b16 0x44424d46559422) (w 0xf1c1e8850a8d2f 0x1f841c6800a8da3 0x10541f688b48db3 0x31c5724415895a))) (q (q (w 0x112c22288b48dbb 0xf2c27c8a9c8dc3 0x1bc607b81208dd7 0x19ba37dc255014d) (w 0x1724264421f843e 0x44c08886f48e2f 0x1cf61f683c28e3b 0xde445a84fd0905)) (q (w 0x18c4486473f8a56 0x1b1436386b11426 0x185c52f878e8e8b 0x1d462c787a68e8f) (w 0x8d400b858f073d 0xcf42a986e108ce 0x17ac13286ff0306 0x5e34286170742)))) (q (q (q (w 0x10f42a981830dfd 0x1d4400b4183884e 0x1a140c182bb0eca 0x60e18c886e802f) (w 0x24443c080170a22 0x1e1c30b8685151a 0x8d61f68450802f 0x1fac42289ed0bd1)) (q (w 0xc6c189851d0a3e 0x18ac4be8b6b1292 0x1e9c3c387890efa 0xc4e054878e8577) (w 0x152c45a431b8576 0x19bc5b883468a97 0x1b8613d8b588bd3 0x1d460b987b31665))) (q (q (w 0x1e3433e83b7108d 0x14361f6850c876f 0xb9e188831705cd 0x1e443a3862b0b01) (w 0x1e4428d878d076e 0x1d1417e4311876e 0x160628d879085fb 0x163a3a3c2610bd9)) (q (w 0xc443c280170d0a 0x5e1db87910f1a 0x1842141c28301ad 0x31c0658499096e) (w 0x106c0688610818f 0x31c24284870962 0x1c2ad861d08c2 0xe7438e849a818f))))) (q (q (q (q (w 0x2962065c61d0dea 0x19e440d40d18a36 0x291c553839e8623 0x106e21286fa876f) (w 0x160420b84150ae9 0x1e1426084270a72 0x13042138b4a896f 0x12da2bac0a90f0a)) (q (w 0x2a42ba87910c36 0x15d60b58542896f 0x13bc38d84c1084e 0x2c5c3c283ed116a) (w 0x245445a44b7896e 0x10544eb45818882 0x141425784948b1f 0x163c30e85810722))) (q (q (w 0x160625b83ed082a 0x1c415c85731651 0x17e422e844c8ae7 0x2d644e486b2889b) (w 0x113448580dd0d26 0xeb42b9876500c2 0xe0c00c89cd09c2 0x34c24a810b0e3a)) (q (w 0x12bc3c1871b0c3a 0x22d422884e509d2 0x130421387890efa 0x12dc3c783ed082a) (w 0x15ce2a485810f02 0x163e30f84bb0ec9 0x105c2ad85930f29 0x111437f858f0826)))) (q (q (q (w 0x11162c087810ae6 0xf44282861d1761 0x1054222844f142e 0x11162c084b707da) (w 0x1c3438e83b5092d 0xdcc572836101fe 0xd8625b83ed082a 0x25f22b9c2bb0f21)) (q (w 0x291c2b945818632 0x185418d87908ae7 0x17fc449431b8926 0xc4618880d30f22) (w 0x24bc30a83350299 0x59c3c880f7010e 0xd842a1880b0a12 0x104c213878508a6))) (q (q (w 0x1c7424984b30962 0xec41da84af0622 0x10541f687390db2 0x12dc3c784c1088a) (w 0xd842a3831a86c3 0xed425884af0622 0x1ce420986d90762 0x1e3c1f684150982)) (q (w 0x22d2188c445096e 0xc441f684410ae6 0xc6e25b878f088a 0x1bfc52384431169) (w 0x150c405816d0f22 0x109c188831b0f0a 0x12dc3c783ed0982 0x129c39b8b148623)))))) (q (q (q (q (q (w 0x2b5c16b89c48637 0xc6c5238791103a 0x13844ec85eb04b2 0x1e0c38d82a1139a) (w 0x1df425084e509d2 0x1e0420a84c1084e 0x1e3c22287870622 0xa862a48547096e)) (q (w 0x82a18dc80f100d 0x2b5c16b85eb061a 0xc6c3c8881d0f4e 0xa8445a8bb7082e) (w 0x130421385470a92 0x1e1c18883ed082a 0x82e25b878f088a 0x26ec56b821b05cd))) (q (q (w 0x11844038791103a 0xf443688505027e 0x1e24105844f142e 0xc441f684c1084e) (w 0x12dc3c784450f0e 0x105c209831a8417 0x5e10580168543 0x233a105c9e1147d)) (q (w 0x8c44f42e78a36 0xd8626985748623 0x194c37486830f0a 0x5c21386370cb2) (w 0x16f43d387908763 0x134c38d8715076b 0x5b42a184cf0986 0x11044f586ff0f0a)))) (q (q (q (w 0x22d420084170886 0x2a443c184270efa 0x1ba2209c641002e 0x1e1437f8659168a) (w 0x225c22384490c0a 0x1e0c21383b10826 0xed21d8c0171522 0x130c269871b080a)) (q (w 0x1e140b68543099e 0x110c22089eb0dfe 0x1df445a8401082e 0x5c5488783084e) (w 0x27ac3d343b58c82 0x146c4b584138b82 0x1c6c37484050f22 0xd86548878306c2))) (q (q (w 0xed41b082c70f09 0x109c00b83b107de 0xb1c36d854a86c3 0x186c5c742c78d06) (w 0xf0451783d68763 0x1e141b083b58742 0x1ce41d88791058e 0x110e20989a4882b)) (q (w 0x105433d84458f22 0x22d436c82c70f0a 0x1fc5ad44158e72 0x170c2bd80930366) (w 0x1e44180833505de 0x19643c38a4b0346 0x156c2b7867b0062 0x1b6c1ff86050aae))))) (q (q (q (q (w 0x1fe2dd889706de 0x1e44049c51b11dd 0x195a249c67b05df 0x144428d879116de) (w 0x134c249816b119e 0x2a443c187390dd2 0x124c41184448927 0x1e1403f841507a2)) (q (w 0x2d1a03fc361058e 0xbbc163c67b0c36 0x18dc27784ad0e36 0xbbe03f84c10e72) (w 0x155c2ad82fd0f0d 0x1df42368507112e 0x104c29883a10f12 0xeea17ec42f086e))) (q (q (w 0xeee41983730db2 0x150c0b78b9f0dfd 0x4fc28382fd06de 0xeec3c185310982) (w 0x1b641da42fd8e72 0x1ce417e871b0a06 0xed64a5871a85fb 0xb1c28886790a06)) (q (w 0x1e0c17e87910c6a 0xd8439c82ef0776 0x2a43c2407f80fe 0x19ec1d8407f80fe) (w 0x2dec1da878285df 0xb1c28886791066 0x1e1439c867b0c6a 0x146c5d042fd8152)))) (q (q (q (w 0x16443c3859b0eca 0x1e44054878500fe 0x1b6424b407f85fa 0xd861c1857885fb) (w 0x156c2c8824f0b11 0x176c2ef861d0722 0xed603683bc8763 0x12341de83f51659)) (q (w 0x10561e3884c8777 0xea2222c3651191 0x1041c544938816 0x14e2250c3a9075e) (w 0x1e02253c5170852 0x164c59044af8a26 0x1c7409344b78ab6 0xae4002871b02e6))) (q (q (w 0x5c2a7451780d6 0xae453640178aa6 0x14b439f454780d6 0x12bc3c7881b08c2) (w 0x424230849b0726 0x34089861b024a 0x4fc03582b9000a 0x5f437f885f0a2e)) (q (w 0x60c3c344af8a8e 0x4fc08484610196 0x44c092800d000a 0x217c25787910a36) (w 0xae403585170a8e 0x4261ce8ab68197 0x332257c0ff12f5 0x2b8c24c443b8876))))))) (q (q (q (q (q (q (w 0x5e33f80168a2f 0x21ea2a3c5151089 0x152e38e854981fe 0x120c41c84c111dd) (w 0x2afc2368379090e 0x14444b387850c36 0x152c230881b0a56 0x1e9c30e8498890f)) (q (w 0xc643fe897d0a22 0x121c3c8854b08c2 0x155e28d88b28a97 0x121c3c880a90f0a) (w 0x2b5438d807f0f02 0x16f2243c54b0f1e 0x1e9c21c8ad704e2 0x152e43487870efa))) (q (q (w 0x221a2b9c63b0c29 0x18d433882c904a6 0x15ee2148a448593 0x177a2c7c251014d) (w 0x3dc37545df84a6 0x2ae22ffc175000e 0xe0231bc55b0b26 0x1c821fbc03307ee)) (q (w 0x67232bc78101f2 0x193432785ef0416 0xb8c13a879901b6 0x126c1dc8a508d07) (w 0x119c45143b9957e 0x6bc1be856c8dd7 0x1f0447487208df7 0x13c42ac470d8f6a)))) (q (q (q (w 0xa04196471589ca 0x1cfe15181af053a 0x296a3aac0130639 0x280c29e8541098a) (w 0x1d8e1cf849a8eaf 0xf7c45083e1163d 0xf862798b9487bf 0x2122279c18f0c85)) (q (w 0x4c48341ff83fe 0x1e360b888c28c87 0xbca3c9c2f71721 0x6040ab418f831e) (w 0x1a5e234869685e7 0x138a150c52d0541 0x14b418d44e38b42 0x1e5655f88fc8637))) (q (q (w 0x11321ddc6070775 0x26e4115435786ae 0x11360e884ba8457 0x2e40598247014d) (w 0x12ee04083548167 0x1b363668a4d0d65 0x11dc23c89c70621 0x1e7e005832c8623)) (q (w 0x120624089050bf5 0xb8455782191121 0x18b4251864c8bf7 0x1ece2198b668947) (w 0x14e23f0c9db03b5 0x1bca3ffc92b0bc2 0xa9a407c1110226 0x20ba410c2c30582))))) (q (q (q (q (w 0x208e30e855b0b22 0x35a415c0fd0d6d 0xe4c1ae81310222 0x16cc4e040d78db2) (w 0x193432488210436 0x1bc603b86f08263 0x207e298881f1589 0xa9a417c1b91011)) (q (w 0x3f43a9483396da 0x3f407686e48ea7 0x76c13280669093 0x3e4465406783ba) (w 0x1dc1e6484d81b2 0x218e0cd8308879b 0x2492432caeb0a75 0x20fa439c4af0c1e))) (q (q (w 0x1b92070c89101c2 0x1b9243ec07100d2 0x21cc442c1130222 0xac408081230252) (w 0x224e3ed818110e7 0x40409284650799 0x12b44e943cd8562 0x118401689fb0106)) (q (w 0x5f40b98a9912a6 0x49443988930a62 0xf361e682b10202 0xad407a8acf0249) (w 0x221207ac3cd0202 0x3d607a895306fe 0x404257802b1621 0x237c435849a879b)))) (q (q (q (w 0x22143728393034e 0x119615a80fd01da 0x136c15181a51109 0x1c42232c2b508ca) (w 0x59c2a1843f02fa 0x21ac26988cc90d7 0x4a444287530fb6 0x3d43e782b509b6)) (q (w 0x21aa232c4650102 0x2aa407c872f09a6 0x3d43e78885056a 0x6043ed44db81fa) (w 0xad455484db10d7 0x119623280fd110a 0x149c3ed88b313c5 0x11943e086770a22))) (q (q (w 0xc9434444db8c36 0x136e3af84db064e 0x4a448d83370eb9 0xa8c50f84db159e) (w 0x12e409c44db856a 0x1d3c40d82cb0292 0xa8c26d81110d2a 0x2b3a0a4c2b51622)) (q (w 0xb2e15a81250f3a 0x1f6c50588cf13c5 0xb2c44281190ea6 0xa8c07a87cf02ce) (w 0x1d3c56742cb856a 0xad40a482cb0252 0xb2e21c85748293 0x2baa0a4c1a70291)))))) (q (q (q (q (q (w 0x11940b3854302fa 0x1cbc07a87cf09a6 0x49c435814901f2 0x2b3c15a80fd110a) (w 0x240a0a4c14901da 0x11f423c845b08ba 0x199c20583ac856b 0xad418c85f1085a)) (q (w 0x364288871108f2 0x48c02f89d310fa 0x1fe43f687c1024e 0x1f3c089803d001a) (w 0x44c27a440b81ea 0xd9c144838a885b 0x1a8c363895d075a 0x5040b142898d9e))) (q (q (w 0xeb4144840d015a 0x13742658169087a 0x3e428883190e5e 0x21f4388812313a6) (w 0x1f04205812700be 0xa1c3d687ed085a 0x343fc81490ef2 0x3d43e78113007a)) (q (w 0x182c24d40ad8562 0xac37241418b1a 0x221418c883282d3 0x282c3ed8ac10216) (w 0xac43fc80ad1092 0x102e18c88148513 0xac414481230216 0x2b605688490ff2)))) (q (q (q (w 0x11a434a8aad0e7d 0x1a443e88490502 0xe0c39d8ba50e22 0x5243bc805f1162) (w 0x2b430f81270872 0xac447b42898562 0x9cc0898849110a 0xa26144810b054e)) (q (w 0x1d1c10c85d103b5 0x1ecc422843904c2 0xc3c0af85150a32 0x19743d687ed062a) (w 0x1f3c0a480ad0ef2 0x8663ed828901ea 0x20141a2827f0f79 0x29640b5872f13c6))) (q (q (w 0x86458287110562 0x1f6c3af8289061a 0x10b43a786e48433 0x1f04144c2b11636) (w 0x265411a42198432 0x19fc179874b0f96 0x221442482b10666 0x864293875f0226)) (q (w 0x143211ac289015a 0x149c19982f3100a 0x8d42bb89670c1e 0x3d405682190c36) (w 0x26942e1864a815b 0x1fd440f87db104e 0x2b43fa82b71646 0x11a40b48b10815b))))) (q (q (q (q (w 0x494544849913a6 0x5cc39782b102ce 0x2b40c087db0c36 0x21920b4c0f50f9e) (w 0x206c24d85110726 0x59c424884d08b2 0x5cc39784d302fa 0x2b40c087db0c36)) (q (w 0x5a60b480f50f9e 0x1a442138a9f15d5 0x1244295852d0a76 0x108c47b42198a22) (w 0x2bac03283ad0706 0xac40a487790f82 0x6043ed817d0e22 0xcec3384235815a))) (q (q (w 0x108c303829d064a 0x1f92144c61b092a 0xa241c18391105e 0x45408c8219046a) (w 0x1de40b4810b110a 0x5f4158814902ce 0x1f3c0b9872f09a6 0x2b40c087db01ea)) (q (w 0x524505853c8293 0x5cc3ed872f09a6 0x1f3c05681670302 0x144445940ad81ea) (w 0x1ce420282c90e36 0x3d603f87810cf6 0x1ce41fc8679058d 0x15d437441498c6a)))) (q (q (q (w 0x130421c8149106a 0x1fc33d878101ea 0x14645ab40f58c36 0x526326864f0a02) (w 0xa9a066c43f0199 0x145432487eb0586 0x57c115851902ba 0x1df40a485430a72)) (q (w 0x14e44b485ea82d3 0xf5c2168ae08433 0x59c3c0816b0e36 0x1e1442f8016846b) (w 0xa260be8878802f 0x122a15bc4c11141 0xfbc2b742c386f6 0xe4c03e81e286f7))) (q (q (w 0xf1c1e8850483c7 0x6cc35088ac881b 0xe0c1c5858d0d8a 0x24241d4806300c2) (w 0x1bd2030c4390ae2 0x146c582406390a6 0x132e0be86ff08cb 0x2d2a26dc80b0f09)) (q (w 0x29840d844f58872 0x16c41b1856d0d72 0x83c130874700c2 0x172430e855b108a) (w 0x25ac3c385c10b96 0x130c2998ba10aa2 0x1ba427a84c1099e 0x1e2438d84db0f1e))))))))) (q (q (q (q (q (q (q (q (w 0x132c21c87830efa 0x1e142ab87850eca 0x1952030c78501a2 0x16d4495831716d6) (w 0xa14268862b1142 0x1fc209878f12fa 0x1df43c480610f02 0x51a030c7850f06)) (q (w 0xc5416086b502be 0x1e2432686490436 0x1fc3c784d10efa 0x1b042d542618f02) (w 0xc4401180d506d2 0x18b4317847908ee 0x5ac0b440d58be2 0x1d9412e85e50a86))) (q (q (w 0x5a603f878f09a2 0x7e00f802503c1 0x14d400f898b0e05 0x192428c81690bd6) (w 0x1e3c268878901aa 0x7e3b2878100fe 0x6cc0dc88230f0d 0xd4c2f186ee82d3)) (q (w 0x11e423b8023003e 0xa9415585f904fa 0x1e2406a864904c2 0x5a403f878f09a2) (w 0x8aa00fc7650f02 0x192432788b70286 0x1344328858b0b66 0x19242f8831081ab)))) (q (q (q (w 0x1b0c50341438c02 0x67c34f86a50d5a 0x17940ef81db003a 0x7c29c842f0286) (w 0x1e3c268816901aa 0x1df43c4878100fe 0x145429c401f8eca 0x4c206ac43909a2)) (q (w 0x1b540ae816b1026 0x14e42a1877d0f12 0x134429c80d50a32 0x7c07a878f0872) (w 0x1e143c180610f22 0x110c3c2401f890e 0x160c520856680c3 0x17043d3861d0ab6))) (q (q (w 0x19842f8844481ab 0x1df406a85bd01eb 0x10e443484870f06 0x1e9c07a854a81ab) (w 0x1e0c00f80d50b26 0x1843c08487094e 0x3d62d884db0f0a 0x22d415282730dd5)) (q (w 0x16142dd83970366 0x156c2c980d50b06 0x179c2e087a70c3a 0x136c3c780f50872) (w 0x1843c084a7003e 0x138a07ac3190f0a 0xa142f38317042a 0x4c63d3854b0bd6))))) (q (q (q (q (w 0x1e0c26884cf0b26 0x10e4243801f01ea 0x50e03087810f0a 0x4c621c85710261) (w 0x219c279816702a1 0xd8c37588950266 0xc1d488b505ea 0x16141c183970386)) (q (w 0x16f42dd85c10b06 0x18dc18c827101aa 0x1e1c30e84b70ab6 0x133c3be87390262) (w 0x134c38d878f0986 0x3d4260878309a2 0x1e1421c8487003e 0xe0a180610f02))) (q (q (w 0x1e140b688430469 0x14f4030c01f03a2 0x1fc3c784d10742 0x1fe24387830f0a) (w 0x59c26889f10f1d 0x1ce421c8a590a72 0x1e0c0018791003e 0x121c3c2807f0f02)) (q (w 0x2aa4497871c80ff 0x3560b9801f0572 0x134406a88a90f01 0x1ce40b989f10f1e) (w 0xc3c8801f0f0a 0x2a8a06ac4870f06 0x35438d40f5821a 0x4c6116895681ab)))) (q (q (q (w 0x4a405c802f0de9 0xf5c0be826f0646 0x109c21c843f0dfe 0x7c06582b90f0a) (w 0x1e1406a84d30a86 0x18206ac4870f06 0x18a030c0d50742 0x9bc0bb80870e3a)) (q (w 0x3340b586ff0e36 0x1fc06a853302ce 0x7c06582b90f0a 0xc7c35f814880c7) (w 0x9bc47380a7045e 0x3340b586ff0e36 0x1e1403f85330efa 0x1e3c06582b900c2))) (q (q (w 0x1e4406a816713e2 0x18c39c801f0006 0x1bd41c18a0c80c7 0x17c03a83ad0e3a) (w 0x1843c080cb00c6 0xc3c8861b003e 0x1fc06a85350a22 0x64436640038f0a)) (q (w 0xb74172851f0a3a 0x1e243c0881d0ff6 0xc6426f862b0efa 0x149c2988016803f) (w 0x15ca00bc0030f22 0x2a4001406187a2 0x42c54240638f1e 0x5c5da84970366)))))) (q (q (q (q (q (w 0x18c00b89550b82 0x18c2c0801680ff 0x5c03182bb00fe 0x178415b854c80c7) (w 0x215c264407f884e 0x22842f6846f0426 0x32e2e485cb155e 0x215c153803f1111)) (q (w 0xd9c06587eb04f6 0x61c03f83ad0752 0x14442e5800302ea 0x1724367871b0ff6) (w 0x5c1ef877d0f12 0x7c28e80630706 0x121c1c887830f02 0x5c2b880630ff6))) (q (q (w 0x5c2c080170632 0x1982001c0030626 0x15e42f7801f8632 0x1e9c3c380630706) (w 0x2d4a001c003002e 0x101c5184017883e 0x1e64400865f05be 0x11f42f8845b07ba)) (q (w 0x134c29c80e5114a 0xa0407682b2807f 0x2dc1f8809880c7 0x1fe0fd82691116) (w 0x1f8204cc1911089 0x1cac00140cb836a 0x4ce42a800281ab 0x19c20a1c2fb0005)))) (q (q (q (w 0xa442f441498c76 0x85626987ce82d3 0x1fec330840f0d99 0x20044c68a308457) (w 0x8d6296899c845b 0xcb2130c9271219 0x44c084426981de 0x9f613e86e0850b)) (q (w 0x902159c52b00c1 0x8e42e781bb0466 0xb6c3cc4233862e 0xaee16d89ca856f) (w 0xa9c41082371669 0xf41a942c18552 0xcb422e83e5004a 0x20fc55a88b708fa))) (q (q (w 0x134406c80eb01ee 0xe441da832c85eb 0x8dc53c42fb95b6 0x8de13a88170552) (w 0x1bc4090806d0659 0x186c29580d28623 0xd9e216832c8627 0xcb21b4c3fb0e9e)) (q (w 0xac41b443b594e2 0xf7e54588fa87af 0x8343aa88ab05a9 0xfee1718aae87cb) (w 0x1344450851b0ffd 0x6ae0d5882a880f 0x104e3fd89851039 0x107e26884d90e45))))) (q (q (q (q (w 0xd7a014c029079d 0xd7e2ad839106ee 0x1f6a1bec37d0015 0xe5c18d43cf903e) (w 0x112c2aa431b8ba6 0x13e4274800a8887 0x11de58287068897 0xb0a243c5870005)) (q (w 0x2d7a161c00b0956 0x44424c44b791e6 0x136e089832c8997 0xad2271c17d0f15) (w 0x6240c380010b5a 0xaaa279c0c9159a 0x9f606482a704fa 0x28d2280ca6f0659))) (q (q (w 0xf7c001450589b6 0x14140888a3487bf 0x1d3c49e83b48a0b 0x5cc42e80f905f2) (w 0x1e2c4808774876b 0x118e231857e8a1b 0xd7228ac94312c9 0xefa225c44b15a6)) (q (w 0x2e5a1cac3951286 0x443cf453b8016 0x13e456984e90a97 0x152e00a854a8acf) (w 0x152a221c1790885 0x5e4221892d067a 0xcf622c84b482f3 0x10861cb80570841)))) (q (q (q (w 0x110e2e9852d110d 0x1a0229dc0110a75 0x15be153827d0b6a 0x15ce27785030a95) (w 0x15d627584fd0a95 0xc6e009831b16de 0x6cc355822f14f9 0x291c2a545798ae2)) (q (w 0x111e223854a8aff 0xa030c61b00c1 0xa842b342f985f2 0x24f453886de8b0f) (w 0x2be22c5c85d01f2 0x12b431045ad84b2 0xde453d45bd8da2 0x201c20e88868b9f))) (q (q (w 0xde220ec61b0a5a 0x2da416484830a56 0x19ec30d8461083a 0x13645cd42c98e6a) (w 0x1e94572441d8ef2 0x41c56483588ba3 0x1643d288fa86b3 0xeca2f0c61b08c2)) (q (w 0x12142588671061a 0x14c417187a513f6 0x12640858059027e 0x1de426c861b08c2) (w 0xbdc1588a8a8767 0x12142588671063a 0xecc001810713f6 0x4fc29887350bc2))))))) (q (q (q (q (q (q (w 0x118430d80590592 0xcac1938a8a8767 0x17541eb839e864f 0xac4545833b0e56) (w 0x121425883270cee 0x1cd4083835913f6 0x164164813f0a62 0xecc230861b092a)) (q (w 0x1e9443d8504820f 0x41c00186830ee2 0x1de426c87350ece 0x186c23080590592) (w 0x41e3bd82c9083a 0x14b402c87a513f5 0x186c230810707a2 0x1dec164813f0a62))) (q (q (w 0x5f41b4876a820f 0x3342a186fd0872 0x2a5c00182b102d6 0x2c2c16342c989a6) (w 0x1cd44f3882907f2 0xc9e31a867b0a62 0xc3422c89ab102d 0x233c28889b1114a)) (q (w 0x2222195c16b0c36 0xcac001420b8416 0x1db41648779064e 0x41e09f877b020e) (w 0x1bf40b8826d11b9 0x221c0668425082e 0x156449f852d063a 0x1cd4260850309de)))) (q (q (q (w 0xb26202861b0cf6 0x2e2a193c3850821 0x3ec11e432b81f6 0xd6627f8850847b) (w 0x150c36a815d102d 0x10e41d9c53906d3 0x35a20ec76b0823 0x125405989af011e)) (q (w 0x1f417a89a7162a 0x1ef420e83a1174e 0x1cd426880cd0dfa 0x5cc30d82c90ef2) (w 0xc31e863b0c0e 0x107206bc609100a 0x2b2424286d90982 0x35c3b680fb1762))) (q (q (w 0x182431d88050006 0x35e30d87350c0e 0x11844d384ab1671 0x130420e8002884b) (w 0xea41b1848b128e 0x1b7c212876b0872 0x2c5440d83830222 0x186c23080fb1762)) (q (w 0xcfc20d80b0884b 0xc3404386710cee 0x42c08888170dbe 0xbd458a812910ee) (w 0x186c20e83a100fa 0x134406686fd01ae 0x1de40b984250eda 0x57415340d78592))))) (q (q (q (q (w 0x14e42a186d504e6 0xf5c3b58439100a 0x1db426880d70006 0x5cc1648779084a) (w 0x44c17a831081af 0x1f40598003001a 0x1bf43b5808f07ae 0x14e406684270872)) (q (w 0x1212188c17309a2 0x1db220ec0fb09fe 0x14ac2ac831106b2 0x1de406b85110a5a) (w 0x1dec08387190592 0x41e07d887481af 0x5ec3bd867f0aa5 0x200a164c0d70ede))) (q (q (w 0x1dec16485290ace 0xb2606b876f02f6 0x35c3b785270ef5 0xc442c3854e8623) (w 0x5ec3bd867f0592 0x1dba164c0d70ede 0x55e3bd80d702ae 0x2a5c00182b10a19)) (q (w 0xacc3bc891508a2 0xfb4150855909ce 0xb2438c867f0e6a 0x35c3b7861b02ae) (w 0x19fc293854f0ef6 0xb263bd80d70ede 0x149c15087150a9d 0x19fc0ab82c90eda)))) (q (q (q (w 0x6043bd80d70ede 0xa06bc0d70ede 0x17044f541578562 0xb263fe80d68563) (w 0x1dc2188c0d70a36 0x2812212c0d715ae 0x27cc3f985590096 0xc642128915096a)) (q (w 0xc443b780d70726 0x2a3a025c5d108c2 0xe34573448b81b2 0x2da42e883730957) (w 0x12e02587791522 0xa258c51b01ad 0x14e42608a99028a 0x1dac21c84b114b2))) (q (q (w 0x12e56a87190096 0x1e94288897514d5 0xa9c08581090932 0x209418c800304ea) (w 0x118430e84b50e2a 0x35c18c84248963 0x109623089750ef2 0x3ec13a88e30e31)) (q (w 0x11b421280d91082 0x12d626482b4884b 0x4a4538811114cd 0xa277c17d0246) (w 0x14ac1db40f981f2 0xa0400143b787a2 0x172c4e885ea8503 0x14360b587228a07)))))) (q (q (q (q (q (w 0xa82294c5931525 0x27ca150c2f30cfe 0x8e412045678226 0x6860d080028473) (w 0xa120c8050005 0xa7c001429b8536 0xa7614e8002853f 0xa175c2eb0005)) (q (w 0x40400142f785ee 0xa8e15180028203 0xa076c0ed0005 0xabc00140fd81fa) (w 0x6960d28002855f 0xa14ac2950005 0x9fc0014297852e 0x69e0d3800284ff))) (q (q (w 0xa0d6c1ad0005 0xa1c0d841af835e 0xa6614c80028363 0xa183c3070005) (w 0xa1c168458790ba 0x174649e800285a3 0xa2f0c9530005 0x23dc00145e3924a)) (q (w 0x17a64a680028bcb 0xc2a300c94f0005 0x2514001430b850e 0x18b63d080028c43) (w 0xa31bc8290005 0x2a2c00146498f96 0xb3616680028c97 0xa09ac1350005)))) (q (q (q (w 0xd0400146559646 0x129625280028683 0xa32fca990005 0x1d3c00144898912) (w 0x19e63a580028ccf 0xa143c2870e6d 0x237c00146819636 0xd561aa80028d2b)) (q (w 0xa344c6890005 0x20ec001469f949e 0xfa61f480028d43 0xa178c2f10005) (w 0x41400146a3926e 0x190e3218002820b 0xa352ca750005 0x1e4c00140f181e2))) (q (q (w 0x90e12180028d57 0xa0c7c18f0005 0x64c00146238c46 0x1ab635b80028327) (w 0xa2eec5dd0005 0x1bec00143e787ce 0x1ae639f80028d6f 0xa056c0ad0005)) (q (w 0x2c4400146bf943e 0xf361e680028d87 0xa1ebc3d70005 0x18c00141ab8356) (w 0x12ee25d800280c7 0xa1dac3b50005 0x162c00146c5913a 0xe29480028b17))))) (q (q (q (q (w 0x29c2294c26503c1 0x4cc3f74287850e 0x9f2368c3450d9b 0xc5435946e18b6a) (w 0xa4a372c693061e 0x1132149c0e7164a 0x24c41d646e98c3e 0x13fc2a546ef83be)) (q (w 0x110422344ed89da 0x13fe2598138888f 0x154c223891500c1 0x2c642aa40618a4e) (w 0x143e2878ac7125a 0xc7e18f833704ad 0xbee1c88a8105f5 0x1fd44138b630cb5))) (q (q (w 0x19da2a9c65d0eb6 0x174c2ca8bb50392 0x182c3038497071e 0x7261c8861d092a) (w 0x67e2da8563033d 0x4224acb510e1d 0x15561c9849d12b2 0x139400a86dd0939)) (q (w 0xa22b1ca9109e2 0xdcc43a83bd13a6 0x111c36c852508c2 0x13c427280130a96) (w 0x1b62014c5631522 0xab2272c4e709ee 0x156c4f584218842 0xe4430e84bb0b22)))) (q (q (q (w 0x1f1a2b1c65d0e92 0xc6428d856310de 0x19da2b1c3d710c2 0x25a2e9c66d0662) (w 0x5f417b83fd0d6e 0x1ab401d860102e6 0x6bc340807706ee 0x177c2c6403b82ae)) (q (w 0x5fe0bf8678812f 0x24821fec603053d 0x177e34c830d136e 0x6de0db810f0551) (w 0x149c17983ed0665 0x196e0368ad08667 0xa72336c1a70d45 0x226a183c30701f2))) (q (q (w 0x17ac11dc23b047e 0xdac484423f84ba 0x1ade140829c8d03 0x134c194c16f0651) (w 0x1bd626c864e8dbb 0x28b237dc3ed0a15 0x12b437d46fd8216 0x12ac24b83bd0aea)) (q (w 0xa403681130726 0x41c1b98351065a 0x41e23088e507b2 0x10941a8c0a90ef1) (w 0xdcc25880d686e7 0x106020830886e7 0x235a212c51b0aa1 0x1dba255c0fb08c2)))))))) (q (q (q (q (q (q (w 0xde2188c3730622 0x12c3b744b18a5a 0x12e188877906e6 0x10e421b87450711) (w 0xc462e185e70806 0x19640a18301169d 0x2a43b783110b62 0x98431485f1008e)) (q (w 0x1d9c3b984bd121a 0x25243bc804b0eda 0x98622c847a808f 0x7b642284c903d9) (w 0x35a023c04701ad 0x18ac1a843118cba 0x2abc2da81ec86e7 0x18a42e4848083db))) (q (q (w 0x2242103c659040e 0x8ec42282130422 0x16c42f385ed0b92 0x1c642618301040e) (w 0x10e422288a50a72 0x35c05485510ede 0x12c3b687670ee6 0x85c436420784ea)) (q (w 0x11bc238822d107e 0x116c21c8539099e 0x35c05482070ede 0x1db43b587670ee6) (w 0xb243bc80470096 0x15841cd82ac840f 0x6b432c839d041a 0x1a8c1f386b904fe)))) (q (q (q (w 0x134c38c80f90482 0x10e40b385390f46 0x50c0ab876f14b2 0x156c39a80a916de) (w 0x12c3b6876b0c3a 0xb243bc80470ee2 0xc640f44207840e 0x84606b88230366)) (q (w 0x245422385151451 0xe4430e85910ab6 0xab630e8b74845b 0x105c015837b08a5) (w 0xddc51583bf174e 0xe545c685148593 0x156c15682c90dbe 0xe444f5861d0b22))) (q (q (w 0x844103422d845a 0x127a023c0470ee2 0x156c288846700ae 0x8b41c885910c3a) (w 0x10ac2f34057808e 0x846054876e840f 0x8b60348113023d 0xa72156c2730481)) (q (w 0x1c64485815701b2 0x9ec0f682d7055a 0x1d9c3b982730bf2 0x103c3158a4d0322) (w 0x15c3b580d712fa 0x7b6023804b0eda 0x1a9c0c583a30d61 0xa941538043037e))))) (q (q (q (q (w 0x62c13a81ec8317 0x18ac4be8a4d081e 0x11c3b387730322 0x1db402b876b0ae2) (w 0x84202bc0d70096 0x11c02b87790a36 0x15e06b831901ae 0x170c281823108fd)) (q (w 0x147428f83c48317 0x7a0f6c6b5037f 0x146c3b785c306e6 0x35c02b8771008e) (w 0xd9418c822a803f 0xb74485847d08b6 0x35c315864d05ca 0x7c26087670ee6))) (q (q (w 0x12c3b6876b0e32 0x29c40d78082808f 0x1ab40c084ef0252 0x1c6454b82d71086) (w 0x12c3b6804701b2 0x11c40e80d6808f 0x11e1a8801f0982 0x9040ab82810b15)) (q (w 0x1dc419e84f280af 0xad406286af1626 0x7c26087670ee6 0x18ac200804b0eda) (w 0x226c02188168423 0x844115c3190087 0xb5c10d805705b6 0x5ec315864d1142)))) (q (q (q (w 0x13a43bc855901ae 0x130402384fb09f2 0x13d2023c76b003e 0x1dac023876f0982) (w 0x11e00f83110ef6 0x35a02bc0c50569 0xe44210417b967a 0x11c2ad859113d6)) (q (w 0x1dc2108c0d70cba 0x1dc20bdc21102f6 0x35c0bd861d167a 0x13e4274855881af) (w 0x5ee06b876f003e 0x1274088814f0dbd 0x13942ac814f8882 0x7c39a84f709ce))) (q (q (w 0x11c06b876f0a46 0x60454b83d68423 0x1dbc025876d0e32 0x8443bc804701ae) (w 0x5ec36c814e8097 0x148c02584f909d2 0x7c02380d70ede 0x10e40f3401f8e6a)) (q (w 0x12e15c801e808f 0x152a06bc5210efd 0x694151414f8b76 0x20dc3df417b855e) (w 0x2bc444d41a58226 0x236432641e7862e 0x1d5c2bd85468423 0xea400d80408437)))))) (q (q (q (q (q (w 0x22ac10c4041875e 0xb1c3658b0a8433 0x107c10a872e8463 0x9ee1be8760842b) (w 0x1f42156c1811619 0xae63e782af8ffa 0x141a164c1a7003d 0x4d2188c3c707a2)) (q (w 0xd6c17c82eb09fe 0x178432f81930c96 0x142a0c9c10102ae 0x29dc25686a10286) (w 0x16a40c0804f13a6 0x55c0898a71024a 0x197c2f083f30202 0xcf41bf8192867b))) (q (q (w 0x19f432a43518bc2 0x7bc2ce827a86b7 0x176412785d50a56 0x7a13dc66f0ce2) (w 0x20743ee41f783ee 0x195426f827b06e7 0xcdc192833b015a 0xa8c16b814301aa)) (q (w 0x17940d786030c12 0x55c09488af0076 0x9ee3e280fd0012 0x1f741ad86e90fb1) (w 0x2b439284df103a 0x50c17c87b70e12 0x1dc038801f05ae 0x55c13d85b90ba2)))) (q (q (q (w 0x1792003c7c5000e 0x6bc356427b8c12 0xd44003433781fa 0x19fc3248670800f) (w 0x18043a0437b8a4e 0xc643708aae86fb 0xdf426f87290e62 0xb400f837d8032)) (q (w 0xdec2e882f905ae 0x2401586bf07fa 0xc641ea827c8713 0x1f2438387230c56) (w 0xbe41bd83890fa2 0xac2e886bf07fa 0x4a4056810b00be 0x1a7c0bf801f0246))) (q (q (w 0x3f400382ad0302 0xd440ab80090032 0x604333832c800f 0x50c14e400982ae) (w 0x55c33386f282ff 0x522156c0070012 0x12e41b981498c36 0xbac192833b0272)) (q (w 0x22bc26f829d05ae 0x4d43e282ad02e6 0x3b4140817f015a 0x1c1a880090de6) (w 0xb940f6400782ae 0x24ac5b5818b05ba 0x18ac26f843d103a 0x14444a440098b86))))) (q (q (w 0x243db8393092e 0x1c243ea81130192 0x28d2004c8af02fa 0x3c00487d312aa) (w 0x263e28113000a 0x19400f81a70c45 0xe0c027805b075a 0x62e3db843d001e)) (q (w 0x211426e83650109 0x17242e582630c62 0xc642f387af0cc6 0x154458586590b62) (w 0x125c0c68511082a 0x1f543db843d0316 0x2160a1865d0f8a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,8523350635138596020276),(3,8993374260),(4,67707668043060252198805600),(5,119860593524869),(8,119860593524871),(9,163),(10,119860593524883),(11,126457260597391),(15,1376296),(20,15101239497),(27,8560307180278673342613),(28,101166278246535),(29,110510851792948),(31,314468810091798112895806906397),(32,123615616863447787264712722),(33,4161183751),(35,307041169708493862059672879132),(37,1515560),(41,13825794191),(43,8052379083746471807875246555832326),(44,135254830104711),(48,1153061707440529568),(49,136901815328820),(51,21762177557233947585331204),(57,923348437818286213),(63,472945991415284149890908749956),(66,23112492612349818837165379318915541731993966583825),(73,69825498677277),(75,628947897418293168175584895142),(76,20771337592412197214243058636586074156),(82,122607224619151),(84,2072801),(86,16912449588),(87,117110337593480),(89,62871743399174749788635270),(94,3099179117818564100100),(95,1148557009174192318),(98,14647097636781151133702),(99,1040451924741341331),(100,67),(101,27490945146916),(102,6510313489),(104,69825498521632),(105,135254830178454),(106,103915527094324),(107,9150598493085468557432),(112,32038969428721474224758790),(116,3099179116718851145732),(118,10000425012),(120,1139511871331786804),(121,11207688245),(122,2150158272886847717547753460629510),(124,10537312308),(126,10000310324),(128,14295408692),(130,1139527816062410804),(131,1745097),(132,127007687098503),(149,4501284810151336230941),(152,130302598029444),(153,12550742068),(154,10335969332),(157,16846143623),(160,9076870067983295496342),(161,16980090932),(162,51130847731741),(163,123314344747335549339582496),(164,1153061707239350462),(165,66800826099900788803485832),(167,139104127500494),(169,544759510679549847462585999500),(171,1515572),(180,42540468506039465927842291342135197858),(187,7637744766371566289032),(188,1153045214430208145),(189,846769648611401780),(191,1139511872741081140),(193,8523669598),(194,27112816739),(195,26643054691),(196,27381252195),(197,67707225492339266928672785),(198,16845947030),(199,9445872497402972512308),(200,68725181620297),(201,117106982027316),(202,10134478901),(206,2535571091334512887541831674511366),(207,309517956960900548364993863684),(208,95119098552372),(210,1117014762439245896),(211,11342749748),(213,103365703934004),(214,11611185204),(215,11074052148),(216,774711505958502453),(219,3355779079),(223,15053115179580162408514),(224,6789194548878142374023),(228,1148544913472348361),(229,126455515512999),(230,126455112851590),(231,16913375373),(236,136904097570966),(241,7416487423028065648785),(243,69827176079407),(244,69825297104934),(251,8560118009300698333224),(252,37480611392548597035008028),(254,122059078746162),(255,95117487751301),(256,68725584339004),(257,262470492037476336092599304198),(259,60480387932233),(260,1884323),(261,2150190463256988754167638385901572),(262,102266259734690),(264,7859258800049681301525),(266,1135023664799686749),(268,42374132308876501307740479729227661360),(269,20771337609740637496645279236191780896),(271,5192928283521803552254378946855056),(272,2040039),(274,68312426258419626032734356),(277,8523259911),(278,828750302299693191),(280,5172640922157183223197072906191010),(281,69825900986415),(282,1148554259388268664),(283,2150190453584585937943940529537028),(284,4058562946884010631206),(285,7449518127),(286,117111747322013),(287,43984022265897),(288,11946663988),(289,9334957825988546854964),(293,9372053998111913722006),(294,9445881521099197178046),(304,116004181540884),(308,117107988676740),(312,69825498570814),(315,68723436593188),(316,2150098844208105591415719610859524),(317,1130504671472951348),(318,3910988990995329368068),(319,12550823988),(320,12013690932),(321,7748474768760792842387),(322,15503868039),(323,7822248237555686367285),(324,110513267851409),(328,140204712648866),(329,46733271146501),(330,103915862663220),(331,98417364869172),(332,103914923008052),(333,846777896962129972),(334,846777896961998900),(335,828760198978109492),(336,17114603727),(337,846777896022474804),(343,1144030861974028372),(344,15503794287),(345,1153061708850053339),(346,32039928803546089866297350),(347,68723436593172),(348,1144052858045055060),(349,68725651234869),(352,37480611392544198384386070),(353,8043739796118229385349),(354,53881573187643),(355,1148557009979424930),(356,11073388584),(357,53332488560669),(358,77378189259858284742082612),(360,12013756469),(361,9076816017641746686098),(371,572010484694515741),(373,12685107252),(374,103915527094429),(375,140204712779938),(376,6789185535631103860788),(377,17114603728),(378,47455836112611445993701429),(379,12684992564),(380,12684861492),(381,127007553298628),(382,8191336265609483927702),(383,16979877940),(385,562996686692261908),(386,1148545463832297679),(387,1139511872741154868),(388,1842008532686258180),(389,1135011021691519029),(392,1008927826794635420),(393,17114554518),(397,1153061709319823573),(398,140200551743650),(399,77077802501888243615932558),(401,101165808377992),(403,33249260492063837212188686),(404,53332488200209),(405,990911779084812445),(406,9798992004),(409,17114603725),(411,12617556020),(414,14295294004),(416,81922609545268),(421,342312608973602825),(424,1744948),(425,2804229396311381688324),(426,905316444706766900),(427,262468981064588178354757353476),(428,14295867549),(429,17114800180),(430,896305396087570564),(431,1135034664949981317),(432,109408789782626),(435,905324690909839492),(436,436901396831928373),(437,1459212463857246212),(441,9371954864486903152700),(444,119861063303365),(446,23203524216132614219698035726884581331928619491350),(448,954875284611965060),(453,1468229558850871302),(455,9408884439714182586569),(458,74357498236005667703390343),(460,14899863687),(463,1035941177416278150),(466,168797667967603080935804582264696155029510),(467,1108007567412846742),(469,17614096571487847391850653825233993734),(472,139654017433801),(473,53332488618037),(474,12349317172),(475,1148553160346525896),(476,9076847549436208005257),(477,633901772900403556802455216264),(482,15053020595190753755202),(484,923326993851793540),(486,959367884894674996),(487,138555176222816),(489,110016824737792940866854953),(491,13490192436),(492,117112082866309),(495,7859159753295217606708),(496,1139532216055480416),(497,2211045119104011747347490360803356),(498,77075957777940727406543002),(499,9482766002593492795444),(500,1148557004543000628),(501,562979093835259945),(507,116561655931021),(509,572025879400980509),(513,7248404551),(514,140204712886429),(515,69827377766485),(516,563003284903239712),(517,8523595798),(518,1135030266232471759),(520,53332488560693),(521,55617081676832655555674204),(522,139653010940109),(525,16040190086),(526,117112082899101),(527,954848891298914397),(529,14899790003),(530,8523620411),(534,110513267933319),(538,8032148671855894959514784274792489),(541,53332488560657),(545,9445881522749001490639),(549,68010231742054406217244806),(550,136344341127185),(554,123159329702032),(555,22542538678277),(559,53331481591837),(561,120410818715796),(562,69825498521617),(565,75566055071188231870718099),(569,7637744768020833730696),(571,7822068058931814105161),(579,141300465705012),(580,123159597883444),(581,81922005311517),(585,499943544405434436),(586,74958714018885525090041885),(587,14899789974),(590,123708951306390),(592,12027736547206319644740),(593,68725852823612),(594,120956816408628),(595,572010485164662857),(596,77077544288009656045191330),(597,14295474269),(599,117112082342021),(600,1148540515157450949),(602,170158797455611338888855223936615650066438),(603,20771662155538044358540889757403488302),(605,110512261316660),(607,1121522764475449491),(611,53332421115933),(612,2535563671855448907461402672087084),(613,135254830104723),(614,2535563671855190644012429787316228),(621,10134634628),(624,68725651120157),(625,9445881487010712273041),(630,121510330744989),(634,69825498677321),(640,828750302165475460),(642,127008492503172),(644,1135030266232471708),(646,954848889419759649),(647,77380403053817254934454392),(649,563003284634443793),(650,74357498236005668173193351),(651,9076743922656729497632),(657,15101141127),(660,22542404427784),(669,981900731069595794),(674,77378263046842276631543965),(676,1745029),(677,14631420108),(680,8523595835),(681,77078171648469690242531448),(682,1013422079834505351),(683,69825498521629),(686,8264789923847803052080),(689,954873630444650548),(691,127007888842887),(695,37782842987066041464700932),(697,139103053660317),(698,139103053717710),(699,135255031505046),(700,345767763258634889695437556463690940997638),(701,53331616145440),(702,46732801286149),(703,140201558638790),(704,8523849838),(707,10537205812),(711,113262516625542),(715,16711753912),(716,16711614633),(719,2576128482901506729126833940480006),(722,7181492262),(723,274744319032999972),(724,117110337675414),(725,1783483730447704105),(726,97314161827913),(727,2951807851952473432101),(731,69822545518633),(734,5111783783781284830813734980616348),(735,138554371571884),(739,6913015855),(743,120960910532814),(744,846777894210412596),(745,9408965512754617893025),(747,8264789916149677891593),(749,139654017630414),(750,130305819648052),(751,9445881505696973373481),(752,14295793716),(753,828760198709551156),(754,828760197904244788),(756,1022420481855488052),(761,563000534983155748),(765,69827377405997),(767,123708816728197),(777,17114800312),(778,77380661420849021262217422),(784,77380587336588966830964788),(785,6235747184622798176308),(787,127008492920982),(790,828755250102034484),(795,140204712886324),(796,2150145887743245451231439786057734),(799,16712007864),(801,139103724445748),(808,563003285440143392),(810,17181909044),(811,900801843922632732),(813,110511657222279),(815,14765695028),(819,101165808377908),(822,1139511872137175092),(825,1153061708313116862),(826,105015844151461),(828,828750302098268212),(832,97926570435479417844203524),(833,37782732306603799036100637),(836,9445881476563875397684),(837,1751936540138848260),(838,1787965337157812228),(839,1013431426018992285),(840,1135026966690889852),(841,1823994134176776196),(842,1112492474402897972),(843,16510402707),(844,56629546958889),(845,609136323133350497794323972231),(846,3350811),(848,1112492474402766900),(849,1139511871801630772),(850,1139546507760082996),(852,252559716987521837668862312452),(853,97868146090036),(854,103365100077108),(855,1783483730447679532),(857,1819512527466643500),(858,1842030525603495980),(859,846777894948724788),(860,846777894948618292),(861,3350845),(862,75319768064038),(863,1130504672546816052),(864,3252549),(865,950360687451996212),(866,101167016550452),(867,3252551),(869,1148557005549748381),(870,97318121783348),(871,14610298737421724516418),(872,57430913236221851631616052),(873,123314344747336099095494722),(874,53332488618047),(875,1153060606586691772),(877,9445872504003129614537),(878,53332018438161),(881,954843394345042004),(882,32038969473756369778688004),(884,66525352763409),(885,1139545960823349426),(886,1143994578694602878),(887,4990062091780815136696132941717512),(888,905311496569012357),(890,563009333559263261),(892,6789163015433138372743),(893,9298167940976811319452),(894,83020040544297),(896,905324691513852052),(902,76170148956014583069712434),(907,21104030009140724628202379155176013868),(911,54432000286740),(921,139648111247486),(925,140202431004822),(926,8560284658432313163912),(929,20771337580030681127413450389388836868),(936,9445881484811152146589),(938,17114325164),(939,20771337609746077662833545067477958688),(940,32038674249289998237212676),(945,74357424354442785506640006),(948,131407076245671),(955,12416122920),(959,1117012568181407864),(966,990895282651799685),(970,74357424354439484287402132),(972,4026966036),(981,1116972980930379896),(983,59378527240209),(984,85771571437601),(990,102266460979345),(1003,563000536660934676),(1013,37782953658532082238308398),(1015,102266461036706),(1021,69827377741886),(1022,8523849822),(1024,69825297276990),(1028,56629546762262),(1029,8523849825),(1030,8302034745000006516893),(1031,123155436830816),(1032,66498963579883003948712076),(1035,4161183766),(1036,1153061709319864540),(1037,140202632429718),(1038,69827377725500),(1040,4094124054),(1041,15503794342),(1043,141295700902008),(1046,7416338797642285908103),(1048,127007687516310),(1052,81919253839900),(1054,50583239565331),(1055,3557064724),(1057,12415565864),(1058,262470492037476332793191841836),(1059,17181909176),(1061,905332937381265540),(1063,101165607075976),(1064,14765695133),(1067,68726054076475),(1068,43984559145005),(1069,1044947826982305928),(1073,123615100264526885496700934),(1076,69825498669118),(1079,69825901346878),(1080,6493974569610130817105),(1083,905311496099233937),(1085,14295400581),(1087,846777896760828064),(1088,1157562007659987028),(1089,828750302903599237),(1090,138548599619708),(1093,7047444454062500708488),(1094,95668719894569),(1095,16912310364),(1096,4026966052),(1098,69825498578976),(1100,1139538264241840292),(1101,4161183782),(1104,69827377856604),(1106,436895898602479645),(1107,69825901010985),(1108,53332488560672),(1109,1148555905367113890),(1111,10805313564),(1112,53331213467656),(1115,563009333223923732),(1117,563000536661000252),(1118,382843355278901268),(1119,314470321470415540720478142508),(1120,109960827248721),(1122,7010609525906457469073),(1128,122602056810528),(1129,77380661434359820144066734),(1130,3557081110),(1131,117112082432093),(1133,1044959372659425413),(1136,1144024264971395153),(1139,554659404659050865896937603208),(1142,81919790981202),(1148,1013430876330582176),(1149,14295793812),(1151,563017029335293981),(1153,262470492295739760873408970758),(1156,53331213451272),(1157,562996688168656916),(1159,1153045214430617760),(1160,16711950520),(1164,9372062950879570657340),(1167,1108000970342842463),(1168,60480052314153),(1169,135254024446087),(1173,69827377872990),(1175,905324690909929605),(1177,101165808402565),(1184,1035944471051493460),(1189,53332622876701),(1194,14966317181),(1200,1143993478645424169),(1201,9408978989464008540320),(1207,954842291477291049),(1208,6494006103054195196039),(1209,900799095143538729),(1212,609136323133309965396133789758),(1216,138004548583588),(1219,15053020599039849799746),(1221,53332421550112),(1223,14899536007),(1225,50583642480660),(1227,572010485097603104),(1231,75319768064036),(1232,14610744602581732540482),(1233,56631426072617),(1234,8523726945),(1242,53332018831392),(1244,876624),(1246,563003285440167968),(1247,16912310332),(1249,140752589652176),(1251,8389484636),(1254,68725651234845),(1255,1148555359906676926),(1257,14899290247),(1258,140204713017532),(1266,12818202662),(1268,17046528094),(1269,15973802185),(1271,56629010014249),(1277,76170591758968490734878868),(1284,56627600588808),(1285,1144052852139499615),(1287,1459226207484157956),(1292,9371648620262064889941),(1294,7822068058931142991945),(1301,1044949476249747589),(1302,56628405936150),(1303,8523620369),(1305,7564070402610823307400),(1306,1040453570586132612),(1307,66498484090639526938181777),(1314,53331683303456),(1315,17114554566),(1316,1076486768202145926),(1322,563003286043754525),(1323,1148557009711120574),(1324,53332622778400),(1326,828750302903672965),(1329,46733271146525),(1330,1116979029250982008),(1332,56631426146377),(1336,101165808386183),(1337,1144037465621504206),(1339,135254226026646),(1342,76775866388575340004229286),(1347,120960574963845),(1351,68723033743380),(1354,6510329873),(1355,68725181423645),(1362,2072825),(1363,135254830178439),(1365,572025877857476637),(1368,119857573224594),(1373,8117414157133615906949),(1375,135254024773782),(1378,2097401),(1379,9150598491985956544632),(1380,117112082899092),(1381,140203236409551),(1382,67076786634805),(1386,16980287645),(1388,8523849831),(1389,15503794323),(1391,10133946418),(1397,9298059812248247607377),(1399,139654017433777),(1403,2150158272886700134584118252052486),(1404,60479649685552),(1405,252563948965760251819355848708),(1406,1008926177124515936),(1407,563003285440069692),(1410,53332622778385),(1411,563000534513369133),(1413,8265145769249046364316),(1414,92919471177861),(1427,1130538761300000918),(1431,563003286044188745),(1432,20771337597365468528672608820727742493),(1434,37480611392548597034950684),(1435,1013427026495864965),(1437,4138077076589425978151056727736452),(1438,8523669601),(1439,436895898468089885),(1440,97309530816520),(1441,56628070391816),(1442,436895898468065297),(1445,69825498677328),(1446,828750302433910919),(1448,436900847075696657),(1450,103907406004244),(1452,262463237744544753136515039236),(1454,68726724976693),(1456,1008923424519667808),(1457,1148557008704086178),(1458,7382630445),(1463,1148557008704340130),(1465,1117015861414002791),(1467,1153061709319610556),(1469,1153060609606656157),(1471,122608030015634),(1474,1067474072261771469),(1481,17047216301),(1484,1144000075715584033),(1485,122602056810525),(1488,69825901346857),(1489,9150648020036314529956),(1493,32988905840659),(1495,7181443145),(1497,990911779084845262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507515 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc33282b10fa5 0x44c1c984970a22 0x90e036824283db 0x2b4042831903d9) (w 0x5cc08980c90012 0x260be8709115e 0x50c31b83f913a9 0xfd41f783bc810b)) (q (w 0x93c12a805c83db 0x35419d83250cde 0x55c361829b0236 0x7a08dc60f001e) (w 0x49402f806b0a52 0x5f438481570532 0x23b414e4255832e 0x2b426f811b04aa))) (q (q (w 0x183c22c853b010a 0x125c0c6849b0a5a 0xc4c30d88af02ae 0x3408980090fba) (w 0xe4c0c540098f8a 0x1c241a880070012 0xc00f400982fa 0x207425487dc8237)) (q (w 0xbac056872509be 0xb5c0a182f905ee 0xd140cb8b408317 0x13400f818b0546) (w 0x55c08f805f00d6 0x65c14d404d801e 0x7c08481e10c1e 0x956089805f00d6)))) (q (q (q (w 0x2bbc33483a70535 0xe7430e869b0b1a 0x1ef42eb42638bd2 0xa6c0d9827f03be) (w 0x9643db800f04c6 0x4dc1f24263803e 0x16341238aef0e76 0x156c0d9805d0d36)) (q (w 0x65c14b821d03b6 0x3c006801f04c6 0xc12c839d0c3a 0xd241a2825904aa) (w 0x10b41ce804d01f2 0x13608987c502ae 0x13406a81c70315 0x1363e2800f073a))) (q (q (w 0x1a4c4e684e10d65 0x137c18180e301ba 0x3540568725045e 0x32416b814305f2) (w 0x9fc14d40dd8faa 0x1940cb87090f7a 0x55c0dc8b4303b6 0x1b3400f40e384b2)) (q (w 0x1f4c06e834501c6 0x1edc01e800f009a 0x1363e28157085a 0x16c24f866b1725) (w 0x1aac34a86230c1e 0xd3c099820d0342 0x44c007806b0d9a 0x13741a540dd82ae))))) (q (q (q (q (w 0x65c15a847b03ba 0x1f5414e829b01b2 0x38c120872481c7 0xa9406182730bf2) (w 0x6e434c83850556 0x1edc01e80dd003e 0x30e1868157085a 0x376384805f0a51)) (q (w 0xbc4116811f032e 0x44c007815701f2 0x8b406e811e81c7 0x25a06ec11302ae) (w 0x1c24034805d013e 0x7840ee81b304ca 0x156c1ce861d0226 0x3c0cb81ad063a))) (q (q (w 0xcbc4b88588812f 0x19640c781310ac2 0x11e448584c1015a 0x194308870908b2) (w 0x6b41068097059e 0x37406c82970ab6 0x1874002800f032e 0x1edc0718725073a)) (q (w 0x126a04bc157085a 0x1874089829b0c1e 0x30c3e98097073a 0x46c3e2804d02ae) (w 0x10b402680c30fa6 0x50204bc7c502ae 0x30e089861d073a 0x17c0358a09003d)))) (q (q (q (w 0xe0c34c82c881bb 0x1760cb80dd00ba 0x6e415282730535 0x1f4c02e81c1003e) (w 0x94c12882450186 0xc34089809710fe 0x1c0048157009a 0x137c1b9405d86a2)) (q (w 0xbdc0568725063a 0x17416b814305f2 0xd443e28009009a 0x1cc2004c007001e) (w 0xc0c157400f8ffa 0x1fda026c0d9001e 0xb5c026405d8ffa 0x2d0c12a87e6809b))) (q (q (w 0x1ac00f805f0ff6 0x2d0c18c87e6812f 0x7c02f8255012e 0x104c4b0409780d6) (w 0xae426f809704b2 0x149c00f804d001e 0x3e4034806b0a22 0x2b4538812713a6)) (q (w 0x44c00481810152 0x1e0ab8351000e 0x14e420980ab0e25 0x29c407c841f0a7a) (w 0x9640ab833d00d2 0x1bb403887128013 0x14f429c84130156 0x202c3e8404d84b2)))))) (q (q (q (q (q (w 0x64a026c04d09a2 0x240268097879a 0x25a004c1570cce 0x202c376404d82ae) (w 0x20741be87d0812f 0xb5c17c810b083e 0xac2e8802d1266 0x274c026809701fa)) (q (w 0x55c33380090a22 0x1c4c28987308013 0x2400f40978f86 0x5f440580968013) (w 0x852004c00902e6 0x230428b854308c2 0x5f408c861b0c82 0x283a055c16702e6))) (q (q (w 0x1f5c57f864f0046 0x1b043da86b905ae 0xcb42d5819301da 0x27344b9806900e2) (w 0x55c3dd872109b2 0x444234891e8187 0x22c419685390706 0x17c03480710872)) (q (w 0x1ec42a140dd8c36 0x30c06e80e39182 0x130432f82148187 0x1d52061c6410186) (w 0xbe41a282a3035a 0x2405580c301f2 0x2612c801f02ae 0x1262055c1570769)))) (q (q (q (w 0x464196846911a2 0x2ac20f83d702ce 0x1b402680770c36 0x202c38940c38012) (w 0x10c4598873081bb 0x19444c5854302e6 0x1bb43e8866709a2 0x324405816d0fe2)) (q (w 0x37412f825b02ae 0x1b403e804d0186 0x1c00f800900ee 0x3b4140829e8013) (w 0x67a036c19702ae 0x107c326864f0c5e 0xb5c17c85e1137e 0x55c00c85d1005a))) (q (q (w 0x1b419640c38c82 0x7840ef81b50186 0x274a036c01f00be 0x1ab2061c53d0a22) (w 0x30a06ec0f905f2 0xcf4034841f0f62 0x7840cb80dd00da 0x1c004805f003e)) (q (w 0x17e17b81aa8013 0x44c19680fd0075 0x234424b406d8222 0x30a08dc3910187) (w 0x107c08d82091096 0x1ec407e810101da 0x161c0368289024a 0x1b6004800702ae))))) (q (q (q (q (w 0x20e2061c16b0cad 0x3e4080841f1736 0x2cbc061411b800e 0x1b408d85110a7a) (w 0x1c07c8101083e 0xe744d187b88187 0x1f0c30d849f0706 0x2cbc28c82b48237)) (q (w 0x168401e81130236 0xcb423c85f508b2 0x36400388b7080e 0x40420f80ed01fa) (w 0x1ed208dc00701f2 0x20e407c841f0596 0x1c061811b0202 0x150a061c06d003e))) (q (q (w 0x46e0b3817d143a 0x6421c86d50add 0x42c08881130dc6 0x1f240ab811b023e) (w 0x44c06786e28237 0x5cc06e811f035e 0x46c2608215094a 0x7c0ab83510f6a)) (q (w 0x16c45d1411b8c82 0xb5c45d864f06c6 0x134430f81af0d5a 0x47c0888113065a) (w 0x150a098c11b02ae 0x59c0be81379182 0x46c26881310283 0x4c620387c28237)))) (q (q (q (w 0x2403680c30235 0x2d143824009800e 0x16ec04a406d8e42 0x14e4260865902aa) (w 0x47c027849f0a22 0x6b4460832d0226 0x18841f3860f035e 0x3c418386a30d4a)) (q (w 0x50c0ab80f902e6 0x1ba437b409585fe 0x1444061c53909a6 0x44c08f804f093e) (w 0x183c14081af065a 0x5fc15186a100da 0x230404a814302ae 0x1444061806c81e3))) (q (q (w 0x240568095003e 0x14a2061c0071182 0x1c4a08dc6f700ca 0x150c15a816f094e) (w 0x1b44dc811b09a6 0x127a0b7c8c1032e 0x183c2ce839d0186 0x17a434a829b006e)) (q (w 0xcb401e811302de 0x55c06c80fd01da 0x2542368143003e 0x1c30f8009015a) (w 0x59c59f811a8187 0xa8c078806d032e 0x7c0ab88c10186 0x2405680950286))))))) (q (q (q (q (q (q (w 0x24c390406d800e 0x30e4708439012b 0x2e62078c22d0d71 0x30c2a185390a36) (w 0xa040bf40c3800e 0x3d208dc15701da 0xc64400840b0b92 0x1ca4398851b134a)) (q (w 0x30c26184d30e42 0x8b406c803d000e 0x46c0a18337065a 0x5f40ab8009015a) (w 0x27403f40c380da 0x5f400280690642 0xd14445820c80ff 0x1ef42e8805f0062))) (q (q (w 0x1a8c116827f065a 0x5f406180f9060e 0xbfc0a1815700da 0x1b600480ad0236) (w 0x27607c81570d71 0x8b408f896f133d 0x1a8c0cb809d0226 0x55c08280f902e6)) (q (w 0x1c8a04ec143003e 0x1f4419e87b50aae 0x2b4036809d067a 0xa8a04ec0070012) (w 0x2741a0832d035e 0x2b408d814302ae 0xf7a04ec06d0012 0x30e0ab8101067a)))) (q (q (q (w 0x50c06185630fa1 0x27600480ad013a 0x3d638986dd0e61 0x5f40b98a2f0ded) (w 0x41626980928203 0x5cc0be80f50202 0x1c04e806d07ae 0x18d4042823080db)) (q (w 0xbfc061806d0c6e 0x55c00480ad0286 0x34a004c0070a62 0x454188854b1616) (w 0x258c31b80850d96 0x186c244815707d2 0x33c26d406d8026 0x9fc31e82d5023e))) (q (q (w 0xc741a287ef03d6 0x5cc06e817b0342 0x4c0ab80f905f2 0x44c586832c810b) (w 0x18b4196409d8222 0x27408f806b00ea 0x4c368409d82ae 0x127c30786c4819f)) (q (w 0xcbc0d081ef00b6 0x16e30d87550cd6 0x35414c83390381 0x44c035805b019e) (w 0x27407e80ed065a 0x16e00981570d12 0x4da04ec01306a9 0x20404e40cf82ce))))) (q (q (q (q (w 0x107c02d817d019e 0x122403680ad010a 0x16e00380090a62 0x1292036c1310f69) (w 0x3e417c8173059a 0x14c40ab8687042a 0x44c37c40858982 0x50c0ab817b065a)) (q (w 0x190c4a0409d8236 0x1c9a067c7d1134a 0x146c18c886f0006 0x50c06784d30e62) (w 0x1ed426987208007 0xf5c3368002819f 0x14c4244808502ae 0xc04240d38c3e))) (q (q (w 0x5cc30f85310912 0x5ec26d87008007 0x90c19640f582ae 0xc07ac0f501fa) (w 0x2140a1811b01a6 0x14c4244861f02ae 0x50c0ab80f48007 0xc0a040858236)) (q (w 0x3e407140d3810a 0xd14099807e81c7 0x50c0ab80e304de 0x46c07e832d01f2) (w 0xc04280d3013a 0x21600986cc80ff 0x2760ab8141069d 0x16d40368b990435)))) (q (q (q (w 0x1934327862f0b66 0x354117888f103a 0x69c06e809d05ae 0x4c24480c9010a) (w 0x187c29886870006 0x4c25d807f015a 0xe003800900b6 0x127c20a8b7f1675)) (q (w 0x6b4307827f009e 0x1a9418380f1023e 0x41439680f901ba 0x1eac089853102ae) (w 0x30c3e683370236 0x41439640098fee 0x30c3e6800902e6 0x2600180070fee))) (q (q (w 0xd3c1a4827f0ce9 0x55c0b980dd0482 0x30c08287cc80b7 0x14c4343805b0e5a) (w 0x3b435b405b8fee 0x1c004805a80db 0xcf40c940098006 0x1cb426c881c80b7)) (q (w 0xb5c0a180ad05f2 0xc00380090fee 0x44408987aa8013 0x199c33c850080ff) (w 0x14fa042c15702fa 0x144446082150f62 0xcb4089812713a6 0x55c1da83d70cce)))))) (q (q (q (q (q (w 0x9fc16a409d80b6 0x230410a853e81a7 0x95c362820c81bb 0x2ac430780d300aa) (w 0x263c09d84970bb6 0x14441cc8aa700b2 0x82430b859701ba 0x55c1da8aa50442)) (q (w 0xd0c0b3805b010a 0x18c19681130662 0x2a9404e86550676 0xe7c2114055810a) (w 0x15b42df83c7082a 0xf5c2f1860d052a 0x17c24383370676 0x2a9432a8055000a))) (q (q (w 0x14c40ab80090442 0x292433b4009800e 0xec2f286090846 0x3f4002861b02ae) (w 0xd6c17b875b063a 0x274c19d81268077 0x181c234835d0ce2 0xec03f881b092e)) (q (w 0xbdc18e861b02ae 0x95a01dc35b0eb6 0x19a409380390092 0x2d4201cc3390676) (w 0x1560be870f09b2 0x49a02dc249069a 0x212c00b804f063e 0x19bc303818d1246)))) (q (q (q (w 0x1fc1e4803900b6 0x2b406a861b02ae 0xbdc18e872d0286 0xd6c11a85110eb6) (w 0xbac17c8139026a 0x1d8a027c03b0a56 0x49401580770d86 0x95a02dc0fd000a)) (q (w 0x28c10f83390cd2 0x1c408c81cd0d7e 0x3540ab80750056 0x3f400282f7063a) (w 0xac02a81288057 0x14b402780fd00b6 0x186c0ab803b0a22 0xbe43968143015a))) (q (q (w 0x932015c35b0eb6 0x55c094833b04f6 0xac2ea82f7063a 0x3f41ad875b01aa) (w 0x193c2d883fe8077 0xb4013850908aa 0xec038804d00ee 0x2b426c82d70a62)) (q (w 0xbe439682350286 0x932016c00506b6 0xf2408480390c0e 0x4e409a802d00fe) (w 0xbe40ab852b046a 0x175417b831d05d6 0xd6c3ad80d50056 0x182419d85e2805b))))) (q (q (q (q (w 0xb428286770ce6 0x186c0ab802b0baa 0x1d6c17b831d01aa 0xc004800706b6) (w 0xb6165872c8057 0x130426886370159 0x1efc14484948073 0x2ac0ab85110e5a)) (q (w 0xac06187cd0072 0x241ad8003000e 0x5f45a6403b8226 0x2ac016803a809b) (w 0xac06187cd0072 0xc004835b000e 0xec19b83c88077 0x241ad875b046a))) (q (q (w 0x55c015806d0006 0x1eac01681a48077 0x2ac0ab806d0076 0x30c3e68039066e) (w 0x241ad80070056 0x41c3e640038006 0x26035801e800f 0x1892015c2bd0b2d)) (q (w 0xac3e1802d8cfa 0x1eda015c617057a 0xaf401585971016 0xb2015c2bd1222) (w 0x1945a1402d857a 0x1f9c2cc801f12c2 0xaf4110802d0e26 0xcb201cc02b0c2e)))) (q (q (q (w 0x88425f8933009a 0x1cca01dc17d057a 0xb4398803b14ba 0xac1d08617057a) (w 0xc54b803902fa 0x2e420c80a68057 0x5f40fd826d03fe 0xc2c1a2402d80e2)) (q (w 0x2e420c858f014e 0x19f43ee40398162 0x202c015403b8d0a 0x15648887d2809f) (w 0x166400f405b8442 0x16c56c802a80bf 0x1f92015c2bd009e 0x2a941e78221167a))) (q (q (w 0x184c3fc404f8056 0xac55282bd009e 0xc453805e8057 0xaf430987e50ff2) (w 0x1f02027c221154a 0x202c3e2405b820e 0xac02786851102 0x13a015c2bd108e)) (q (w 0x8443cc405f95b2 0x154405804e80c7 0x15615e822100be 0x1cca02fc2e30de9) (w 0x19623083b9095e 0x144446084d90a7d 0x13442587311732 0x1bb453b85a903b2)))))))) (q (q (q (q (q (q (q (w 0xec02782090e66 0x18fc03280af158a 0x88430980550c2e 0x142a01dc02b057a) (w 0x4a456481730b7a 0x190407f83d9150e 0x1942308911009e 0x184c02a86170c7e)) (q (w 0xec110802b057a 0xee3fe80968057 0x13e01d8aeb0a81 0x156329833b0cb1) (w 0x1960b388c10a81 0x6e434c81611011 0x157c2b281f3003e 0x146c04b406b80aa))) (q (q (w 0x194035806d9416 0x1ae54787da80cb 0x15940f989ef003d 0xc6403580550abe) (w 0x60403288af0fba 0x1f9a02ac00301b2 0x1c2c3e987b908ca 0x263c24b838300aa)) (q (w 0x16a4142881b0276 0x49c0c08125009a 0x1ee202ac4830226 0x14fa032c70b160a) (w 0x22fc26b80779182 0x32418c89a510d2 0x8cc2a881f90aa2 0x1f0a042c00304ea)))) (q (q (q (w 0x85c0428713160a 0xc3cc883f13d2 0x1444142803b00ca 0xec18984b08077) (w 0x49c0b3804d0b52 0x120c089812501b2 0x364035403b80aa 0x6044578003024a)) (q (w 0x2062032c113024e 0x19ec57e83e1170a 0x1f72042c3130a5a 0x1f4c03280850306) (w 0x44c0938181050a 0x13403b40658a22 0x194288812702ce 0x19401d81130982))) (q (q (w 0x13e036804e8077 0x4627e84eb0021 0x44027806b115d 0xec40d839900aa) (w 0x59c02685a90006 0x49406c81270302 0xcb2008c1070226 0xfb4005403b95b6)) (q (w 0x5340bb80b90966 0x21c19a833f02aa 0x5cc2168a648017 0x8405e404f8056) (w 0x14ac296854a8043 0x1964c0865880ab 0x14ea028c0510b1d 0x186c1594015802a))))) (q (q (q (q (w 0x21608182c280db 0xeda04bc6190885 0x1a3c225409d8c36 0x29e29681c88147) (w 0x1412055c635058d 0x1401640ad8026 0x2c618e8148805b 0x1b9205ec59106bd)) (q (w 0xbd407c40c38192 0x356135801e81a7 0x7a06ec267003d 0x164c00f40e384de) (w 0x3c62cd801e81db 0x7a07ac595003d 0x1ec00f40f983ca 0x206040801e80f7))) (q (q (w 0x7a03ac075003d 0x70c00f406f80de 0x4060e2801e81fb 0x7a081c1a3003d) (w 0x1e400f41058352 0x4260f8801e80f3 0x7a08ac1ef003d 0x7440e5401f83ea)) (q (w 0x46e0e881b08233 0x1d5a041c1d10105 0x56c1878161062a 0x9d44f788d507d6) (w 0x2041df41318372 0x4d602587508267 0xf1c3ad82fd0f7d 0x149406b413787a2)))) (q (q (q (w 0x4e607180b881af 0x2d209dc5c5040d 0x46a024c0b90092 0xffc11380318062) (w 0x1d459b40b58ada 0x17bc1b084968283 0x21bc330810b0a22 0x50e2e18319102e)) (q (w 0x1aa2008c0090021 0x28ac196414981ce 0x156c1d884170a2a 0xe4430e89eb0b22) (w 0x55e56d865d029b 0xdbc0fd811b0ad9 0x7ec05241198232 0xef42b684490236))) (q (q (w 0xa0a052c1ed06de 0x13b4242411b825e 0x1bc196412f9596 0x19ec18d406f80f2) (w 0xdfc407831280f3 0x2d8403c88fb13f6 0x273a03cc461050a 0x268c2e085f713ca)) (q (w 0x236a0b7c1b91242 0x416076855b020a 0x174c1a187690229 0x4940938615006a) (w 0x123c1c6884b091a 0x11a4303861b0096 0x1f14072806a806b 0x532035c0030e4a)))))) (q (q (q (q (q (w 0x29cc242414d95b6 0x1184025801082ef 0x5ee09d86ce8023 0xb20bfc07b023d) (w 0x6ec44d402d8112 0x20fa044c7d30006 0xf12011c0250046 0x1fac2d9827710c6)) (q (w 0x2ddc2958afc804b 0x1d345b180970156 0x66c22b883e8307 0x27bc1f580c38186) (w 0x43408782750372 0x14ac0a788188317 0x53e17780ab0aea 0x63603683330a95))) (q (q (w 0x2c20c7c8430d89 0x2b42a58451005a 0x4c15082f30666 0xa840c6402d8a4e) (w 0xa8404e854a8163 0x229c3f2409d8666 0x1d4196418d8ff2 0x8a40fb40758012)) (q (w 0x2ebc3dd41938446 0x5fe06c817e833f 0x10606f84750081 0xc24481801d1211) (w 0xb04087810d0343 0x1b4c0208799107e 0x150c4c5857b09a6 0x68e21c82750192)))) (q (q (q (w 0x1045b285c50789 0x1b5411b84c3099e 0x10e4064815b061e 0x69e3cc80df0526) (w 0x1b4c0d4c5c5064d 0x5640ae80010a72 0x1e640d388170086 0x21620d3c4390192)) (q (w 0xc540fc41ab8426 0x68436941ad861e 0x10445e41a18986 0x6a436989030342) (w 0x57408685390986 0x6b440b804302b2 0x68c0b581a70356 0x2cba0acc4390192))) (q (q (w 0x576268843906d2 0x7422d8047075d 0x8c41f847d08f6 0x1c7a023c0c901ce) (w 0x4ee534813b0c8e 0x2dc047809f0a95 0x1d541a440498092 0x4d4180817301aa)) (q (w 0x56204fc67b0096 0x4220d0c7250e52 0x4c05541098366 0x69c2968168834f) (w 0x186c0d08a6305ae 0x18d433d80030096 0x1ad20b4c013013e 0x17d416c82df0b8e))))) (q (q (q (q (w 0x22940b58a63028e 0x1edc3dd8721019e 0x27c00180c902d2 0x5ac0d141478026) (w 0x1f4c3ef87b90e4e 0xc009809f028e 0x1f940ac87c0828f 0xc0a387db0fda)) (q (w 0x43c0de8808828f 0x6740bd4169870e 0x8043cc80df018a 0x15c357417b84ea) (w 0x17ac323823b0b8a 0x38c384843d0f5e 0x5ec16d82e104b2 0x12d202bc1910faa))) (q (q (w 0x22435780c50276 0xb6c02b8345061a 0x1f540bd82d705c2 0x324025819102ba) (w 0x574457800302d2 0x86202bc003152e 0xd1412c80d501ba 0x1b5404388708113)) (q (w 0x42c0888817065a 0x38c03d822d023e 0x34c0b980cd0e0a 0x12c3db872109a2) (w 0x1f4a09dc003152e 0x51c09d805702ba 0x19fc05840578006 0x69a02bc0570163)))) (q (q (q (w 0x1c8c0b58a590a22 0x1ed43e28749013e 0x17044e7413b80ae 0x35406e8af91156) (w 0x20fa0a3c34504b2 0x8c484801d0036 0x6cc03a81148037 0x8407488d50176)) (q (w 0xce44488799032e 0x1aba00ec04b05ae 0x6ec34680e9056e 0x205c44d820f021a) (w 0x11da05dc30d0eaa 0xd140a380e30a22 0x5cc0b4801d0176 0x1e5c3e48749027e))) (q (q (w 0x6c09d87cf0096 0x15c3da87c70f8a 0x1c8c10a8682803b 0x15120a3c7cf0f2e) (w 0x4d40b480dd0176 0x51c09f8173003a 0x12c09d87cf0036 0x1f143cb87c90e92)) (q (w 0xc02b87c70f6a 0x5cc441401d813a 0x24bc191836680af 0x4d62178a448177) (w 0xcb209dc45d1599 0x5cc05d41478222 0x7a0b4c04b0102 0x234c33780dd049e))))))) (q (q (q (q (q (q (w 0x4c33d86350522 0xd4265884a81bb 0x14441e183c106ee 0x8542a1853d084e) (w 0x3c430d80dd0026 0xd600e80810096 0x38c01c802f0659 0x1ec414381290646)) (q (w 0x374035803502ce 0x12c040861b02d2 0x76058801d01e2 0xbbc0368b7b0a95) (w 0xd6009867b0c6a 0xbbc0368b770a95 0x231201cc0130cf6 0x74001406b81c6))) (q (q (w 0xb645d5868c803b 0x117c26388450d9e 0x106a06ec16b026a 0x14c2c28589073a) (w 0x5ee03d88e682d3 0x3d409983770075 0x68641181010722 0x291c053885b0a95)) (q (w 0x6a61c880f50102 0x49a0c1c67b0305 0x3e445586770922 0xbb4025834501aa) (w 0x18642c2858301fa 0x17042d640f982e6 0x19ec5b180bf068e 0x6c21c8afa817f)))) (q (q (q (w 0x56c0d140fd8192 0x6be13a82a91136 0x1c120d8c0ed0039 0x1c84067832909c6) (w 0x2fe14880be8377 0x85438880e302f5 0x5a40d183b302da 0x156c182819f0872)) (q (w 0x12c05f81b10c32 0x141a05fc013003a 0x2dbc5bb852b0ae6 0x25c0098b630156) (w 0x2ae00e80978cf6 0x2d8c025809f0375 0x4c05f87c10cf6 0x40c084409f803a))) (q (q (w 0xc343aa889b01aa 0x3560ae809e817f 0xbb4044806b1181 0x12c30c80f90baa) (w 0x2fc076855b02e6 0x1c34268804b01da 0x4c04f864101aa 0x1572044c275003a)) (q (w 0xbb41a2806b04b2 0x12c07c85c10baa 0x2fc076855b02e6 0x2a5c392804b01da) (w 0x2243db81830fb6 0x740d4801d0026 0x19fc0d4802c8113 0x22600e8089013f))))) (q (q (q (q (w 0xdc1fa85dd0545 0x3b416485690ad6 0x22401bc8430ab6 0xfd42bf40bf803a) (w 0xb242b4856b071e 0x2fc1c880f50ab6 0x1ba044c01d0112 0x16fc0c781930502)) (q (w 0xb242b4856b07ea 0x1be07a88430ab6 0x1b04363836b0941 0x102426280bf8d9e) (w 0x10e40b683b3026a 0x10e405f40d58036 0x47c028806a817f 0x20fc44880d905ae))) (q (q (w 0x239c0298115032e 0x38c03d80bf0802 0x35426284d50e0e 0x1f242b881730766) (w 0x2ac3e7804b0f2e 0x1ed43e2801b0872 0x146044801d0352 0x10e402882150765)) (q (w 0x2ac3e281a90f6a 0x72028c089003a 0x1460288053813e 0x1bc02880370039) (w 0x14c00e80510156 0xe0c5938670803b 0x28b42ef830d0216 0x80a01bc61b13de)))) (q (q (q (w 0x5640ad81351316 0x17041ed8921008a 0xc342968a570a96 0x27bc51680370b4a) (w 0x32430d86410372 0x1c9a01bc67b00da 0x69c288894b006a 0x20fa01bc01d006e)) (q (w 0x1b4c42280010332 0x4d44da898b0a7a 0xc3c18a815b02c2 0x6e44f78a2d0b4a) (w 0x11613a81b70192 0x2cc036840d1021 0x44419680870016 0x1f443b865b0176))) (q (q (w 0x109c385817301a6 0xecc06687270f72 0x1f942688a9702ba 0x2e00e8037008a) (w 0x125c303838302dd 0x18e201bc61b0932 0x6dc18a872505ae 0x1e6c3ed80350072)) (q (w 0x1f4c4f782750faa 0x1f4c3ea818a808b 0x2c3e98a2d008a 0x42c01b400b803a) (w 0x2c40054037945a 0x1161b782fa8017 0x9e2028c171146d 0x11d42d74053818a)))))) (q (q (q (q (q (w 0x1be13a87990516 0x11ac39d839d0659 0x54c02840878a96 0x2a028c3cb011e) (w 0x10e41a94089812e 0x20f41d989b50336 0x134c0b5883f08fa 0x27e13a81b701ca)) (q (w 0x1442a5863b010d 0x43434686cf0802 0x1e3440b82bf110a 0xb5c0d581ad03f2) (w 0x130426184cf00de 0x5b41d9823f0e22 0x11c0d18439035e 0x1fb413a81b70192))) (q (q (w 0x14604f872f02e6 0x24417d83ed1021 0x2b42a5837101ee 0xe4456d8a47014e) (w 0x1cbc0b980510f82 0x2c00e809f0112 0x10bc21b874280a3 0x3240db815d0766)) (q (w 0x20f44e3857d04ea 0x74028808789a2 0x1abc0c4885680a3 0x1e64029800108e2) (w 0x61c09d868c80a7 0x14c16d86450d5e 0x97418a823880a7 0x22613a81b50476)))) (q (q (q (w 0x20f434682bb0d5d 0x6dc04480530192 0x9d41f5857d0192 0x1f540c187db00a7) (w 0x2c2b880510123 0x11bc1d44051803a 0x1b3c0c283d3058a 0x1a2c34686930dce)) (q (w 0x6ac0fc8821021a 0x6bc1d9806f0986 0x3242b88baf0872 0x27c13a81b70afa) (w 0x364130406f8112 0xef432d828506c6 0x112404783910166 0x1c443e0817300fa))) (q (q (w 0x2a5403780970e5e 0x144400e800b013e 0x14b4295854b07b6 0x24400e808700a2) (w 0x14600e800b0ae2 0x19fc0c080610059 0xc028800b005b 0xc3c18a86ae8017)) (q (w 0x19fc030405184fa 0x5ac5bd872280c3 0x2c33d863514b2 0x20c416b8038810f) (w 0xc43b80d90f32 0x1cc196409182fa 0x24408881130922 0x1ed403e84490776))))) (q (q (q (q (w 0x1f1454a8707010e 0x154288800b0cf6 0x32c0704073834e 0x25c01c408784ea) (w 0x840e988d48073 0x191c37787991122 0x10e457c85ed0b82 0x211420188b08123)) (q (w 0x20fc15b864703ae 0x131413a83eb0f32 0x1b0434040ab89aa 0x43446a805103aa) (w 0x156c04880ab01d2 0xfac0db801b01ba 0xecc26a808904ea 0x1ed409887c70872))) (q (q (w 0x2b200dc7970f92 0x14601b87c7017a 0x1f1a044c18b1459 0x1c1c2248089008a) (w 0x1442888055152a 0x1f1430d87c90036 0xc00e80730f9e 0x434061401b8016)) (q (w 0x6dc4f78a2d0372 0x1754446404584ea 0x208c2c8855b072a 0x14630d836f13d6) (w 0x149c01b802d0f8d 0xc00e800b0036 0x6e13a83ea8017 0xcb200ec01305dd)))) (q (q (q (w 0x16401bc1110a92 0x2c230861b0932 0x4c33d814e80ab 0x1ce07f832c80b3) (w 0x51a048c0af0252 0x242042c5a9010a 0x2460b387b100f6 0x154288800b14b2)) (q (w 0x2ac5b08ac88157 0x1184008804b010a 0x14ac2a585270016 0x2eca042c0550a5a) (w 0x118421c85390982 0x1444295852d0016 0x5c24d40ab80aa 0x203c03c80690296))) (q (q (w 0x3ec5b086fb02fa 0x2b24241870901fe 0x187c02c8379089a 0x152c1d084610c36) (w 0x214005852d0a56 0x5e02a85270156 0x14441ac8a550e41 0x154296852b0a96)) (q (w 0x16a034c00b002e 0x1660058059002e 0x2c02c810700d1 0x5ac20e872080b3) (w 0x14ac2a5801708c2 0x16e00580550a5a 0x2cc090808b04d1 0x11241de83930922))))))))) (q (q (q (q (q (q (q (w 0xdb411e87b100fa 0x14ac2a5800b00b6 0x1640b380550a5a 0x5c08387b680b3) (w 0x15429380590016 0x1f440ac87e68017 0x1fc40d187d080ab 0x4b202cc0d10016)) (q (w 0x26c0b281630182 0x26f43e8405b861a 0x16421c80d10016 0x1a650c87d080b3) (w 0x10e4068800b0a86 0x3ac07b86ec80f3 0x444075811a810b 0x234196820d08d2))) (q (q (w 0x2dc05c878d0142 0x12607183010092 0x22e00588950f85 0x236005851b0f85) (w 0x38c035805b016d 0x1f04212804b0602 0x1a74046853d09a2 0x23044c3807b02e2)) (q (w 0x1eec298844f0116 0x4fc00587c3132e 0x134402487c080b7 0x5c4046853d0982) (w 0x22c21388c100f6 0x126009805b07a2 0x16e39080cf0125 0x1643da87c30092)))) (q (q (q (w 0x4e2024c00b0192 0x230403d808f02e2 0x1640468541084e 0x16603c80498092) (w 0x1ed43e182e70e41 0x126005804900b2 0x16641f8b350f31 0x1e629a853306d1)) (q (w 0x56440b810d01f9 0x47c042803d035e 0x1e340358733061a 0x59c0b6871300f6) (w 0xc04260804b0fe2 0x14e400584d10ff2 0x9c2035c0790872 0x85c17440798632))) (q (q (w 0x1aec0208799107e 0xc5c11d86648083 0x4340a48058810b 0x8ec2e681e90086) (w 0x15444d283190816 0x1062a880410da6 0x14dc29984d113d2 0x1ac064813f0016)) (q (w 0x10c57b408b8092 0x101c18c805910d2 0x21404dc433011f 0x4fc28d85390aa2) (w 0x2ebc03584a70192 0x23a035c0490116 0x133c2a8808500f2 0x1f0c3dd813f0a66))))) (q (q (q (q (w 0x10bc04740798016 0x1f0c3dd813f086e 0x154404285390016 0x1ac3e18079011a) (w 0x1ae024800b0192 0x164383810b02fd 0x59c3fe816d0816 0x12c04285510f92)) (q (w 0x1f4409f80490a36 0x2e62035c00b00d6 0x1ac28d80798016 0x1ca4020408b8092) (w 0x51429b8533083e 0x1ac03c80c9019e 0x10a404d40418092 0x154404285390e42))) (q (q (w 0x2c04589e9007e 0x1ac03c80410192 0x124035850d0092 0x10602d87c2807f) (w 0xfdc112803100c9 0xc632c81550c0a 0xa34147819905d1 0x67c03780548093)) (q (w 0x133c268800b007e 0x11d4214849280ab 0x26942128059011e 0x16e2db84cf09a2) (w 0x3240cf8055027e 0x26c1d94055807e 0x1042032c4a7084a 0x1724047405580aa)))) (q (q (q (w 0x133c035c9a5084a 0x1eec00587c30b6e 0x1aa037c0c9027e 0x16dc09f83b3086e) (w 0x1eec00587c300de 0x15601f80550192 0x1a4269872900b5 0x15401f80c90016)) (q (w 0x1ae04f873080b7 0x2ebc2db809300c9 0x324005805b00d6 0x1540208055007e) (w 0xa1419640418016 0x15a202ac46101de 0x209c0a7405b81da 0x14942e740658fee))) (q (q (w 0x172c38b406b8a42 0x2a1c008826880df 0x1e63e68461090a 0x7c08f810114c9) (w 0x1e3403d80e300fe 0x2dcc3f1401f82e6 0x134c39684050fee 0x1f6426087f500f2)) (q (w 0x7c517870e810b 0x10143fb808501da 0x134c39687770602 0x1f6426087f500f2) (w 0x1f8c4538064803f 0x11842428a8700aa 0x4c3fa84c10f9a 0x14446897880ab)))))) (q (q (q (q (q (w 0xf40008048800b 0x81415f8005065a 0x134c0648469027a 0x187418c82750a36) (w 0x1635d88a70fc6 0xe7412580f30d35 0xc645328117023a 0x229c3f1855b0c3a)) (q (w 0x134c39684050fee 0x1f6402a84c10fea 0x141694049803e 0x10041cb86d30d2e) (w 0xb442dd86eb0a96 0xe8402481510062 0xc0423687e90192 0x1f8c2ad861d02e6))) (q (q (w 0x1cb420287f7114e 0x13043fa805509a6 0x1c3a002c7d9003e 0x2994517807f009a) (w 0xc6269872d01ee 0x554094802700fd 0x1efc00280310246 0x1fdc45387e3029a)) (q (w 0x1fd418084c1080a 0x154269872d02e6 0x1d2002c7d9003e 0x1ddc09481230222) (w 0x1f34428872c803f 0x1f6400284d109b2 0x50413440058982 0x2409340278022)))) (q (q (q (w 0x1cb407b8a6500fe 0x7c01387cd09be 0x2a43fa81810eee 0x122c3fa4009800a) (w 0x118424280050152 0x1fd426084df0f9a 0x1cb200fc0050152 0x1fda018c01f0956)) (q (w 0x2743f18049914e 0x172026c009000a 0x134056802d0a22 0x1405487f50a46) (w 0x7c3968a6501ee 0x143c33f804880ab 0x240c087e3009a 0x136002801f0e5a))) (q (q (w 0x2b406b83f10169 0x55455d81cf07ee 0xc400480a90982 0x134016814d0ab6) (w 0x1540c0801f0e5a 0x344084031800a 0x11442ff83f10106 0xcd44e18179121e)) (q (w 0x48409185770062 0x187402a80090302 0x134016814d0982 0x2b7c002801f0e5a) (w 0xb43fb831904ea 0x160158005009a 0x2624e85770a95 0x2d8a006c0131469))))) (q (q (q (q (w 0x4c063401f8026 0x13600981e28063 0x1f32009c0131095 0xb643ac4055952e) (w 0x298c14781e705be 0xb2a02ec27501ca 0x1efc3ec872d000a 0x1e6077807480cb)) (q (w 0x20e28d80050a7d 0x2e4094802f00fd 0x1c3c0be80e30512 0xbe0408427087e) (w 0x152c1b7873d0db5 0x6a403680f1003a 0xbc04187f7104e 0x1cb43bb808102d6))) (q (q (w 0x7632080650fb2 0x1fdc13a8b550071 0x39423687e3114e 0x1cb4032801d000e) (w 0x760328157000f 0xbec1f783ed0aa5 0x7c523877f0dae 0x743fb8827014e)) (q (w 0x19432080070722 0x1cb40838054800f 0x291c028877e803b 0x1fd200fc14d014e) (w 0x1e0328007003a 0x246200ec52d026d 0x2a43fa8005013a 0xbc0168918805f)))) (q (q (q (w 0x1405487f505c6 0x1fda017c72d000e 0x6043fa80611556 0xbc01487cd0152) (w 0x2d2a003c72d000e 0x1f643df8439000a 0x3ac03a40298fee 0x15a017c1270246)) (q (w 0xbc088807f00ea 0xe600381730eee 0xd600380350fe9 0x2cbc2a1815f13dd) (w 0xd63e680350872 0x11843ca887b00fd 0x1c0b9861b01f6 0x1f640028039006a))) (q (q (w 0xa601487bf0fc6 0xd63fb88a70071 0x182c05281191059 0x4c0d281ed0936) (w 0x13c0758a65023a 0x5cc37880390c36 0x74189877f000e 0xa41d087e3006a)) (q (w 0x13c35e8120809f 0x1c0dc817304ca 0x28ca027c7e30072 0x13c387807d009a) (w 0x74189877f06de 0xa401a83a1000e 0x1f8c01c86fd0fc6 0x43c086868c803b))))))) (q (q (q (q (q (q (w 0x7404e80488053 0x12201ac7e30072 0x5d43f1803900c2 0x76003801d006a) (w 0x7201ac2bb0131 0x2d641524049812e 0xa3c23c819b08ba 0x13615d8275160e)) (q (w 0x39c06f8b591135 0x9d458382bb009a 0x1f343f487a9000a 0xd5a026c7f50072) (w 0x11e4147819b0052 0x312027c6af04ea 0x2c1c357804f036e 0x134187831504ea))) (q (q (w 0xe43f487a9000a 0x1fda026c7f50f9a 0x11843fa880b025e 0x1f6400e8ad501f6) (w 0x1243fb404f800e 0x1402784f5009a 0x7f2002c7d90f7e 0x12613a83970a4a)) (q (w 0x1e34038833500ad 0x153c2a685ff08a2 0x2b1c3fe8511015a 0x1fd43fb83190092) (w 0x5d400e80a9005a 0x7a002c007000a 0xe400e80050722 0x1ac278854a800b)))) (q (q (q (w 0xac00240078a4a 0x16c42ad805a800b 0x3bc039401d832e 0x1402087d0803f) (w 0xb605487ec8057 0x18a01cc0a90f9d 0x264c422404988c2 0x6fc49585c900de)) (q (w 0x1f9a026c2b70d6a 0x2c3fc404f8016 0x1402087c680a3 0x2d741f182ba80ab) (w 0x18600587dc80b7 0x1544251851f00b5 0x10c354405b85b6 0xe43e240639136))) (q (q (w 0x2c05487dc80cb 0x2a43db406b80a2 0x1be01687d480db 0x1cc2038c00b0f85) (w 0x15c402940738016 0x2b4290800680fb 0x28c235407f820a 0x1d402b832c8107)) (q (w 0xbe01781110226 0xba02bc0190051 0x1ccc091402f8096 0x12c0c080270282) (w 0x36c115819c804f 0x3241718a8f07f6 0x133401a407584ea 0x147c02180df01ce))))) (q (q (q (q (w 0x64418c804d0a3a 0x1c34394800f0e46 0x79c0c08075005e 0x324320862b0bf6) (w 0x3e00282750016 0xb7c02185791135 0x1cbc531831905b2 0xe40548181005e)) (q (w 0x156c03f800f005a 0x2c076861d0342 0x1243e3400f800a 0x18ac39382e311fe) (w 0x2a40c087e5005e 0xbc039400f801e 0x1f440358a970302 0x2c007804f00fe))) (q (q (w 0xc4297400f800a 0x44056832d157e 0xc630e810508c2 0x1340df80430001) (w 0x6440f387fd0632 0x1f54064862b0bf6 0x642f8805c8003 0x15ac1b1838108f6)) (q (w 0x39441f81971132 0x29f411780628033 0x226c40b81b3021a 0x1f6c00c80470632) (w 0x65401887c50002 0x18740d0855b0f6e 0x1f543e9800b01da 0x324002800f00c2)))) (q (q (q (w 0x48c03c81268003 0x4cc1ba803a801f 0x6607a83910ace 0x8614580210519) (w 0x5f4071803308e5 0x2afc389873300f6 0x121426085750876 0x5c30e801f11f6)) (q (w 0x15c400084610022 0x742f94017800a 0x426c82e300be 0x1c400b80510ae2) (w 0x5cc0174017800a 0x1cc0838016803b 0x34200bc005003a 0x7439080110122))) (q (q (w 0x12c00b85710002 0x235c04a40198032 0x4400f813f0aae 0x5c2b8800108c2) (w 0xfa00bc1070032 0x5c2b880010342 0x50c0004017800a 0x42c42787268003)) (q (w 0x146c3e382a71296 0x2040a181070632 0x6600b82750096 0x59c24284c100ed) (w 0x42c092800f00f6 0x9d418c851b054e 0x4400f804b08c2 0x3e00c8005007e)))))) (q (q (q (q (q (w 0x17d401183dd0415 0x22942a1851908fa 0x1f44034894b01ca 0x2c3f887e704ea) (w 0x41c0028073002e 0x2c007801d1732 0x13044544017800a 0x4400f8461090a)) (q (w 0x1c4008801d0122 0x140258017007e 0x2a4397400f801e 0x2a5c03940118e4a) (w 0x184013801d0fa2 0x2c007800100d6 0x2c0a64001800a 0x3ec231400f800a))) (q (q (w 0x18cc16c812a802f 0xa9c043810d0b3e 0x32413a8319036e 0x229c3e940198002) (w 0x76000800500c2 0x44c24b85111741 0x19a011c0010726 0x11408681990afa)) (q (w 0x8c3e88a2d0372 0x125c28889e9007a 0x2c00083930226 0x196a011c3a1000a) (w 0x1c9c02c817301b2 0x6421285b71016 0x7408380230fce 0x44c24b851113d2)))) (q (q (q (w 0x1400580010726 0x9e00c87268047 0x6e40cc85a71121 0x2c0a187f1008a) (w 0x267a017c0050002 0x3ac0fc81210426 0x1bc42cf832d1122 0x10c085810d02e6)) (q (w 0xc642db840b0e4e 0x146c212880b0032 0x8c01787e70fbe 0x400580c9003a) (w 0x20a011c00f000a 0x242aa80130bfa 0x203424b86f1093a 0x1c9c40b85110216))) (q (q (w 0x1f7c00c83190ffa 0x2c0c681810286 0x8c0548001000a 0x1fc404487e68013) (w 0x4005818d0012 0x3c01180a9000a 0x445380548013 0x50c013400f8012)) (q (w 0x74007819f15aa 0x2c004818d0152 0x152a007c0050002 0xf6c47c87c7002e) (w 0x2d7425b84c10992 0x43424b80251142 0x144428f851d0216 0x22bc3938817003a))))) (q (q (q (q (w 0xc6440587fd036e 0x3240a187df0032 0x400d85b704ea 0x1aa007c00f0c56) (w 0x5840ad801b14b2 0x2c3e187f1008a 0x44f78009000a 0x2c00787e7145a)) (q (w 0x189a007c0050002 0x7c30e8abf02ee 0x140058461050a 0xa1401b8013801e) (w 0x5e298800f08c2 0x4200dc5490e65 0x152c27880190656 0x189c0098521005a))) (q (q (w 0x3c230861d157e 0x65400b800500d6 0x4e00b800500d6 0x189a003c577000d) (w 0xdc009800f12aa 0x4e0078461050a 0x6c30e80070c4d 0x14005801300c2)) (q (w 0x82003c017001e 0x16440b810d074a 0xc640db880b084a 0x42db82750032) (w 0x2401580410f92 0x4e00380050016 0x1a4431885c91341 0x144429286630cca)))) (q (q (q (w 0xe5c00a40178192 0x3424b84990bfe 0x42c0148577002e 0x6418c8011102e) (w 0x3c30e80c90fb6 0x4c032857d00d6 0x360028001000e 0x199431885c90869)) (q (w 0x406485510cc6 0x14741c583aa8023 0xc2436480110a3e 0x6dc40b810d0052) (w 0x324006806d0632 0x9d400785710012 0x4c032857d00d6 0x1bc0028001000e))) (q (q (w 0x15c21a400d8026 0x147402d8817015a 0x6418c85110a3e 0x1f443e487b50572) (w 0x3c00080090192 0x1c009800d0c82 0x3a003c0050016 0x34000800700fa)) (q (w 0x242d185808013 0x1fc40294009801a 0x2c00080070012 0x340078571000a) (w 0x6 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h76 h91 h96 h107 h108 h114 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1064 85),Z1958,(R u121 Z2937 121)⟩,⟨(R u76 Z187 76),(R u121 Z1271 121),Z2161,(R u96 Z3303 96)⟩,⟨(R u76 Z501 76),(R u96 Z1542 96),Z2374,Z3904⟩,⟨(R u96 (R u76 Z822 76) 96),Z1760,Z2630,Z4038⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1105 85),(R u101 Z1998 101),Z3083⟩,⟨Z336,(R Z1339 u122 122),Z2276,Z3489⟩,⟨(R (R u76 Z613 76) u108 108),(R (R Z1605 u79 79) u91 91),(R u107 Z2409 107),Z3949⟩,⟨Z920,Z1818,(R u37 (R u21 Z2710 21) 37),Z4090⟩⟩,⟨⟨(R u1 Z92 1),(R Z1154 u151 151),Z2042,Z3158⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2329,Z3635⟩,⟨Z680,(R u96 Z1651 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3992⟩,⟨Z968,(R Z1869 u108 108),Z2806,Z4112⟩⟩,⟨⟨Z151,(R u56 Z1195 56),(R u121 (R u107 Z2093 107) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z476,Z1518,Z2351,Z3769⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1704 65) 101),(R u114 Z2580 114),Z4015⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R u56 Z2862 56),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u37 Z1969 37),(R u121 Z2941 121)⟩,⟨Z285,Z1305,(R Z2168 u122 122),Z3317⟩,⟨Z510,Z1546,Z2378,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u43 43),Z2644,Z4044⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1109 85),Z2016,Z3105⟩,⟨Z353,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3505⟩,⟨(R (R u76 Z617 76) u108 108),(R u96 Z1637 96),Z2416,Z3955⟩,⟨(R u114 Z925 114),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z4097⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1159 85),Z2050,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2335,Z3651⟩,⟨Z700,(R u96 Z1655 96),Z2476,Z3996⟩,⟨(R Z983 u91 91),(R u101 Z1890 101),(R u56 Z2814 56),Z4118⟩⟩,⟨⟨(R u76 Z172 76),(R u96 Z1216 96),(R u121 (R u107 Z2106 107) 121),Z3245⟩,⟨(R Z481 u12 12),(R Z1524 u32 32),Z2359,Z3816⟩,⟨(R u15 Z779 15),(R Z1735 u50 50),(R (R u114 Z2589 114) u122 122),Z4021⟩,⟨Z1026,(R Z1931 u166 166),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R Z1983 u167 167),(R (R u121 Z2945 121) u122 122)⟩,⟨Z291,(R (R Z1313 u58 58) u154 154),(R u107 Z2214 107),Z3323⟩,⟨(R u107 (R u76 Z542 76) 107),(R u27 Z1566 27),Z2382,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),(R u107 Z1799 107),(R u114 Z2676 114),Z4049⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1130 21),Z2020,(R u57 Z3117 57)⟩,⟨Z400,(R u96 (R u76 Z1432 76) 96),(R u101 Z2310 101),Z3522⟩,⟨Z651,(R u96 Z1642 96),Z2435,Z3960⟩,⟨Z930,Z1845,Z2753,Z4101⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1169 85),(R Z2060 u120 120),Z3188⟩,⟨(R u65 Z446 65),(R u85 Z1490 85),Z2341,Z3666⟩,⟨Z720,Z1659,Z2485,Z4004⟩,⟨Z989,(R u101 Z1895 101),Z2832,Z4123⟩⟩,⟨⟨(R u76 Z178 76),(R Z1231 u120 120),Z2124,Z3260⟩,⟨Z491,Z1532,Z2366,Z3854⟩,⟨(R u76 Z814 76),Z1751,Z2594,Z4027⟩,⟨Z1037,(R u101 Z1935 101),(R u57 Z2924 57),Z4160⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u101 Z1988 101),(R u121 Z3036 121)⟩,⟨(R Z298 u69 69),Z1331,(R (R u107 Z2219 107) u108 108),Z3351⟩,⟨(R u76 Z596 76),(R u27 (R u15 Z1572 15) 27),(R u15 Z2391 15),Z3943⟩,⟨Z894,(R u107 Z1809 107),(R u114 Z2688 114),Z4082⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1141 21),(R u56 Z2028 56),(R u121 Z3138 121)⟩,⟨Z405,(R u96 (R u76 Z1437 76) 96),(R u101 Z2317 101),Z3602⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1647 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3984⟩,⟨(R u27 Z945 27),Z1854,(R Z2778 u50 50),Z4107⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2064,(R Z3209 u122 122)⟩,⟨Z459,Z1506,Z2345,Z3742⟩,⟨(R u15 Z729 15),(R u37 (R u1 Z1678 1) 37),(R Z2511 u50 50),Z4008⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2852,Z4138⟩⟩,⟨⟨Z183,(R u57 Z1245 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u76 Z497 76),(R u96 Z1538 96),Z2370,Z3898⟩,⟨Z818,(R u114 Z1755 114),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4032⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u57 Z2928 57),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),(R u37 Z1959 37),(R u121 Z2938 121)⟩,⟨Z190,(R u121 Z1280 121),(R (R Z2164 u108 108) u122 122),(R u96 Z3306 96)⟩,⟨Z503,Z1543,Z2375,Z3905⟩,⟨(R u96 Z823 96),Z1765,Z2641,Z4039⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R u101 Z1999 101),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R Z348 u69 69) u79 79),(R Z1340 u122 122),(R u37 Z2278 37),Z3491⟩,⟨(R (R u76 Z614 76) u108 108),(R u96 Z1634 96),Z2411,Z3950⟩,⟨(R u114 Z922 114),Z1819,(R u37 (R u21 Z2716 21) 37),Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),Z2044,Z3167⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),Z2330,Z3639⟩,⟨Z683,(R u96 Z1652 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3993⟩,⟨Z969,(R Z1870 u108 108),(R u56 Z2811 56),Z4113⟩⟩,⟨⟨Z157,(R u56 Z1198 56),(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z477,Z1519,Z2353,Z3773⟩,⟨(R (R u15 Z748 15) u143 143),Z1712,(R u114 Z2583 114),Z4016⟩,⟨Z1016,(R u37 Z1910 37),(R u56 Z2863 56),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),(R u37 Z1970 37),(R u121 Z2942 121)⟩,⟨Z286,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2169 u108 108) u122 122),Z3318⟩,⟨Z512,Z1551,Z2379,Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1791 u43 43),Z2645,Z4045⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1111 85),(R u56 Z2017 56),(R u57 Z3106 57)⟩,⟨Z373,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3517⟩,⟨(R u15 Z621 15),(R u96 Z1639 96),(R u107 Z2420 107),Z3956⟩,⟨Z926,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2742 85) 101),Z4098⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1166 85),Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),Z2336,Z3661⟩,⟨Z715,(R u96 Z1656 96),(R Z2482 u108 108),Z3999⟩,⟨(R Z984 u91 91),(R u101 Z1891 101),(R u56 Z2815 56),Z4119⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1219 96),(R u121 Z2109 121),Z3247⟩,⟨(R u76 Z486 76),(R u96 Z1527 96),Z2361,Z3817⟩,⟨(R u15 Z781 15),(R Z1737 u50 50),(R (R u114 Z2591 114) u122 122),Z4022⟩,⟨Z1027,(R u101 Z1932 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1078 21),(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨(R Z294 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u107 Z2216 107),Z3325⟩,⟨(R u107 (R u76 Z547 76) 107),(R u15 Z1569 15),Z2385,Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),(R u107 Z1800 107),(R u114 Z2677 114),Z4079⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1131 21),Z2022,(R u57 Z3118 57)⟩,⟨Z401,(R u96 Z1433 96),(R u101 Z2311 101),Z3524⟩,⟨Z654,(R u96 Z1643 96),Z2439,Z3981⟩,⟨Z936,Z1848,(R u56 Z2767 56),Z4102⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),(R Z2061 u120 120),(R Z3205 u122 122)⟩,⟨(R u65 Z449 65),(R u85 Z1493 85),Z2342,Z3668⟩,⟨Z721,(R u37 (R u1 Z1666 1) 37),(R Z2486 u108 108),Z4005⟩,⟨Z992,(R u101 Z1896 101),Z2849,Z4134⟩⟩,⟨⟨Z180,Z1235,Z2126,Z3261⟩,⟨Z492,Z1533,Z2367,Z3866⟩,⟨(R u96 (R u76 Z815 76) 96),(R u114 Z1752 114),Z2607,Z4028⟩,⟨Z1039,(R u101 Z1936 101),(R u57 Z2925 57),Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u101 Z1995 101),(R u121 (R u107 Z3037 107) 121)⟩,⟨Z300,(R Z1336 u122 122),(R (R u107 Z2220 107) u108 108),Z3412⟩,⟨(R u76 Z602 76),(R u15 Z1573 15),(R u15 Z2392 15),Z3944⟩,⟨Z897,Z1810,(R u114 Z2689 114),Z4085⟩⟩,⟨⟨Z87,(R u21 Z1142 21),Z2029,(R u121 Z3143 121)⟩,⟨Z406,(R u96 Z1438 96),(R u101 Z2320 101),Z3604⟩,⟨(R Z669 u69 69),(R u96 Z1648 96),(R (R Z2457 u44 44) u176 176),Z3989⟩,⟨(R u27 Z954 27),(R Z1865 u108 108),(R u114 Z2796 114),Z4108⟩⟩,⟨⟨(R u65 Z130 65),Z1188,(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨Z465,Z1507,Z2346,Z3746⟩,⟨(R u15 Z730 15),(R u101 (R u65 Z1692 65) 101),(R u121 (R u114 Z2516 114) 121),Z4012⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1905,(R Z2853 u120 120),Z4139⟩⟩,⟨⟨(R u76 Z184 76),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u96 Z3294 96)⟩,⟨(R u76 Z498 76),(R u96 Z1539 96),Z2371,Z3899⟩,⟨(R u96 Z819 96),Z1756,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4033⟩,⟨(R u85 Z1060 85),(R u101 Z1940 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨Z262,(R Z1282 u91 91),(R (R Z2166 u108 108) u122 122),(R u96 Z3309 96)⟩,⟨Z504,Z1544,Z2376,Z3906⟩,⟨Z830,Z1771,Z2642,Z4041⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R u101 Z2000 101),(R (R Z3101 u108 108) u122 122)⟩,⟨(R (R Z350 u69 69) u79 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3495⟩,⟨(R (R u76 Z615 76) u108 108),(R u96 Z1635 96),(R u107 Z2413 107),Z3952⟩,⟨Z923,Z1822,(R u37 (R u21 Z2719 21) 37),Z4093⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1157 85),Z2046,Z3168⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),Z2332,Z3644⟩,⟨Z684,(R u96 Z1653 96),Z2463,Z3994⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R u56 Z2812 56),Z4115⟩⟩,⟨⟨Z160,(R u56 Z1201 56),(R u121 Z2100 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z478,Z1520,Z2356,Z3774⟩,⟨(R (R u15 Z749 15) u143 143),Z1723,(R u114 Z2586 114),Z4017⟩,⟨Z1021,(R u37 Z1911 37),(R u56 Z2875 56),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 Z2943 121)⟩,⟨Z287,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u107 Z2207 107),Z3321⟩,⟨(R u27 (R u15 Z524 15) 27),Z1553,Z2380,Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),(R u107 Z1796 107),Z2646,Z4047⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1112 85),Z2018,(R u57 Z3111 57)⟩,⟨(R Z375 u136 136),(R (R (R u27 Z1367 27) u59 59) u155 155),(R u101 Z2304 101),Z3519⟩,⟨(R Z643 u5 5),(R u96 Z1640 96),(R u107 Z2425 107),Z3958⟩,⟨(R u114 Z927 114),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z4099⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1167 85),Z2055,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),(R u85 Z1487 85),Z2339,Z3663⟩,⟨Z718,(R u96 Z1657 96),(R Z2483 u108 108),Z4000⟩,⟨(R Z986 u91 91),(R u101 Z1892 101),Z2823,Z4121⟩⟩,⟨⟨(R u76 Z176 76),(R u96 Z1222 96),Z2117,Z3258⟩,⟨(R u76 Z488 76),(R u96 Z1529 96),Z2362,Z3823⟩,⟨(R u15 Z786 15),Z1749,(R (R u114 Z2592 114) u122 122),Z4023⟩,⟨Z1033,(R u101 Z1933 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨(R Z296 u69 69),Z1319,(R (R u107 Z2217 107) u108 108),Z3327⟩,⟨(R u76 Z592 76),(R u27 (R u15 Z1570 15) 27),(R u15 Z2386 15),Z3941⟩,⟨(R u85 (R u65 Z875 65) 85),Z1801,Z2683,Z4080⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1133 21),(R u56 Z2023 56),(R u121 Z3132 121)⟩,⟨Z403,(R u76 Z1434 76),(R u101 Z2313 101),Z3525⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1645 96),Z2444,Z3982⟩,⟨(R u27 Z941 27),Z1850,(R u56 Z2768 56),Z4103⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),(R Z2062 u120 120),(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),Z1496,Z2343,Z3670⟩,⟨Z723,(R u37 (R u1 Z1672 1) 37),(R Z2487 u108 108),Z4006⟩,⟨Z995,(R u101 Z1898 101),Z2850,Z4135⟩⟩,⟨⟨(R u76 Z181 76),(R u57 (R u27 Z1239 27) 57),Z2135,Z3262⟩,⟨Z495,Z1536,Z2368,Z3868⟩,⟨(R u76 Z816 76),Z1753,Z2610,Z4029⟩,⟨Z1040,(R u101 Z1937 101),(R u57 Z2926 57),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1103 85),(R u101 Z1996 101),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z332,(R Z1337 u122 122),(R (R u107 Z2221 107) u108 108),Z3449⟩,⟨(R u76 Z605 76),(R u96 Z1583 96),(R u15 Z2398 15),Z3947⟩,⟨(R Z906 u50 50),(R u107 Z1811 107),(R Z2698 u120 120),Z4086⟩⟩,⟨⟨Z88,(R u21 Z1143 21),(R u56 Z2030 56),(R u121 Z3144 121)⟩,⟨(R u1 Z408 1),(R u96 (R u76 Z1439 76) 96),(R u101 Z2322 101),Z3613⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1649 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3990⟩,⟨(R u27 Z956 27),(R Z1866 u108 108),(R u114 Z2797 114),Z4109⟩⟩,⟨⟨Z139,(R u56 Z1189 56),(R u57 Z2074 57),Z3211⟩,⟨Z466,Z1510,Z2347,Z3756⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1698 65) 101),(R u114 Z2574 114),Z4013⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R Z2855 u120 120),Z4140⟩⟩,⟨⟨(R u76 Z185 76),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u96 Z3297 96)⟩,⟨(R u76 Z499 76),(R u96 Z1540 96),Z2372,Z3900⟩,⟨(R u96 (R u76 Z820 76) 96),(R u114 Z1757 114),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4036⟩,⟨(R u85 Z1061 85),(R u101 Z1941 101),(R u121 Z2935 121),(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u37 Z1961 37),(R u121 Z2940 121)⟩,⟨Z284,Z1288,(R (R Z2167 u108 108) u122 122),(R Z3311 u120 120)⟩,⟨Z505,Z1545,Z2377,Z3907⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,Z2643,Z4043⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1108 85),Z2011,(R (R Z3102 u108 108) u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3500⟩,⟨(R (R u76 Z616 76) u108 108),(R u96 Z1636 96),(R u107 Z2414 107),Z3954⟩,⟨(R u114 Z924 114),Z1831,(R u37 (R u21 Z2720 21) 37),Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1158 85),Z2048,Z3178⟩,⟨(R u65 Z434 65),(R Z1470 u157 157),Z2333,Z3645⟩,⟨Z687,(R u96 Z1654 96),Z2475,Z3995⟩,⟨Z981,(R u101 Z1889 101),(R u56 Z2813 56),Z4117⟩⟩,⟨⟨(R Z163 u12 12),(R u96 Z1213 96),(R u121 (R u107 Z2102 107) 121),(R (R Z3237 u59 59) u191 191)⟩,⟨Z479,(R Z1521 u32 32),Z2358,Z3810⟩,⟨Z777,Z1727,(R (R u114 Z2588 114) u122 122),Z4020⟩,⟨Z1022,(R u37 Z1913 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨Z288,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u107 Z2211 107),Z3322⟩,⟨(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z1565 15) 27),Z2381,Z3915⟩,⟨(R u85 (R u65 Z862 65) 85),Z1797,(R u114 Z2675 114),Z4048⟩⟩,⟨⟨(R u65 Z66 65),Z1129,(R u56 Z2019 56),(R u57 Z3112 57)⟩,⟨Z398,(R u96 Z1431 96),(R u101 Z2307 101),Z3521⟩,⟨Z650,(R u96 Z1641 96),(R Z2432 u79 79),Z3959⟩,⟨(R u114 Z929 114),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z4100⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1168 85),(R Z2058 u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),(R u85 Z1488 85),Z2340,Z3665⟩,⟨Z719,(R u96 Z1658 96),(R Z2484 u108 108),Z4003⟩,⟨(R Z988 u91 91),(R u101 Z1894 101),Z2824,Z4122⟩⟩,⟨⟨Z177,(R u96 Z1225 96),Z2122,Z3259⟩,⟨(R u76 Z489 76),(R u96 Z1530 96),Z2365,Z3824⟩,⟨Z792,(R u114 Z1750 114),(R (R u114 Z2593 114) u122 122),Z4025⟩,⟨Z1036,(R u101 Z1934 101),(R u57 Z2923 57),Z4159⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),(R u101 Z1987 101),(R u121 (R u107 Z3028 107) 121)⟩,⟨(R Z297 u69 69),Z1322,(R (R u107 Z2218 107) u108 108),Z3328⟩,⟨(R u76 Z594 76),(R u27 Z1571 27),Z2390,Z3942⟩,⟨Z883,(R u107 Z1808 107),(R u114 Z2687 114),Z4081⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1140 21),(R u56 Z2025 56),(R u121 Z3137 121)⟩,⟨Z404,(R u76 Z1436 76),(R u101 Z2316 101),Z3598⟩,⟨(R (R Z666 u69 69) u79 79),(R u96 Z1646 96),Z2450,Z3983⟩,⟨(R u27 Z944 27),Z1851,(R u56 Z2769 56),Z4105⟩⟩,⟨⟨(R u65 Z128 65),Z1180,(R Z2063 u120 120),(R Z3207 u122 122)⟩,⟨Z455,Z1500,Z2344,Z3703⟩,⟨(R u15 Z727 15),(R u37 (R u1 Z1677 1) 37),Z2488,Z4007⟩,⟨Z1001,(R u101 Z1901 101),Z2851,Z4136⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1242 57),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3263⟩,⟨(R u76 Z496 76),(R u96 Z1537 96),Z2369,Z3896⟩,⟨(R u96 Z817 96),(R u114 Z1754 114),Z2613,Z4031⟩,⟨Z1041,(R u101 Z1938 101),(R u57 Z2927 57),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1104 85),(R u101 Z1997 101),Z3052⟩,⟨Z333,(R Z1338 u122 122),(R u107 Z2222 107),Z3488⟩,⟨(R u76 Z612 76),(R u96 Z1588 96),(R u15 Z2402 15),Z3948⟩,⟨(R Z908 u50 50),Z1814,Z2700,Z4089⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1144 21),(R u56 Z2031 56),Z3155⟩,⟨(R u1 Z415 1),Z1447,Z2325,Z3632⟩,⟨Z671,(R u96 Z1650 96),(R (R Z2459 u64 64) u176 176),Z3991⟩,⟨Z959,(R Z1868 u108 108),(R Z2803 u120 120),Z4111⟩⟩,⟨⟨Z141,Z1194,(R Z2086 u43 43),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z469,Z1517,Z2348,Z3767⟩,⟨(R u15 Z734 15),(R u101 (R u65 Z1703 65) 101),(R u114 Z2579 114),Z4014⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R Z2856 u120 120),Z4148⟩⟩,⟨⟨Z186,(R u121 Z1268 121),Z2152,(R u96 Z3300 96)⟩,⟨(R u76 Z500 76),(R u96 Z1541 96),Z2373,Z3901⟩,⟨(R u76 Z821 76),(R u114 Z1758 114),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4037⟩,⟨(R u85 Z1062 85),Z1957,(R u121 Z2936 121),(R u85 Z1062 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
