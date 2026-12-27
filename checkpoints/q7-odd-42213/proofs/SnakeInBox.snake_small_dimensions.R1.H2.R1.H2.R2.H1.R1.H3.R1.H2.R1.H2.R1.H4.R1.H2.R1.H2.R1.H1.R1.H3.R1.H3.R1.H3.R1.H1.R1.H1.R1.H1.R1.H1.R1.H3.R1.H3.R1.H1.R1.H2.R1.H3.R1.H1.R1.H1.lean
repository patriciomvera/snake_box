import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2722927 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354795368476) (lf 155653) (lf 155653)) (lf 811043) (lf 1613893) (lf 139104127393965)) (node (node (lf 9887797121270329483268) (lf 123157516910646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315267629) (lf 6375989319) (lf 16779034814)) (node (node (lf 702645114753925252) (lf 2031851) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661720085) (lf 136354006220952) (lf 3473719)) (node (lf 88521223397525) (lf 106115557138589) (lf 6913040483) (lf 3408241))) (node (node (node (lf 4630585349) (lf 688163) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 5839052807) (lf 1657385143260479568)) (node (node (lf 13892706439) (lf 138551351017536) (lf 13892706439) (lf 13892706439)) (lf 1433647) (lf 6510223437) (lf 3547567)) (node (lf 10268893319) (lf 1396149973036711974) (lf 123709890863261) (lf 3375433)) (node (lf 14966595735) (lf 35738356244535) (lf 1062975421309026468) (lf 3441021))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 7046995977) (lf 1859795)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 5839151123) (lf 3408153)) (node (lf 18143619768329) (lf 8254873627) (lf 123710025162959) (lf 3490133)) (node (lf 53328528777241) (lf 12819292335) (lf 1071984270166769830) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 105565196386356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044928033423917192) (lf 5436448837) (lf 2056411)) (node (node (lf 46730922074117) (lf 125359358771296) (lf 46730922074117) (lf 46730922074117)) (lf 864788446912544912) (lf 119311441748167) (lf 3309863)) (node (lf 972865490711134356) (lf 35738221977629) (lf 1585320401457250336) (lf 3539297)) (node (lf 12953329809) (lf 106115557105825) (lf 1007723) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 5704818693) (lf 1957999)) (node (node (lf 112710479126669) (lf 16644489270) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 16040730831) (lf 3187075)) (node (lf 30238247673875) (lf 11363464594523139899412) (lf 8255168603) (lf 3211583)) (node (lf 121508719730843) (lf 139101174472861) (lf 1876069) (lf 3506545))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 98531217821735768159698950) (lf 1657385142991847472)) (node (node (lf 114910844559501) (lf 14362894422) (lf 114910844559501) (lf 114910844559501)) (lf 4228243495) (lf 6510223377) (lf 3227913)) (node (lf 118207768879239) (lf 11437260579116744491030) (lf 1008927827197264028) (lf 3490121)) (node (lf 12819062927) (lf 106115691405495) (lf 13208364209916567371846) (lf 3383707))) (node (node (node (lf 2617434119) (lf 1376323) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 1477237857751433224) (lf 16712007896)) (node (node (lf 14161240211) (lf 15435874388) (lf 14161240211) (lf 14161240211)) (lf 4362477615) (lf 981902380672499858) (lf 3522841)) (node (lf 1261025489527685140) (lf 12819325107) (lf 15101321423) (lf 3473751)) (node (lf 35736342700049) (lf 35738356260913) (lf 7047274597) (lf 10200834072))) (node (node (node (lf 13745036271621) (lf 117659824472116) (lf 13745036271621) (lf 13745036271621)) (lf 876591) (lf 14027432133) (lf 208915598884972)) (node (node (lf 46732801187861) (lf 16644833376) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 122609976533143) (lf 3260715)) (node (lf 1269787) (lf 68723839311901) (lf 193520556703776) (lf 3424613)) (node (lf 106113677893785) (lf 869299194305052832) (lf 2056427) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 12080930868) (lf 1335431) (lf 1335431)) (lf 10773132750418740527108) (lf 97926681115943859833552900) (lf 16040911055)) (node (node (lf 918828891648401540) (lf 12885590080) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906250925) (lf 13893165199) (lf 3260675)) (node (lf 47832447000599) (lf 103366241173668) (lf 14832853147) (lf 3440961)) (node (lf 121508719730829) (lf 139100905906333) (lf 13134568226422340206628) (lf 3252619))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 30239724199943) (lf 1035945575865442498) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 15302418532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702695) (lf 123709085556881) (lf 3244303)) (node (lf 118209782145171) (lf 104465887019158) (lf 1826911) (lf 3244363)) (node (lf 999887088542466190) (lf 12953575607) (lf 13208364209366475784230) (lf 11275468816))) (node (node (node (lf 11208302727) (lf 15033761888) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 1679555) (lf 16712007896)) (node (node (lf 29138736029715) (lf 16912449620) (lf 29138736029715) (lf 29138736029715)) (lf 97318524493969) (lf 1531270608053633044) (lf 3490077)) (node (lf 84122774184073) (lf 9224227824150620029082) (lf 1827035) (lf 3244383)) (node (lf 10625756950164750401552) (lf 11806208975238779502624) (lf 128108608659625) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 12080472116) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 14832738501) (lf 208915598770236)) (node (node (lf 83418980840616371454885892) (lf 15772450916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 999917878962077846) (lf 3391797)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 123709890961569) (lf 3359079)) (node (lf 123708011454621) (lf 565315) (lf 7315693613) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 12886237248) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692598437) (lf 1630279) (lf 7449976913)) (node (node (lf 113809185431687) (lf 126456722931776) (lf 113809185431687) (lf 113809185431687)) (lf 12684992653) (lf 1712209) (lf 3416479)) (node (lf 10256777027746147745798) (lf 103366241058964) (lf 139103322218715) (lf 3547567)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 130307766132901) (lf 3309947))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 5436399625) (lf 1666398938913718322)) (node (node (lf 1812127763) (lf 1597547) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 5839167571) (lf 3277077)) (node (lf 118209782145159) (lf 1531963) (lf 1576312102422495310) (lf 3375445)) (node (lf 999903581216882830) (lf 12819325111) (lf 131407143297191) (lf 9664364560))) (node (node (node (lf 13355835527) (lf 1925288) (lf 13355835527) (lf 13355835527)) (lf 128104447385737) (lf 1925327) (lf 13946297033705294348346)) (node (node (lf 15944596496389) (lf 14362173526) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 1540282755446358086) (lf 3227941)) (node (lf 119307817394325) (lf 68723839311931) (lf 1827023) (lf 3440993)) (node (lf 15100813469) (lf 1441187619047604256) (lf 128108541542568) (lf 10201235480))) (node (node (node (lf 92918464454789) (lf 12214362166) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430754) (lf 14832738445) (lf 1139548160517701820)) (node (node (lf 86321931657349) (lf 15772467302) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 136903762043033) (lf 3522869)) (node (lf 1286173) (lf 103916399665309) (lf 1013431976714698912) (lf 3539303)) (node (lf 1335331) (lf 1614019) (lf 68726792233005) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 1351843) (lf 5704884293) (lf 1135037413930598604)) (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 4094009381) (lf 7449862223) (lf 15973728446)) (node (node (lf 810731505810817156) (lf 16912449643) (lf 810731505810817156) (lf 810731505810817156)) (lf 1387141674136125476) (lf 136354476007576) (lf 3506487)) (node (lf 103914386186389) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1335380) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 6912794631) (lf 1657385143260479536)) (node (node (lf 927837190414786694) (lf 688195) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288719399) (lf 663629) (lf 3383707)) (node (lf 12282175639) (lf 1396149973036711958) (lf 139103322218653) (lf 3408201)) (node (lf 10403111055) (lf 35738356211759) (lf 1062977070777794724) (lf 3473789))) (node (node (node (lf 1543577607) (lf 12080971828) (lf 1543577607) (lf 1543577607)) (lf 127005875314855) (lf 1477237857751449668) (lf 1859763)) (node (node (lf 14161191059) (lf 14362001492) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 14698602707) (lf 3424537)) (node (lf 18143619751945) (lf 12819341499) (lf 15101321431) (lf 3539285)) (node (lf 35736342732817) (lf 1564855) (lf 1071983720075411622) (lf 16644177936))) (node (node (node (lf 1122313) (lf 12080144436) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 7315529805) (lf 2056379)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 119311441748119) (lf 3162411)) (node (lf 972861642219094152) (lf 68723839311925) (lf 193520556818464) (lf 3342691)) (node (lf 15100813457) (lf 869299194305052832) (lf 1941739) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 1376291) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 6778560517) (lf 7449927759)) (node (node (lf 95118293049477) (lf 138550679928886) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 14027448463) (lf 3195139)) (node (lf 47830433718291) (lf 1387141674136010772) (lf 8255135771) (lf 3277119)) (node (lf 103914654638229) (lf 103915996946589) (lf 59930162520133) (lf 3539313))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (lf 8412490009117514285188) (lf 127008023109831) (lf 1657384043480219696)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 663569) (lf 3178765)) (node (lf 118209782161559) (lf 100617327796375) (lf 1135030266232520860) (lf 3539273)) (node (lf 14966546575) (lf 12953575611) (lf 13208364209916567371814) (lf 83572547584016))) (node (node (node (lf 4764917767) (lf 1597608) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 745551) (lf 2040040)) (node (node (lf 7748434236364146507923) (lf 876628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477613) (lf 186922681647172) (lf 3244315)) (node (lf 1261021641035644936) (lf 12819325083) (lf 1843423) (lf 3490135)) (node (lf 53328528744465) (lf 35738356260897) (lf 860263) (lf 10939990040))) (node (node (node (lf 1677795333) (lf 123157382692916) (lf 1677795333) (lf 1677795333)) (lf 10994736881380318609442) (lf 14832771277) (lf 1711436586065690684)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 3959873587) (lf 999917878962176198) (lf 3309867)) (node (lf 1270064576834265106) (lf 68723570810925) (lf 123710025212121) (lf 3457381)) (node (lf 123705863938201) (lf 106115624206496) (lf 1941613) (lf 10469269532)))) (node (node (node (node (lf 1597575) (lf 12214255651) (lf 1597575) (lf 1597575)) (lf 10773348923200854310916) (lf 125907840311429) (lf 16040911023)) (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 16040845519) (lf 3293443)) (node (lf 47832446984211) (lf 103366241173652) (lf 14967070931) (lf 3473729)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 13134550210374361710628) (lf 3449251))) (node (node (node (lf 10000375941) (lf 15436374118) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 963883583311200390) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 123159329751244) (lf 3457297)) (node (lf 12282159239) (lf 100617260679318) (lf 53332690034775) (lf 3260747)) (node (lf 999903581619568790) (lf 12953575607) (lf 131407277777095) (lf 98965710602256))) (node (node (node (lf 13355786375) (lf 15302197348) (lf 13355786375) (lf 13355786375)) (lf 128104447402149) (lf 1794253) (lf 2056315)) (node (node (lf 46730922074131) (lf 123159664394326) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 186922681532436) (lf 3522845)) (node (lf 119307280507029) (lf 1548349) (lf 14967038159) (lf 3318163)) (node (lf 10805813401) (lf 1441187619047702576) (lf 136904835915945) (lf 105563317338136))) (node (node (node (lf 92918464454791) (lf 16644472884) (lf 92918464454791) (lf 92918464454791)) (lf 1433763) (lf 15906480325) (lf 139105000063196)) (node (node (lf 86321931657363) (lf 16644866148) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 999917328870719638) (lf 3424565)) (node (lf 120407060603027) (lf 106115557187765) (lf 1013431976714764496) (lf 3408231)) (node (lf 123705863905425) (lf 581699) (lf 8389501005) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 1597475) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 5839118407) (lf 7449976881)) (node (node (lf 11745239183) (lf 12885778496) (lf 11745239183) (lf 11745239183)) (lf 15906349229) (lf 6510223439) (lf 3449251)) (node (lf 10268893331) (lf 1499191) (lf 123709890977949) (lf 3227973)) (node (lf 8117414157133615890572) (lf 9298010295745849426076) (lf 1062977070778040516) (lf 3375485))) (node (node (node (lf 13221666949) (lf 2031651) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 7047012361) (lf 2056419)) (node (node (lf 5570224147) (lf 2031683) (lf 5570224147) (lf 5570224147)) (lf 11745419407) (lf 6107603027) (lf 3211543)) (node (lf 7896026202252887867526) (lf 4228358203) (lf 123710025195735) (lf 3391829)) (node (lf 1318945) (lf 12819325111) (lf 1071984270166999238) (lf 117657408552976))) (node (node (node (lf 11208417415) (lf 2031784) (lf 11208417415) (lf 11208417415)) (lf 128104984289417) (lf 1794243) (lf 2072827)) (node (node (lf 29139004497941) (lf 15772336214) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 1540282755446358038) (lf 3309861)) (node (lf 119307280490633) (lf 68723570860085) (lf 1843297) (lf 3473761)) (node (lf 10805780625) (lf 1441187618913386528) (lf 893035) (lf 117657945423896))) (node (node (node (lf 92919001325701) (lf 13087719478) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 15906480269) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 16644882534) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 136904298930329) (lf 3359031)) (node (lf 10478020867438799962132) (lf 139100906021045) (lf 1013431976446263456) (lf 3285391)) (node (lf 303139) (lf 1630403) (lf 139104127590605) (lf 10469670940))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 6778626117) (lf 1067481769849749676)) (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 7315234853) (lf 14027448519) (lf 137454927200446)) (node (node (lf 810733704834072708) (lf 16913358972) (lf 810733704834072708) (lf 810733704834072708)) (lf 1387141674136125460) (lf 1794139) (lf 3522871)) (node (lf 121506572230805) (lf 106115557073053) (lf 15504023779) (lf 3457393))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 125905692565637) (lf 56630687948871) (lf 13577299093589848621104)) (node (node (lf 82209907429036952849072136) (lf 1597524) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 6510223437) (lf 3178761)) (node (lf 14429659287) (lf 1396146124410372118) (lf 139103053652125) (lf 3424585)) (node (lf 12819062935) (lf 1432179870104240174) (lf 1892455) (lf 3506557))) (node (node (node (lf 2617319431) (lf 12215189558) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 1477237857080344584) (lf 1728691)) (node (node (lf 14161207443) (lf 15033172052) (lf 14161207443) (lf 14161207443)) (lf 8781505959783715618958) (lf 14430134419) (lf 3473689)) (node (lf 10330320810210796666888) (lf 12685107355) (lf 15101321431) (lf 3359063)) (node (lf 53328528777233) (lf 1564847) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 1140924423) (lf 13087703092) (lf 1140924423) (lf 1140924423)) (lf 1044931881915941000) (lf 7315497029) (lf 16846119099)) (node (node (lf 29139004465157) (lf 15033262176) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 122610110881943) (lf 3195179)) (node (lf 972865490711134344) (lf 35738221912093) (lf 1585320401457250336) (lf 3375461)) (node (lf 15101075617) (lf 106115624304816) (lf 1958123) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 1376419) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 55531042086981) (lf 7449927727)) (node (node (lf 112710479093893) (lf 12885450816) (lf 112710479093893) (lf 112710479093893)) (lf 12685025453) (lf 14966972615) (lf 3227907)) (node (lf 30238247673863) (lf 103915996995733) (lf 14967087323) (lf 3375425)) (node (lf 121506840682645) (lf 139100905971885) (lf 59930162520101) (lf 3359091))) (node (node (node (lf 10000343173) (lf 15301640227) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 118211393151111) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7449600047) (lf 6510223377) (lf 3244301)) (node (lf 12282159251) (lf 105015642742935) (lf 1135028616763637916) (lf 3162443)) (node (lf 12819030159) (lf 12953575611) (lf 13208337187768711561254) (lf 85771570872336))) (node (node (node (lf 4765048839) (lf 1376340) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 2040024)) (node (node (lf 1220629) (lf 1925204) (lf 1220629) (lf 1220629)) (lf 4362477585) (lf 186922681647124) (lf 3277083)) (node (lf 1261025489527685128) (lf 16845889723) (lf 14967070935) (lf 3539287)) (node (lf 53330676293657) (lf 35738356162593) (lf 860261) (lf 11275534360))) (node (node (node (lf 1677860873) (lf 125356405981236) (lf 1677860873) (lf 1677860873)) (lf 1433773) (lf 15906513101) (lf 208915598884924)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 999917878962176150) (lf 3326251)) (node (lf 10537361555) (lf 68723570810909) (lf 123710025179345) (lf 3506533)) (node (lf 106113677893777) (lf 106115489988768) (lf 8389501029) (lf 10940022812)))) (node (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (lf 99517413531813) (lf 112163408068740) (lf 16040714415)) (node (node (lf 1216014783430647814) (lf 123158187999296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11611185293) (lf 16040714383) (lf 3326211)) (node (lf 47832446984199) (lf 99517749035156) (lf 14698569883) (lf 3506497)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 13134568226422339960868) (lf 3187075))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 56628540137479) (lf 1035941177349128326) (lf 811059)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 11879702671) (lf 114912791199888) (lf 3522835)) (node (lf 14429642887) (lf 104465886920854) (lf 53332690001999) (lf 3293515)) (node (lf 999903581619568782) (lf 12953575599) (lf 131407277777063) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 15436415078) (lf 10134610055) (lf 10134610055)) (lf 128104984289447) (lf 1695939) (lf 8389615707)) (node (node (lf 46731190509587) (lf 125358687682646) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 1761367) (lf 3244321)) (node (lf 119307280507017) (lf 35738222026805) (lf 14967038159) (lf 3375457)) (node (lf 10805813393) (lf 1441187619047702560) (lf 136904835899561) (lf 10201096216))) (node (node (node (lf 92919001325703) (lf 138550545711156) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 13758931085) (lf 139105000063164)) (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 136904298930391) (lf 3473717)) (node (lf 12550627475) (lf 106115557187741) (lf 8302034753247350751392) (lf 3457383)) (node (lf 123708011454617) (lf 680003) (lf 8389500973) (lf 105563585773596)))) (node (node (node (node (lf 872488965) (lf 1335363) (lf 872488965) (lf 872488965)) (lf 125906229469349) (lf 6912860231) (lf 7315726385)) (node (node (lf 13892722831) (lf 15772155968) (lf 13892722831) (lf 13892722831)) (lf 15906218125) (lf 663631) (lf 3482023)) (node (lf 100615582834835) (lf 34638307680295) (lf 139103053766813) (lf 3342661)) (node (lf 10805797015) (lf 9298023808193998979228) (lf 1062977070778040484) (lf 3391869))) (node (node (node (lf 13221798021) (lf 2031779) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 7047094341) (lf 2056403)) (node (node (lf 82814444134824463330082835) (lf 2031811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452263) (lf 5704933395) (lf 3277079)) (node (lf 1253401) (lf 4094124083) (lf 15101321435) (lf 3424597)) (node (lf 18143888220177) (lf 1564859) (lf 1071984270166999206) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 16912810108) (lf 13355901063) (lf 13355901063)) (lf 792726454291169416) (lf 1053962173398220994) (lf 16980599003)) (node (node (lf 46731190542357) (lf 16644751446) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544936) (lf 1540278906820018198) (lf 3211559)) (node (lf 720660063086346376) (lf 68723570860061) (lf 53332689952801) (lf 3490145)) (node (lf 12953329817) (lf 106115691421873) (lf 909419) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 12214501430) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 1695823) (lf 16779165918)) (node (node (lf 99516071190661) (lf 138553901154406) (lf 99516071190661) (lf 99516071190661)) (lf 1482805) (lf 136354476007638) (lf 3408183)) (node (lf 10478020865789331144716) (lf 139100906021021) (lf 1013430876934635680) (lf 3342703)) (node (lf 319523) (lf 1728707) (lf 139104127590573) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 16644276252) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 6778691653) (lf 1135037413930401964)) (node (node (lf 95118293082253) (lf 12214689846) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 14966989007) (lf 3162371)) (node (node (lf 1237015) (lf 16913465468) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 6376087635) (lf 3244349)) (node (lf 103914386186381) (lf 139101174472877) (lf 8634112179769926238370) (lf 3482023))) (node (node (node (lf 4630683653) (lf 14362632278) (lf 4630683653) (lf 4630683653)) (lf 125906229436549) (lf 56630687883271) (lf 1657385143260282928)) (node (node (lf 97316511015053) (lf 14362001475) (lf 97316511015053) (lf 97316511015053)) (lf 7449485359) (lf 794705) (lf 3211529)) (node (lf 100615582834823) (lf 1396149973036613654) (lf 1135030266232520908) (lf 3457353)) (node (lf 14966546583) (lf 1432179320012849198) (lf 57731273252903) (lf 3539325))) (node (node (node (lf 4764803079) (lf 12886278208) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 1477237857751449608) (lf 137454121795762)) (node (node (lf 12013756563) (lf 15301640276) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 14698569875) (lf 3490073)) (node (lf 10330320810210796666888) (lf 16845873339) (lf 15101321423) (lf 3408215)) (node (lf 53330676293661) (lf 1581121) (lf 7047274597) (lf 85772107743256))) (node (node (node (lf 1677795335) (lf 12080283700) (lf 1677795335) (lf 1677795335)) (lf 483375) (lf 7315496973) (lf 2072701)) (node (node (lf 46731190509573) (lf 15772418144) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 119311441649815) (lf 3244331)) (node (lf 972865490711117960) (lf 68723839311917) (lf 1585320401457250336) (lf 3391845)) (node (lf 88521223381137) (lf 106115624304800) (lf 1925347) (lf 16644243480)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 55531042021381) (lf 13503516619794991923246)) (node (node (lf 112711552966797) (lf 13087801408) (lf 112711552966797) (lf 112711552966797)) (lf 11879686285) (lf 16040714439) (lf 3252619)) (node (lf 47830433718279) (lf 103915996881045) (lf 14832853203) (lf 3408193)) (node (lf 121506572181645) (lf 139100905971869) (lf 13134568226422340206660) (lf 3391859))) (node (node (node (lf 11074084997) (lf 15302156388) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 127008023044231) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 15301640259) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468943) (lf 123709085573265) (lf 3293453)) (node (lf 14429642899) (lf 104465887019174) (lf 1135030266232406172) (lf 3195211)) (node (lf 855771900466610318) (lf 106115691372719) (lf 13208364209916567142438) (lf 10939924496))) (node (node (node (lf 10134560903) (lf 14362673238) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 1695949) (lf 16712007896)) (node (node (lf 15944596496403) (lf 2031700) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783081) (lf 1531270608053633044) (lf 3293467)) (node (lf 1261025489527668744) (lf 12550824091) (lf 14967070935) (lf 3211615)) (node (lf 53330676293649) (lf 35738221944865) (lf 136904835916005) (lf 98966247473176))) (node (node (node (lf 9739988966106397196292) (lf 126455917625396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1417379) (lf 14027432077) (lf 1711436586065690684)) (node (node (lf 83418980732527781374738436) (lf 15301697636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405043) (lf 972895731106496662) (lf 3375413)) (node (lf 12550643867) (lf 68723570745373) (lf 123710025179297) (lf 3539301)) (node (lf 123705863938193) (lf 1597507) (lf 7315693645) (lf 11275567132)))) (node (node (node (node (lf 1597587) (lf 12885426211) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 125357547602052) (lf 1076488969238724782)) (node (node (lf 9731956871) (lf 125357211287616) (lf 9731956871) (lf 9731956871)) (lf 15906218149) (lf 8781650092566125265038) (lf 3350935)) (node (lf 10256632912558071889926) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3522881)) (node (lf 8117414157133615939732) (lf 9298023808194401697948) (lf 130307766132963) (lf 3219847))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 4765294601) (lf 679987)) (node (node (lf 1543675923) (lf 1925187) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 1728595) (lf 3178773)) (node (lf 14429905047) (lf 855784546461073558) (lf 1576312652513886286) (lf 3342667)) (node (lf 999903581619536014) (lf 1581247) (lf 128108608413863) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 1376363) (lf 11208351879) (lf 11208351879)) (lf 128104447402121) (lf 1794255) (lf 8389615675)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 52232641372183) (lf 3178789)) (node (lf 88520954912905) (lf 35738222026781) (lf 1827031) (lf 3408225)) (node (lf 12953329821) (lf 11806208975238779502624) (lf 136355080093924) (lf 13087473688))) (node (node (node (lf 84122371432581) (lf 105565330604086) (lf 84122371432581) (lf 84122371432581)) (lf 1532067) (lf 15906611405) (lf 139104999932092)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 123709622509721) (lf 3506485)) (node (lf 981886983818403986) (lf 139101174472891) (lf 1013431976714764448) (lf 3506535)) (node (lf 123708011454609) (lf 811075) (lf 68726792429645) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 6912925767) (lf 7315529777)) (node (node (lf 11745222791) (lf 16644571200) (lf 11745222791) (lf 11745222791)) (lf 8707709976289488437388) (lf 6510223439) (lf 3514795)) (node (lf 118207768879251) (lf 34638307581975) (lf 139103322218701) (lf 3342663)) (node (lf 12819112087) (lf 1564735) (lf 1044961022799544484) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 16912449571) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 5436383241) (lf 2056371)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 6107619411) (lf 3375385)) (node (lf 13745439023113) (lf 4228341787) (lf 15101321435) (lf 3473749)) (node (lf 35736342732825) (lf 12819292335) (lf 1044962122311188646) (lf 125353990062096))) (node (node (node (lf 13356032135) (lf 100067638165556) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957412) (lf 1679437) (lf 16980598971)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 1540282755446259734) (lf 3227943)) (node (lf 7969714099905612644488) (lf 35738221977645) (lf 193520556818512) (lf 3514795)) (node (lf 15100813465) (lf 106115691421857) (lf 876643) (lf 125354526933016))) (node (node (node (lf 756683911430455428) (lf 117659958689846) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094042157) (lf 6376005711) (lf 16779165886)) (node (node (lf 99516339626117) (lf 2031723) (lf 99516339626117) (lf 99516339626117)) (lf 29140480991253) (lf 123159866687640) (lf 3424567)) (node (lf 10478020867438799912972) (lf 106115557138605) (lf 1859683) (lf 3375473)) (node (lf 417827) (lf 1859779) (lf 130307497500845) (lf 123155772080156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x136232cc5e10cb1 0x14d426c4909883e 0x1e4c3ac490b884a 0xe2c18c490d8d86) (w 0xcc2110c0ff0442 0x86c18c490f85de 0x12e426d491181fe 0xa4c14a81929227)) (q (w 0x19a431784ca852b 0x1a743d0873f122b 0x16543b4876b0d36 0x1a762f684070b9a) (w 0xeb61d683b504f1 0x15240db805d092d 0x1d9a48bc2b3056e 0x1d1426f49198f3e))) (q (q (w 0x53448dc6bf0d46 0xb940718304923b 0x24862a984ea923f 0x1c84491c7a90e89) (w 0x249e3d486fa924b 0x52419189298d7e 0x1e7c3ce492b85ca 0x19a4497c757125b)) (q (w 0x1a2436b82129263 0x28a499c0050d0e 0x4440a440a38586 0x24de31e867c926b) (w 0x136c49cc9230d7d 0x24f631b84da9277 0x19ca49fc2e50645 0x12e426649418cb6)))) (q (q (q (w 0x251609284ec9287 0x251e08d81210031 0x19a44a4c92d0f01 0x36c182494b8c42) (w 0x253e31b8361129b 0x5924a8c1df02c9 0x16042d4495383ba 0x255e32d867692ab)) (q (w 0x25663a287a90e71 0x256e47481e5113d 0x1e36351878d0c71 0x1cba4aec79f0e1d) (w 0xe0c4ab495f8f2e 0x258e3d4875492c3 0x15924b2c7930de5 0x159a2b2c6990eae))) (q (q (w 0x259e38a869f0eba 0x155c4b4c3b70d01 0x1dd43c3874892d7 0x1b343bd873292db) (w 0x249c3774733889a 0x25c61e1833492df 0xcc24b9c6330b25 0x1e7c39d49758786)) (q (w 0x225a4bcc75712ef 0x25ee423889f0baa 0x25f634c86f1060d 0x15844b1c9630e89) (w 0x26063ab856892ff 0x13624c1c73b0d32 0x13624c2c6a30e8a 0x1d7c3ae498792c6))))) (q (q (q (q (w 0x1bc24c5c7151313 0xd040b5498d92ba 0x25d443b43418a16 0x15962b2873a8a17) (w 0xc1a4c7c7930e79 0x26463a0869f0dee 0x19d24c9c54509d9 0xbbc4ba49958cb6)) (q (w 0x26664b383da932f 0x1e6a4cdc24500c1 0x1aec08b499d8f52 0x1aee493870c822f) (w 0x9e24cfc1d3035d 0x74c0ae49a1842a 0x269616a82789347 0xc1a4d3c1d30361))) (q (q (w 0x1ea43bf49a985ca 0x1a7c36849ab8ee2 0x1bac3a987348da3 0xcca4d6c26b089a) (w 0xbcc18949af8482 0x26ce10a83189363 0xfaa4dac3830ced 0x1bb24dbc1dd076e)) (q (w 0xf92376c26b0d2e 0x26e61c18215075a 0x9e24ddc38f0ced 0x155c4a249bd8cbe) (w 0x26fe1778312928b 0x1bc24e0c28b04f1 0x22f400c49c38f3e 0x1d7c37b48bd907a)))) (q (q (q (w 0x133a4e3c741138b 0x1cfa4c8c2e51322 0x133c4e4c76b0f0e 0x8ec19a49cb8b26) (w 0xeee1dd8278939b 0x134a4e7c98d07b5 0x1d7c3a049d19306 0x27564e384ce93a7)) (q (w 0x9824ebc3b10661 0x13c24ecc203040a 0x1ea43b849db8a8a 0x145a4efc76513bb) (w 0x18dc26749e18cba 0x1bae375826a93c7 0x27960ef854b0af5 0x145a4f3c5231375))) (q (q (w 0x992263c4c702e6 0x59a4f4c2d5042a 0x251a4f5c1e901f6 0x27b609288271152) (w 0x251e4528823128d 0x81410383331029 0x7a41c483ec93df 0x27ce35d83d493e3)) (q (w 0x1bee35186fb0649 0xc144b2c9650f41 0x27d606d836d0cda 0x19b24fbc7930f41) (w 0x27ee18589f992ca 0x1e724fec0830155 0x3e40b3495d92ba 0x2806239860693ff)))))) (q (q (q (q (q (w 0x1c92501c6370609 0x281e3ac8a058f26 0x282e2b38a09888e 0x1bfa506c65b0cf9) (w 0x1e4434646ff8f26 0x284600286e7141f 0x166c2cf82970c0d 0xa4414b82649427)) (q (w 0xe3413c4a158c0e 0x283c3984a1786f6 0x157a507c44d000a 0x18fc34249319262) (w 0x1a643ce866c9433 0x2876497866c9437 0x268418a4a1f8ad2 0x288617283029343))) (q (q (w 0xc52511c62d0b21 0x1e7c3914a2585de 0x28a62218a278e76 0x28ae0b8851d0a2d) (w 0xc4a516c5fb0b39 0xb941904a2f86a6 0xdf41c882789463 0x1a5634b86949467)) (q (w 0x1cb234bc2f30195 0x1aae22686ab0f2a 0x9942cf82911401 0x163a396c21d0b3a) (w 0x1cec3b384cb0c66 0xa4c13c47678d32 0x243c18a83130772 0xbd432343b985de)))) (q (q (q (w 0x28d6491879a9403 0x1c0c51bc75f0e95 0x26c607b89b09473 0x191a51dc2f504f1) (w 0x3a42664a3d8cba 0x16de2db864a947f 0x19b2520c92f0ad1 0x262c1ea4a438f36)) (q (w 0x158a523c563148b 0x101c44b4987930e 0x292e4bc85629493 0xfa2526c3fb0865) (w 0x17b44414a4f86a6 0x294e25c84d894a3 0xc144c6c98d07a9 0x295e253856894ab))) (q (q (w 0x28742b14a59839a 0x10ce246843294b7 0x19aa52ec66304f1 0x28e41924a5f92ba) (w 0x298e2fa866a94c3 0x1b22532c75f0e51 0xe141d646c98d42 0x299e0eb83ed07d6)) (q (w 0x132a534c40709a5 0x3743f84a6b880e 0x29be4c787a094db 0x17ac200866909a6) (w 0x1332538c59d0b3e 0x1d04539c66d0c5e 0x1bdc34d869f0f42 0x75c1f346f38de6))))) (q (q (q (q (w 0x1a3c34680048e83 0x1a3e1a9891e8d1b 0x18dc34d873d0999 0x1bcc33683050f42) (w 0x1cf60e585688d37 0x13fa53ac16f0365 0x101c4364a778ab6 0x38c1b1869a94f3)) (q (w 0x29f6203888294f7 0xcc253fc4650cd1 0x2a0610282471476 0x134a541c03d082d) (w 0xbbc1884a85819a 0x1c163508704950f 0x662544c23f04f1 0x38c4d44a8b82de))) (q (q (w 0x1be635086f89353 0x2a1a508ca1104d5 0x281c2b44a8d8446 0x1cf6253873c951f) (w 0x18c4548c6f30609 0x29ec1b180e31527 0x2a56423884314f7 0x1332373c6e704d5)) (q (w 0x18b42c74a9794de 0x1cc6398844c9533 0x9e254dc37304f1 0x1fd41bcc38b06f2) (w 0x25743384a9d913a 0x18fc1a389a092bb 0x18bc33649a18bd2 0x1a6439d879d0996)))) (q (q (q (w 0x2a863ab8a56953f 0x1d6c3c2c7870f09 0x2a962b4862b1547 0x2a9e2b48a070885) (w 0x2aa625384070b9a 0x2aae20385cd0885 0x2742556c5ff0b39 0x1e7c3604aaf894e)) (q (w 0x24643914ab18de2 0x18ac350878a9567 0xe418946a18e2e 0x2ade1498312956b) (w 0x1c9a55cc0e3060d 0x2aee36287278f0e 0xbea536c0e314d9 0x20c0cd40c7818e))) (q (q (w 0x2afe0b78350957b 0x15a2560c06d0f61 0x2b160a78ac3921a 0x1fd2563c5fd0b39) (w 0x1b02564c1cd0382 0x1a1c0024acb92ee 0x5b40d946878d12 0x2b3606286468d13)) (q (w 0x1372567c9230ddd 0x12e408889351272 0x298653084dc9273 0x52252ec5e914b9) (w 0x1332568c4cd1596 0x28bc3364ad39596 0x7ec0ff8ab895ab 0x19842a8868495af))))))) (q (q (q (q (q (q (w 0x2b6e20084ca95b3 0x1ce4351874509b9 0x1e4c36146a3899a 0x52456ec7110d87) (w 0x2b8625c8ad095bf 0x53c269843f0ad1 0x2b9632d867e95c7 0x53a573c39f064d)) (q (w 0x18dc26e4ae980d6 0xf6c56e814c95d7 0x1a7c3ae8a5695bb 0x287a576c7150d3f) (w 0xf0c3424aef8ca6 0x2bce06f814e95e3 0x2ba57ac9f31461 0x18c43364af7810e))) (q (q (w 0x1bc43ce8af9860a 0x1bc63ab86998d32 0xc123cec36315e9 0x27160a486c7138a) (w 0x53257ac97f09bd 0xef43424afb9576 0x1e9437b8af895fb 0x262e4c5856895f3)) (q (w 0x193a57fc4a715e9 0x1dc0564b0189f2 0x2ac23784b29607 0x260c51f4b058162) (w 0x12340db49838972 0xdb40748a90960f 0x2c2606081b09523 0xc0a585c0cd0999)))) (q (q (q (w 0x17b4334498d931a 0xfec2748432961b 0x17d41b5866a8867 0x2c3e4b1855e89d3) (w 0x14e4226895f0e9d 0x257e0418b028a73 0x2bf2588c3450729 0x5b40d84afd8cc6)) (q (w 0x1d7c38a83da9627 0x1fd23aec5690eba 0x28e426e4b1586da 0xdfc54d4a398652) (w 0x2c5e14983989537 0xe5e1cb82710739 0x19421cec1bb1551 0x25bc1824b1989f6))) (q (q (w 0xf6435d832692df 0x2c762a5867c9637 0x2c7e335862f099d 0x167c590c4730b39) (w 0x2c9624285749647 0x101c3388a6f0995 0xf6a594c5ed164f 0x6fc1ed4adf95be)) (q (w 0x1ea43b24b2b86d2 0x2cb609183308f53 0x3a44a18a6f0cd9 0x18cc2d44b2f86da) (w 0xb4c54d4b3189ba 0x1fca599c3eb07ce 0x3744a14b3581ba 0xfb416c83ac966f))))) (q (q (q (q (w 0x13d43264b3987ce 0x18fc14583109677 0x111a59ec2910cea 0x16142df4b3f8956) (w 0x2d0e30982789683 0x2d161f5828d07cd 0xf9c15b828d05bd 0x289c22442df87d6)) (q (w 0x27de4fb8768968f 0x3fc54383430731 0x15042754b498072 0xbbc55a8a869697) (w 0x244c4ac84cc956b 0x2d3e3af8776969b 0x2d461ba838504f1 0x51a5a9c54b0d01))) (q (q (w 0x29242674b5595a6 0x19ac4ce877096af 0x1dc62c085ed0b56 0x13724ceca970cd9) (w 0x2d662d78a9792da 0x16b4394cb4f0e51 0x2d6e083850a969f 0x9c4178822b0621)) (q (w 0x111c55d814696bb 0x2d863cf877296bf 0x2d8e02e805f0665 0x2a1c05f80391179) (w 0x11125b2c2ef0626 0x18cc2d64b679566 0x2496492844496d3 0x1e0a5b5c5850b79)))) (q (q (q (w 0x107c35147838f26 0x1ddc2d646a38972 0x1d2e3a586350ebe 0xfac1f683af16a1) (w 0x13743a58a3896db 0x2dbe537866e8e97 0x163a3b4c7930ed1 0x17ac33a47939392)) (q (w 0x1dd63c3877496e3 0x133a39dcb610e75 0x15ea5b0c4b914f2 0x146c2bb4b738a8a) (w 0x17b43354b758a76 0x2de64ac84ca96ef 0x1daa5bdc43f0b29 0xb40b0476b8f0e))) (q (q (w 0x173c3274b7d82ca 0xc4c1a18b1696ff 0x3ec18c4b17862a 0x1c963c187249703) (w 0xfb23c1c2b107d5 0xed41d68a9b05b2 0x18fc1894b839666 0x18fc5b88594970b)) (q (w 0x2dc618c83130416 0x2e1e11784190b7d 0x9e25c4cb6909b9 0xecc1974b8b8752) (w 0xb40178318971b 0x232425c88d6971f 0x164c3d487449723 0x160420f840709ba)))))) (q (q (q (q (q (w 0x1ea615989c08e8b 0xc424e0c0530b7d 0x12ac2244b938c86 0x2e5e3218314972b) (w 0x16ba34ac6950009 0x26c0db4b99883e 0xeee1e083ba9737 0xc525cec2750731)) (q (w 0xaf41974b9f844e 0x196c1e0867f1743 0x243c15c83329747 0x16042d54ba585de) (w 0x2ade55b8314974f 0x6da38bc7190e2d 0xaee1df83350576 0x18aa5d4c2b10669))) (q (q (w 0xeec4874bab8956 0x107c2c085ac975b 0xee65d283b8975f 0x285a5d8c3b3121d) (w 0x191a5d9c2ef1746 0xeb41f54bb58186 0x1c0804bb783ca 0x16c1974bb9801e)) (q (w 0x2ef615b8a5c9777 0x2efe1c3837704f1 0x2f0613682750735 0x2f0e5df82b715c9) (w 0x2ea61d78ba907d5 0xf5a5a6c4b91699 0x1a025e2c5ed12ba 0x18c43298323073e)))) (q (q (q (w 0x2f260918974978f 0xef43404bcb85de 0x23d25e6ca5d04f2 0x12540514bcf880e) (w 0xbee10382fa8147 0x10c230bc5e50c2d 0xfec21a443187f6 0x161e1ff8586886b)) (q (w 0x1052264c3fd0991 0xfe420b441587f2 0x92e102824a882f 0x932127c205049d) (w 0x178c301424d840a 0x18162f186048c07 0x8aa303c5e30c0d 0x80c114422b8406))) (q (q (w 0x8b6101822c8453 0x31a541c3f91505 0x80c3d440c7869e 0x8de0fe8236869f) (w 0x104211cc1fd0471 0xfcc214441187e2 0x8460fd82108853 0x160a307c5dd0c1d)) (q (w 0x7ec10945838bbe 0x1ea640c8a9c8427 0x2eba4afc1e712bd 0xe3459e4a9d8b92) (w 0x28562f18a14967b 0x2d725adc11116b5 0x78459c4b5d84ee 0x245e15a8916975f))))) (q (q (q (q (w 0x1dc24dcc2031371 0x7ec49947718b8e 0x1a4e34980049267 0x12345c68b0009) (w 0x1ad405e40058d22 0x1a46371826a817b 0x9aa35ac6e504d5 0x1cbc226426b8dd2)) (q (w 0x1b9639a844c8dc7 0x160a226c7370899 0x1e3c31c45838ec6 0x19663cc86588c73) (w 0x1aca31cc79f0c71 0x1d7c36346b38f0e 0x1b4e38c86d28d8f 0x1a4205ec7190179))) (q (q (w 0x1e5c34546918f2a 0x1ad63cb86b48d17 0x1aa2371c7970dc5 0x1e4436c46a98f22) (w 0x1b7e3c886de8db3 0x12374c7910e35 0x1dec13540058ef6 0x1abe3a986ae84d7)) (q (w 0x1a4a367c7530d9d 0x1d4c37246938ea6 0x115622a80188dcb 0x621fec3fd0031) (w 0x206c00c43f987f2 0x1c6e45c80188e33 0x621f7c3ef0031 0xffc00c43fb87f6)))) (q (q (q (w 0x1146228801887ff 0x6222dc45b0031 0x22c400c472f9096 0x1cde45280188e6b) (w 0x623a9c88f0031 0x22a400c475f9182 0x1dee43d80188ec7 0x623c3c8b50031)) (q (w 0x22b400c478f8fae 0x1e5643280188f23 0x623cbc7b70031 0x5c22e40198ff2) (w 0x1e6640f845c802f 0x1172006c00d08b9 0x20e43cc40138026 0x161e104858688bb))) (q (q (w 0x1c62063c207018d 0x20dc38d471983f2 0xfbe40e83ee8e37 0x160a1ffc20907fd) (w 0x203439745838402 0x1cd641787348e5f 0x1d4a39bc8230e6d 0x21043af47539032)) (q (w 0x1d8e41387628ebf 0x1e1a3bdc8150ef5 0x1f2c3c747879066 0x1e4641587908f1f) (w 0x1e5a3cac8110f29 0x1fb400c47978f5e 0x1e6654083348033 0x1cb21eec3dd1785)))))))) (q (q (q (q (q (q (q (w 0x17243a2472d8baa 0x49c08e87528e8b 0x1ebe2f585a08f3f 0xba617482e71421) (w 0xc5455b802f0455 0x4c00b88bc8f6f 0xfe23ebc901001a 0x16fa3fcc127023a)) (q (w 0x1c14191481b8486 0x20e658b832e903f 0x212e302829b0ced 0x198c55b83990625) (w 0xbcc18a48658c7e 0xeec198487b843a 0xb342f68baa911f 0x22a620f886e914b))) (q (q (w 0x22b6177821b0629 0x1e52425c84b0ce5 0x2ef2458c127023a 0x22e634188b5851a) (w 0x23061f583e70d02 0x2c5e2ab8a81876e 0x2efc1ee83b507d5 0x273e4e7830287bb)) (q (w 0xf9c16982d91715 0xebc1f54b8b87da 0xf761ee83e69757 0xbc45dec0390621) (w 0x18b43344b5d96ba 0x2f0e48c892d0b22 0x283e25e84bb141d 0x11225e8c0dd09a5)))) (q (q (q (w 0x3744e84bd3894e 0x2f5e56584d297ab 0x2f6e06e8bd9829e 0x164a547ca8f0891) (w 0x33431983190416 0x18125eec4d30996 0x24645ee4bdf852e 0x11dc5ef4be192ee)) (q (w 0x25dc4f1830497c7 0xa444de49e39386 0x1a6a4dec67b0cee 0x196c340469b9526) (w 0x2f9630486229527 0x2d761788b5d0625 0x2f9e16c82d304f1 0x11325f4c1090d19))) (q (q (w 0x1cda5f5c49f094a 0xbc455f4bed81ee 0x1824298867c97df 0x28461758a1097e3) (w 0x19742a784c31455 0x131409780ca9457 0x2fce07b816d05e6 0x4245fac2ed0645)) (q (w 0x162e2c5863897ef 0x181231cc5571525 0x15343eb4bf988ee 0x2ff6304862897f7) (w 0x2a4a5ffc097036d 0x300e2ab8c01876e 0x1fd235cc0050d71 0x13aa602c7b503aa))))) (q (q (q (q (w 0x11dc33b4c078aae 0x1c9639284489813 0x1a4a5fdc55517f5 0x5c3a94c0b819e) (w 0x1882606c00d0026 0x30464ca8c0f8bd6 0x2aa5ffc13517fd 0x15a2609c097010e)) (q (w 0x120c31044a5894a 0x2fa60868be8982b 0x22fc60bc5ed0b1d 0x30661f883f7115e) (w 0x176c2f0866b1205 0x30761d983e29837 0xcec1d2826b0e15 0x307e2f08668874b))) (q (q (w 0x19b230fc61f0ad1 0xd761ae8c218cae 0x308e09781351179 0x30961fa83f10995) (w 0x16b2613c3c31525 0x176c60f4c298c6a 0x30ae13f8670983f 0x19a2616c3591841)) (q (w 0x1ae40784c2f9532 0x12e02585ac81e3 0x1ae615382a3174d 0x2e9e24084830b51) (w 0x1a02025c0490095 0x196c1e18c318aae 0x30d631a83229867 0xf5261bc5810b1d)))) (q (q (q (w 0x30ee1cf8c3986a6 0x3c254cca990cd5 0x12a422440f1816e 0x34c05d84cc987b) (w 0x5c00987348177 0xa046154c3f801a 0x310608384f09857 0x1d9a606c89d1819)) (q (w 0x163a621c46108c6 0x1d8a622c5db0bbe 0x236c00b800d0026 0x159c5038448988f) (w 0x1c2e38583a6940f 0x132a504ca090ad1 0x1c441ea4c498976 0x14743eb4c4b8d86))) (q (q (w 0x1c9c2244c4d8a4a 0xedc3414c4f8d8a 0x314e205844498a3 0x8aa62ac9f70b1d) (w 0x2a1a62bca87156a 0x1c143bc4c5986a6 0x297e52f83d498b7 0x25d262ec9191889)) (q (w 0x17ac3b34c5f826e 0x17b43154c61932a 0x2e0e0f08b8298c7 0xc42632c4a9140d) (w 0xc52633c2070406 0x6340804c698c7e 0x13cc32085be98d7 0x2f841a98a9e98db)))))) (q (q (q (q (q (w 0x31c62f6876698df 0x31ce3f6838118cd 0x31d64788b830f7d 0x31de38689270645) (w 0xf6a63cc6550cd1 0x25761b385f512ba 0x16fc2dd82bd0495 0x161e2f385868497)) (q (w 0x179e2b189790999 0x185a5decbbd0625 0x2a4c5068c7b8582 0x3026604899498fb) (w 0x317a63fc4c507f9 0x2ff43414c5f85de 0x315e5d98c5697fb 0x2a1a640c0970155))) (q (q (w 0x2ecc62b8675052e 0x1b461e4c578cb6 0x320e033814c987b 0x532642c0dd0999) (w 0x1ae41ec4c878872 0x10142fb858e8d73 0xe7c2ab86849913 0xfcc1f884429917)) (q (w 0x110c0338428991b 0x274c26544298892 0x103448a4c8f8eda 0x324649689770bee) (w 0x324e1d182330641 0x2fa464ac2350649 0x325e37586e70d26 0x2cc04b80830ea5)))) (q (q (q (w 0x8ec1974c998162 0x327614282109937 0x18b434286090b55 0x16f264fc66d0ca6) (w 0x19aa2dbc5bb0b6e 0x123c21a4ca186c6 0x1742194ca38b66 0x329627c864c8867)) (q (w 0x14aa653c4a70abd 0xc4a229c52f08a6 0x185c33f452b81f6 0x32a64968b768a5f) (w 0xcc23c818f0125 0xce05680b1051e 0x63e08d81210e5d 0x1362147c4c90c8d))) (q (q (w 0x1932655c9230a62 0xecc1ee4cad89f6 0x12ac39288a487bb 0x274c3d18b1e8e4b) (w 0x2c7e2c7876d0ed6 0x136a028c0511381 0x136a4e0c7551246 0x31543384caf8c5e)) (q (w 0x158a658c3630bda 0x18bc52d49c19382 0x32d603b81669967 0x244a65bc09b035d) (w 0x12b45524cb99246 0x123421a4cbb859a 0x1314246c4ef09da 0x76c0908164997b))))) (q (q (q (q (w 0x10742d44cbf80e2 0x2a8c2b44cc18c16 0x27dc3384cc38c52 0x584027816693ef) (w 0x24245f885a8998b 0x29043384cc7883e 0x101c5bc89089483 0x2da65b489089993)) (q (w 0x260a115c22b0631 0xf143404ccb838e 0x333e4ac8a6a999b 0x157c316843d0b59) (w 0x2a7c3ba87550cda 0x1d1c3a48923125a 0x10f620f84b91212 0x334607c807702b9))) (q (q (w 0x334e2e785850b35 0x335604d82b10155 0x1cba5d0c2c11741 0x243a66bc12d0266) (w 0x185a5ddc2ef1776 0x16d430b4cd98926 0x101c5e84cdb857a 0x337602d824c97a3)) (q (w 0x337e1ba8be714cd 0x33862e785850b6d 0x16a2671c5cf0c95 0xfb2672c4df12da) (w 0x305a673c1ed17ce 0x25b42d64c178b02 0x33ae227852899d3 0x2d425d7ccdf175d)))) (q (q (q (w 0xedc1f38683056e 0x297266fca6703ae 0xeec34186811742 0x33be20389ca99db) (w 0x2e52678c5810b92 0x27745984cf380da 0x32e435f4b319246 0x33d63c984ce9973)) (q (w 0xe2c5464cf7880e 0x33e607f8b9e951b 0x33ee2c085c70b21 0x69e0d081a70329) (w 0x33f629984bf1381 0x24be52b892f0ce1 0x30ac1ed4cff8be6 0x8cc5084c2b86ce))) (q (q (w 0xc9e193832317ee 0x1372283c5070999 0x16143234a118222 0x340e17283049a03) (w 0x5225edc1c117b5 0x1ec4ff4bd797ae 0x341e0e085689a0b 0x1d1c612c9771849)) (q (w 0x34261f983f51422 0x522685c0db0291 0x271c1824d0d839a 0x1a0c16181b69a1f) (w 0x344e10e83189a23 0x2c92521c78d1485 0x151c3414b258a82 0x345e4ea83049a2b))))))) (q (q (q (q (q (q (w 0x58268cc0e90609 0x152c3414d1b83ba 0x196c1c386749a3b 0x1b641094d1f8bfa) (w 0x348e32d89e69a43 0x2d4a40fc81f0e99 0x255a692c65b078a 0x3745eb4d278a46)) (q (w 0x15ea5ebc111037e 0x1be43b74d29895e 0x34b60ee83e69a57 0x34be27d81f502c1) (w 0x34c60ed807d02b9 0xd8c699cc7707a9 0x1cfc3938c8c9a6b 0x34e60e08a569a6f))) (q (q (w 0x323269dc6090b51 0x34dc2654d3d894e 0x12641f883f51146 0x212269bc4fb13ca) (w 0x1742764d3f8baa 0x10b42784d4189d6 0x22aa6a2c1351a87 0x10542cf4d479a7a)) (q (w 0x7642bb4d49945a 0x13ec68487d49a97 0x38c2674d099156 0x30626a6c3f107ea) (w 0x22bc2e684431566 0x13226a7c3f107e6 0x342445145158a2a 0x3546036814c9a13)))) (q (q (q (w 0x31ee33e8c7b0d01 0xc126a9c5c50c95 0x10b42794d55819a 0x355e1d683e2885b) (w 0xf526acc63d1a81 0x4840ae4d5b837e 0x357e2a585789abb 0x181a6a1c1291a85)) (q (w 0x16142cf4d61853a 0x121c24486829ac7 0x359e32688ba9acb 0x15d2531c36714c5) (w 0x18a22bac52103b2 0x181a6b4c2cd0956 0x174c3274d6b8536 0x13d468488a69adb))) (q (q (w 0x21e42ad88bb1ace 0x1c9c2e28d4710f3 0x18242ab8a0c9a13 0x277460c85a91a8f) (w 0x323439187211232 0x129c2e283f707e6 0x22cc2ea88791156 0x331a6b3c8490ba6)) (q (w 0x24644ee8c190cb6 0x229c64687230e42 0x174c2ea88b31ace 0x34243a484a71092) (w 0x22ac1fb83f50b8a 0x168a43cc64b10f2 0x71c1ea4c198416 0x331e21a84ea991b))))) (q (q (q (q (w 0x22ea684c24504c1 0x153c276487990f2 0x130c2764d678986 0x35c612182609adf) (w 0x34fe69f864f1175 0x22ea6b9c5d11091 0xe7c1e94d3f9a7e 0x35de09188789aeb)) (q (w 0x22dc40e83bb0f31 0x8642cf479990f2 0x35ee24c85789af3 0x16146bb8d790f31) (w 0x16b23cccd731092 0x1c844ee8971045e 0x13ec45585cb1a7a 0x35dc3cc88b31176))) (q (q (w 0x21e41fb83f31a7e 0x1c8c4bb8a6a8f33 0xfd42e68d3d1a7f 0xf0c19748af915e) (w 0x1e6445788a29ae7 0x1e6465688aa8f33 0x309439147999176 0x22aa457c8a31a7a)) (q (w 0x2122457c8af1a6e 0x2a0c0188c259ae2 0x17143cc8879082e 0x105e45785cb1166) (w 0x21e4018803d1849 0xb0413c4a838b8a 0x864199833505ea 0x21e445b881d0486)))) (q (q (q (w 0x1054239859d1092 0x33842c28a830ff2 0x17142e588b3082e 0x1e6443c881d115e) (w 0x3d418a44179176 0x5cc0654799843a 0x5d60ba835082e7 0xf523fcc21d1449)) (q (w 0x38c49a48af86c6 0x24f649e8324916f 0x4c00680170e6d 0xef45f74a83919a) (w 0x3d407e873697df 0x13b42178c7e984b 0x25c4cd4c7f89e2 0x87417883109337))) (q (q (w 0x269616789a49a6f 0x8da69ec03d0451 0x35c62d485ad0556 0x33026bbc5851035) (w 0x79458b4cc18b96 0x35c07586949af3 0x196c1e28c309afb 0x4c00b878e9863)) (q (w 0x2c226bfc7e5001a 0xd2c0bb4b09817e 0x360631e8b528697 0xa6c6c1c34304f1) (w 0xcd26c2c6770ce6 0xac12e4d878246 0xb412e402b806a 0xba41824d898072)))))) (q (q (q (q (q (w 0xd2e1a581b085d3 0x35da6c5c4fd02c1 0x34843734d778ba2 0x363614286709a43) (w 0x363e16184950c2d 0x270c1b58d8d0605 0x9d41ca4d8d925a 0x7e41dc439584da)) (q (w 0x12e43a24d91906a 0x2a744b684de8e8b 0x41c6c84d93883e 0x36460a7814d019a) (w 0x2ad418980bf0e31 0x2eec197823b142e 0xbbc41a81f9121e 0x174c6c988309b2b))) (q (q (w 0x3f45cf4d9783fa 0x2fc09987189b33 0x366e55a82ef0626 0x7e441a83bf142e) (w 0x161c1a68bb49b3b 0x90412182790e32 0xbbc41a81f9042a 0x2ad46ce83331016)) (q (w 0xefc50b83110626 0x2ed617781f9106a 0xc445da821d1015 0x20d40fc83bf142e) (w 0x36544054bb585de 0x3fc38c4bb5976a 0x6fc3f58d958266 0x2fc6ca4d9d817e)))) (q (q (q (w 0x41c62581489b2b 0x1fac1b48d9d019a 0xe7c5da883f1b2a 0xa346c44c4b9776) (w 0x2d261968b491b3f 0x7ec2ea869d1059 0x168c2f5892e9b43 0x13d432388290b0e)) (q (w 0x41c351882509c6 0xa341cc83471062 0x90c6d0864f04ca 0xf1c1778b49065e) (w 0x2ad41b48d9d019a 0x208401680390076 0x20fc05f8c4b0e32 0x202c6ca87eb176a))) (q (q (w 0x138e2e9880a805b 0x20c420f8a970b59 0x209441084b909c6 0x7f43258b3b0b8a) (w 0x368440544e38402 0x94c1dd832e8fd7 0x24be405883503f2 0x98c36180631b21)) (q (w 0xd0c1ea834f0e22 0xbbc41a832f073e 0x161c5664a9786a6 0x8ec12187191342) (w 0x1fe410d8a9700b6 0x20a40e681f91016 0x2adc18984e3125e 0xbbc083802d144a))))) (q (q (q (q (w 0x138e2538a08805b 0x2a6c38cc3af1935 0xb440b880b1b36 0x265c177883503f2) (w 0x7f420f85ac805b 0x2f2c3e441f98402 0x101c2c9402d805a 0x4e609c89ae902f)) (q (w 0x7ee10081fb102d 0xb441d4835905a 0x24be1238b6a805b 0x20ea54bc6450629) (w 0x181433a4b498c9a 0x13ec41d4b6b8a3e 0x192c41d4b499692 0x284425c8820976b))) (q (q (w 0x2a7420f8777146e 0x2cec4168831104a 0x2ed440585d50ba6 0x7f45a487c91076) (w 0xca25a4c02d1026 0x1de45498705073e 0x365c4188531153a 0x7fc0fe864b0ba6)) (q (w 0xca62ea864a83ff 0x204c08881ff105a 0x351c2d5402d805a 0x20c40fd876513ba) (w 0x20842ea85d3105a 0x7f401688250c96 0x2082016cd530402 0x129c3bb8a651556)))) (q (q (q (w 0x20b44188a9d083e 0x20a40fe85d50ba6 0x1f2465288251692 0x20ec405864b005a) (w 0x18242988682805b 0x7fe239841483fb 0x806342863d09e5 0x20fc32587eb1041)) (q (w 0x2df463f402d805a 0x15a23f5c1df024a 0x7746ab48138952 0x20fe1b98d369053) (w 0x20ea5a4c1bd029d 0x123c526402d805a 0x1882625c5bd176b 0x277c0fd4d578c12))) (q (q (w 0x1bdc4e984cc83f7 0x11ec14e86049b23 0x365e1db83e69b2b 0x20c441681fb03f1) (w 0x192c2e285d30baa 0x7e6410883b1016 0x2afa0fdc4870af9 0xa44302448785ea)) (q (w 0x17142ea8834905b 0x1bd43b5864b1042 0x2b5c407480b9016 0xb64058821005a) (w 0x1f240fc8ca51049 0x1ec0b3402d805a 0xb6016883a83f3 0x10523e4c63f0661))))))))) (q (q (q (q (q (q (q (q (w 0x105c3ea403d807a 0xfde1fb8582882f 0x105a2c1c47b1ac1 0x173445247d59a9a) (w 0x203e32d88649017 0x3022410c00f1979 0x20bc63a48258cb6 0x20d60e08bd49063)) (q (w 0x1c9241dc2cb12b9 0x75464c47258b9a 0x1e66179879890cb 0x66623884750331) (w 0x2296003800f18d5 0x257601680d91815 0x2b5e33d8d950335 0x132a5eac20f060d))) (q (q (w 0x12e42038c09968e 0x197428e89ba9817 0x1cee39d8a9c8cbb 0x24f649389231279) (w 0x107c260810b09b9 0xc1c695859298d7 0x3266280857698eb 0x52265ec3c30d01)) (q (w 0x3f43cf4cb99972 0x358608886a29a9b 0x267631886371339 0x365625385ed1481) (w 0x16046cdc41f0b51 0x30fe4788c3e9b3b 0x17b452b8bc30ead 0x1b8c3a785369787)))) (q (q (q (w 0x368e20f84dc9b43 0x18cc20285ef0b1d 0x2a7462d83249b4b 0x36a626184f29b4f) (w 0x6dc0dc81d302ed 0x44c17683249b57 0x36b6155860e85db 0xb434386b701d9)) (q (w 0x32d607e8cb481db 0x36be08f80f502c1 0x1f5a6c9c1071b25 0xfa6d8c5590aa2) (w 0x184c2e04db38b06 0x36d630986848b83 0x1e426dbc23d04b9 0x33ea6dcc1210236))) (q (q (w 0x17945a149f793ee 0x7ec2bb4b438b86 0x157c4b1891283f7 0x44c08a80ec9b77) (w 0x150c2794dbd8222 0xa8c15586289b7f 0x37061db8b528547 0xf4a6e1c2431719)) (q (w 0xa646c14c7798ee 0x269c0ca8197057e 0x12408c42bf8366 0x13c208cc3230642) (w 0x326c1c04f00a6 0x1a1a6e2c4b1095e 0xb40024687805a 0x1a2e016868a800b))))) (q (q (q (q (w 0x1a52507c02d141d 0xb43464695805a 0x1a4e01686928d1b 0x1bb2375c02d0dd5) (w 0xb437346ed805a 0x1a4601686908dcf 0x9aa35ac02d0d69 0xb44d6426b805a)) (q (w 0x3c601680f0935b 0x2fa21d2c02d0749 0xb464b4be9805a 0xc9e0168326992f) (w 0x35f2174c02d05d1 0xb46904d7d805a 0x34862ea864e805b 0x371e03a824104c5))) (q (q (w 0x37262e985d511d9 0x372e46184f90fb1 0x373607980f91179 0x373e34986e10471) (w 0x8da6e8c6930dd5 0x2dc02586930dc2 0x374e36b8212846f 0x1a926eac07d04b9)) (q (w 0x1f40b246a58d0e 0x201c3f387c303ce 0x3766506888a9baf 0x33ba6edc5330bcd) (w 0x44465c4cef8b02 0x3400987909bbb 0x11326efc8e7002e 0x106c2214de18d2a)))) (q (q (q (w 0x71c2b14de38936 0x14342498d7e9bcb 0x258423b8ae51526 0x379e1db8383132a) (w 0x37a6131802f04bd 0x1fea6f5c63f0ce5 0x2a426f6c0e301b6 0x66a6f7cb2f0c62)) (q (w 0x2a2214ec29d0536 0x2d9c2c74a89840a 0x31fc21a84f096cf 0xc1401289329be3) (w 0x8942d14df38606 0x10846be83f6844b 0x1a2c08b43f7883e 0x91421785be822f))) (q (q (w 0x14d429987309beb 0xcc411d8a3a9bef 0xeec3424a3b866a 0x37ee1b08d189bf3) (w 0xc8a6fec4031bc1 0x16726ffc2e50222 0x14c526403d807a 0x35ee6bd84429c03)) (q (w 0x380e2f185e90ce9 0x2c7e1b685ed163d 0x366a702c5f51359 0x33741984e078c6a) (w 0x107c2214cdd865e 0x24f6088893c9c13 0x2842705c20b0b39 0x166a706c3250c6e)))))) (q (q (q (q (q (w 0x57269ec59d1a7a 0x44c26d4e0f81f2 0x384e20f8b309c23 0x57270ac2ef065d) (w 0x86c1304e17824a 0x3ec1cc4e1980f6 0x331a70dc311062a 0x107c5b44e1d9a82)) (q (w 0x109c08a8b8896d3 0x387e0e683d89713 0x3886079811b1a61 0xc82711c3c316a5) (w 0x30a638289dd1852 0x389655586191b39 0x2da2713c12509e1 0x10d25b4c92313ba))) (q (q (w 0x18344d6405f80be 0x27ce4f98dfe9c53 0x2c762f285e91639 0x17942f483b70cfd) (w 0x32c62038cb09c57 0x1b82716c75714b1 0x163a717cd710d26 0x107c5554e318ed6)) (q (w 0x23e465288cd11b6 0x192c2ea88f10ba6 0x1f940e68a4691b7 0x157c3ac8a0511b6) (w 0xe7c2b588e7094e 0x31ec33f864d0a62 0x38ac44e84590bca 0x380c1a9864b0ba6)))) (q (q (q (w 0x178e2f485e30ce6 0x24642c784071199 0x129c0e685670eae 0x227447c85810b8a) (w 0x178c48285ed1c56 0x31ec29885d511e2 0x116432585d30bd2 0x179458e88e68bcb)) (q (w 0x31ec2988ca68bcb 0x1db44c484590bd2 0x17b446684070b1e 0x16042f189050b8a) (w 0x175447885d311f2 0x32b447344598c96 0x11662f287e508b2 0x163c2f1cab30885))) (q (q (w 0x17a632a89ac8bcb 0x26b222cc45910b1 0x1afa2f8c5f10bde 0x29bc53547e59662) (w 0x2f4244ec66910b3 0x10d2466c6f713a6 0x101c267405980b2 0x239e0688c9691b7)) (q (w 0x522478c3b107d5 0x32742c748f98212 0xb9c18149058b26 0x38c20389e29567) (w 0x2c762038c4893c7 0x310e2f78c430c55 0x3276085810f0d29 0x380e32b835b0cd5))))) (q (q (q (q (w 0x38ae1b382cb07a5 0x22ba354c6a90dcd 0x1147064e33839a 0x1b72706c111008e) (w 0xe7c1ea46b58d6a 0x1ad635a82389c6b 0x362a71bc5f30c41 0x18b42d54e3981f6)) (q (w 0x383e03d8e0e9c77 0x1b9a71ec1150d19 0x8d45c44e3f8742 0xf2c25289ac9713) (w 0xab42d544a58746 0x1435e4e418552 0xc420a41198232 0xa1e143862a8d7b))) (q (q (w 0x25ca5f0c40717c1 0x18dc51f4973880e 0x390e37c89771bf6 0x2402722c0eb0d19) (w 0x11fc314445988b2 0x152c613447f8906 0x391e1b4866c9203 0x238c4018d2311f9)) (q (w 0x392e20684ca9c93 0x19aa726c4b911b5 0x10dc0a54e4f8cae 0x5bc0d74e5189ba) (w 0x12e472884ce9ca7 0x3956166862a9ca3 0x395e22684210d29 0x113272ccd650969)))) (q (q (q (w 0x8341854e5b8836 0xd647274e5d86be 0x102420d8de09cbf 0x398e1c183ec9cc3) (w 0x379e3e78de70fd1 0xea41d7820504f1 0x399622c83310666 0x1e362f085df0f19)) (q (w 0x1682733c4030899 0x24044704e698bfa 0xd6c5594e6b9106 0x39b673384ca9567) (w 0x39be47285231009 0x398620184211cc1 0x39c61038205065d 0x1a02739c11309b9))) (q (q (w 0x184c5064e758766 0x2fd60898bf49cef 0xeb273cc5fd0451 0x116413c43ad88b2) (w 0x26e622c89b884f3 0x299a1dcc4590771 0x11643964a6788b2 0x28ce22c8a328e5b)) (q (w 0x284a1bcc45906f1 0x116454d4a1388b2 0x2d4622c8b509537 0xd3a5b6c45916d9) (w 0x11641dd434f88b2 0x2ede22c8bb68777 0x285a5dfc459177d 0x11645e64a1788b2))))))) (q (q (q (q (q (q (w 0x2ece22c8bb2979b 0x2cca5d6c4591759 0x11644474b3388b2 0x3622c800c911f) (w 0x2ce25c5c4591715 0x11644de4b3988b2 0x2f9e22c8be6937b 0x5a009c4590025)) (q (w 0x11645c1401788b2 0x315e22c8c569707 0x33b21eec45907b9 0x11645d74ced88b2) (w 0x337e22c8cde975f 0x3612673c45919cd 0x11644d24d8588b2 0x371622c8dc4934b))) (q (q (w 0x20a215fc459057d 0x116451d482988b2 0x37e622c8df89477 0x218222cc4591511) (w 0x2dc08b4a899802 0x7943ee4117882e 0x7d43ff4e7b83ba 0x343ca4e7d83d2)) (q (w 0x3a0609983349cff 0x1baa741c4811b41 0x2e343bd4e858746 0x3a2621c862a9d0f) (w 0x21d2745cba11bf1 0x5c3bd4a899512 0x75c3d64e8d801a 0x2692602cc0503c2)))) (q (q (q (w 0xedc1f583e706e6 0x1f2c3e98e7b1d1f 0x3a4628d8d7e9cf7 0xf9a749c37f0759) (w 0x25646d14e95875a 0x3a6611d8a9a9d2f 0xb544d28a5d090d 0x75c1db8c1d059e)) (q (w 0x5c0098e7e983b 0x3a6e16a83ac9cff 0x3a7e1f38e9d87da 0x3a1a750cd8d1be5) (w 0x81c0058011040a 0xf0c51d4e87802a 0x399a752c1231d47 0x18fc3404e679afa))) (q (q (w 0x3a9e09183c312ea 0x18b42848ba71b41 0xeb44d283e2974f 0x3aae66f88009d53) (w 0xc4c4dc82f11349 0x26e61c18c670632 0x3ab600680170e5d 0x3abe1d689a507d5)) (q (w 0x3ac674f838706ee 0x27a430b85b504b9 0x19f413682d5042a 0x55c29484570c0a) (w 0x3ec74f847703ea 0x25844dc8c67132a 0x18820abc65b0706 0xeb41f2446588ca))))) (q (q (q (q (w 0x20fc6338d1f134a 0x2daa0abc38302ae 0x26944de883f0cbe 0xe0c73182cf167a) (w 0xf9c1d489a4937b 0x26945d549e987da 0x2dae4f48377177e 0x6da5d5c3c504f1)) (q (w 0x398e09080a10696 0x3ace42f80e30fa1 0x9e417a819d06a1 0x12c6b8419d9476) (w 0x35c6041803e9477 0xc0a75ac3630ce1 0x17446b14eb78c62 0x37cc13e83d29ac7))) (q (q (w 0xd7c3754eb98606 0xda43f74ebb86aa 0x1f74071886a9d7b 0x3b0675b866c9d7f) (w 0x1372761c3cd0c55 0xc52762c1150842 0x164a763c2070406 0xf145494ec98b02)) (q (w 0x344c766ca171d97 0x363c0db4ecf9d8e 0x34461e28d109da3 0x1f3a745c65b1d15) (w 0x29b653687c701d2 0x3b4e43680e30fbd 0x19e404380890c09 0xf146da4ed58336)))) (q (q (q (w 0x3b5e30486829b6b 0x1ffa76ccd111799 0x362a76dc1d303be 0x156c09180cd09aa) (w 0x3b7e0e98d8a9dbb 0x285a770c1d30fdd 0x26fc7638ab71d16 0x7c47474e8b85de)) (q (w 0x3b962f685949dc7 0x326a6b1c21d1ac5 0xe2c3d48ee78776 0x25d23d4c81905de) (w 0xe147574ee9820e 0x13721bace9f06ea 0xb4405543859d06 0x6540cd81a31466))) (q (q (w 0x13f46824eaf8106 0x3bb604d80aa9dd7 0x22a2777ca3312ad 0x3612778c4191aee) (w 0x3bce32d86810782 0x3bd607980f90f21 0x9e277bce8707b9 0x66c0cb808702de)) (q (w 0x115c6d54ef99466 0x3bee6c78dab8c2e 0xdd277ec1dd1d61 0x18fc73a4eff83b2) (w 0x2f0416a8a5c9e03 0xecc4f48e7507d6 0x217448088449e07 0x21dc758888a9e0b)))))) (q (q (q (q (q (w 0x3c0c4504f07902a 0x8745434f039082 0x3c2e10a8e649e13 0x242786ca29099d) (w 0x85476a867908f6 0x344c0cd83190c7e 0xe3c07d89110a56 0x379e6f387d29dab)) (q (w 0x185a787cbb116b5 0xb540ce4dc39b86 0x6761d983e5059e 0x45a788ce6109b1) (w 0x1474606411781d6 0x3c560f48e8e9e27 0x18271cc1d31c71 0x14ba78bc23d013e))) (q (q (w 0x3a9c31f82430ab2 0x14be1e1897512e2 0x1f4278cc2391461 0xbbc7874b35966a) (w 0x41c5d887d3020e 0x3c6e0b682be9e1f 0x1f1c07b80ff0f1d 0x1efc3cc87969e3b)) (q (w 0x3c7e03a807d00f6 0xc0a790c6010cf1 0x2d6a791c35f041a 0x45a5adc10713ae) (w 0x34447774f2581c6 0x39dc7774f278a46 0xecc16a83ea9e53 0xbd46e1867e9e57)))) (q (q (q (w 0x2f041cd8a5d0a8e 0x3a7c1d98f2b1e06 0x370e7838e871dee 0x28c2743c54b1e4d) (w 0x183e3078dad0746 0x28c26d6c5231e51 0x3bde11c86eb0742 0x3a32756c0131d59)) (q (w 0xd7c4994e8d8026 0xea413c40298052 0x24ce30686288753 0x3c0e3b289231211) (w 0x2fd411cc2a90471 0x1540d942ed85da 0x5bc7544f07836a 0x3aa41d68f069d53))) (q (q (w 0x3ca675481969e4f 0x242046c08d0019 0x64c1f1847905b6 0x24675483ad1e52) (w 0x3a0223cc97711b5 0x2e144da4e818482 0x18c12e49b58706 0x3ca60f28b6a9d53)) (q (w 0x3572736c6951cd9 0x46c78d4d5d80ea 0x39c06a8e6c9e37 0x34b674e8d2c9cdb) (w 0xddc5dbc9a5176d 0x3a766968377870e 0x9721d4c3af0751 0x37f21d7c23d00ea))))) (q (q (q (q (w 0x4cc3c84dfd8812 0x38434a4f2d825a 0xfc46fe4f2f81a6 0x3c6e00a8f1a9e63) (w 0x972799c3bb1b0d 0x98279aca170566 0x392a79bc2450ba2 0x3bc453c4f3992ee)) (q (w 0x23f44198f289de3 0x77c74e4f3b9132 0x3a476d815c9d3b 0xa0c1094f3d819a) (w 0x3bce2918ef29e7f 0x2db47a0c2cf16a1 0xdb45b749e993d2 0xbbc41c4b6f947e))) (q (q (w 0x80c51288109073 0x2adc77383789e87 0x22f2773c2ef0626 0x2eb27a2c133025a) (w 0x25b454e4f47842a 0x312c2df4f499b46 0x1f9a7a5c5d31897 0x29b27a6c80701ba)) (q (w 0x2d627a7c873195a 0x41c117886f1152 0x192c4ba832f0ba6 0x1a04341863f0c12) (w 0x3d0c77388730786 0x25544b68da29ea3 0x16fa4b6c86f1152 0x13ec0b04b6396c6)))) (q (q (q (w 0x12e47a84f5383d6 0x132422b86169ea3 0x168a7aac6470d0a 0x2a8c3144db39b66) (w 0x3d662988f509eaf 0xcbc12e828d0775 0x161c5668f549eb7 0x37e441c8ba10486)) (q (w 0x203c7458bad0776 0x135417787f9156e 0x20e629883c7019a 0xbdc34280a31b55) (w 0x9c469882430c7e 0x48c6c38331139a 0x29b41e18ea51d02 0x3d0c2988f591072))) (q (q (w 0x3d0c7734839819a 0x23d45e78592959b 0x1ffc06e87dc9b0f 0x282c7788a069b57) (w 0x5743d98063039e 0x281e25381d31a62 0xde411d83c1065d 0x191c06283fc9d03)) (q (w 0xcbc1218e8b8b0e 0x203c5d683bb1776 0x3b9c5128ab70436 0xf1c06682ef0ff2) (w 0x3342a58f509d4b 0x22a4554886c9de3 0x3340918a069ea3 0x3d42503cef110d6)))))))) (q (q (q (q (q (q (q (w 0x13fc32785d30baa 0x1f3c0e6886b09aa 0x21cc778886b140e 0x3347a188391d4a) (w 0x29347008f36940f 0x33846bb82190c22 0x132c4848a7910de 0x1d5475189771246)) (q (w 0x71c2b181230eae 0x1fc45368f4f10d6 0x20e47528873140e 0x3347a184b909aa) (w 0xcbc74c87529073 0xbbc09983bb025a 0x29ac5378b0c940f 0x35de0eb89e8949b))) (q (q (w 0x22c2700c4ff0c99 0x34bc27d81f503f2 0x5e41c087a89163 0x3743cf87d28f53) (w 0x2a6a3cfc7f5175a 0x1ea43cf87198e32 0x28941898ab70436 0x21823cfc0cd05de)) (q (w 0x14c475347a99aee 0x34be09189d6975b 0x22a41f5839d10d9 0x192c4d285d30baa) (w 0x22c44358d2f05ea 0x21841d987a914da 0x3d0c41c879f10e6 0xc3c79a439d819a)))) (q (q (q (w 0x101c03687248f3f 0x9047a283328f53 0x3b9c07b80ff117a 0x3d1241cc83d05de) (w 0x22c61778975115a 0x14c44ee87a5193d 0x13345a6873913a6 0xd4c50b8907193f)) (q (w 0x23ec5de883d0972 0xcbc117823b0486 0x41c05f81010786 0x22c44ba8d2f85de) (w 0xbbc1ce88391796 0x22c61778e809073 0xcbc1218cef0f0d 0x12e409983bb0e6a))) (q (q (w 0x3a0610a82ef0416 0xcbc323823b14b9 0x4cc1dd83ff07fa 0xbbc4588a87042a) (w 0x39c274cc0ff01ee 0x2a1a74cce990786 0xccc10283791e8e 0xbbc5668e99174a)) (q (w 0x90c4d08e8a9d33 0x367c1dd49a18476 0xeec1974d9f865a 0x1fe44d082ef156e) (w 0x289410d82ef0626 0x26841dd8bba9343 0x26861778f43156e 0xc3c17781511eb5))))) (q (q (q (q (w 0x5446cf810082a3 0x8541dd4151817e 0xbbc1978151150e 0x3a2e351878682a3) (w 0x1374040841b0d55 0x19c423386550512 0x248c3d2817f0cda 0x1ce44e9806d0da6)) (q (w 0x6fc2668b550e86 0x12e445987e11006 0x1aae1a984b9193e 0x3f435586a311f9) (w 0x41c50b8e8b0036 0x90c11d822f017e 0xe744d08151065a 0x2ad4745432d9d32))) (q (q (w 0x41c0a88243065a 0xe7474c89a1017e 0x1c093810082a3 0x54c326432d817e) (w 0x54400586ab8202 0x20e44d080bf065a 0xea20a8c9971d32 0x3c247404839842a)) (q (w 0x3fc07b88b1150e 0x22ce63988189163 0x90454388390ea5 0x243c5d2833306f2) (w 0x3dc07f88b31162 0xbbc1ce8179159a 0xbbc38c483982a2 0x22c64df883d0e33)))) (q (q (q (w 0xcb445e80fd1a5d 0x22c644f88b1017e 0xdfc54d83a91399 0x22cc7858a869167) (w 0x20f444f88b11167 0x86c50348b185de 0xbbc5128313156e 0x90c35188989343)) (q (w 0x40455a8d9f065e 0xbbc4d08d4d017e 0xea464d49a1820e 0xbbc1898ab71536) (w 0x193c2e98e8a939b 0x1c6455a810102a6 0x26844e680bf065a 0x3b1a196c1071162))) (q (q (w 0xcb400a800b0d56 0xc6c285432d9162 0xccc10288b305de 0xbbc0a88839065a) (w 0x363c0da4151873a 0x22e0458192865b 0x192a285c1070d45 0x142c43746ab8ba6)) (q (w 0x544439839d0d56 0x1cec5b0450b92e2 0x15fc538473b90da 0x1cea41cc5ad0c5a) (w 0x90c43788730652 0x5441ce850b045e 0xe764bb8aa082a3 0x864563450b899a)))))) (q (q (q (q (q (w 0x202c4a48b768e77 0x23ea458c2d10f86 0x974117823f1e92 0x1ec1a983791162) (w 0x48445e821b1222 0x22c6083883d0236 0x4ea459c06d0f85 0x48445e4949809e)) (q (w 0x26cc04849a18236 0x972048c3811222 0x82c79382d500b6 0x1dac4898ee50a62) (w 0x1ce439f804f1246 0x33405f84cf0276 0xe0448889a10122 0x41c26a883d0972))) (q (q (w 0x1f0c03187249367 0x1c9607d8d3102ba 0x38624e6c51b0fad 0x23ec7a4822f0bae) (w 0x194c48883791b6a 0x162441e88b11342 0x12c43eb48b1820e 0xd4c5934a07895e)) (q (w 0xb1c7444a718bda 0x1e1412e814b1422 0x16c02786c91246 0x4ec3a187390e7e) (w 0xc6406680bf099e 0x17b4538869d0416 0x12e42a588b10fce 0x101c08384d51112)))) (q (q (q (w 0x9e452e8bee809f 0x2b36598877e956b 0x3b8c44f8151009d 0x7ac392404f907a) (w 0x101c41e8ee3113e 0x163c1cf8c348e4b 0x25c382876b036e 0x133c45e87430e7e)) (q (w 0x244418c80cd01ee 0x1a743e1820b14e2 0x7642a585ed0f52 0x1f9c08884070972) (w 0x20f4771889f0e4a 0x29c656589348e4b 0x544444804f0e49 0x1c966438568809f))) (q (q (w 0x41c45887e7039a 0x227c0eb89b29163 0x137448985311162 0x1d1c36084b9020e) (w 0x22c62038c6f0eae 0x4440e687251421 0x204e0e788128e4b 0x1f0a392c7251bae)) (q (w 0xf8c61e89b385b6 0x38e41db81d70fce 0x1c9444f838111d2 0x1c8c3a387571162) (w 0x13f42038c6f0d82 0x5e426a88890972 0x33a4508472591d2 0xb541678ab49163))))) (q (q (q (q (w 0xe041db81d707c6 0x54402787249597 0x1c9625c8b28809f 0x29c626681bf14e1) (w 0x201c25c8f4d0fce 0x201c1b487249653 0x227c4ad8e8e96c3 0x13c41e855b16c2)) (q (w 0xda40e38d9496c3 0x201c5b088e9174b 0x26844a94bef809e 0x1f0c3f38063196a) (w 0x15740e281c11816 0x1d5c4898a570376 0x13f42038c6f0e8e 0x2a6a61ac8e909aa))) (q (q (w 0xb6c1f180b10136 0x20f424c84ad0f86 0x30d661a880698df 0x1d44a9c4fd12a5) (w 0x362c07a80fd117a 0x41c08887e703ba 0x2fbc44f84d5186a 0x544444804f16c2)) (q (w 0x241c1c78956809f 0xac258809296c3 0xb4411f80b10156 0xae50b838d0136) (w 0x212c339846d0af1 0x2682049c65b0a96 0x34c41c6c3190436 0x30d60ef809297df)))) (q (q (q (w 0x3f41878db71179 0x24a639c15d01ea 0x285a049c1df0b12 0x17ac4ca883d1cee) (w 0x1e1416684ab0c56 0x23ec48985310e7e 0x29ac39c89231b46 0xcc5f74c878972)) (q (w 0x1f401584af013a 0x147c3eb8c870f86 0x23ec04985230a32 0x248c0ef883d1b46) (w 0xae25c8a6b0e72 0x22f2019c5231da9 0x24e07a80fd1cc6 0x5743e180631729))) (q (q (w 0x1f5c2a480931a62 0xcc61a85190a3e 0x1cfc393802b020e 0x12e40ef840714d6) (w 0xae47489070b12 0x201c7a681bf15a1 0x148c5b040338fce 0xac3f381110066)) (q (w 0x241c44484b911d2 0x38e448889a08057 0xe745354b61871e 0xe361c68d8a972b) (w 0x3d407e80751179 0x2e525f7cd8b18e6 0x2d844038c35838e 0x2d862ad84b909aa))))))) (q (q (q (q (q (q (w 0x11342b48f390ead 0x22f40208f2f17d6 0x2b44066831305e6 0xe3c29985351222) (w 0x4440e680331382 0x12e40158b610fce 0xae483888910f2 0x12e45b0ce9714d5)) (q (w 0x23a44ad89bc98e7 0xe324adc89f107a 0x2d344e080cd0376 0xe362ad84b909aa) (w 0xe0c1c6853102ad 0x3d340dd809082af 0x12e45a689c1019a 0x14c4600438d907a))) (q (q (w 0x55c1c6c38d137b 0x256e483895b113e 0x256c0888efd0fcd 0x13c483802b113e) (w 0xae0a8883d1112 0x1ec15e82b704b9 0x35741e288bd0d0a 0xde431f854b009f)) (q (w 0x252412e495b862a 0x363c15e82b7036e 0xc5431f8db50d0a 0x21ee1e2821d10f6) (w 0x3fc0c18f071179 0xf142a5887b01ee 0x135441e837903b2 0x252651b8e5090f7)))) (q (q (q (w 0x1bf438189770d8e 0x7ac07d895a9803 0x23cc3cc821d107a 0x9942e8824e92b7) (w 0xe6403d828d04ba 0x357417888bd009e 0x1e6410e8315101e 0x23ec03a8f36990f)) (q (w 0x33407e86a3117a 0x77c2a58c871937 0x368a643c799043a 0x100447d8a9f0e8e) (w 0xa6c2ce85a10ba2 0xc545cb82f10732 0xd4c333821d0972 0x199c4ad8c86993f))) (q (q (w 0x344a4adc8f3078e 0x8743cc895b1936 0x21ec594495b91e6 0x17cc6d0487b9112) (w 0x19b4338847f0caa 0x1e143d283cd0796 0x300439f89d30646 0xb8c5a684cd15a2)) (q (w 0x21ec18c8311019a 0x21e425c895b0fce 0x23a4479821d1112 0x57403d88bc90f7) (w 0x118c221495b9aba 0x366c2418ba71bfa 0x19b4338862d0caa 0x13641b48483883e))))) (q (q (q (q (w 0x1e9479b88fb083e 0x1d449189dd0e4e 0x22f439c873f13a6 0x3ec07e8b0b100e) (w 0x1f9c0ef879912b6 0x41c0888113022a 0x21e425c88e910f6 0x21ee479821d1112)) (q (w 0x74c5d3ceeb1341 0x327c18c4c879c72 0xe745854c9f843a 0x201c0e38c9f073b) (w 0x156c1e384d5190e 0x18fc6664c878972 0x14c418c831506f2 0x73456889c1019a))) (q (q (w 0x12e464387e71652 0x2a7a594c21d107a 0x15a42d087570802 0x1f0c1cc84ad0536) (w 0xc545cb8d3105e2 0x321e333821d0632 0x119c1a085350e65 0x5ec6f2866d0ce2)) (q (w 0x1b4c3ab87a502fe 0x376c3a1897713a6 0x71c64380cd1616 0x1f9c71c880706d2) (w 0x2ca408381110226 0x12e41e3887b0ab6 0x54426a888910f2 0x39b2399c02b11e6)))) (q (q (q (w 0x7d4747487b9d8a 0x31bc6dd4b29907a 0x13c4d0853100f6 0x23a426a81dd1b16) (w 0x3f45cf863f076a 0xf8c54d8bef1342 0x1e6459481dd076e 0x20fc4d2821d09aa)) (q (w 0x1cc609404f907a 0x2fbe41e8ee29653 0x6ec0fb88b316a9 0x12e45f78f4d1d1e) (w 0x142a5aac7e7107a 0x2b2c4038f4d0382 0x13c3f38b5511d2 0xac479883d0972))) (q (q (w 0x3a3a027c733113e 0x13c08887e703ba 0x20f44448733113e 0x17ec6f5404f82a2) (w 0x151c29e87d70a3e 0x326c10e83151d9e 0x23cc3cc8907043a 0x1cce25c80328a17)) (q (w 0x17f46c482b904f1 0x18fc17986750202 0x269418c831107ca 0x1ccc44f8383107e) (w 0x87441e8d230a16 0x2e02080c90711e6 0x87464d450b871e 0x14c476747338f32)))))) (q (q (q (q (q (w 0x55c44f81c71382 0x12e428588070e66 0x3345684157843a 0x734019838f0632) (w 0xce3f389070972 0x55c019838d113d 0x23cc10e810111d2 0x2c1c2184033920e)) (q (w 0x8f404f8f170f3e 0x24c3eb4101942e 0x19dc28c851f0ad6 0x254408083110c7e) (w 0x3f445e80751e6e 0x1e6441e81df12b6 0x2b6a049c21d0a16 0x17ac3ab85a112ee))) (q (q (w 0x1f0c2568cbb0ad2 0x201c0e38b971a62 0x9e2080c21d0a16 0xe740804157958e) (w 0x24c47484b9038e 0x142c40384d5020e 0x11c420a4093843a 0x18fc2fe86790b42)) (q (w 0x2e4c188882901fa 0xe0c41f89a50632 0x4443f38093113e 0x87402789070066) (w 0x20f4444802b11e6 0x2e4c0ab402b82a2 0x9941588a171a6e 0x44c6fe403384c2)))) (q (q (q (w 0x24e7668318809f 0x19b2080c1ed07c5 0x18b4718415790b2 0xe365358a4d0e7e) (w 0x32b4015439d8bda 0x16245288c2e8863 0x1cfc4e9876b0f4a 0x12e44458a7d14d6)) (q (w 0x16da399c58902a2 0x1c923cfc5d30c26 0x2ad241fc31906a6 0x12e41ce485986f2) (w 0x2e2434a439d880e 0x1d7a4adc90b089a 0x36f2526c07b00ea 0x133c2c98da3004a))) (q (q (w 0x1c844bb89191246 0x160420f84430e46 0x1e7c1bc4ab58972 0x14aa565c319172e) (w 0x14ae1bc827905e2 0x17046c384190bc5 0x14ac3cf823f0afe 0x174c565820b042a)) (q (w 0x3ec2538ab511fa 0x2f3c420887902f2 0x1f122f1c8eb0b12 0x71c0e288a11706) (w 0x23ac2f18809172a 0x10c4399839d1082 0x10c601581510972 0x181a2f1c11b0e69))))) (q (q (q (q (w 0x167c2ce873388e6 0x2b6e4708ab58baa 0x1efc29881cf130d 0xadc15982d10d0a) (w 0xaf415c867e960f 0xebc39a807b04ba 0x2b2c476841f160e 0x18fc1c084b9112e)) (q (w 0xc641bc831505e6 0x2b6c55a80fb1d8e 0x3ec18c8b970716 0x3c7c0e78a08875f) (w 0x2c1c1318ab580c6 0x8fc2e0863b0832 0x129c6e488ed0f3e 0x2b2e6ae85e28b83))) (q (q (w 0x74c5658ab502b9 0x129c07d85c1083e 0x170478a88968b83 0x87410d852b11c2) (w 0x3b1c25c83af042a 0x10c40158cad01f6 0x167414d8732875f 0x17546898b970b3e)) (q (w 0x107c41c452b843a 0x3cdc1308885045e 0x1dec39c807513ba 0x14ac06680fd099a) (w 0x220c2ea821d0f32 0x21ec26645c18972 0x14cc29a89771246 0x15a44c387570eaa)))) (q (q (q (w 0x20c444b47338972 0x39b2418c1c7038a 0x24b4266866d0caa 0x1d5c20d842112ee) (w 0x129c41885690e66 0xd4c4008cad11c2 0x20e625c83190a56 0x295a43dc1ff0b39)) (q (w 0x13344bb87571062 0xca425c880111c2 0x21e441c80cd195a 0xac21883af0b82) (w 0x3724325483982a2 0x1ccc565c41f156b 0x32b44708831094e 0x170441c821d1002))) (q (q (w 0xac0a88879075e 0xde418c43af8862 0x15fc39645c181f6 0x133439c89dd0b5a) (w 0x1d7c79b88fd083e 0x8bc29580cd01fa 0x8743cc8a4d04c2 0x10c41d788f50baa)) (q (w 0x22621d7c02b0972 0x1d92218c803186a 0x31ec2c78531130a 0x212c339844f0bd6) (w 0x294c29880928a57 0x107c53587391246 0x1cce76384b911c6 0x20e622186190b1d)))))))))) (q (q (q (q (q (q (w 0x1c9c3b589859b3a 0x29ac39c873f13ba 0x101c2188581083e 0x3b1c0494adb8972) (w 0x1cce56d87328127 0xc641c1850b0ba6 0x1d47a54adb995a 0x1ccc583c23f04c2)) (q (w 0x285c1c18cad15b6 0x13547638319172e 0x186422147338a16 0xbc44d283ec95b7) (w 0x1934633831102b2 0x10c44714b558706 0x160420f89848863 0x2774393876b0862))) (q (q (w 0x101c26787390e7e 0x2d5435580cd0972 0x1cce3998cad0a16 0x368c2218533009d) (w 0x3b1420f89091216 0x2c1c476404f8972 0x248c502804f1b92 0x129c2b487550eb2)) (q (w 0x225c65688e1038e 0xc645cb8383142e 0x142c400882f09aa 0x372468488ec960f) (w 0x248c502804e9703 0x71c2b487550eb2 0x23845aa8897094e 0x2e042858801195a)))) (q (q (q (w 0x3d407e873500ea 0x21e43998883160e 0x2c1e6478b708e67 0x12e42188b55871e) (w 0x274c5354431880e 0x164e2c98b718eda 0x2e0620384b90b02 0x2e042188383160d)) (q (w 0x82c1d784b9080e 0x209430289948863 0x1ccc656843097df 0x1aac0a8802b075e) (w 0xc3c5f744318056 0xebc39982150862 0x2fba187c1510056 0x3b2a218c215071e))) (q (q (w 0x2fbc4c38a170a62 0x20c625c8acb1062 0x238441884311001 0xc3c10a8203195a) (w 0xebc01581510e66 0x8744ec8032861f 0x1d41ff8d488067 0x8743cc803300f6)) (q (w 0xebc015830f0baa 0x368c09f84ce861f 0x1d943b6892313a6 0x160420f858f16ce) (w 0x192c2e98a51110a 0x12e44458a7d0fa2 0x18d41e58322875f 0x4442c78a990292))))) (q (q (q (q (w 0x305c3f088990bda 0x1c14364876b0f4a 0x133c3a1873f13a6 0x101c25c883f019a) (w 0x15bc1ef86808863 0xc6418a8e8f0c7e 0x1f022b7c64d1d8e 0x6ec0fb814700da)) (q (w 0x20cc3f08e8f0222 0x107c5088e7a8b1f 0x1ce436489230b1e 0x15bc06684cf0e86) (w 0x15be2ad84b9078e 0x246439387751309 0x107c6d187470e92 0x1fa447e81110b02))) (q (q (w 0x12e4203856f0862 0x2d4a218c6ab075e 0xb8c31f8323073e 0x3346b0456f862a) (w 0x368c3a687050ade 0x1f7c32581111b92 0x54425c84311106 0x1792218c30f0056)) (q (w 0x1cce253856f8bda 0x3802418c4d51c01 0xc3c01584d50862 0x20fe35588fc8863) (w 0x1a743f481110e8a 0xc3c0158151075e 0xc9a1d7c4310416 0x4443a58e2b046a)))) (q (q (q (w 0x2f1c31f8ad4864f 0xc9c1cf854b16a6 0x1c5c20f80cd01c2 0x1d1c496874d0e0a) (w 0x261625c81111b46 0xe7c1e6854b17f9 0x52c204843f064e 0x225c4c284cf1272)) (q (w 0x1e1459b88011dc6 0x1c5c38286c912ee 0x368c3a687470e92 0x4443258dc9083e) (w 0xebc44188f50fbe 0xac0a888790972 0xc9e2188203061e 0xc9c27f864d0055))) (q (q (w 0x2cd2193c30f09aa 0x38921d7c0cd16aa 0x1ce439f89dd0e4e 0xebc1e6ccf5099e) (w 0x1aac4428581083e 0x200a1d7c4070972 0x33406e8b07071e 0x163c5eb88988863)) (q (w 0x133c3a186c91c92 0x199c25c87e10862 0x10c6355855b080e 0x1934295856b0125) (w 0x12e406683150c7e 0x107c2c086ab080e 0x2e0410583cd0862 0x107c2c084070972)))))) (q (q (q (w 0x3804015830f0862 0xac0a884d5075e 0x2e121d7c327061e 0x37440089e7071e) (w 0x358447643cd819a 0x1f7c70083cd0d56 0x135419383af1106 0xc3e187802b02a2)) (q (w 0x167c2ce803b03fd 0xac194830e8077 0xbc410a82788057 0x7fe1bc83130632) (w 0x532187c2d71651 0x109457a43279c1a 0x6d21d7c535093e 0x8cc2d543cd82da))) (q (q (w 0x17cc70244318c1a 0x146c29080168a57 0x163e3c984ca8ad7 0x25b23c9c53112d1) (w 0x21b453c85811072 0xca4454886f0972 0x1d1c3a489190e4e 0x32b43e781111422)) (w 0x217c25c86ab1152 0x546015887302a2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,2028411816040262799992341643018246),(21,54710128814497624928985140),(22,32040223829836485148057604),(25,9335097462316812542088),(29,1044961022799282325),(30,8707908163813707972805),(37,13208337187768711176199),(39,465560778445863940217352858378621157916727),(40,1044962122310688903),(44,126457663250575),(47,126457663250599),(69,56825896815999337094086789),(70,981897979001675909),(72,58337349278957948743426196),(73,1139532763663466644),(81,131401304367238),(93,1531270604228059155),(94,130869245464505973024653331),(99,100067639189659),(118,163423802254450952530827460612),(120,207993875794555024665588318212),(128,7121298999746992775313),(139,25691666153874806527926278),(140,51509329287318229683920247373133037572),(156,968374537145360519),(168,68008312830258545850753076),(171,4612235513112969232444),(185,66196437058138960729112723),(186,9224227824150620029075),(199,92369245626500),(204,7564052382712339865754),(206,75564985015904121908379809),(211,8228238735114278961292),(252,7969754636150751002757),(253,1013430876934627488),(254,12751593567),(255,6678505073937625620628),(256,8781650096413811916950),(264,1315079681447600132),(265,1315106069726666756),(272,99517413433477),(274,8707908163811694452869),(276,810742502202318980),(277,68915708509051679579209860),(278,1026919682631049348),(283,487301631484059928958990654722889727778820),(284,1324114369768120326),(293,70126220951332925597876358),(294,1035923583082487942),(295,1035927981531652230),(309,1806001728584532012),(316,102266259734690),(323,13577272056596035665965),(327,9224389970231691722898),(330,6383316631413488566420),(334,8744747577974843482260),(337,1657381842846081063),(349,999899734335553686),(351,4503239674595355761083128193663124),(367,8818412966426128416912),(372,51177427936563469212387987540404125700),(374,93702598165064096694820870),(381,837769598330101906),(391,6383334645811997974663),(403,6937351691901245574968838457573383),(404,16711983273),(406,8818579617206003564698),(416,155039394127890),(421,549711270947254737214635131022),(423,105015844151461),(430,208915598368797),(442,869287647687999645),(443,9335065917328748519586),(444,851279847053607069),(450,56826646992936343495517341979530248214),(454,37782916828106975261376580),(458,1135012671898681519),(459,1135012671898681500),(462,563007134804664405),(466,3910998008641286946860),(468,869299743725289634),(470,106115691282594),(471,3800466176182080241686),(476,824258248483979412),(477,105015642783906),(486,8191210140627708829838),(494,1139516820879065248),(503,80273342496835),(507,247617931981227830882779701269),(508,887298196832829572),(509,896305396087570564),(510,950348591616016516),(511,124804368744580),(520,11953940565911115702276),(522,13691822212),(523,548888),(532,6653437518339196800118881595719705),(534,8191322758109539254407),(536,13208337187768711438383),(537,14966907031),(538,126457663250566),(542,309516143240291881925116133414),(550,15053020595190753755202),(552,923326993851793540),(553,138553499295900),(554,932334193106534532),(556,1040433780048076967),(557,986377388634980484),(558,119860593524899),(562,13577299091389214728261),(572,1878056575655624724),(575,1657381843852976176),(577,2329661139482444776041406158754467369670458625796692131846),(579,9224227824150620070045),(582,8486475169637499846790),(594,3925075450783679209713824299019932716698624044),(611,9224371956933029240979),(612,119861130453138),(625,468427692258361352),(628,1711436586065240109),(643,1531276106215890964),(645,1139510222534189209),(650,117661905412242),(661,309517956961044677848063229998),(663,824254400663068822),(668,32040039506532928642973762),(690,1535780805556174880),(693,1013431426018943123),(695,37782769240641937099767876),(698,8302034751047790600349),(705,16913375373),(707,15436906723),(709,126035018191326966817792050),(711,32644834507279763442909252),(713,31435797993682746101760036),(731,1121527164670107874),(736,6678505071188846551193),(753,8412404431376664789092),(754,32644834507279763107266628),(755,3579091735399373209620),(756,2535605765745535260714062871642156),(760,269902968825080357342314709038),(769,138554371768524),(770,130307430383788),(771,138554371571884),(775,906265804603555089398026919989),(779,131407076245678),(783,1585326998728089632),(796,16980304062),(812,1819522427433730106),(814,139102919237789),(835,1751936540138848260),(836,8191210140627708854419),(837,1769950938648330244),(838,1787965337157812228),(839,11364045576467592421401),(840,1751958533056086060),(841,1823994134176776196),(842,1842008532686258180),(843,7748447747163028619411),(844,1878069768117198868),(845,562996686692458516),(846,68726255427620),(847,28790497312),(848,1445714860993806384),(849,463918596079403028),(850,1193490186344906756),(852,1193512179262144556),(853,16711999657),(855,3318029),(857,3481873),(858,32040297616812779986280454),(860,7261894951168312449307894763348000),(861,2629943),(862,13691822217),(865,3449113),(867,3514649),(868,3547417),(871,3318043),(872,3514653),(873,3547421),(876,3252517),(879,3252519),(881,14499618272979467206722),(882,14942340130748496445506),(883,1783483730447679532),(884,3252549),(885,1819512527466643500),(886,1842030525603495980),(888,1589839391965487124),(889,1391681010038964244),(892,3547445),(893,1860016886029533206),(895,3449143),(898,3547447),(901,1801474489457229870),(907,3547457),(908,7121294493398921978018),(909,80273342496875),(914,563005484597682236),(915,3481929),(916,2941257),(918,76171514145718916993065096),(919,92368775725188),(920,14610298737421724516418),(921,37782769240641938240618564),(922,1026900988382969956),(923,80273342496852),(925,9335097462319832473769),(926,193520556253201),(928,106115624304797),(930,3800484190580992409622),(933,2109625640725028670359478737354774),(937,864771401797632064),(942,3579028674007997480992),(943,1134987379439861884),(945,963850593599782998),(947,15385071003414905397316),(948,3449189),(949,3481957),(952,37783433363963737478234150),(954,3481959),(957,819735405523927094),(961,869299193432563872),(962,3481969),(963,1035908187637710950),(966,227056332455986),(967,684627416702812184),(968,1008886589873487968),(969,16778797151),(970,810728206269186100),(971,657604719426961424),(972,1031423831812808851),(974,37781330218940160975093792),(975,1121523315976298665),(980,4612140928723358785553),(983,1031448572636463213),(987,8412530547011919970441),(996,138001461469334),(1002,186922681524277),(1003,136354073264332),(1010,84931097580054907558871062),(1013,69823768117495883099291801),(1020,1031424932129874068),(1029,1657393389127606289),(1031,1130509071734243476),(1033,193520556580881),(1035,13134550210374361849892),(1037,8560329705973257527465),(1039,1544768760739938326),(1040,1035946675980648595),(1042,16980222140),(1044,7121289985950399873177),(1046,130307430383793),(1048,136904231288919),(1050,3579051200253008257049),(1053,68723839180832),(1055,1135044006637437030),(1061,1139548159980830924),(1068,815247201609728157),(1074,515041091276020755919761637440),(1084,1491011),(1085,8560320698773935521924),(1095,824256599887724694),(1102,4612235516962333696082),(1106,995384038536683655),(1108,1035926876180766772),(1110,824258248953725061),(1111,11806479192865823432736),(1112,2109625644049759195788039638269977),(1113,136349105725449),(1114,1130534910794539170),(1115,84628017489329076144701465),(1116,9261265428585760825506),(1118,136349240836228),(1120,999905232900341920),(1126,1391667815899176985),(1133,1531279404348096532),(1139,28317776302989068642130713966038496449290116964356),(1144,106115154444448),(1148,10330424396850718212115),(1152,16980385975),(1154,881501563393400308432514744324),(1156,1540287703718486098),(1157,12618036870511105556559),(1158,2892057),(1159,104465887043734),(1160,846776247090651269),(1161,1540282755446382614),(1162,14021056788619290386500),(1163,68009752131199995640807559),(1164,3416421),(1165,1265563178176659478),(1166,28412966809682178847457288),(1167,11363577188362450542617),(1168,972895731106570438),(1169,3383639),(1170,1544791851490902024),(1171,3383607),(1172,2547993),(1173,18740379584583234373206036),(1174,3416445),(1175,8781695141208258961583),(1176,4612235516962065334352),(1177,13577272069241694453807),(1178,10330568524683647590420),(1179,15973728467),(1180,26297272838392927807021076),(1181,1265563178176757782),(1182,15237433991081509568537),(1183,1396149973036736534),(1184,16980476124),(1185,186922815889428),(1186,118761685926041),(1187,84122774044756),(1188,1062255322732092060519150829588),(1189,4612235518062315241552),(1190,11363464594523139842073),(1191,11363568183911840456729),(1192,1013428673683046536),(1193,74961665921328464109158536),(1194,13208364209916567396422),(1195,16980345020),(1196,2810197),(1197,267918644895784199447479418080907264428498130846236676),(1198,14942159953224739758086),(1199,7674552683927042113669),(1200,139102986444981),(1201,2892119),(1202,3121461),(1203,1445708813008764960),(1204,16779034817),(1205,16778977473),(1207,1400652473018236948),(1208,12282282134),(1209,13134550210373489418276),(1210,12282380438),(1211,3416405),(1212,2892117),(1213,128105990357056),(1214,1878030185027371028),(1215,1544788004810915872),(1216,228704928792608),(1217,29319661241973535297241117),(1219,3579091736498885148704),(1220,3514721),(1221,176478126473248),(1222,19647332235247982129479712),(1223,3449173),(1224,25692699239113973116993556),(1225,1013428677844287638),(1226,16980476092),(1227,12282405014),(1228,29319919473864323226796064),(1229,69822771754588833951318151),(1230,562996686692442132),(1231,7010469897823791005838),(1232,136349710737540),(1233,707149264204234888),(1234,869296994543542434),(1235,8191061518541202309262),(1236,11363577185613537116185),(1237,3023207),(1238,262470492037476332793191841836),(1239,824256599686299783),(1240,103366241001619),(1241,1116998822339616784),(1242,1139531664957284500),(1243,12953452697),(1244,1139516820744904852),(1245,1139548159443640477),(1246,16980123743),(1247,103366375415956),(1248,3579091736498884837398),(1249,3416373),(1250,18135842874288826065534996),(1251,2793781),(1252,2924885),(1253,257522057164249056065618214932),(1254,9150598491985956929693),(1255,19647258416744840498020384),(1256,3579051200253008281620),(1257,3514709),(1258,1391659019605147668),(1259,106115154460822),(1260,127554691555464),(1261,1013428677844189334),(1262,3383655),(1263,2941285),(1264,9335052421375286984858),(1265,15385039467769401614361),(1266,123709555343513),(1267,1139548159779184797),(1268,7121267464103301218461),(1269,7969862734086948462728),(1270,84122774044758),(1271,10939973686),(1272,1139516820409262233),(1273,215421214167891416914290016281),(1274,4612235486722340921369),(1275,4612172463818771234852),(1276,169882936098876),(1277,4612235490570833002516),(1278,53198639728292136364343429),(1279,7969714102104837128325),(1280,1126024165750956215),(1281,1387154318989631508),(1282,3449161),(1283,1117016417277452433),(1284,3837359660480604667912),(1285,31435650401713008331194376),(1286,16980492510),(1287,262468981064678267941168398340),(1288,12617964804669589348377),(1289,9298203974172413624516),(1290,9298226493818341236872),(1291,1139514621721690274),(1292,130856783429811),(1293,229256563998780),(1294,194072191909948),(1295,4612235510913610252320),(1296,1387141674270367780),(1297,13134635782615975370788),(1298,100617461989524),(1299,2793801),(1300,1535784652907266116),(1301,139102919516317),(1302,9335097462319832735908),(1303,99517748903997),(1304,1396149973036736550),(1305,1139514621251829917),(1306,3121495),(1307,3514711),(1308,215426352397781691466688806934),(1309,886453928013460644046087569431),(1310,1139534965237235890),(1311,1531270608053510173),(1312,4612172460518827065376),(1313,4612235511463500283954),(1314,1589806406750928928),(1315,3579091724402914983968),(1316,1026926273861558336),(1317,187473242865696),(1318,9297920205609078169724),(1319,869299193499615293),(1321,1540282755446382662),(1322,19647332235247982129446932),(1323,23623114784),(1324,193520556580889),(1325,4612235510914549776416),(1326,138000387637410),(1327,37783433354935644885319712),(1328,26297162157928486757777430),(1329,1711436586065338413),(1330,3514697),(1331,106114684567709),(1332,186923755413524),(1333,186923755413586),(1334,810733705034899477),(1335,3121493),(1336,215427259534881771005071794196),(1337,14021056788617746677780),(1338,8191210155471317213334),(1339,119311374155873),(1340,1026919676791791668),(1341,562996687028002841),(1343,1711436586065436741),(1344,122058744021152),(1345,119860593524820),(1346,186926976639044),(1347,103366375415972),(1348,999898081644773428),(1349,8117414171977224265868),(1350,1031424932129906845),(1351,3837359660480470450184),(1352,562996686222671901),(1353,16980361406),(1354,7084360464604760547353),(1355,116010624778388),(1356,940942028867007175288410374204),(1357,869298644079460514),(1358,1612345298226176038),(1359,1878069769795043388),(1360,27918082080),(1361,3023201),(1362,3984965147614192730144),(1363,3837359660480604962848),(1364,454916894383194144),(1365,1477236208819634246),(1366,8560320698774472466596),(1367,436895897662783508),(1368,2531609),(1369,1387177408666705956),(1370,136900539891812),(1371,99517749108884),(1372,11363577184513824161817),(1373,2695449),(1374,66497856775238581375606917),(1375,9224227824150620029085),(1376,92368640614409),(1377,154487893917728),(1378,3579028655863706583048),(1379,9335097462319832473764),(1380,864776896871931929),(1382,111527465611576749402406934),(1383,2810165),(1384,3136315805293932101652),(1385,154487088627732),(1387,76472970796818189708927124),(1388,15973703870),(1389,12101564071842467594308),(1390,19647258394216945212899336),(1391,19647258394216945212899348),(1392,3210116292387652419604),(1393,871612556682188534181429190676),(1394,16980492478),(1395,1396220891536605206),(1396,1261025489527668741),(1397,1540278906014556182),(1398,21542740000),(1399,9260828528287299371040),(1400,137454927200439),(1401,10330415389651463372805),(1402,29319919505397767626555414),(1403,62870636653085369849487502),(1404,1927609364018274324),(1405,1481701871268839432),(1406,15973728443),(1407,3579091736498079531030),(1408,136904768675993),(1409,62870046267194771252543621),(1410,67707446749699107198189704),(1412,999887088206897294),(1413,186926976639058),(1414,208915598884965),(1415,188572754493520),(1416,9298023808193998979227),(1417,8191075030989150511246),(1418,7084252354570109820981),(1419,118210453323936),(1420,136904768757913),(1421,19647332212727234408218646),(1422,186923755462741),(1423,2535558722513623052041774440882196),(1424,8560320698774472663204),(1425,1044961022799618212),(1426,68010194893611054185111712),(1427,4612172462718186045500),(1429,11806479192864883712025),(1430,104465887019161),(1431,4612235505416387600413),(1432,124825649627337670324174870),(1433,7121298995897762578577),(1435,1531271707766267929),(1436,869298093048463505),(1437,16711950551),(1438,139100369068205),(1439,1477237857079926792),(1440,1044962122512515238),(1441,69823804902881143901438114),(1442,106115624181920),(1443,1535784652907249672),(1444,10330307299411780313096),(1445,8302007728900404797638),(1446,423386199433068564),(1447,12138426031493557567526),(1448,869298643609600157),(1449,16779059390),(1450,5131897811473893049468073481486404),(1451,102767107247278954608328724),(1452,272378244514514778272773226518),(1453,6752310019544418820119),(1454,1026924081684324520),(1455,257515709270439689015296950280),(1456,3800484190580992786454),(1457,70126220951324678992216199),(1458,9150431837907345137798),(1459,32644834507279762436161544),(1460,15237479035876493942822),(1461,9334921796641772290208),(1462,7121267467951591915677),(1463,37783433354946641343717405),(1464,196269604249682),(1465,1013428677844271264),(1466,8302021240249377882269),(1467,1711436586065633340),(1468,188571949088836),(1469,107598382910851809831845897),(1470,972865490711134341),(1471,136904701681880),(1473,106115020112017),(1475,1044962122310148135),(1476,108211478896886720403791879),(1477,7121289989798019465361),(1478,106115154460838),(1479,103366240837765),(1480,126458199326803),(1481,124807187701924),(1482,454916894383292448),(1483,124806717800596),(1484,13208364209916567281702),(1485,8191210148874247389329),(1486,9298023808193663434908),(1487,1031423832416747653),(1488,131403921899695),(1489,139100503294127),(1490,563005485268607005),(1491,614085967227414695439930433687),(1492,869295345141809302),(1493,105015844110498),(1494,12282175583),(1495,106113745002641),(1496,106115154485398),(1497,1139514621855965346),(1498,131406002446470),(1499,8301904130163506225314),(1500,85772108734599),(1501,104465887043719),(1502,103366241173637),(1503,1139516821281816738),(1504,1135011022027219100),(1505,4612154448320481493024),(1506,37782658398028115705462816),(1508,12282380441),(1509,12282405017),(1510,122057469034658),(1511,1135032458745126981),(1512,1531279404347662361),(1513,1477237858892283912),(1514,11363649242107861958661),(1515,26297272829391227653955609),(1516,3136252754899148898312),(1517,3579051193653321211912),(1518,881516073602648979636755275844),(1519,130307430383781),(1520,15385431333716494164053),(1521,130307430523045),(1522,1657456061760471088),(1523,869296994543485073),(1524,14647012062339038109700),(1525,15053020599039849799746),(1526,6678428501746964791380),(1527,139103523274924),(1528,16778125407),(1529,118209647976595),(1530,1396163717401862163),(1531,1396149973036507155),(1532,130307430523052),(1533,136354408882380),(1535,8191322747111268819079),(1536,11474266673745844420628),(1537,16980304065),(1538,88514981232656),(1539,118761685926086),(1540,3837305618385259233288),(1541,3837377678728411873288),(1542,981897982156210240),(1543,1657454962383061072),(1544,13577943152317430562896),(1546,13577290084190966644815),(1548,1062977070777794597),(1549,208924121587772),(1550,7121289989798489243805),(1551,25502392427),(1552,208915598377019),(1553,136353871487108),(1554,815235655193903188),(1555,16980361399),(1556,1072180899449401205105204060198),(1557,14020966716623856967712),(1558,208915598417979),(1559,114861087508179586827198532),(1560,16980304047),(1561,16980304055),(1562,3726679198787932004381),(1563,13134568226422474448964),(1564,1441255788969967648),(1565,1441256896803119136),(1566,12101532540045589946385),(1567,1026940575633997924),(1568,999917878962077719),(1569,126044093966893233981726768),(1570,1603340298196131908),(1571,981902380337037398),(1572,186923084324932),(1573,8560329705974331129990),(1574,1139547059999326365),(1575,1265568675265019912),(1576,15973728449),(1577,12101532542244747280389),(1578,14056905430107817787460),(1579,9335079422629535613090),(1580,100617461989437),(1581,2941239),(1582,1878059875465732164),(1583,14429905077),(1584,126039851594060299825225796),(1585,13577366645385034596400),(1586,31435650401706408711168008),(1587,12617949347),(1588,138000857333908),(1589,1540287703248216083),(1590,70126220933327874010955926),(1592,15385147564608570695748),(1593,463926292795531286),(1594,257522057164172478927826354196),(1595,19647332235249081641205782),(1596,208915598770267),(1597,137454390329550),(1598,139103657771214),(1599,69823657410009289765077124),(1600,6493974569610130817159),(1601,1261025489527685127),(1602,1531270608053313561),(1604,13134644787616005505101),(1605,137454927142975),(1606,11806353092076257116189),(1608,1878069770868924493),(1609,11437445232199360462895),(1610,11437445226701466550279),(1611,3456759802610970293228846808983953707041439748),(1612,74961702850860256047923352),(1614,15089828501747556081668),(1616,14020088513050138124341),(1617,131407277514886),(1618,16711868569),(1619,23623114846),(1620,1878069772278341692),(1621,1860109247489654854),(1622,16711950489),(1623,1540298698834763798),(1624,37782769240641937435271221),(1625,4612122919273859874848),(1627,7010550965915685666961),(1628,28412966877236173258014740),(1629,3984965147613185966097),(1630,16779034807),(1631,118757524643975),(1632,196819494387791),(1633,4058752123909030936608),(1634,972865490711117959),(1635,69521425955105635693084806),(1636,3800484194429417726034),(1637,29319661241973536102719517),(1638,16779034799),(1639,188573022855250),(1640,5903665252851260727429),(1641,1121526065091354820),(1642,6457112614906776092808),(1643,100616589467780),(1644,131407076384942),(1645,131407277572263),(1646,8486358058452854882472),(1647,122058744021149),(1648,136905171460325),(1649,16711999717),(1650,272378244514564324466885181462),(1651,7121289991447286882449),(1653,1008927827197288604),(1654,999899734536978594),(1655,31435871794169839821815828),(1656,3800484189481279455252),(1657,1477237856945774609),(1658,267426484283635822124312592404),(1659,32644834507279763442909204),(1660,1031423832416821381),(1661,1603340847884836900),(1662,436899197472735254),(1663,563003284903133216),(1664,1126026915805282482),(1665,1387141674270367764),(1666,7969754636151019479173),(1667,1585320400517308441),(1669,10330415389651731947542),(1670,10330613566177009647636),(1671,1535760461839351828),(1672,122057536045206),(1673,1031427680908943508),(1674,130856984895678),(1675,25692699239116721896177684),(1676,11363577188362316300317),(1677,972883632652992660),(1678,15973753022),(1679,139103590424749),(1680,136904567357609),(1681,139103321890973),(1682,16980385967),(1683,139103321948317),(1684,8302034751047723122833),(1685,2924853),(1686,7121289982101438070937),(1688,761192459732680849),(1689,19647332235249081641074710),(1690,309504657153557798708773650454),(1692,193520556285977),(1693,13208945174268498165830),(1694,71335183677961894102401192),(1695,180876441460818),(1696,999917878962176135),(1697,8191327264457945718919),(1698,999917878962151559),(1699,16980303983),(1701,1013431976714764445),(1703,138553766576195),(1704,1261025489527685137),(1705,2039913),(1706,1387190602873348146),(1707,1657456061760471120),(1708,1130525566757953671),(1709,11806208975238779346969),(1710,761196308224704647),(1711,123709823778976),(1712,3800421139084684238868),(1713,1040457421158785193),(1714,14027448510),(1715,120411020517526),(1716,1657385142991724561),(1717,138554371571901),(1718,136904701575337),(1719,999919528296767638),(1720,59243416400319521383055493),(1721,12282380454),(1722,1441256888481579056),(1723,869295344739172509),(1724,123709488111778),(1725,812156676039908031837875257412),(1726,15089819494550180372486),(1727,981897982155882520),(1728,15101223102),(1729,999917878961578119),(1730,9335178522162974015650),(1733,74961665921310322167300244),(1734,1878069767647412269),(1735,16040902799),(1736,169880251416596),(1737,5571380636553549897766),(1738,563005485268566048),(1739,12953551008),(1740,1031423832416788613),(1741,13208364209916567371863),(1742,13208364209916567396439),(1744,32040076422541273222185026),(1745,1540287703248683030),(1746,1603338648727216205),(1747,31133566489222998084861974),(1748,999919528229519510),(1749,8264843990133075779605),(1750,9335092956520913322141),(1751,7969961813278951940243),(1752,16644825292),(1753,623991905946860888497117528197),(1756,1008890439305035872),(1757,3579091736499086557206),(1758,215421516141055859897210675204),(1759,1013428127752831126),(1760,16779059393),(1761,4564020060084687604991179899797558),(1762,1013429776952729733),(1763,8560113505701406646407),(1764,1121524411662123108),(1765,1121515609998917656),(1766,1116979029519540358),(1767,30830043577577798159613956),(1768,262463237744553761983627837444),(1769,1747451633954234372),(1770,6494015113553259995281),(1772,1071978769319690294),(1773,29319808824936074953621524),(1774,28412966877248818111520788),(1775,1008926177124515936),(1776,262470492037476332790507159556),(1777,12101532540046865457220),(1779,684615317376630808),(1780,1044931881915957381),(1782,85765463941141),(1783,562997787881807901),(1784,549710667369995814319500083332),(1785,6247229765882061438279230744051718),(1786,8560329705974398263431),(1787,119687567288493311217205314),(1788,9224444015624163000482),(1789,11363577191111095369757),(1790,262470492295739758674184388614),(1791,11437373172956055117849),(1792,136904231796888),(1793,1711436585125765173),(1795,13208364209916567281715),(1796,12101532543345400348740),(1797,1062977070778040357),(1798,103374594950219900188172295),(1799,6235720159176139391109),(1800,12617996332616565317651),(1801,15237506058024617959446),(1802,104465887043750),(1803,968361891083747464),(1805,623979815102177205570130706585),(1806,8486502191785355919566),(1807,11806353092076257017881),(1808,761194658957254801),(1809,16779059383),(1811,999917878962077849),(1812,2251609940426824538008949281472556),(1813,1441220604597878829),(1814,228704928669721),(1815,59485062437019034444379789088444694532),(1817,96718677692073663508422681),(1818,1441256888481579040),(1819,13577366648683770806349),(1821,13208422760010325221414),(1822,119989097627488584571437060),(1823,119687567144360528807575596),(1824,13208337187768711503919),(1825,15976758415610691887133),(1826,119989023840511190087385094),(1827,1711436586065338397),(1829,1531279404348096589),(1830,1531279404482338836),(1831,1711436585125773371),(1832,846853755896435892686703214612),(1833,7010605009111415439502),(1834,13577290084189959888913),(1835,2150158273491163044394182490865668),(1836,114912656867472),(1837,123314344715807602564980802),(1838,11363649248705133256724),(1839,1711436585125814331),(1840,262470492369558261266127536146),(1842,869295345343234198),(1843,2150158272886700103058920860459014),(1844,9335083949869669654692),(1845,1139536056761974838),(1847,1139532208941039644),(1848,12752183459),(1849,12617964804669589348371),(1850,137453853221047),(1851,139103724880047),(1852,76473302878739515617616004),(1854,869283249036984348),(1855,981897982156111924),(1857,32040076422541273087926338),(1858,122105418783589787358388268),(1859,9335065900284372033686),(1862,981897982156128310),(1863,869294245227544736),(1864,68010231742057154660728856),(1865,869299744128016546),(1866,869298093719568544),(1869,869299743322611874),(1870,9335065917327406284953),(1871,869298093518241952),(1872,69292256571961899991677416072374534150),(1873,824253301151514774),(1875,14899667097),(1876,792726454291169289),(1877,8412715202842576322588),(1878,119860593524904),(1879,344402312522002174164126464620489035808901),(1880,1139516819939541152),(1881,6715425574331791884309),(1882,1711436585125814325),(1883,1387176309222187044),(1884,435612606965043340591911241923478046261254),(1885,14905446628856040955950),(1886,756690507694350397),(1887,8264952076524132671509),(1888,14020912673427993042980),(1889,111225160369684151410352161),(1890,1540278906819895303),(1891,12148039828),(1892,13134550211474074664996),(1896,8818579617206003564694),(1897,8412526029114077519893),(1899,14899724399),(1900,999893686149185686),(1901,88520954478620),(1902,74960153045098046056751125),(1903,74961665921308672899858580),(1904,92369782513692),(1906,13134644787616005259300),(1908,12282380311),(1910,6494042131851214160008),(1911,1139531663682060445),(1913,9335065933271264411805),(1914,8264848494286016135264),(1915,549947818492364120038814718021839633088518),(1916,626464157218677832465591206033),(1917,4848065414793214095374973951721618),(1918,1139516819939541145),(1919,1013416030373167261),(1920,122058744193203),(1921,1607841698129043538),(1922,123706333429814),(1924,1031427681043259561),(1926,31435207625812043773804564),(1927,6752323566078972657687),(1928,56826646987983072070411830951483555858),(1929,76472712479359561232523328),(1932,767611684168092490135570333702),(1933,67103500276666613709832339),(1934,6678405983748827086872),(1936,9335178522163913654445),(1937,11363649248705133297709),(1938,3136189716049103593478),(1940,9335065917328345866402),(1941,869295345007665312),(1942,1008906931979452512),(1943,15089819494548301324294),(1944,32039855016569794759639046),(1945,824253300950188185),(1949,69521536486925995707514944),(1950,46246947236024010383204373),(1951,1315106070867517444),(1952,7121294490099581730973),(1954,136351724003460),(1957,75264155684703894810968198),(1958,1116978479696093205),(1961,9187491944945446731924),(1963,1589831148581290032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722927,get4 s2722927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a42538d3f1555 0x21ac43984b90d56 0x546015886d02a2 0x33846698609181d) (w 0x21cc19481509073 0x2564762402b8056 0xe320a8c4b914d6 0xf621c6c5f7081a)) (q (w 0x185434248a98592 0x3b14210892492b3 0x24964928a1092db 0x5324c2c0451b9d) (w 0x10545094a51989e 0x2b2e32d8b5294fb 0x352a56ac727088d 0x7c44f44b078a46))) (q (q (w 0x2ca63088a0c93d3 0x2d524e6c5211399 0x14342944b3581f6 0x344c5c9803a96ab) (w 0x2e160de8ad09703 0x3a7a5e3c4070b1d 0x26e61c189b902b2 0x1c143ba8e070645)) (q (w 0x2ff66d1874d0e92 0x2a4c506839f0c12 0x26461078990981f 0xac609c3630e49) (w 0x313e033814a982f 0x1cd2637cc9d0899 0x34147a98cc5023a 0x3b4c40084fb03d6)))) (q (q (q (w 0x321e17e80cd01d2 0x323e0888c011bfd 0x19b250ccd8f1431 0x368c3a3892d06c6) (w 0x33046fe4c9b8972 0x6dc6c78684993f 0x286650c81b6996b 0x132a674c16d1179)) (q (w 0x2de46d14d0992ee 0x1dd464f4b798972 0x1d243168655046a 0x368c64d8b7914c2) (w 0x35c17284b9083e 0x326e4e18ea096f3 0x298419284210dfa 0x23ec2e88261045e))) (q (q (w 0x162425c80d716f2 0xac17283631176 0x1f9c4d0807b043e 0xac1b1869b01c6) (w 0x1a343a84c9f820e 0x244c762841b0a6e 0xb23a8c4b909ba 0xc8c1818c2d0746)) (q (w 0x1c1437c892d1b1a 0xb941b1874d0e8e 0xfdc2848a42805b 0xb426e89130ea2) (w 0x1c5c37c8eb887ef 0x35c07583f68a13 0xd8c17284b90d36 0xfde01585891176))))) (q (q (q (q (w 0x17442dd87811aad 0x2a7c2f984a30b0a 0x107c730844d11f6 0x1d4645d84190836) (w 0x1d343a386f91d41 0x1b1c4e98e509487 0x247c37786f71246 0x1132697c0e30222)) (q (w 0x19546be87231bc6 0x101c0ab8151153e 0x23ea1c6c4b9071a 0x34de1178243153a) (w 0x1bf43c0860f1c6d 0x35f464d877d089a 0x107c2108533094e 0xb426e89130902))) (q (q (w 0x178c34d801b01ae 0x305c441812105ca 0xd8c083813d082e 0x1a6a69fc4b90056) (w 0x1c8c5554d49819a 0x32ee0e78cba9a9b 0x12a40e782cd0eb9 0x332625c8cc89aaf)) (q (w 0x133c26e804b022d 0x1c844bb892313ba 0x129c20f8aab0e46 0x23f42c084b9080e) (w 0x25b40228a608097 0x1aa403740458842 0x3c8c00d83a10746 0x1c1437c875f0646)))) (q (q (q (w 0x1d0c0e781210236 0x1145358b951812 0x4f425c8407094e 0x45e083802b05ca) (w 0x1aa651f89c71bf5 0x266c3af496d85ca 0x13c710841911fa 0x1c9c70787c50886)) (q (w 0x6ec0e780631246 0x2e5460487390e7e 0x22fc20384a714d6 0xac445896d1012) (w 0x107c786499b8972 0x2e5625c8407094e 0x18c79e4d8791fa 0x367e0e98e0e9b13))) (q (q (w 0xd8c03a8f3d0d35 0xac41274db58056 0x36de13282610563 0x13a6abcd570f81) (w 0x45464d8a430e46 0x35c17284a716f2 0x355c01583630d36 0xd8c34d80cd1a62)) (q (w 0x8bc1924dd78056 0x248c393804e9bc7 0x3ad2027c7390e7e 0x201a6f2cdfb12ca) (w 0x20f41a9836d183a 0x17441324c1d920e 0x1f0c47d88f305b6 0x71401c86a30e4a)))))) (q (q (q (q (q (w 0x59c074898306da 0x2684682807b100e 0x135425384fd03ba 0x1c96083855b0056) (w 0xe92682c6091295 0x37ae19283a58552 0x59260ecc1d1a91 0x398427e8c0900c6)) (q (w 0x156c25c84d5094e 0x13740b480bd1176 0x14c429989230366 0x13345a687430e72) (w 0xedc0ee8d8b019a 0xb942ad84b909aa 0x30746c54c098056 0x156c3f3889f03ba))) (q (q (w 0x36ea60ec90709aa 0x2c3c4844d49894e 0x28a42654b0f894e 0x14d429984d71bfa) (w 0x152c7534a298972 0x1f9c6ddc8e91b17 0x305c64f88f29bfb 0x37f4444889f120e)) (q (w 0x29d61de8a74993f 0x6cc38782cd1ae9 0x38840b68c9b0f86 0xfdc45e8113022a) (w 0x383c60b88f31b6a 0x201c0f582e506c6 0x152c3f384b912da 0x2224474802b1176)))) (q (q (q (w 0x327c483889f1bfa 0x14cc34a875087ef 0xb426e89131d8a 0x1a6c06b838d11e6) (w 0x48c4d088890036 0xd8c45d84b9020e 0x9b4297402d8056 0x33476f438d9d46)) (q (w 0x129c66588070d36 0xac1b184d5005a 0x227c1fb855b0fce 0x29ec483402d920e) (w 0xb6015889f005a 0x2f321fbc1dd11e1 0x2f044db854b05aa 0xbf40fa83751d3e))) (q (q (w 0xac01687e7107a 0x1f9c0918c1c86eb 0x25e42af452f878e 0x28a44bcc4cd0ea3) (w 0x30240668113022a 0x129c45d84b91a36 0x13f429788890e4a 0x1f9c26a837511d2)) (q (w 0xdd60158907005a 0x3702297c68f1111 0x11ac6b287d70cc2 0x152c0f285770af6) (w 0x1354280868f876e 0x1c961ba813d005a 0x784478852f07d1 0x1cf43e183b705b6))))) (q (q (q (q (w 0x1d0c4bb86f90eae 0x38c39288e9099a 0xac25c802d06ea 0xdd60918888805b) (w 0x345a297c6ab1131 0x41c7094725880e 0x1aac4ba879b0fc2 0x18fc329860916ee)) (q (w 0x362c5a986830fbe 0xd8c194854b0786 0x1f4a39ec02d0056 0xb439e88f1995a) (w 0x28a6656802c8e7b 0x136437c87a70905 0x290c6f987230ee6 0x45476c827b1936))) (q (q (w 0x12e420f8b79020e 0x105c06b82e506c6 0x17fc74844838056 0x184410c859d053a) (w 0x16143cf85b7179a 0x152c0ec84830fc2 0x33460987df0baa 0x1f1c3e5802d0ab6)) (q (w 0x1a6c25c802b12da 0xac1b18a290fa2 0x33d46c48b668907 0x107c6398581020e) (w 0x25ec44c8a490bda 0x13ec32885d30baa 0x12e439e84830fa6 0x120e2ad802d0056)))) (q (q (q (w 0xb42418cad0fd1 0x1cf60158a7b0907 0x17b467a85810a5d 0xca439e88971492) (w 0x120c071802d0972 0x152c6a5473d8056 0x367456d8cf48f3f 0x1aac47e8581083e)) (q (w 0x1ce439f89dd0e4e 0xca447a8bcf099e 0x38c39e8a298972 0x120e016802b0906) (w 0x1aac4768bad161d 0x12e41ce88e10fbe 0x1cf6241802d0652 0x1cf409e88310059))) (q (q (w 0xca4470473d8906 0x292619488829487 0xb46eb83291a7d 0x13fc6904adb90f2) (w 0x135456d8b678fbe 0xb41ce8a431492 0xac53d802d0d56 0x1a32524c73d0906)) (q (w 0x164c0898df7041e 0x16046398cc91912 0x1cfc3b58151080e 0xac29784b914d6) (w 0x225439e887710f2 0x546524802d0906 0xb40a8897b0c95 0xdac1d241519492))))))) (q (q (q (q (q (q (w 0x23d22c9c3250a5f 0xc6c19486ab0096 0xb424188eb0056 0x45c4cd404b82a2) (w 0x1fa4450848311d6 0x12e0a8804b1116 0x12c08bc32911e9 0x361a025c151005a)) (q (w 0x23ac016873d8d56 0x12c07181510906 0xb40a881170056 0x45e0748b1e8097) (w 0x7746968f4114cd 0x120e36f8df682a3 0xeb433f8cd90d01 0x8b24cdc2d5059e))) (q (q (w 0x164c48f4a499bd2 0x1c1417281111bfe 0x1f7a2c9c7430df2 0x1f7a1fbc32907ee) (w 0x192c2ea88e1195a 0x2c7e1ce802d15b7 0xb541678a5d1335 0x3aaa1fbc6ab07ee)) (q (w 0x2c3c0278531147e 0x2ad4253882f0972 0xac41783f71106 0x2c7c1ce84170096) (w 0xfde0168329005a 0x13645ad85311e01 0x1aac476841f1b46 0x1ce42c989231106)))) (q (q (q (w 0x20bc77f8801147e 0xca41e384b911c2 0xe74016804b0056 0x156c700439d87ee) (w 0x13541fb813d073a 0xb9468b439d805a 0x20246e1835301d2 0x7d477f8bcf1d3e)) (q (w 0xf1c17e84b90652 0x3a439e43f79082 0x23ac42081511012 0x38c51443f787ee) (w 0xca447a83f70fd2 0xac1ce802d0096 0x109c2128de0805b 0xe760e78c648097))) (q (q (w 0x18ac26586590b15 0x310c2ae83550dca 0x1c344bb83d907a6 0xc8c38089270f0a) (w 0x392c4d643f785ca 0x3c8c1fb83a10746 0xfde17289c312ee 0xe8c34285f117c9)) (q (w 0x1e04191839f0742 0x14d429983f70dfa 0x22ec33384b90a62 0xac172802d0cb6) (w 0x73c16683d887ef 0x162e35083d28abb 0x18c03e839d0f85 0x164e25c8a6a873b))))) (q (q (q (q (w 0xfdc164804f1ded 0x1a2c34984d70dba 0x1c9c7918ec51556 0x1cfc38286f91246) (w 0x12e42c987430e72 0x35c25382e51176 0x244a2f8c02b01d6 0xe740af8107199e)) (q (w 0x201c0e980cd0be2 0x101c25c802b12da 0xfdc1e48322873b 0x157c01582e509ae) (w 0x1c1439387571556 0x345c3a1873f12ee 0x12e4203839d099e 0xe76253802b05ca))) (q (q (w 0xc14183835f0425 0x1e043078620860f 0x163c3b385810dfa 0x2fac22685ef081a) (w 0x103c4c843f78efa 0x183e6be86950b1f 0x1c143ab84a50645 0x1d0c4bb835f06aa)) (q (w 0x129617284cf1a2e 0x196616b82d104f1 0x1572350c81f1225 0x1cf625681cf12ce) (w 0x38c18280291571 0x244c23c87468053 0x73465c44798972 0x2fac4bf477d81c6)))) (q (q (q (w 0x8421b8c9d09b2 0x1afc4918f10886f 0x22ec25c8437029e 0x376c52584cf0216) (w 0x10de25c80e3039a 0x12e46d68b6111f5 0x23a4298883d005a 0x207e01580e9100e)) (q (w 0x259e4e586350611 0xc8c4c8c39f1525 0x101c26787430e0a 0x1c924cdc2e50972) (w 0x2222392c80706c2 0xac40f8dfd1336 0x227a40fc531005a 0x1f9c41e899b9d3a))) (q (q (w 0x201c0f58e869397 0x28a6083883d01d2 0x70c3e182d71e65 0x82c12e82c707ae) (w 0x148c403836112ce 0x1264031839f0af2 0x34dc2218445066a 0x1c5c37c89dd0e4e)) (q (w 0x133c3a187390e7e 0x14c441e84b9080e 0x272c51484d7020e 0x35ea4b3c7e711d2) (w 0xd8439388070a46 0x23a42678d170e7e 0x222417284071497 0x135c51481df12ce)))))) (q (q (q (q (q (w 0x12e447489cb103e 0x14c43f3802d0056 0x309c2f88888903f 0x29822f8c531005a) (w 0x12924b3c235084e 0x17c445d84b9080e 0x309c44485330a6a 0x17c60158531005a)) (q (w 0x20f44e5cefd113d 0x22ec1fb4b1f8fce 0x17c408a81130c1e 0x14cc6138889163e) (w 0x12e4298881f0a6a 0x17c645d802d0056 0x1a84346820d1c7d 0x23ec17280450e8a))) (q (q (w 0x3bbc6d688890542 0x22ec25c84071de6 0x3ac06b85f1107a 0x3a4403802d0a46) (w 0x23a42a588e90056 0xb44cd85f108f2 0x11647487e7107a 0x7ac083883d1d0d)) (q (w 0xb4514802a8543 0x114307c8e90fce 0x207e48088e88e8b 0xa843924a29805a) (w 0x12e4514888905ca 0x23a43f3802d0056 0x23a44cd8745008a 0x1163f3883d005a)))) (q (q (q (w 0xac07481d3100d 0x2b5a150c4791dba 0x184c6d88a330a4a 0x259c47d867f1526) (w 0x33406b80eb0d26 0x196c41e88bb0972 0x3c8c3758b4d05ca 0xe841d186f903a6)) (q (w 0x1a84403874d073e 0x2224172896d1226 0xb401584b90542 0xe2469642a18b12) (w 0x25dc51f880703d2 0x20f425c89130e8e 0xb401582a1113e 0xa8602285f10fce))) (q (q (w 0x2b9223cc3a11d09 0x22222f8c613078a 0xe72392c83d071a 0x1c942ad84d509fa) (w 0x11415089cb020e 0x1163f3883d005a 0x26841e28eaf1cb1 0x196c77786730bf6)) (q (w 0x15dc2bc883d02aa 0x3a1c0f585310a46 0x334074880703d6 0x1f9c41e802d0056) (w 0xa86474804511e6 0x3abc2fd83c51cb1 0x3e42bc86731dde 0xe7603d865b0a46))))) (q (q (q (q (w 0x1c964038d911bf5 0x20f425c89a1073a 0xdd4172853111d2 0xdd647488f303be) (w 0x1a8c3eb861111f5 0x9b46c285190a3e 0x196c7518a0d1526 0xb44448531107a)) (q (w 0x2b5e2918eee8e8b 0xb940ef8d110e4a 0x12e415083750e8a 0x1143f3883d0056) (w 0xa8629888e9005a 0xa821bacd8b1111 0x3644183460f8c1e 0x292c20486930db6))) (q (q (w 0x45408981df0c1e 0xa8426b837505ca 0x22ec01584b90a62 0x23a401680450fce) (w 0xc1e40f88888543 0x152c4d0839d100d 0x1d3437c8dfb03be 0xb9441e81071226)) (q (w 0xe762008d1686eb 0x183e29186a9100d 0x255c339829b1db1 0x77c307865b0a96) (w 0xa8418382e506ea 0x1f9c41e802b0972 0x23a4016804511e6 0x20f401688e91336)))) (q (q (q (w 0x333451942a18fce 0xc1e32d883d0cee 0x74c26a855b174d 0x22244b688070fce) (w 0xa84298802d184e 0x26521bac4b90056 0x28cc13c860f8bfa 0xdd4354cd1114ea)) (q (w 0x22244b6880703a6 0xac25c8531184e 0x23cc3f3883d005a 0x48c1c64375808a) (w 0x1f9c41e8889071b 0x19cc2fd8db08e4b 0x3522183c65b060e 0x14946d886a9020e))) (q (q (w 0x25b440381d3060e 0xac25c83750e4a 0x23cc3f3883d005a 0x1f9c4e582a1008a) (w 0x2c1a022c83d005a 0xa8626a85310a02 0x309a183ca291111 0x10dc3be43758a62)) (q (w 0xb4444830706ea 0xa82183c02b008a 0x247a150c8e9027a 0x1a841e5874d0df2) (w 0xb940718ddd1226 0x2ac445b43cb8222 0x10de17281bf1bf6 0x10dc40382a10795)))))))) (q (q (q (q (q (q (q (w 0x1aa60e68ad08543 0x12e418381110542 0xac02280e3005a 0x20f4794802c860f) (w 0x3262392c307113e 0x794298813d09aa 0xe7c527474591d2 0x1f0c6ff891f05b6)) (q (w 0x1d0c0de87050df2 0x148c56884cd100e 0x38c25c81e50e8a 0x4445a6811111d2) (w 0xb447487251112 0x227c015804501c6 0x12a42b04725860e 0x201c51f89770eae))) (q (q (w 0x12e40f081d70f86 0xdd441e8b6b0376 0x2dac32d819c86eb 0x1d160e08ad0833b) (w 0x72c1cf89b307d1 0x26f46ee86a10376 0x4443a288070712 0x1c941ba888905ca)) (q (w 0x1140718307113e 0x116016802b0972 0x1d4a1bac4ff1ad9 0x157a392c11b0242) (w 0x1d4426747458eae 0x238a3a8c4a70972 0x13ec2bd477d995a 0x22de355877c903f)))) (q (q (q (w 0x22de45b86ab0fc1 0x22124cdc3cf0c55 0x183411b49b38d56 0x34243b98a9d12aa) (w 0x12e4203858118e6 0x238211bc0eb083e 0x22024e5c329190e 0x272c7598a29995a)) (q (w 0xbf445b8417046e 0x2aac30c89549397 0x33d468487230ee6 0x2b6c30cc4070b02) (w 0x12e445b841f1396 0x1aac48088e29397 0x146428f8e8c9497 0x2a4c3088e771b0a))) (q (q (w 0x22046ec88850cb6 0x292c40ac667102a 0x1b8451d4a4f8a62 0x42c08786930ee6) (w 0x1604639820f1a12 0x38c25c8cef080e 0xca47354adb883e 0x293c20f8619160f)) (q (w 0x1144e580e30972 0x2052527c02b005a 0x205652588810a96 0x25dc3ea8adb160d) (w 0x205420f84d90e8e 0xac25c89cb149e 0xe323eac02d008a 0x26cc35587e11066))))) (q (q (q (q (w 0x26ce09e8e00902b 0x20562ad84d5102a 0x272e194882f0719 0x13fc4e582371729) (w 0x20542ad84d50c9a 0x220c11b86189397 0x12e420b89cb0652 0x156c4d98815083e)) (q (w 0x11401584d50faa 0x29b43e58ad6846f 0x186675f8d251d7e 0x367429886091419) (w 0x34243a3877314a6 0x1f5620f84b9080e 0x186440accad1485 0xe7230cc2fd0faa))) (q (q (w 0x8643e385a306c2 0x2f3456b85d50bfa 0x1f743ef8d250a96 0x1f5430c88150f96) (w 0xe7617284b9116e 0xa4414b8ea917a5 0x318433a8bef0e46 0x162432d8a33049e)) (q (w 0x1e1a30cc6ab080e 0x6540d3816d1b3e 0x3574339884b08f6 0x12cc05741a783a6) (w 0x69c29281911aae 0xd4c2ac82c3056e 0xf145f78a9315ca 0x74c6ae861904da)))) (q (q (q (w 0x156c35588331006 0x1f820d3c5890cb6 0x69c55a42c386ea 0x3340d3c55b0586) (w 0xfdc089869486eb 0x14d42998041094a 0x3e407987510f0e 0x3724401858f080e)) (q (w 0x69c161864b0d56 0x25b41ba855b10f2 0x8dc18d839d0972 0x1354015802d008a) (w 0x97403e87be834f 0x17ac14882971976 0x28cc127867517de 0xb0e194882f0cb6))) (q (q (w 0x2a4c1bac531161d 0x3346ae82c3078a 0x20040e985a50636 0x2d9c19484b912da) (w 0xe742ad81a70faa 0x114015802d046e 0x129c02784cd09aa 0xe7418d88790972)) (q (w 0x1140d3802b046e 0x5b4147404f805a 0x2a8c2b340c7818e 0x12e435441a78c42) (w 0x1332161c11101c6 0xe7c6ff86fd12ee 0x38c1e585311526 0xac25c8237009e)))))) (q (q (q (q (q (w 0x3bf444b402d805a 0x1494789404f905e 0xca43ea804e846f 0x22644198efc809f) (w 0x1f7a027c6ab009e 0x1aac3f083290faa 0x17545ab404f809e 0xd4c105826107ce)) (q (w 0x247c4d4822f00c6 0x1be44bb83250296 0x1d1c1cf87050d92 0x136c35081bb0e9a) (w 0xb9407184b91972 0x3a6c1f3439d8222 0x20c21e5c1d714ce 0x12962ad83f7827a))) (q (q (w 0x3a7a2c7c0e31699 0x303a1bbc1e506ee 0xe7429881110972 0x3a7a1cec02b009e) (w 0x34bc1a9861983ca 0xe7444c88e31066 0x1aac015804f094a 0x1296194882e873b)) (q (w 0x38041bb881d15b6 0x13c09e802b073a 0x2b6c4bd46a189aa 0xe74350888d0c96) (w 0x2212350c04f0056 0x380435586671e76 0xe7435084d5027a 0x4544b3404f809e)))) (q (q (q (w 0x1f346568850873b 0x200c67188008d43 0x1d4602787cc8d53 0x19fa40ac1e91d29) (w 0x2efc425c3ad0c26 0xe2440187ed116f 0x2fba4b3c65b070e 0x26543f789f10522)) (q (w 0x1aa441988149367 0x26cc2fe85890b9e 0x1aa63258967132a 0xeb400a8207051d) (w 0x196c0f4851d07ce 0x1434549428f92ae 0xa3c3f68529075a 0x255c2ec8d1f0b2e))) (q (q (w 0x32b43258995104a 0x115c2868c7a851f 0x196c41289570a52 0x14a428689688b2f) (w 0x205632d882512ae 0xe1c42a880d116d 0x32b43548179102a 0x5e414746a98cb6)) (q (w 0x1ce2147ccad0b2e 0xeb451f8a931956 0xe1c1c4880d0fde 0x1aa42d2841f051e) (w 0x1d4402784b909aa 0x19fc2498a928b2f 0x165c42347518cb6 0xc645444597809e))))) (q (q (q (q (w 0xfb429481590a1a 0x2fbc148829713e2 0x20944ab828f0b9e 0x13ec33384d5132a) (w 0x25fa147c64b0c9a 0xfac25389090376 0x19fc30982b710de 0x21ac5df83ad0f26)) (q (w 0xa3c1c383831022 0x196c6f3864d09f6 0x165c02786670972 0x92a2cbc04f108e) (w 0xfdc2cb424b976a 0x2fc19943f78ab6 0x205615e83348b2f 0x214445bc65b1b81))) (q (q (w 0x2f321fbc04f07ee 0x2a4c1e28a170c1e 0x13c1fb88468c1f 0xf9c14883ac809f) (w 0x7a41fbc9f1132a 0x1aac35449578712 0x201407486a311ee 0x13c41b889b12ae)) (q (w 0xe0c4dc828e92cf 0x19344b3828f90e2 0x3804027889b106e 0x1aa24b3c55b09aa) (w 0x33dc47783291b36 0x3a451f873913ba 0x176c25c8957100a 0x226c2ef85dd106e)))) (q (q (q (w 0xaf430b46a9809e 0x1d4466d864a92af 0x221c1db89710cfe 0x25fe32d81070222) (w 0x1f8c32686a9051d 0x226c41b896712fe 0xca442b428f809e 0x12e4354ccf711de)) (q (w 0x1f8c07185df0bb6 0x39bc4da4967995a 0x12e435480cd01ba 0x32b43f185df0bb6) (w 0x259c43845df91ca 0x226c14788e50bbe 0x172c44c404f809e 0x13e6a9804e851f))) (q (q (w 0x167a04fc09f04f1 0x216a2efc59b1cf2 0x13c41e87e71dfa 0x259e2e688f28d53) (w 0x1614689821d0075 0x17142e6885b11e6 0x27644d2826292ff 0x26d63098ae49367)) (q (w 0x26d22dec6130b79 0x26d65df8387075a 0x163e4de81110b1d 0x26e64d48f3f123d) (w 0xec473849bd8dae 0x27c610e8b809397 0x25fc521c5cb11f5 0x163e2c7888892ff))))))) (q (q (q (q (q (q (w 0x163c0ce89b51485 0x23fc439885b008a 0x25fc022419d907a 0x23fc0ce838310b6) (w 0x16f20cec6a9009e 0x227a22cc27908b2 0x19da027c04f033a 0x23c3eb419d8a3a)) (q (w 0x23e0cb819b02e2 0x1ffa243c48704f1 0xa2c2ce458f837e 0x144c26445bd9a7a) (w 0x1aa61de8baa8993 0x1f524bfc1bb1c69 0x185c57247d58b92 0x199c21b8f049497))) (q (q (w 0x17f41dd8486886f 0x149433944878cf2 0x154475646798bf6 0x2a260e68ddc949f) (w 0x164a551c4b9161d 0x67255ac75712ee 0x18443098ead1466 0x2ad44298ce10cf2)) (q (w 0x1fbc32d880d0abe 0x67602784a71996 0x2152173c2e71359 0x67625c819d161e) (w 0x214c30887d510a9 0x265428e85fd1d5a 0x2f345198d85104a 0x14c45068a930582)))) (q (q (q (w 0x196c66587ef033a 0x676027880d094e 0x2b5a33cc7511495 0x1fba3eac80d1a4a) (w 0x13c42887d5086e 0x10dc65687cc886f 0x19ea0cec19d10a2 0x28cc13c84378c02)) (q (w 0x177e20a85de8c03 0x2cb23eac2e51bf5 0x292e1dd827905ea 0x210a55ac2c91d75) (w 0x184c497419d833a 0x36c43088af095af 0x196c28e85250fae 0x2b963058e2895b7))) (q (q (w 0xf0c0918ed115e1 0x26660e78998960f 0x216a55ec0f91579 0x32428a4b1f833a) (w 0x32617a8a0106a2 0x36621a8c54d1b51 0x17346d2451585de 0xfd61fa8a0e9403)) (q (w 0x7fa076c41701d9 0x3b1c1dc41ff9d8e 0x1fae2a287ea8773 0x14aa507c3f31cc1) (w 0xfcc025452b8bb6 0xfce2ee8ae48097 0x376a15fc1d3057d 0xc1764ae5897e))))) (q (q (q (q (w 0x2cb62e68bc285db 0x26c25abc00b1d5d 0x17246ce4b5b871e 0xc3e0ea830e96c3) (w 0x3c6a3f5c4f70fd5 0x75c0484b6781e6 0x121e51984868123 0x315a5abc1d516ad)) (q (w 0x674406864b0b9e 0x2a4c73b8d8496f3 0x1fbc4f388509703 0x13c0888bd71a1a) (w 0x1a8461a87ee974f 0x17345d387cd166a 0x101c46d87430d92 0x1a8632d804f0972))) (q (q (w 0x1a8459acce310a5 0x1a860ce8b79108a 0xbbc5d183c319b9 0x2b9a5bcc6a1033a) (w 0x14c435f8a93124e 0x4440278a891a1a 0x2fd4207895a95cf 0xe7c42984cb1c96)) (q (w 0x25dc493892313ba 0x1b0435f8a930c1e 0x14c429989390b4e 0x2a240e68ae71a1a) (w 0x203442b804f0972 0x152c307440f8222 0x6fc4f387ee8b4f 0x13c207893910a2)))) (q (q (q (w 0x14c4307440f8cb6 0x17145ca8853161e 0x1f34656864b10a2 0x2114406841f081e) (w 0x1a845bc887910aa 0xb2207c19d0972 0x1cec13c46a18b8a 0x121e243863b0cbe)) (q (w 0x192c2e28c450059 0x101c46d873f0ed6 0xb24adc04f0972 0x192c19485c511de) (w 0x103e207804f12b6 0x256e0e4806d029d 0x31a544c6ab10dd 0x20b41f640c782e2))) (q (q (w 0x18fc19b482d8cea 0x201c56d848695cf 0x129c4798ccb15ae 0x290c2e2883d0b9a) (w 0x23fc027830710e6 0x121e2078b1f11d2 0x121a56bc5cd060d 0xb0c15044879202)) (q (w 0x2222150c04f081e 0x21cc3f382a1090e 0x2b5c58f42a1881e 0xb0e207804f11fe) (w 0x6662fd81990b35 0x184407c8c4d032d 0x36c453a8afd1342 0x31c22c837d0332)))))) (q (q (q (q (q (w 0x74c41e85850e76 0x23cc52180c78cb6 0x13544b688070586 0x171415088730972) (w 0x23fc0278b1f060e 0x65e20784871112 0x23fc2e6802b10b5 0x28b435e419985fa)) (q (w 0x874019cd630066 0x30a439c42a18b0a 0x316c2d642c38e86 0x23ec2c28032890f) (w 0xc1c10e85c50b96 0x23fc0cc88f310b6 0xce207804f032e 0x1afa0cbc1bf0291))) (q (q (w 0xa8447d41998df6 0x17142e685cb11e6 0xc1e0b881b28543 0x1f1a207c0dd0fdd) (w 0x298235ec1c7039a 0x18d608888b10c6a 0x1fb63e580dd0fd9 0xc621bdc37b16b9)) (q (w 0x285c13c8995052e 0x17c42ec48b19d8e 0x2a8a1bdc37b1162 0x173c42a860f0a62) (w 0x334406864b06f6 0x37e21bdcb1f0066 0x184c19b85c30866 0x16140648279048e)))) (q (q (q (w 0x262c2ae40c98776 0x2562219c1cf095a 0x57a2aec559078a 0xdec42d45c380ee) (w 0x173c30885b686f7 0xdec42845f18b0a 0x103e20787cc86f7 0x674656865b13ce)) (q (w 0x20020cec37b0066 0x58a1bdc86d01d2 0x67442d460f8f6e 0x248c3618326833b) (w 0xc9e3868711124e 0x98c3dbc2f50cb1 0x31743b948b1865e 0x23dc4778b61080e))) (q (q (w 0x192c2e2802d0bba 0x67402783290d56 0x31c17a80c8809f 0x1f9c32d845906fa) (w 0x21cc07480e3100e 0x1cec41e803309aa 0x23cc2e588fb0b0a 0x67402285c50b9a)) (q (w 0x114150804f11fe 0xce02788ff033a 0x522022c3450369 0x13e260810b1276) (w 0xba2063c91b0291 0x32672e830b041e 0x522085cf570acd 0x814199419d921a))))) (q (q (q (q (w 0x2ad41ec42a1840e 0x371405642e987aa 0x6da1bec1710346 0x1c2a48dc549013a) (w 0xacc13c426b84d6 0x32616480c88567 0x1b42558ad50d89 0x1aac467470b92b6)) (q (w 0x262e03c8b569277 0x206a4f3c5230ff5 0xdf240dc3ff07f6 0x1baa1bec08303b2) (w 0x2e021abc35706ca 0x1d421b2c65b0a96 0x12bc5414aa3876e 0x2b2e1cf8aca956b))) (q (q (w 0xd7c185827d07b5 0x2134019893a86bf 0x243452b493b8066 0x111c2028e56921b) (w 0x19c3494ad58892 0x19c210891c95af 0x7246a8491d821e 0x2bf601988ce95b7)) (q (w 0x105c34386b701dd 0x1ade2608e1081df 0x1f3258fc1d51df1 0xb343d84b578d56) (w 0x8e011821296f3 0x2e060a48ab11a05 0x4440e080db1389 0x12a43e04b9585ca)))) (q (q (q (w 0x2e9e19488429747 0x2a4c1ee81a112e1 0xf146c241a1876e 0x8bc6c943dd8cb6) (w 0x111a5d5c32f0662 0x18cc2434afb95f6 0x16fa243ca61064a 0x18dc2434a619bc6)) (q (w 0x4445c044878c6a 0x2eb60de8d508c6b 0x121a5dac2eb1ba1 0xe7c76b44878222) (w 0x25bc6ff4bc39662 0x2f4e2e5885492df 0x33922a3c5471651 0x7f25ebc6090a62))) (q (q (w 0x156452741fd873e 0x200c0e087e0949f 0x6be1a281ae97cb 0x204216ec28d05b9) (w 0xb2c23c4c0998ce 0x572609c3db07aa 0x10944aa407180e2 0xf0c42244258c16)) (q (w 0xd5c1d188a892ab 0x30763728c179826 0x80c1028dd50f2d 0x30a600a800b0022) (w 0x1882621c1131c79 0x1042622c5db0bba 0x315e22384430042 0x1a9c34584c11ce5))))))))) (q (q (q (q (q (q (q (q (w 0x135c53046a780de 0x8435344d78832 0x107c5c48443088e 0x3aec60946a7882e) (w 0x4446854a618dca 0x37c06886949713 0x31764918c6a98b7 0x12cc23684690b35)) (q (w 0xd5e4ae83568b37 0x32521eec3dd1b01 0x11e437386931886 0x1ac6294c658742) (w 0x43c21384de98a7 0x107c6358e2e98cf 0x321e0258b3098d7 0x2774598831f0b5d))) (q (q (w 0x1a2c4ae8ae8992b 0x1a4a64cc6dd0dc2 0x2d7a4aec95d15d2 0x90c70a4ae98956) (w 0x3be05b80ee9937 0x327649189dd18d5 0x327e033806b0eaa 0x32ae20f8a0b0ace)) (q (w 0x42e30485310215 0x16e465cc48f0c2d 0x18f457384f3057a 0x31c22dcc6810d06) (w 0x149a573c5cd080e 0x129c62245118a22 0x31c63d18785188b 0x101c46d89c9186d)))) (q (q (q (w 0x20942cc8bde999b 0x192c5d98a87132a 0x2ece1c889948b33 0x2f7e4388ca11135) (w 0x13ca667c407022d 0x280c2664cd9896e 0x33be071814899b7 0xfca040c4670101)) (q (w 0x1dd467d8b61041a 0x13743a387491232 0x19ac727862f0caa 0x1d94644841f0bda) (w 0x259433744678f36 0x19be1b680e9060a 0x252636389d31291 0x33d60748d0f147d))) (q (q (w 0x1e0a67bc54b19bd 0x271c46d47838572 0x81c1048646938f 0x219c01988689a13) (w 0x343e03687b89a17 0x7944e58b6b1099 0x2dae4138f289397 0x30da68bc919186d)) (q (w 0x4dc4f74d1f880e 0xcc5b5831b1e52 0xcc4274b6b9396 0x272e5b589cb1a5b) (w 0x272c59d8b6b10b5 0x2dae696884c9397 0x34b641380331045 0x34a2697c03311b9))))) (q (q (q (q (w 0x842694d298a82 0x1d8436480e1029e 0x382269bc75712ee 0xdb45ca4d3f8b96) (w 0x184421585ba972b 0x17d42f68df29a93 0x53400f81489a97 0x8d421384869aa3)) (q (w 0x2fdc6a88694884f 0x1c3438889270d86 0x30ac61686e69aa7 0x31de23c8c769aaf) (w 0x2c26bac5431525 0x3c0c68f4d7b83ee 0x19142754d818972 0xfec1fe84ea9b0f))) (q (q (w 0x21fc019887c9b13 0x36462e9884c9b17 0x193a6c9c5cf0b3d 0x1aac4264d919b22) (w 0x36765a8819a9b33 0x14aa6d2c4a91415 0xd743368da98caa 0x36a632b8da89b5b)) (q (w 0xe36411838d1099 0x188257fc41f15fd 0x16042334db187e6 0x18241b18b310b92) (w 0x152c480868311a2 0x107c2e488a30786 0x94c62c877088cf 0xcbc3298609045e)))) (q (q (q (w 0xf0c2a58b530d06 0x16642ec88d105de 0x208c23388670c96 0x2a1a233c5a5118e) (w 0x2e342ec82530e32 0x2ba2129c2ef0c96 0x6ec3dc8d0f01b6 0x27a47958d7b0ff6)) (q (w 0x9346b2825504ae 0x9b46c786170c96 0x16c2988ced0d06 0x208c5c683311756) (w 0x17242d2838d0fb2 0x19fa12ac3b3083e 0x95431f868117ae 0x22441d9825310ce))) (q (q (w 0x16042d2882308ce 0x94e20f88c70b92 0x248c5988bf109bd 0xf0c3e48b5284ab) (w 0xf9a129c253020e 0x232212bc1f116a2 0x94e12984679b32 0x94e129838d1061)) (q (w 0x25ba145c28b07c9 0x253c6d1483185ca 0x1b0435f89c31246 0x16fa4b7c0db032e) (w 0x39fa4f4c2050412 0x209a574c5530a9a 0x2cec6964bd78066 0x38c0ff881097e3)))))) (q (q (q (q (q (w 0x4f413980cd0fda 0x81c1378e1a83ff 0xb823f6c2770406 0x9bc12f8db700fa) (w 0x9cc10282030022 0xb1c1668c2885c3 0x31662e9872e9853 0x3092676c5d50e5d)) (q (w 0x81c18a87ed0066 0x329441382030022 0x30961b183d28fdb 0x13743c0862f1951) (w 0x32a62f684a70c56 0x18246548d1d1055 0x277454e8b61063e 0x2d861cf841f1246))) (q (q (w 0x3224311865507e5 0x1d943bf866b1e46 0x17b45b0879b0dde 0xe8433c884106c6) (w 0x169440e8273073e 0x17a2311c58105ca 0x324c791866b1c9e 0x270c49684a3093a)) (q (w 0x1c34387858b124e 0x20741b18c250bda 0x1cda2f4c2e5106e 0x188c2f488410066) (w 0xb842e285d50e6a 0x1d4c18d880d1852 0x1fb43ca8ca5104e 0x4400a87cb0b4a)))) (q (q (q (w 0x1dea170c83d0016 0x4410382e11792 0xb863e580150016 0x82410280111e95) (w 0x329417088330e5e 0x2c00a87cb107a 0x5439742e18022 0x15ea2f4c0110016)) (q (w 0x12c42ba462389ee 0x8140088c4a8aeb 0xd8c60447ed8412 0x150c5064b6186a6) (w 0x32a620e84429853 0x1172696c5fb0b41 0x46222ec54d0aa6 0x46617280d701d6))) (q (q (w 0x6dc24884950401 0x35ee06b8e448403 0x22f26dac4bd0999 0x329441e4dc389f2) (w 0x4400a87630f96 0x302c2524dc58016 0x20ac03185cb094e 0x9dc1028b191366)) (q (w 0x20aa252c2e10f96 0x14c424c84a7103e 0x17b42038d810bca 0x17142ea87350b02) (w 0x2c00a841f094a 0xcc42087cb0022 0xb843e581dd0bd2 0x129641e88231b8a))))) (q (q (q (q (w 0x59a2f4cd950e69 0x150c31149b3819a 0x8241018b228c47 0x54676883c9647) (w 0x1e22605c0110016 0xb8434fc1cd0d3e 0x30ec4ca4d81878e 0x18842f688410cf2)) (q (w 0x129c0e682731b02 0x5439a83c705c2 0x181457680110016 0x17542e98617089e) (w 0x734406827304de 0x18242e283c705c2 0x167459186068c0b 0x9bc2ea8a0d15db))) (q (q (w 0x22f2591c2090406 0x30ee00880150016 0x303a60acc151359 0x4443f687870b96) (w 0x34243bd84b70c0a 0x135432d8a0d184e 0xb84008800b002a 0x2742302c531078e)) (q (w 0x1cd42ec840703fe 0x129c411864b1816 0x20f41e382e1039a 0x7fe008800b002a) (w 0x44005801518b1 0x19242708d089817 0x302c270c9e90cb6 0x54302876303fe)))) (q (q (q (w 0x7fe41e80110016 0x138660584e10fd9 0x10542d08a6b0e69 0x185c310844f0bd6) (w 0x9cc10482030c12 0x2c00a87870b96 0x2092302c8230022 0x1814506845d1872)) (q (w 0x342425b89090ec6 0x1e1427087870cb6 0x1d6c38b89771246 0x159c3b087570eaa) (w 0x44005801503fe 0xf1c17081cd094e 0x2d841ea41ff907a 0xb840e687610e2e))) (q (q (w 0x295c0ff8841078e 0x7fe1e382e1039a 0x10645548aed105d 0x155c5498c0b13d2) (w 0x824101826f1046 0xe7c1e382e1039a 0x11760ff8c3b1066 0x20cc22e8f4b0e5d)) (q (w 0x814008800b002a 0x208a22ecc3b0412 0x39c4066877b1272 0x81c00a8811062a) (w 0xb8410180110016 0x1a32270c41f078e 0x37dc035870d18ba 0x2bd41d78afb14c2))))))) (q (q (q (q (q (q (w 0xe8c088842719fa 0x107c2538837103a 0x172c270836319fe 0x21041e382e1039a) (w 0x16940ff839f0cf2 0x1dea1d7c27308ba 0x2c00a83af1ce2 0xebe0ff839f0022)) (q (w 0xb84270ca7b0e6d 0x2c33c8841078e 0x7fc1cf8011002a 0x1816139845d0b4a) (w 0x6d46c78b230bd1 0xc541cc818b0306 0x81c1378b611812 0xb840e682770406))) (q (q (w 0xe7c33c8841078e 0x2044139845d0b4a 0x7fc61d85570c0a 0x5400583af0ec6) (w 0x54005872f0022 0x9bc576418b8022 0x1d120ffc2090406 0x33b40ff420795ce)) (q (w 0x20f4194880c83ff 0x81e253820684df 0x2032139c1cb13a1 0x1124163806304ba) (w 0x17b439187810c56 0x129c102820315ce 0x9de41184070b9a 0x9dc4208c0317ad)))) (q (q (q (w 0x5439a818b1032 0x62e41180110016 0x9de20185f31229 0x387a0c5c26f0315) (w 0x2842137c3230d76 0x33343c34399959e 0x12e40158f4b01c6 0x20dc104820509aa)) (q (w 0x81600a80110016 0x17341028b3b0ec5 0x208c5f888410bda 0x44005818b1056) (w 0x174c4194205802a 0x8143e584a51632 0x1cd40c5882b101a 0x816008800b002a))) (q (q (w 0x7fc0c58bf11055 0x54008800b040a 0x7fe23585768317 0x8163d087691a3d) (w 0x2c008818b1179 0x13d4275400b802a 0xfec2a288bd0023 0x276a0c5c00b07fa)) (q (w 0x13ba104c4f7024a 0x2c1fe83fb1b86 0x377c0e68d7f13da 0x114422a845b0316) (w 0x11e21d7c4d50016 0x188222ecc1306ce 0x29643ad87851a8e 0x377c25389950bd6))))) (q (q (q (q (w 0x116c22884550316 0x329445e45e98016 0x18142f4878e8c0b 0x17a61d783d506a6) (w 0x17a42e2864b0fad 0x2c22d845108aa 0x13e452c878e8bd3 0x114422a818b1bbe)) (q (w 0x1c544c4800b08b6 0x17a645e85e90c9a 0x284a302c2e51a69 0x2b9c61f864999da) (w 0xffc39b8a570eae 0x116c2288455075e 0x377c3af800b07f2 0x11543eb85e90316))) (q (q (w 0x17a6005845108b6 0x138627c84e10f1d 0x34340a680d315ad 0x1d8441d86c908f2) (w 0x1c6c39b8a571a6e 0x62c6ef83af07de 0x41c22d845108aa 0x155c27981250f1e)) (q (w 0x17a400583fd07f6 0xebc549875e875f 0xebe2f4839f0aae 0xebe1d78c5f0ef5) (w 0x2c1fe83fb180d 0xfbc27088bc87df 0x17a21d7c3af0f2a 0x155c1d7875f1322)))) (q (q (q (w 0xc8c0338bb4875f 0x1bfc0a68d5117ee 0x38434943ef8d86 0x26c5a844e181a6) (w 0x1aee3178b0c8bd3 0x1e5c3b086c91759 0x6ec0f0801914ae 0x13cc0838b1719be)) (q (w 0xebc60683fd07f6 0x2c228845b08aa 0x150c00846ff8aae 0x1bfc6528d7e8023) (w 0xff41fd80111bbe 0x2c228845b08aa 0x1f2473a4011917a 0x22d41f343fb8766))) (q (q (w 0x1bfe043819287fb 0x13a41b5820d1d6d 0xaee15d824c8e8b 0x1e1c61f8d630e5d) (w 0xfe422d85cb0b9a 0x1e5e005845108aa 0x284a1e4c3c907dd 0xac39b43ef8baa)) (q (w 0x11540088c470e36 0xbf4005845b08a2 0x299a3cbc72f0f2e 0x5844a8810504b6) (w 0x1cbc0168651181a 0x4446bf84fb03be 0x4462387970e36 0x11546ef85cb020e)))))) (q (q (q (q (q (w 0x416005845b08a2 0x101c2c081170031 0xca460687351aee 0x1e5c3ca871b005a) (w 0x4462380330ebe 0x2c22d845108aa 0x4143bd872f0b96 0xfe41ff8648820b)) (q (w 0x11540088c470066 0x45e005845b08a2 0x1cd420385810add 0x172c08284a7022e) (w 0x311c019875f083e 0x116c22884550022 0x2b9c6a641058016 0xc0454c425b894e))) (q (q (w 0x246449688db0b2a 0x1cba1ffc40712ee 0x4142b7c7870d56 0x1d1c6d1856e820b) (w 0x1cd42e685ed07fe 0x12e43af8105022e 0x11540088c470066 0x1e54005845b08a2)) (q (w 0x4645e87370f2e 0x1372082c1f50aed 0x289c69f41178c5e 0x2f1a1ffc4b90996) (w 0x2e32228c62f0c5a 0x116e1778bb100b6 0x1d8a2b7c4510cd1 0x1d8a2cac0f501fa)))) (q (q (q (w 0x1d8a324c11d024e 0x1a2a328c07500f6 0x390435c466981a2 0xe6448f46b98b02) (w 0x267418443998972 0x24b476043098de6 0xdb467a46f39386 0xbb424186b68e37)) (q (w 0x24644b984ca85db 0x9640b1448392ee 0x327239bc4f90c9e 0x2aa3bdc06b00ce) (w 0x26323c3c0b30916 0x258c2b4479586c6 0x126c57a47979b46 0x6640a647c98a6a))) (q (q (w 0x16c20ccc067046a 0x9bc3198775054e 0x324c1d18a390e02 0x2dda137c1110466) (w 0x1be43d183030c62 0x17b467d876f0ed6 0x399417a82788b63 0x123c24984f08f97)) (q (w 0x19c024814c891f 0x20762158b4a8fdb 0xdbe1b785f50ce1 0x66a41bc1d316cd) (w 0x104245ac1951622 0x70c1ed441188c2 0x14ec6b741c386d2 0x14ee2c28d9288c3))))) (q (q (q (q (w 0x1d5a4a8c3831ad5 0x29524b1c7611c86 0x25ce17281bf01b6 0x8a24c6c5451be1) (w 0x2e1c26f4229852a 0xa560888923127a 0x227249ec6091a39 0xb7c33f499188a2)) (q (w 0x276e59d886a85bf 0x27a643a8b3b1a15 0x284e5198c611c59 0x28e643a8c311a15) (w 0x173450988350fe1 0x21844368811094e 0x219c53c8ca50f9e 0x21ac43a8d0b174e))) (q (q (w 0x1eca4f4ca3913d2 0x1c8c2948cf303da 0x31ec2e6876708ae 0x210c3558eb114f2) (w 0x2e9c43688670ab6 0xed46c28ca50f9e 0x342c4128ae90cb6 0xeb41c389950bd6)) (q (w 0x276c43a89e91022 0x342c31c88751a16 0x2b0c4ad438790ea 0x110441c48758952) (w 0x4d40978d889073 0x7bc2be495b98fe 0x276e2e58a888afb 0xfaa4f4c12509e5)))) (q (q (q (w 0x310c6fb4a1383c2 0x29862988a5a9473 0x2a262f685c7186d 0x1d02561c4b90bcd) (w 0x28742af4741876e 0x299c1678842943b 0x2b3e408874116a2 0x1f3a56bcae71541)) (q (w 0x29e42538835194a 0x1fc459d886b0652 0x210c4398867159e 0x21c44ed802a8fe3) (w 0x219c439884313b7 0x15ba3f8c7f110d2 0x5c40da4205840a 0x2b3e3198c5494f3))) (q (q (w 0x15a2574c2f90195 0x2bb6083819d833a 0x1a3257ac13709e5 0x6d2586c06b00ce) (w 0x35ba2f4c3e30bd2 0xcb43424b11824a 0x248649b8920865b 0x2c42242c489090a)) (q (w 0x1a94037493789f2 0x1a961f985a880df 0xcae322832b09e5 0x18cc27584190b51) (w 0x150c63e45a9896e 0x2c6620184ca9623 0x2c8e2c285d11be9 0x202c2f68d170f01)))))))) (q (q (q (q (q (q (q (w 0x25c0574b4b8b92 0x2f9c5a88a8a96c3 0x198463d42d385a6 0x36141608a0c9517) (w 0x30525b3c65b0d02 0x4d42164b878592 0x3a45018a3e885b 0x1d5c4bb87610df2)) (q (w 0x24644968a989407 0x16142e8873a974f 0xdc23a84148e77 0x19a606f8668806f) (w 0xace1a1828d0565 0x7545f383ab1ca5 0x2b06560814a8757 0x2eb63ed80db0ff9))) (q (q (w 0x137c26c86331475 0xcda5dac9dd1246 0xcde123892f0582 0x24be17783430625) (w 0x30c49780c5121d 0x26fc05f890e8187 0x30c3238347069a 0x1fea05fc2ef0b0a)) (q (w 0xc5a061c89106d2 0x88c2ce829b0076 0xbbc2c2824704f2 0x165a062c0bf002a) (w 0xc5a062c0c505de 0x91e111859d0536 0x91c13c812d066d 0x161400a80bf018a)))) (q (q (q (w 0xec5cf40bf85de 0x9245b140c5844e 0x1cba123c2ef0b0a 0x31405f82471036) (w 0x2fe00582ef0b0a 0x34b2062c4c31479 0x91e113800d0826 0x216a124c0ff007d)) (q (w 0x2fc19bc5d10b9e 0xd363318b42817f 0x165e07b80ff0021 0x206e3ec80330fb5) (w 0x2672497c2231cd1 0x1fba4ceca9101d2 0x28f6426885d1522 0x233a548c4b90e35))) (q (q (w 0x11d46694b439a5e 0xbd41a7447588f6 0xa9423189ac96c7 0x30b41ed83d50ce2) (w 0x7dc69444639856 0x2d2606d8b48978f 0x42038c12100e1 0xc64113831305e6)) (q (w 0xc8c11c832497af 0x138425e88da8473 0x1ac36b86db0d0e 0xb244994bf180ce) (w 0x34ec34249339aae 0x6d2603c6530c5a 0xa240404c0982de 0x4ae09586488103))))) (q (q (q (q (w 0x2af2144c54f126d 0x78c48d464983ce 0x24de0ee8d5c9237 0x1212311c1f50c45) (w 0x149430044858aa6 0x8062ac82008c03 0xd32490c5531241 0xdb44ce434d8c76)) (q (w 0x2af60058ed8933b 0x120a3e4c41b0f91 0x7b41694483880e 0x22c64ec88b085a7) (w 0x2b8243ac1cb10e9 0x4340cc49d981ba 0xa61f880288333 0x462570cc1f1aad))) (q (q (w 0x307c2314119882e 0x1bcc2f58c1888c7 0xd8c49684011d6a 0x160c14e88b49817) (w 0x160e2ed8bde853b 0x5b45efc00d0021 0x87443d4c0d82e2 0x2e7243dc5851ac6)) (q (w 0x19543364b9d84da 0x235401988c6981f 0x5340868f2e982b 0x3cbc47c4c19829e) (w 0x306403580670d2a 0x73408889c091f3 0x363423c8a469833 0x36f4349836305ca)))) (q (q (q (w 0x44c4bb84cb004e 0x179c4e08757022a 0xfa523c4b90ac6 0x11a445a819b0526) (w 0xdb44a64c1f88d6 0xcf419d8322929b 0xcf607e83188677 0x248c5088e8309b5)) (q (w 0xe041f344db8222 0x2a6c1458310984f 0x16cc309863f069a 0x2dca145c6830d02) (w 0x26321a6c54503fe 0x77c5be816500a6 0x2636092820909ee 0x331a5b9cb0d0dcd))) (q (q (w 0x30ae31e844f1ab2 0x5b40c982b30369 0xab42d74b099612 0x74c18342ad8552) (w 0x30c6242857a8b5f 0x15ea61bc19f0d01 0x31d22bdc57708d6 0x38c2c08cf10c6e)) (q (w 0x33cc55d814a9873 0x1dcc6354abb80da 0x30e44f1820f0e8e 0x22fc3f48111021e) (w 0x2174481802b0b02 0x228430c8353195a 0x21044818bcf005a 0x23f446888f510ba)))))) (q (q (q (q (q (w 0x192c2e285d30baa 0x26a2087c8df10ba 0xca45e7420f8416 0xac4bb80e3099e) (w 0x240c6d185cb0e8e 0x1fa442e883f0972 0x237c08788d1195a 0x20fe0928164821f)) (q (w 0x1f12087cb3b021d 0xd3c18c484180da 0xd3e61383ed16ba 0x145a1f6c63f12e9) (w 0x241a28bc1710a36 0x324c6324c27821e 0x19840b8832c9873 0x21743558906865b))) (q (q (w 0xca45e783fe9877 0x23ac42e8907094e 0x30ec47e4c55984e 0x86445a4c3b98aa) (w 0xa74669859d006e 0x135c6ee429d8b0a 0x307249ccc011272 0x47c3af4c018e2e)) (q (w 0x309c475475f8252 0x31560ed8070984f 0x251262cc21b0ebd 0x30ec46f84f9152e) (w 0x1cda62ec90711a2 0x234461d88df18b2 0x2aba39bcc5d120e 0x2c0447585d5179e)))) (q (q (q (w 0x234461d88df021e 0x6ec4838737019a 0x12ec25e8f309603 0x59427c890698b3) (w 0x3d43af8a4d1602 0x30ec46f873701fa 0x3164266473791a2 0x13144c9475f89a6)) (q (w 0x21724c9c4f7023e 0x82c4fb47378e6e 0x17b4189831506a6 0x7c41c0834e93ef) (w 0x29363298cbc869f 0x158c2998beb0ad1 0x2c061f98d9a8ac7 0x34ca0e1c2cd0385))) (q (q (w 0x158a5f5c35905d6 0x8c462cc9891aa6 0xb2470f8b1b0e2a 0x1c52118c1cd0222) (w 0xc9a62cc11118b2 0x2bac19143278222 0x219a575c9271246 0x33724edc84313b6)) (q (w 0x13842664c5d9742 0x276c59d886898cb 0x31d627086ea98d7 0x1a4c570845d1151) (w 0x5340698067161a 0x1c5c364892d1a1a 0x117652b87610eae 0x21b42f6820510cd))))) (q (q (q (q (w 0x35b42e285d510de 0x149a454c3870c9e 0x210a293c44f08ae 0xda43ae48a99152) (w 0x18bc50d475d838e 0x276c4344a1b8eae 0x2b5a570c8a909f2 0x219c3f88861039a)) (q (w 0x31ac43587cf070e 0xb241d18e1e993b 0x34dc22e8be90dce 0x30b43b087171076) (w 0x73452b8757125a 0x210a42fc85f08bb 0x10745534cbd8d56 0x12fc4c34aa78936))) (q (q (w 0x2b8464e4cc78a66 0x135427f486d90da 0x218c438885e993b 0x31ac4358ae10f9e) (w 0xe1c43387f110c2 0x3a8c09883ae90bf 0x168c09c8219043e 0x17541f78a150c86)) (q (w 0x185c52e86848263 0xeec27288b10476 0x17fc2d141399d46 0x4c422781390432) (w 0x28143d984430802 0x28243ac806300da 0x217c25385cb14ae 0xe1c33388110baa)))) (q (q (q (w 0x2b843e781cd1152 0x1fc44308c6b10d6 0x21a44368cbd10de 0x24ca098c84313b6) (w 0x1d7c07080d30d1a 0x1c5c4bb892d0f0a 0x295c3b087570eb6 0x108c20e84a70b96)) (q (w 0x32f443788670262 0x21c457087cf039a 0xe1c635886b10c6 0x170a098c7f110c2) (w 0x118c2b4413981f2 0xe8c348438786d2 0x13046d182ec875f 0x2962221cc430d2a))) (q (q (w 0x106466c44639312 0x1126035844889cb 0x8422ffc10d189d 0x115c54547b397e2) (w 0x4fc19d86e68f9f 0x21ca19dcbf7161a 0x124402c41318262 0x12462d188d480b3)) (q (w 0x1fc617980f50625 0x311a408ca9b0261 0x4c2421c5190a3e 0x1984340485f8706) (w 0x2d441698eec90c3 0x178e09085e290c7 0x6dc0b88559187d 0x2242f181d5133e))))))) (q (q (q (w 0x21a641786a890cf 0x30fa435c34704f1 0x30fa436c53f0a92 0x125a437c5550a9e) (w 0x16c30a82c50152 0x24442940a980ba 0x3347698c19112e 0x12e44178111169a)) (q (w 0x24411542c5827a 0x20bc0668ed30702 0x29e05383aa8123 0x7540c38cb716a1) (w 0x2d3408380a707c6 0x20bc1dd853103aa 0x21bc46a88c7010e 0x220c09e80910112))) (q (q (w 0x238443788d5058a 0x231c298808910da 0x243a048c0870106 0x29ec09889c1020e) (w 0xeec0488897039a 0x21c41782c51106 0xcc47a84b90a62 0x21b4470886f11aa)) (q (w 0x1f7a048c8c70112 0x29e041809110ce 0x1cd428980f315d1 0x25c0d58c3f04f2) (w 0x21c417809d0136 0x2443ef85e30112 0x918106 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(5,163),(6,119860593524869),(8,9798992004),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1315106069726666765),(20,51177306289150289321057413483997577222),(21,6235476935654773530676),(22,6235476935654773530689),(25,16979255381),(27,1613965),(29,1044961022799282325),(30,8707908163813707972805),(34,8191210156572640805006),(37,262474421489161483201370275844),(39,3468379716618840866835),(40,1044962122310688903),(44,15436669071),(47,126457663250599),(55,19948161548430509430849540),(56,720660062952104071),(64,1207024624592855044),(69,56825896815999337094086789),(70,981897979001675909),(71,614084758006532751171349880980),(72,68916999673035603106177124),(73,1139532763663466644),(79,837764099563708551),(81,131401304367238),(83,564568062539046813805740925028),(84,4503207496617368453794050021105799),(93,1531270604228059155),(94,130869245464505973024653331),(95,127008962437301),(97,864776898751397949),(98,1139534965237276850),(99,28412966809682178847457300),(100,51177428023221085793878941840665903110),(118,15717068780756244143063044),(119,25388475337674377253666820),(120,207993875794555024665588318212),(128,7121298999746992775313),(130,8302034753247350628505),(133,72241545438258660578295840),(135,138555177050236),(139,1540298698364862486),(140,6287759928510736227634058669236230),(149,824242854582845526),(152,1474612),(156,65287897924442826694860933),(168,869287647687975065),(171,4612235513112969232444),(185,66196437058138960729112723),(186,9224227824150620029075),(197,1013428123457339524),(199,92369245626500),(203,10330469431197724491796),(204,3800277004653611393031),(206,3579028655863706599444),(208,1139516820879098018),(211,33249445004549917436936224),(215,7010614031154278482062),(225,1441220604597608465),(252,7969754636150751002757),(253,1013430876934627488),(254,7449862207),(255,8302034751047857709216),(256,968387732090126486),(258,4612172464368661602389),(259,563005485268844629),(260,123709488152729),(263,11363937490076535529497),(264,1315079681447600132),(265,1315106069726666756),(272,99517413433477),(274,8707908163811694452869),(276,445709195115306919975552450692),(278,1026919682631049348),(280,2150175604651270268315717608005657),(283,9335047910077265846336),(284,93702598165046504173256710),(291,76473007717344430653874309),(292,59244043621148172366184581),(293,591805464999363113123472277638),(294,1035923583082487942),(295,1035927981531652230),(297,1121521663822454868),(298,124830814715678308998627350),(299,8301904132362663641245),(301,563005485268770886),(309,3910993502292410744876),(311,2089328375840462830992616904319001),(313,29319587432472643373269009),(315,1711554783766814797),(316,102266259734690),(323,13577272056596035665965),(324,136903896260761),(325,576949881964293620858707296418),(327,126456722956352),(330,1022608598670675382811293573145),(334,2810232854804609451967149870684467819342700692),(336,12282257558),(337,1657381842846081063),(342,13208337187766832455727),(344,1035927981732978822),(345,105016045478050),(349,569519520206528565907847037062),(351,549711874340239876355876110484),(353,103064763508823717417771046),(361,66498041319243261519470732),(366,864795044183654568),(367,9224241336047738552464),(368,12886237208),(371,2150158270771006118239079124811820),(372,122113314174702019548717088),(374,56830784629256405100430172050558476307),(381,837769598330101906),(387,8191340761509778399382),(388,4612068857384620294164),(391,779215654804922503),(403,11843201538727830822919),(404,16711983273),(405,8191322751510859112615),(406,8486502193432945229981),(411,15638257893),(413,421967748591700401673930221954524130746377),(414,846776246755074181),(416,155039394127890),(421,549711270947254737214635131022),(422,1013428677844246688),(423,68917073622161277416874132),(424,120410953269398),(427,2150098845719558013830939430526982),(430,208915598368797),(431,96725429056282854917668884),(434,1139537714419040418),(439,208915598254109),(442,1004359348262723666),(443,1139534413736255650),(444,851279847053607069),(445,8412526031313100775445),(446,68007870329103000978653317),(450,56826646992936343495517341979530248214),(451,517287690242321588260864942443869596024861),(454,12282175572),(458,1135012671898681519),(459,1135012671898681500),(460,26297272838395678129823769),(462,3800421137435417001991),(466,3910998008641286930471),(468,869299743725289634),(470,106115691282594),(471,117571946960034927953240108),(476,100617461874836),(477,105015642783906),(484,4694451154981720122096879808084199672020934678),(485,869298093518241949),(486,8191210140627708829838),(494,1139534415548539042),(502,16845824150),(503,76171514145718918536790185),(505,33551491928950896100589612),(506,32039670540121858879045636),(507,76471679380603548313297049),(508,887298196832829572),(509,122058744193174),(510,75868913593784407445225632),(511,463918596079878212),(519,756690509506453525),(520,11953940565911451246596),(522,13691822212),(523,548888),(530,13208337187768913027151),(531,3837386685925652897799),(532,6653437518339196800118881595719705),(534,999917328870793351),(536,13208337187768711438383),(537,53330676531217),(538,126457663250566),(539,1139531665762648237),(542,309516143240291881925116133414),(545,4561042818328967511978927799804418771594035204),(548,12101532530699741110277),(550,15053020595190753755202),(552,554002134774620245),(553,138553499295900),(554,932334193106534532),(556,70126220951326327857029282),(557,106115154485383),(558,309517049934616048954136518681),(560,1013430327178879126),(561,235851754250265),(562,13577299091389214728261),(563,16710942804),(570,1121523316177870989),(572,14905446628856175190060),(575,1657381843852976176),(577,1878058225996832804),(578,118761685917903),(579,31435871731111196889497625),(582,8486475169637499846790),(583,1076479072627450006),(584,71335183610391405943095382),(594,10939588632),(611,9224371956933029240979),(612,122609909522578),(619,6288121451134050686827150770102322),(621,68623545455525960599561125613449699353),(624,14942245541958624911366),(625,468427692258361352),(626,999917324843245639),(628,1711436586065240109),(643,1531276106215890964),(644,71946493676246669305866396131615981574),(645,1139510222534189209),(648,1135030266232406171),(650,1031424932129742981),(651,9224385468831423414429),(659,138553499295951),(661,37782953658532082238308398),(663,37782842860965802996572199),(668,32040039506532928642973762),(669,1121523316177797284),(675,139103724904655),(686,16778911919),(689,123323420585954959998599200),(690,1535780805556174880),(693,1013431426018943123),(695,14020088505353288589397),(698,8302034751047588880529),(701,1013431976446238880),(702,8302025743848535466129),(705,14020390286112150470763),(707,15436906723),(709,32644834412686027782586416),(711,8264843959344669401113),(713,186923755429973),(714,7896021699202881994838),(715,99516339626118),(716,1139547607204798626),(717,8560320698775747829966),(723,1139536614907093154),(724,886432171481282662989499785299),(727,8191340761509577040022),(728,4612149944718371233828),(731,1121527164670107874),(732,999917327528419478),(734,71335183677961894102442152),(736,6678505071188846551193),(737,65287897906426778783719557),(751,626467786025566779028117192836),(754,32644834507279763107266628),(755,3579091735399373209620),(756,4503172834296305406182343509754001),(760,136904701681871),(767,1261038133911388167),(768,9334975841486903722141),(769,138554371768524),(770,37781330218940160975044630),(771,138554371571884),(775,564565946586915683115210031252),(779,131407076245678),(780,1013416031648293026),(783,1585326998728089632),(785,1013428127618572441),(794,26296350433634148407255060),(796,16980304062),(804,8117414155484079988869),(808,7895967656007152246870),(812,837766848812695697),(814,139102919237789),(820,14499438108649850052614),(823,37783433354946639397535773),(828,139103657509038),(835,1751936540138848260),(836,8191210140627708854419),(837,1769950938648330244),(838,1787965337157812228),(839,136354543108289),(840,1751958533056086060),(841,1823994134176776196),(842,1842008532686258180),(843,7748447747163028619411),(844,1878069768117198868),(845,562996686692458516),(846,68726255427620),(847,202866405416985),(848,8596943904965632106561),(849,463918596079403028),(850,59485062437019035182294596832415137836),(851,59489890207579535826670932935758250000),(852,12819202210),(853,16711999657),(855,3318029),(857,3481873),(858,32040297616812779986280454),(859,1540282755446136851),(860,886461786031288140784654999584),(861,208915598712915),(862,702645111263600673),(865,3449113),(867,3514649),(868,3547417),(871,3318043),(872,3514653),(873,3547421),(876,3252517),(879,3252519),(881,14499618272979467206722),(882,14942340130748496445506),(883,1783483730447679532),(884,3252549),(885,1819512527466643500),(886,1842030525603495980),(888,1589839391965487124),(889,1878069768117198884),(892,3547445),(893,1860016886029533206),(895,56825896815999337094086801),(898,3547447),(901,3837238055041308459025),(907,3547457),(908,7121294493398921978018),(909,4612068869479248314397),(914,864775251229179968),(915,3481929),(916,2941257),(918,76171514145718916993065096),(919,92368775725188),(920,14610298737421724516418),(921,37782769240641938240618564),(922,1026900988382969956),(923,138550613057660),(925,1139537714687090857),(926,436900845264027665),(928,12953551005),(930,14020912673430744506413),(933,2109625640725028670359478737354774),(936,16980238526),(937,864771401797632064),(942,4612122911576070422557),(943,12544263398417475207174),(945,963850593599782998),(947,15385071003414905397316),(948,3449189),(949,3481957),(952,37783433363963737478234150),(954,3481959),(957,8376892688969767052951997208797193),(958,1121522761320939616),(961,106114617499808),(962,3481969),(963,7637744768020833730696),(966,227056332455986),(967,684627416702812184),(968,1008886589873487968),(969,16778797151),(970,37781330218939061262123040),(971,31133418915285253828640790),(972,1031423831812808851),(974,37781330218940160975093792),(975,123709823844509),(980,4612140928723358785553),(983,1031448572636463213),(985,56494238554698649290322469240568881156),(987,6752314572629116993681),(996,436896997912608790),(997,7121267466852751392918),(999,15436857563),(1002,11363577191111229612061),(1003,136354073264332),(1010,84931097580054907558871062),(1013,1040455223410442393),(1014,1261029338288168967),(1016,103366240968851),(1020,1031424932129874068),(1029,1657393389127606289),(1031,1130509071734243476),(1032,869298643609600052),(1033,193520556580881),(1034,1076464776828543126),(1035,13134550210374361849892),(1037,139102583455768),(1038,8523409190731657134287),(1039,9187491980683265704089),(1040,1035946675980648595),(1042,16980222140),(1044,7121289985950399873177),(1046,76473782489595028256030880),(1048,26296424243129542303227924),(1050,3579051200253008257049),(1051,999920074092650643),(1052,911199133069738087117870374921),(1053,68723839180832),(1055,972895727750684808),(1056,1134986279256268809),(1057,9335065932723589333078),(1061,9224412474483315933346),(1068,815247201609728157),(1071,139101174472756),(1072,14899962046),(1073,4462608014786254092587878518456456),(1074,515041091276020755919761637440),(1076,125357144768612),(1077,1130507421997170850),(1078,1026944425065545828),(1082,436884899660726289),(1084,1491011),(1085,8560329707621384003716),(1095,824256599887724694),(1102,4612235516962333696082),(1106,995384038536683655),(1110,824258248953725061),(1111,11806479192865823432736),(1113,136349105725449),(1114,5111711971772587458231506138464396),(1115,16980385985),(1116,9261265428585760825506),(1118,136349240836228),(1120,999905232900341920),(1126,1391667815899176985),(1133,1531279404348096532),(1139,28317776302989068642130713966038496449290116964356),(1144,1121520015158804504),(1148,123622995615119366364069913),(1152,16980385975),(1154,881501563393400308432514744324),(1156,1540287703718486098),(1157,12618036870511105556559),(1158,18858385440),(1159,104465887043734),(1160,846776247090651269),(1161,1540282755446382614),(1162,14021056788619290386500),(1163,68009752131199995640807559),(1164,3416421),(1165,1013423728363749521),(1166,423386195876323335),(1167,11363577188362450542617),(1168,1071975473000079558),(1169,3383639),(1170,257517825333517032812936634376),(1171,3383607),(1172,2547993),(1173,18740379584583234373206036),(1174,3416445),(1175,9335083949869669720237),(1176,4612235516962065334352),(1178,10330568524683647590420),(1179,869287647083921543),(1180,315820422545049181223657938962010979090452),(1181,16980435031),(1182,15101050991),(1183,1396149973036736534),(1184,16980476124),(1185,186922815889428),(1186,118761685926041),(1187,84122774044756),(1188,15827698275141298602004),(1189,4612235518062315241552),(1190,11363757328498918924313),(1191,11363568183911840456729),(1192,1067465274826399925),(1193,74961665921328464109158536),(1194,12819169334),(1195,131407076245671),(1196,1126021966526398639),(1197,8523395679932774629508),(1198,1002816059063645395572853194758),(1199,7674552683927042113669),(1200,139102986444981),(1201,1589817402068475933),(1202,3121461),(1203,16644866153),(1204,16779034817),(1205,16778977473),(1206,3136315823437887479837),(1207,31133049881308641494245398),(1208,12282282134),(1209,19647332235249081842376729),(1210,12282380438),(1211,3416405),(1212,3579091735399373602836),(1213,128105990357056),(1214,1878030185027371028),(1215,1441256894924070972),(1216,228704928792608),(1217,29319661241973535297241117),(1218,30830043577577798159638532),(1219,3579091736498885148704),(1220,3514721),(1221,626464157034187868781952508037),(1222,1013428127484100761),(1223,3449173),(1224,4612172464368527253586),(1225,123709487784083),(1226,16980476092),(1227,12282405014),(1228,29319919473864323226796049),(1229,111225160369684151410335777),(1230,68725181423645),(1232,136349710737540),(1233,707149264204234888),(1234,869296994543542434),(1235,8191061518541202309262),(1236,11363577185613537116185),(1237,3023207),(1238,262470492037476332793191841836),(1239,824256599686299783),(1240,103366241001619),(1241,972865490711019541),(1242,1139537712271302818),(1243,12953452697),(1244,762659319474357768217977626628),(1245,1139548159443640477),(1246,960734561463297070718536327172),(1247,103366375415956),(1248,3579091736498884837398),(1249,3416373),(1250,18135842874288826065534996),(1251,1391667815899611156),(1252,2924885),(1253,139103321989303),(1254,1117016417478754461),(1255,19647258416744840498020384),(1256,3579051200253008281620),(1257,3514709),(1258,1391659019605147668),(1259,106115154460822),(1260,3210116292387920879638),(1262,3383655),(1263,2941285),(1264,9335052421375286984858),(1265,15385039467769401614361),(1266,123709555343513),(1267,1139534415614607388),(1268,999917328870719641),(1269,7969862734086948462728),(1270,84122774044758),(1271,10939973686),(1272,1044961020249284777),(1273,215421214167891416914290016281),(1274,4612235486722340921369),(1275,6678523076788779540581),(1276,169882936098876),(1277,4612235490570833002516),(1278,53198639728292136364343429),(1279,7969714102104837128325),(1280,195719848419405),(1281,1589817401732931613),(1282,3449161),(1283,1117016417277452433),(1285,31435650401713008331194376),(1286,16980492510),(1287,32039855025580842439712786),(1288,12617964804669589348377),(1289,106115624206481),(1291,1139514621721690274),(1292,8486502177489288429718),(1293,194072191590460),(1294,4612235510914549940284),(1295,4612235510913610252320),(1296,1387141674270367780),(1297,13134635782615975370788),(1298,100617461989524),(1299,2793801),(1300,1121496373041823798),(1301,139102919516317),(1302,9335097462319832735908),(1303,99517748903997),(1304,1396149973036736550),(1305,1139514621251829917),(1306,3121495),(1307,3514711),(1308,2150175607069896720337866682720260),(1309,886453928013460644046087569431),(1310,1134999475543515186),(1311,1531270608053510173),(1312,4612172460518827065376),(1313,16644882537),(1314,1589806406750928928),(1315,170158797699039872445873782158025629630492),(1316,574473093641755076055350427813),(1317,824254400864469145),(1318,14899667067),(1319,14966948008),(1320,31435023095294520595759112),(1321,1540282755446382662),(1322,19647332235247982129446932),(1323,23623114784),(1324,193520556580889),(1325,4612235510914549776416),(1326,138000387637410),(1327,37783433354935644885319712),(1328,8227810873904600678432),(1329,1711436586065338413),(1330,3514697),(1331,106114684567709),(1332,186923755413524),(1333,186923755413586),(1334,810733705034899477),(1335,3121493),(1336,215427259534881771005071794196),(1337,14021056788617746677780),(1338,999901932352151702),(1339,119311374155873),(1340,8191340761509778399374),(1341,562996687028002841),(1342,9298203974172413624452),(1343,1711436586065436741),(1344,122058744021152),(1345,119860593524820),(1346,186926976639044),(1347,103366375415972),(1348,1603350193733673028),(1350,1031424932129906845),(1351,3837359660480470450184),(1352,4612077878327770497053),(1353,16980361406),(1354,7084360464604760547353),(1355,116010624778388),(1356,940942028867007175288410374204),(1357,869298644079460514),(1358,1612345298226176038),(1359,1878069769795043388),(1360,27918082080),(1361,16980238529),(1362,3984965147614192730144),(1363,3837386691424822001696),(1364,454916894383194144),(1365,1477236208819634246),(1366,8560320698774472466596),(1367,436895897662783508),(1368,2531609),(1369,1387177408666705956),(1370,8302016732800721494100),(1371,99517749108884),(1372,11363577184513824161817),(1373,3837229025851619835921),(1374,122057334718614),(1375,9224227824150620029085),(1376,10330933365181262250004),(1377,3579091736499086163988),(1378,3579028655863706583048),(1379,9335097462319832473764),(1380,864776896871931929),(1381,16980385855),(1382,111527465611576749402406934),(1383,14056905430107817664580),(1384,3136315805293932101652),(1385,154487088627732),(1386,3657466509564609364549745593785629328673931268),(1387,563005485268770848),(1388,15973703870),(1389,1261043631469543441),(1390,19647258394216945212899336),(1391,19647258394216945212899348),(1393,871612556682188534181429190676),(1394,3579078225700204052500),(1395,229256563826773),(1397,15237402456538739040278),(1398,5571353603406752325652),(1399,9260828528287299371040),(1400,137454927200439),(1401,10330415389651463372805),(1402,999917328870719671),(1403,62870636653085369849487502),(1404,1927609364018274324),(1405,31435023104301719850500104),(1406,16980574295),(1407,3800466180030907809814),(1408,59485062437019035182344139726851096620),(1409,62870046267194771252543621),(1410,67707446749699107198189704),(1411,9224407986827143938201),(1412,549698878387692531539994853516),(1413,186926976639058),(1414,1787965337627672585),(1415,463924094242054226),(1416,1139537164663185614),(1417,8191075030989150511246),(1418,7084252354570109820981),(1419,118210453323936),(1420,186922681647181),(1421,19647332212727234408218646),(1422,186923755462741),(1423,76472675441733133644497041),(1424,8560320698774472663204),(1425,1040457422433755271),(1426,68010194893611054185111712),(1427,4612172462718186045500),(1428,139103724880079),(1429,11806479192864883712025),(1430,563005485268369440),(1431,4612235505416387600413),(1432,124825649627337670324174870),(1433,7121298995897762578577),(1434,136904701182052),(1435,1531271707766267929),(1436,869298093048463505),(1437,16711950551),(1438,139100369068205),(1439,1477237857079926792),(1440,1044962122512515238),(1441,16980574422),(1442,106115624181920),(1443,1535784652907249672),(1444,10330415388002196004872),(1445,4612149944718908203025),(1446,423386199433068564),(1447,12138426031493557567526),(1448,869298643609600157),(1449,16779059390),(1450,1008928926910218396),(1451,136904701050904),(1452,272378244514514778272773226518),(1453,139100368904339),(1454,1026924081684324520),(1455,257515709270439689015296950280),(1456,7674638256168252833927),(1457,860288146155643045),(1458,9150431837907345137798),(1459,139103120883874),(1460,15237479035876493942822),(1461,16980295848),(1462,7121267467951591915677),(1463,37783433354946641343717405),(1464,196269604249682),(1465,262463237744553761984097697801),(1466,8302021240249377882269),(1467,1711436586065633340),(1468,92368640942129),(1469,107598382910851809831845897),(1470,972865490711134341),(1471,136904701681880),(1472,18135916674775919785852948),(1473,106115020112017),(1474,25692699063457092894621713),(1475,33615742043148493237809272231380468896032625139756),(1476,84628017354219986402648089),(1477,7121289989798019465361),(1478,106115154460838),(1479,103366240837765),(1480,126458199326803),(1481,124807187701924),(1482,37782510923150869070585881),(1483,124806717800596),(1484,13208364209916567281702),(1485,8191210148874247389329),(1486,1135012671898640540),(1487,1031423832416747653),(1488,131403921899695),(1489,1035907085978312785),(1490,563005485268607005),(1491,126035128867289459990233148),(1492,869295345141809302),(1493,57430728741723228793978967),(1494,7895909108658213396501),(1495,106113745002641),(1496,106115154485398),(1497,139104060022941),(1498,1022627332334852472087108960310),(1499,8301904130163506225314),(1500,85772108734599),(1501,104465887043719),(1502,103366241173637),(1503,1139516821281816738),(1504,1135011022027219100),(1505,1022605571670099404912532643862),(1506,37782658398028115705462816),(1507,8302007728900203356305),(1508,12282380441),(1509,12282405017),(1510,122057469034658),(1511,1135032458745126981),(1512,1531279404347662361),(1513,15436415081),(1514,11363649242107861958661),(1515,1031427680908771462),(1516,3136252754899148898312),(1517,3579051193653321211912),(1518,881516073602648979636755275844),(1519,981897982155833478),(1520,15385431333716494164053),(1521,130307430523045),(1522,8486204919017993150497),(1523,869296994543485073),(1524,14647012062339038109700),(1525,37781330218942360132517910),(1526,6678428501746964791380),(1527,139103523274924),(1529,118209647976595),(1530,1396163717401862163),(1531,1396149973036507155),(1532,130307430523052),(1533,136354408882380),(1534,272378244514514778272236494870),(1535,8191322747111268819079),(1536,71946615430129342627036802814136549405),(1537,16980304065),(1538,88514981232656),(1539,108207052065629594322788422),(1540,8191210155471317213326),(1541,126039077015468331470692405),(1542,927853683961716870),(1543,208915598630972),(1544,13577943152317430562896),(1545,122113314174702019414515744),(1546,139103523487844),(1547,122113314174702019078783005),(1549,208924121587772),(1550,53171269989667405922270528087676682269),(1551,343039356096065244229504787093834630758533),(1552,208915598377019),(1553,136353871487108),(1554,11806479192865823432752),(1555,16912449632),(1556,139104194666711),(1557,9261301474976778084557),(1558,208915598417979),(1559,114861087508179586827198532),(1560,8302034751048260378784),(1561,16980304055),(1562,3726679198787932004381),(1563,137453852958871),(1564,3456759802611396243640586916833859183545827332),(1565,138546787311701),(1566,12101532540045589946385),(1567,1026940575633997924),(1568,999917878962077719),(1569,14647106643980540108804),(1570,202317321011297),(1572,186923084324932),(1573,8560329705974331129990),(1574,1139547059999326365),(1576,15973728449),(1577,12101532542244747419653),(1578,84122572824711),(1579,812186592599971418776158175302),(1580,53337423506474400670520059362640338950),(1581,15089733919008555704326),(1582,8818579599613347905704),(1583,14429905077),(1584,126039851594060299825225796),(1585,13577366645385034596400),(1586,122416283404802379166720006),(1587,12618036868861837647879),(1588,138000857333908),(1590,70126220933327874010955926),(1591,2150158273491163044391430960373764),(1592,209464146591841),(1593,463926292795531286),(1594,2150145887743171632728846970822662),(1595,8194355942810861777645007886712854),(1596,208915598770267),(1597,137454390329550),(1598,139103657771214),(1599,69823657410009289765077124),(1600,6493974569610130817159),(1601,1261025489527685127),(1602,1531270608053313561),(1603,562164749188525324883156363724867061825540),(1604,13134644787616005505101),(1605,137454927142975),(1606,11806353092076257116189),(1607,26297272802364132197343252),(1608,1878069770868924493),(1609,11437445232199360462895),(1610,1022571721747150195295640870967),(1611,3456759802610970293228846808983953707041439748),(1612,730469250420861735095045865478),(1613,1040435979809628329),(1614,123159866179671),(1615,7159948112750666827515162131636233),(1616,14020088513050138124341),(1617,131407277514886),(1618,16711868569),(1619,23623114846),(1620,12101532543344930578500),(1621,141574580437472461531079393264546506604569),(1622,16711950489),(1623,1540298698834763798),(1624,37782769240641937435271221),(1625,4612122919273859874848),(1626,9224407986827613700246),(1628,131407076188334),(1629,486445940870750225),(1631,118757524643975),(1632,196819494387791),(1633,4058752123909030936608),(1634,972865490711117959),(1635,436899197473046560),(1636,463926293265309781),(1637,29319661241973536102719517),(1639,37782769240641937435172893),(1640,5903665252851260727429),(1641,1121526065091354820),(1642,6457112614906776092808),(1643,100616589467780),(1645,12545173125540996358164),(1646,8486358058452854882472),(1647,122058744021149),(1648,136905171460325),(1649,16711999717),(1650,272378244514564324466885181462),(1651,7121289991447286882449),(1652,1116979029653635204),(1653,1008927827197288604),(1655,10330559516384881221654),(1656,3800484189481279455252),(1657,1477237856945774609),(1659,123708011462813),(1660,1031423832416821381),(1662,436899197472735254),(1663,563003284903133216),(1664,1126026915805282482),(1665,1387141674270367764),(1666,8818106684264044888144),(1667,1585320400517308441),(1670,10330613566177009647636),(1671,79170474549257),(1672,122057536045206),(1673,1031427680908943508),(1674,130856984895678),(1676,11363577188362316300317),(1677,972883632652992660),(1678,15973753022),(1679,13134568226422474448981),(1680,136904567357609),(1681,139103321890973),(1682,16980385967),(1683,139103321948317),(1685,2924853),(1688,761192459732680849),(1691,1589817399853654021),(1692,193520556285977),(1694,71335183677961894102401192),(1695,1477237308465479748),(1696,999917878962176135),(1697,8191327264457945718919),(1698,999917878962151559),(1700,1044962122311327951),(1701,6247291675880199660605970904662022),(1703,138553766576195),(1706,1387190602873348146),(1709,11806208975238779346969),(1711,123709823778976),(1712,3800421139084684238868),(1714,14027448510),(1715,120411020517526),(1716,1657385142991724561),(1717,138554371571901),(1718,136904701575337),(1720,59243416400319521383055493),(1721,12282380454),(1722,139103322169534),(1724,123709488111778),(1725,14647097636781151133702),(1726,15089819494550180372486),(1729,999917878961578119),(1730,9335178522162974015650),(1731,999917878962077875),(1733,139102583701558),(1734,1878069767647412269),(1735,16040902799),(1736,136904701575252),(1738,563005485268566048),(1739,12953551008),(1740,16711999572),(1741,13208364209916567371863),(1742,544751954376560335575319740556),(1743,761194658957279365),(1744,32040076422541273222185026),(1745,1540287703248683030),(1746,31435650401707508222795784),(1747,31133566489222998084861974),(1748,4612240021110173220910),(1749,8264843990133075779605),(1750,940872212810493491212571754525),(1751,7969961813278951940243),(1752,61146678563865985865969347980081709100),(1753,623991905946860888497117528197),(1754,186922681139219),(1755,70126183859670450447646854),(1756,1008890439305035872),(1757,136351724019808),(1759,1013428127752831126),(1760,16779059393),(1763,8560113505701406646407),(1765,1121515609998917656),(1766,1116979029519540358),(1767,30830043577577798159613956),(1769,1747451633954234372),(1778,37782916742518788984291357),(1779,684615317376630808),(1781,6287809439765484010379097906970646),(1782,85765463941141),(1783,562997787881807901),(1785,6247229765882061438279230744051718),(1787,119687567288493311217205314),(1788,9224444015624163000482),(1789,11363577191111095369757),(1791,11437373172956055117849),(1792,136904231796888),(1793,1711436585125765173),(1797,1062977070778040357),(1798,103374594950219900188172295),(1803,968361891083747464),(1806,8486502191785355919566),(1809,16779059383),(1811,999917878962077849),(1813,1441220604597878829),(1817,96718677692073663508422681),(1821,13208422760010325221414),(1827,1711436586065338397),(1830,1531279404482338836),(1834,13577290084189959888913),(1837,123314344715807602564980802),(1839,1711436585125814331),(1843,2150158272886700103058920860459014),(1848,12752183459),(1850,137453853221047),(1851,139103724880047),(1854,869283249036984348),(1863,869294245227544736),(1865,869299744128016546),(1871,869298093518241952),(1873,824253301151514774),(1875,14899667097),(1878,119860593524904),(1880,1139516819939541152),(1882,1711436585125814325),(1884,435612606965043340591911241923478046261254),(1886,756690507694350397),(1887,8264952076524132671509),(1889,111225160369684151410352161),(1890,1540278906819895303),(1892,13134550211474074664996),(1901,88520954478620),(1904,92369782513692),(1906,13134644787616005259300),(1908,12282380311),(1910,6494042131851214160008),(1914,8264848494286016135264),(1917,4848065414793214095374973951721618),(1918,1139516819939541145),(1924,1031427681043259561),(1927,6752323566078972657687),(1932,767611684168092490135570333702),(1934,6678405983748827086872),(1936,9335178522163913654445),(1938,3136189716049103593478),(1942,1008906931979452512),(1943,15089819494548301324294),(1944,32039855016569794759639046),(1950,46246947236024010383204373),(1954,136351724003460),(1958,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c0488869014d 0xbe40c88abe8123 0x9e439a8665098e 0x27404d8097187e) (w 0x20c0448087105e 0x2a439a40a78122 0x5c40b68279187e 0x29c0da8c09036e)) (q (w 0x22404381d5105e 0x21c35480910106 0xb244d64091905e 0x7345228a58814f) (w 0x2b403988528153 0x148461f809d095e 0x214a0c8c1d90a36 0x2bc584873500f2))) (q (q (w 0x12bc056882f10da 0x148461f809d03b2 0x2440c880910a36 0x2be5f38a128123) (w 0x217425385ed0c49 0x18bc50f419190a6 0x1d5c4bb836d147e 0x46c00841ab8ad2)) (q (w 0x237c61d88d08457 0xeae2a687ce858b 0x1a6a24bc2db04c9 0x1e341d244c781c6) (w 0x4446ff836b064a 0x1c1425c82e51a06 0x250c39c87430df2 0x2dac16243a581c6)))) (q (q (q (w 0x25345588b488a27 0xae615c824e8bc7 0x2b44360863712f9 0x145a312c0e319de) (w 0xdb44fc45178a7e 0x1cd666280108ccb 0x26544b08be30631 0x1b6c48243838706)) (q (w 0x219e0968010905f 0x5ca434ce031359 0x1cdc3f4417385ee 0x21be17d80c490db) (w 0x1f62438ca2709a5 0xa4c4ca4873871a 0x211a454cac70bfa 0x154418348b18d56))) (q (q (w 0x24ce27a8850860f 0x23aa006c4130019 0xcc469497d821e 0x276e4b28ca0933f) (w 0x2642504ca6f0add 0x1e4a4c8c5ed0b9a 0x12e44c847938ca6 0x13aa50ac87f1427)) (q (w 0x264420c8531096e 0x2482275c25b040e 0x19ea490c6110856 0x1aac422467b8a46) (w 0x1dac3d28a98944f 0x1faa51fc73f13a6 0x276c18247eb8016 0x276e1b186370c5e))))) (q (q (q (q (w 0x17342038a3f11b5 0x38c4ed8a3f8bda 0x213a4edc5ed06c6 0x214c4268b3b1426) (w 0x2f42522c6ab19c6 0x2132504c5ed1412 0x1ff2545c7ef133a 0x2daa54cc7fb0066)) (q (w 0x291408786ab1676 0x2afe7978e5a948b 0x1cc2563c3790625 0x34409f8b0d0f92) (w 0x2b8634a8562827f 0x2bd2574c5eb1329 0x26442988419096e 0x2134429820704b6))) (q (q (w 0x1aac6718c3310ba 0x101c567425b944e 0x289e2f6856f1322 0x2174567ca131099) (w 0x338c429884f16d6 0x103a12dc25b0d56 0x2142563c0cd158e 0x96e3558a4504b6)) (q (w 0x2a0a129c2531185 0x2fb2522c51d0a4a 0xe9257ac7fb01fe 0x14440c943a594f6) (w 0x21be004886e8a23 0x734253840713a1 0x1be4107853a9613 0x83e4e887610802)))) (q (q (q (w 0x15f25f1c4f51ad9 0x303c1c3457d8a46 0x2fc623c8aea97db 0x97e11f82cf04bd) (w 0x17b448c892d185d 0x30be08881969833 0x248c39382ed15a9 0x1afc3628405124e)) (q (w 0x1f2467e814d14a2 0xbb6088831b10f2 0x1b840a489290471 0xc6c43c86e5027e) (w 0x19c08887c905ca 0x4f426a8a76827f 0x14bc18247c99ada 0x1c0c37b8dff064a))) (q (q (w 0x340a297c2e50222 0xe8c118492986c6 0xc6c43c85630dda 0x26241d08563839a) (w 0x21e438a832718b2 0x2faa193c1cd0636 0xcec1ea46ed8742 0xc9c18d88790462)) (q (w 0x1d8438286c9029a 0x4440e686ed0ac6 0xc9e15489848463 0x137a19dc2cd1331) (w 0x29a4c2c1150842 0xb2c3388c2d0be6 0x29de32a8a1c9333 0x21a24adc55712b5)))))) (q (q (q (q (q (w 0x11445b744e989d2 0x8aa228c5cd0bda 0x86401d422b8242 0x37da14ec29d179a) (w 0x17345f048699af6 0x7c023806e95ab 0x2aa454789d1097a 0x12408c401f986a)) (q (w 0x5744c589ec808f 0x11c190406f80fa 0x11e38282e50646 0x2a4a08cc9910fbd) (w 0x3162a680c50692 0x17ec4a0847119a5 0x197c17c8d008643 0xd262a98b2885f3))) (q (q (w 0x231232fc6ab10a1 0x7fc40f498b933e 0x184468a41ff89f6 0x17b42038ba6903f) (w 0x31fc07e860e933f 0x32b432f460f8c8a 0x2f740984b2996ae 0x36bc5c7873496df)) (q (w 0x7a44f580fb0702 0x329435585128e6b 0x27ae355884e8a27 0x3a4c5994b8f994a) (w 0x7145304b339672 0x212c400828b0ca6 0xdfc1c08783076a 0x1efc32583531536)))) (q (q (q (w 0x7745948d971666 0x1aac42684b91322 0x22c4289800b171e 0xed65098d988517) (w 0x28723c1c513171e 0xb7c29883530ca6 0xedc66f8baf07ce 0x231c4ce81dd1002)) (q (w 0x129c14581310f06 0x144c59486ab0016 0x1aac3e68ce31162 0x16f614885bc8517) (w 0x16da3c1cb210a75 0x92e12d831b0496 0x2cd22dbc3130261 0x82c510484b8d56))) (q (q (w 0x17ac387859d1386 0x2de4253862707b6 0x27ac1da884a8c4f 0x28765118ca0876b) (w 0x256a511c4790645 0x13e414583c705c2 0x2df44ad4a61876a 0xb845ab84f9024a)) (q (w 0x6ec1da828b078e 0x25142ab860e9537 0xf1c17086ab16fe 0xed409284f90516) (w 0x2f141bd88c68c1f 0x1a145bc839f14aa 0x2df42d981db03a6 0x96c17286ab0c9e))))) (q (q (q (q (w 0x18f4098828b06c6 0x13e42ab84f1128a 0x189a1bdc3b5024a 0x57c37a81db0f0a) (w 0x82c01c802f0606 0x338400686090a76 0x13c4215837b0b9e 0x1aac4a285570c82)) (q (w 0x49414484f91652 0xd8c12d82e5076a 0x183c53081310516 0x3635587cd1536) (w 0x2172145c4f91829 0x34289437b8d56 0x6d2006c6ab0f9a 0x1bfa1dac09b078a))) (q (q (w 0x5b41da885906f2 0x3af442e451381ee 0x4c5ef45b3908e 0x14842b5851b0c1f) (w 0x5e00b860e8ad7 0x30340ca80830969 0x17344294195800e 0x173c2c287828c1f)) (q (w 0x224401988928c4f 0x1aac499864c8dff 0x28447628abe8f07 0x32444918b1d1c9a) (w 0x21e436086bf12ee 0x55a499c4b90636 0x8e41718631145e 0x169406684e10dc2)))) (q (q (q (w 0x108425c81110262 0x342c987430e0a 0x55e12d831b10f2 0x10e42f6899b147d) (w 0x55c49a814b0876 0x12e42c9873f0f0a 0x96c00681111266 0x249414187b282af)) (q (w 0x21e42e68ee5133e 0x38420389190636 0x13743a389771c9a 0x340ab84b90222) (w 0x178444e415784b6 0x22c425c81570bb6 0xcc4f5415793d6 0x214a0abc15712fa))) (q (q (w 0x338c0ab82838d56 0x1ec20abcd990f06 0x2d740668ce71576 0x101c3f78381069e) (w 0x1aac425864b0b8a 0x55c32f8ce30016 0x96c00681110262 0x2b021a7c6ab109a)) (q (w 0x32143a186c91706 0xd3c6cc84b901ba 0x1aac006825b0222 0x213c09881570016) (w 0x55e32f8b3b0d56 0x2b5c1d68b3d10b9 0x75c53381cb07ce 0x2e0c3f787b10702))))))) (q (q (q (q (q (q (w 0x214c20384a7106a 0x55c0068ce3109a 0xd3e35581310016 0x1934006813d1939) (w 0x24c221cc1570ab6 0x3221dc5330caa 0x21e422e45938f92 0x2094756445d8636)) (q (w 0x21741a4838f0cba 0x213c42b884d08ba 0x96c00681570262 0x1aac1a788470872) (w 0x214c20088388873 0x1e140a78a6909a6 0x1d5c3ad86c912ee 0x2b242538a570ec2))) (q (q (w 0x1fbc06e8157069e 0x55e426800d0872 0x28221a7c45d118d 0x1aac0ab44398b9a) (w 0x19dc286801682af 0x177a286c65b104a 0xd844b945db90de 0x151c42183648bbf)) (q (w 0x4f449d882709fe 0xf46694365801a 0x5a01ec5cf0b0a 0x116232ec51d0a4a) (w 0x2c2e785850e76 0xc842ed80168dc3 0xbf412d831b0dc2 0x173c2c2836502ae)))) (q (q (q (w 0x17ec06280168643 0x16140ab82fd1a7a 0x3122edc2710b9e 0x3161b283210b0a) (w 0x87c1fc84c505f1 0x5c2fd862719a6 0xc842ed8b23018a 0x3162f8800b06ca)) (q (w 0x1ed407184a704e5 0x2ac45ea42739122 0xfd217cc06b15e6 0x155c5b343219402) (w 0x1bdc4e984d287f3 0xd9427a865e8bb7 0x1bdc4e98a688dc3 0x38c584473b923e))) (q (q (w 0x1e0e3708157001a 0x10a455584810ac1 0x23e425385cd0e3e 0x169460182371592) (w 0x24ec12d831b10f2 0x1e0c20383650692 0x1cfc39387430d92 0x1b8453489770eae)) (q (w 0x19dc0ab800d01c6 0xd4c39d42378cb6 0x34071825b046e 0x118c37b423782ae) (w 0xd4c4da891f112e 0x300c2ef88968853 0x15344008a93073e 0x10a44128c3f0a3a))))) (q (q (q (q (w 0x55c370823707f2 0x2c062800d04b6 0x3166cc83650692 0x193211bc0df05f1) (w 0x2b4c56040c5818a 0xd2653d88c285f3 0x1bbc49384d70529 0xa561728399123e)) (q (w 0x14366834113e9 0x5ec084810d003a 0x1b440a7814902fe 0x25341b686f70d8e) (w 0x96c172831b10f2 0x340e0815701b6 0x274c4c48ae2800b 0x125a1b2c00d0d8e))) (q (q (w 0x1b442e87c50ba6 0xe66062800d00c6 0x2f6c200853b179d 0x26a4450820b0732) (w 0x23441b286f71bf6 0x96c17281c1000a 0x55c00680db018a 0xd345e38a82800b)) (q (w 0x230c3dc84f508c2 0x3c621b2c891118a 0x5f40b58267067e 0x1ab436586dd0102) (w 0x19bc2048be90d16 0x1c6c269862f0976 0x4340dd81bf06ca 0x52c0a781070212)))) (q (q (q (w 0xc6c43c85a50bc6 0x1bbc493836d01b6 0x1bdc4e986d10d8e 0x314002897d129a) (w 0x3412d815705ca 0xcfc6e78a3082fb 0x5ec365816b04ce 0x21e4086814117d2)) (q (w 0x249c1b680db0636 0x253437b86d10dde 0xc9c49f414185ca 0x12f40108141064a) (w 0x169438d84d30976 0x249c06d831b10f2 0x253437b89d30dde 0x3412d815705ca))) (q (q (w 0x5ae27a8d908283 0x5f40a088c51186 0x16062800512fa 0xfa20a0c0c506f5) (w 0xedc5e68b510b7a 0x9ca0bec6130aae 0x24018829110ca 0x29f401e86070802)) (q (w 0x3140ab800d07de 0x29d2004c5cf0b0a 0x4413c81bb025e 0x82c10f82190c4a) (w 0x206459180090c4e 0x17c42cd8ce10c26 0x155c2ad85cf0b0a 0x211c0ab800d14f6)))))) (q (q (q (q (q (w 0xc60ab800d14f6 0x86422c855714e9 0x166c40c80090c4e 0x161467081bb0c22) (w 0x26423855b0b9e 0x41c004820f0ad1 0x38c12d84a70062 0x260ab800d14f6)) (q (w 0x274c3d286bb1321 0x1fd4004889714d2 0x55c00680e314f6 0xc644880098282) (w 0x1be43b587a71439 0xf61b183030dea 0x1c143648c830471 0x1a1430486210f16))) (q (q (w 0x344586420f8ca6 0x1e9c3648d0d029a 0x1b7c5f4820f16ee 0x17b401e820d0dce) (w 0xe8c2ab84a70b9a 0x21e42d2839f0742 0x73411b83630636 0x340ab88cb05ca)) (q (w 0x31e45c3403d84b6 0x33fc2c585671c06 0xd8c0e684a70bda 0x1c4c3c2870f125a) (w 0x21e471987151312 0x1e5410688cb0636 0x3412d82e5039a 0x231c01e85cd02ae)))) (q (q (q (w 0x504004803119c6 0x292412f4009800a 0xc6136823f059e 0x6ec0a7806d1809) (w 0x18240c8403d878e 0xfa4341860f058e 0x3a7c06283b70aae 0x340c1a9803d0016)) (q (w 0x1cfc36486f90f0a 0x55c0718a690e86 0x3664141800d04b6 0x55c17e817c8283) (w 0x1fbc0eb85cf0b0a 0x2c0a08ce10d56 0xbe2004c0050012 0x310440e8bc7096e))) (q (q (w 0xd3475685410856 0x55c07181f116ea 0x21443f784f5001a 0x1ffc5a883ca8283) (w 0x174c5f1800b0062 0xc60ab82fd0282 0x197c0a0c4f516fd 0x5ac46280318062)) (q (w 0x276c3fd40318062 0x55c00687f51002 0x24842b5879e82d7 0x25f4018816b09ea) (w 0x276c006416b818a 0x3144be815711c2 0xc40b58895118a 0x3426388c482d7))))) (q (q (q (q (w 0x55c018889506c6 0x5ac0a080c512fa 0x164f580050012 0x297c3ca85eb1c15) (w 0x2594681400986c6 0x13437d40318cd6 0x19c0a68afb0d7e 0xa9c375404d821a)) (q (w 0x1d1470186210c56 0x1c044e1892d0f0a 0x5320a0c5ed0dfa 0x4fc176416b961a) (w 0x44467e82e5046e 0x343e48856827f 0x30643ab417d800a 0x6462e6840514ae))) (q (q (w 0x96c2d2817d027d 0x129c2e6800502ae 0x226a09fc00d0322 0x55c1a983630c32) (w 0xc943f68dce82fb 0x1e9c06887050d92 0x215c0be8c1b0062 0x16942f0826911ca)) (q (w 0x314172831b10f2 0x140ab825b0222 0x10fc5d34031801a 0x1b7411c86fd0282) (w 0x52403386690d26 0x17b418d8879029a 0x64617282370b9a 0x1014317865509b5)))) (q (q (q (w 0x1afc4968ba716ee 0x17b418d88790d82 0x3440c8420f8b9a 0x646088820f0292) (w 0x249c19282a90d69 0x34449581490d7e 0x13a2001c2e50006 0x13408b8a01093a)) (q (w 0x31e46e784211d8a 0x248c6ff83250552 0x1afc48c892d124e 0x44418d88790d82) (w 0xb9411b85cd0bda 0x50448c8b7a809b 0x1a4c36e82390dfa 0x52403383010cd2))) (q (q (w 0xd6c001804d029a 0x4fc018819106d6 0x21e42d285cd046e 0x1408882e50636) (w 0x55c005825b001a 0x164c00240038bda 0x96c0ab83a5109a 0x24e2018c00d000a)) (q (w 0x16142e7884d01c6 0x4440ab82e510a6 0x13612d800d000a 0x231a08bc0030652) (w 0x4440ab8b8101c6 0x4fe12d800d000a 0xd4c1b18619112d 0x13408b88e1027e)))))))) (q (q (q (q (q (q (q (w 0xc0ab800b0062 0x5f414a88ca8007 0x55c12d8005001a 0x1343e488e4809b) (w 0x23bc42b85850b9e 0x1360058005001a 0xd4c1b18e9f112d 0x38c4a486f7123e)) (q (w 0x96c0888853118e 0x140dd81570016 0x14ba08bc003001a 0x224409fc0e31292) (w 0x96c00680050222 0x11d46ce417d82ae 0x29f40818a3d0a42 0x184c428800f000e))) (q (q (w 0x4f467086ab0496 0x96c0ab82e505fa 0x1400584d5018a 0x40e2e78585001a) (w 0x1fec2a5856b0539 0x2c062815705fa 0x23142f885cf0b0a 0xa546708613109a)) (q (w 0x40c0be8363037e 0xc408b85850b9e 0x6ec0ab825b009a 0xe00680050006) (w 0xe0018acf0009 0xa002c00b19ed 0x3141bd864b0ba6 0x4bc09a87528007)))) (q (q (q (w 0xc625c84ca801b 0x3172026c3a1075d 0x152c71186830c7e 0x932062c0030786) (w 0xbdc1988333077e 0x3342081ccd70e5e 0x2a5208bc1d50246 0x1f3442684ff18be)) (q (w 0x5f6148822482af 0xec45d48b450f95 0x35843518845020e 0x4c20c8c80d01c6) (w 0x2ccc098420f8702 0x8de4068cf6844b 0x4c442281071761 0x103c0c88d610d46))) (q (q (w 0x79465687cd046e 0x646426800310aa 0x6460c88b3b109d 0x8de25c80dd1709) (w 0x8e6001853d0f9d 0xff2125c53118a1 0x96e1db89b703ba 0x21140e0811113b1)) (q (w 0xc66f8c5d0fde 0x1f3431f83b7109a 0x92c298896904b6 0x2c3c406819110a2) (w 0x214400188550972 0xc42125c84d0322 0x287a12dc22306fe 0xf941f583530376))))) (q (q (q (q (w 0x194c12d8a5d056e 0xedc34186810c7e 0x129c32585d90aae 0x2034001824b109e) (w 0xf212dc19110a2 0xedc1f381bb121a 0x267407184c706a6 0x1f34426825b0262)) (q (w 0x2144125884f09f2 0x300c42e403d8322 0xf6125884f007a 0x64634986db1371) (w 0x1d7a01ec03d0c99 0x3872125c6331982 0x96e22b84c30a9e 0x97e24f85350abd))) (q (q (w 0x1a22133c1251a35 0x75c1db8557025e 0x9a65de8130825f 0x52a139c03d10b5) (w 0x31d2141c06b01be 0x358414ac233046a 0x121c715832305d6 0x12e426e874d0e0a)) (q (w 0x2c3214ec111083e 0x6d40a58169017a 0x298c6c782950dce 0xc742a58c070d06) (w 0x1dd414e839f0742 0x8cc3a6874903de 0x121c3d884dd0fde 0x107c56d84b9166e)))) (q (q (q (w 0xc42a8bd3109a 0x1e6c35f873910b6 0x44442b88490e1a 0x52e001885a817b) (w 0x1b243b0883b0ac5 0x2ed20b4c3a1039a 0x55c42242a7883e 0x215c27c87cd08ba)) (q (w 0x21342ad803d108e 0x117462f884482af 0xf454a884710ae 0xbb642682a990ba) (w 0x2de4253875d1dc1 0x10d46c18cbf02ca 0x13c401e88470006 0x55c2278557024a))) (q (q (w 0x55e17687cd10ba 0xbb64228107132d 0x41c08883b91089 0x2e744df884485f3) (w 0xe7c34286171826 0x215c2d9880f07aa 0xc7601e88470006 0xc9e1b186990d81)) (q (w 0x37cc1ce89711089 0x29ac33882ff050a 0x270c4bb892d0de6 0x1a6c06b84b91092) (w 0x211c001885506c6 0x310c4aa4285807a 0x368c2988df70366 0x93414287471212)))))) (q (q (q (q (q (w 0x1cbc0b68193072a 0x12e422f88571092 0x73c3d880890376 0x3ac17e81c70fde) (w 0xc42a83630d36 0x55c427885d109a 0x63c038803d108e 0x211c0e787b10376)) (q (w 0x6ec6684071807a 0x73c3d881c70fde 0x64a126c03d108e 0xad412681a305ba) (w 0x1dc60f8b030166 0x2240dd82fd00e2 0x71c3f781cf0f62 0xfa038c03d108e))) (q (q (w 0x214c23481a3844e 0x41c04d8c73015a 0x1dc1108cd110b2 0x144a056c089101a) (w 0x2034056872f06ea 0x315425c800310aa 0x1ec40388131015b 0x6ec0e381cf0fde)) (q (w 0x55c427803d108e 0xe746bd4071909a 0x21146fb82e5049b 0x212408381231382) (w 0x21a2142c4b910ae 0x12e41728a47073a 0x10415d8970856b 0xad41428d7b108a)))) (q (q (q (w 0xd8c4ce869b1dc2 0xc42a88571092 0x110a142c03d108e 0x248c1ce82b58812) (w 0x1d543188705153e 0x204c50f87610eae 0x14d42268df70952 0x107c66384b9130e)) (q (w 0x2a7c76282b48577 0x1c3438789271246 0x1ec40ed80ad063a 0x1134372844f0576) (w 0x2f2c4228cc70a6a 0x21246fb82850262 0x211c22f853110ae 0x215420f8987007a))) (q (q (w 0x12e4038885d0006 0xad60ab884f109a 0x1ec438189891025 0x26b417180ad1926) (w 0xd9c1ac831303a6 0x211415a83530b66 0x37dc14281311796 0x331c4c385310a6a)) (q (w 0x215c4248071083e 0x215422f803d108e 0x213442e84b90006 0x5aa038c157109e) (w 0x37dc26e874d0d92 0x270407080d30096 0x2a5417c8ad119fa 0x212403887cd039a))))) (q (q (q (q (w 0x117c01e884710ae 0x217425c800310aa 0x1c60ab884f109a 0x2a540a4893505d9) (w 0x250c3a186c9039a 0x2b6427803d108e 0xa140b5c0fb0261 0xe1c39885310fde)) (q (w 0x215c4248ae50bce 0x274c3d287430e2e 0x12e439c89231216 0x25dc3ab800310aa) (w 0x213c01e88471286 0xad606680ad0f9a 0x4c415dc3630d35 0xad40e387ef01f6))) (q (q (w 0x1c406680ad0f9a 0x217422f8157109a 0x2fb2038c03d108e 0x3ec3f785b3038e) (w 0x1e9448582bb0262 0x274c38b89230eae 0x250c3a1873912ee 0x215442e88490972)) (q (w 0x33401e88470006 0x154c6a140fb909a 0x1cbc0948d671d5a 0xaec09880fd01ea) (w 0x3ec42784f9109a 0x1c401e884710ba 0xaa43e640fb819a 0x4c20abc84d01f6)))) (q (q (q (w 0x6040db42a9921e 0x2b442641818372 0x3ec3e68157019a 0x76c2e140fb90ba) (w 0x5840e18ee082af 0x1ec440987610e2e 0x15546a1872f02ae 0xa240928ead1042)) (q (w 0x217401e88470006 0x55e27c807101f6 0x21120dcc1370771 0x1f3454a81b908ba) (w 0xf4423885702ae 0x55e42680fb10ba 0x261a0dcc2f30261 0x63c34b42899966))) (q (q (w 0xad60e687cd02da 0xb760e68327029d 0xa941af82e70609 0x296a173c3d507b6) (w 0x1c452742ed8caa 0xbfe62a872e85e7 0x73c3d881cd0f9a 0x214a189c03d108e)) (q (w 0xffc50984010346 0x2ac24c828d116a 0x1dc041864912be 0x213429388370626) (w 0x156c0018855013a 0x3ec0ab884f05e6 0x71c3f781bb10ba 0x7343e681cf0f62))))))) (q (q (q (q (q (q (w 0x2aa0d1c03d108e 0xcb20dac1b50566 0xc40682790686 0x26641e943138fde) (w 0x1e94485832d073e 0x2a7c4e9870f0e8e 0xa4c01f84010062 0xd4c0da809b0626)) (q (w 0x212403b80830326 0xc42a880d10ae 0x14143d8803d108e 0x213c25c87ef02e2) (w 0x2c9c2fb8df6836b 0x10542d088531992 0x35ec04381930536 0xe741b182bb0d52))) (q (q (w 0x4c411482e30c86 0x5cc15a80cb108a 0xafc04b850f0e5e 0x6d40c785af0362) (w 0x215c424884d0972 0x6ec0018855101a 0x7343e681cf0f62 0x71c3f78ead02e2)) (q (w 0x68c427803d108e 0x55c07d807110ba 0x9c51c40cb85e6 0xc44a18b191b46) (w 0x1d5c3aa89771246 0x48c2d741738972 0x295c0b988450786 0x215c424841f130e)))) (q (q (q (w 0x213425c800310aa 0x248c706418f909e 0x1d540a684e10e0a 0x158c0b484790ec2) (w 0x5a6088883b0462 0x444376884d015a 0xf442388571092 0x64e427818f0f9a)) (q (w 0xefc5d086610d09 0x2b454a82ef158e 0x21343e6803d101a 0x3ab40c78193108a) (w 0xf0c1188844831f 0x214a0c9c857073e 0x2eec4fb810319f2 0x68e001885505de))) (q (q (w 0x68c42286ed02d1 0x215c424883b0326 0xf454a82f9108e 0x2b642787cd015a) (w 0x291c25381730ad1 0x215c4248bcb108a 0xc42a803d108e 0x37dc176873082d3)) (q (w 0x4c41b18cff050a 0x211c42b884902d2 0x2b423e8179007a 0xbcc065818f109e) (w 0x217403880fb02ae 0x21745458071909a 0x310c5f8870c815b 0x12c6fb8c1d0dca))))) (q (q (q (q (w 0xa220b4c5330a6a 0x3540b482ed0096 0x12e67f883b01ce 0x2b943a185351801) (w 0x33fc02584cd0bce 0x2f2c422884d0972 0xc42a88571092 0x4c4427803d108e)) (q (w 0x1d8430f86708097 0x52436086c9125a 0x186c643416995be 0xf6c33885f30c3a) (w 0x1d5c3aa8717125a 0x3640678a570ec2 0x1f3417c8cfd02d2 0x16cc05681310096))) (q (q (w 0x213c06580710fde 0x217442b80fb02ae 0xf4423800310aa 0x15d404b8c0c8097) (w 0x1c648d81b3036e 0x2b60df80db06bd 0x4c2065c4b11569 0x78c6af40d99a46)) (q (w 0x278207dc17913ce 0x15b4065817107ba 0x5e44f3882301f6 0x14fc065857c81f7) (w 0x279c07d857701f6 0x27c207dc17903c6 0x121431141578ba2 0x42400e869282d3)))) (q (q (q (w 0x5240a7817f021a 0x1c5c36486d31826 0x1e9c539401d837e 0xcfc13541738e86) (w 0x7459583d50592 0x1b4c0bd87171076 0x4c200ec369037e 0x854098418f8716)) (q (w 0x68e17e82fa8327 0x4c20d8c3110261 0x88409841b5862a 0x8561b9813083c7) (w 0x4c2110c37f0261 0xc640984229862e 0x9ae48881308463 0x4c207fc0ff0261))) (q (q (w 0x3d409840f781ee 0x3f607e813081eb 0x4c210dc21b0261 0xbf41cd428585de) (w 0xa4e17e83928513 0x4c214dc30d0261 0x87409842b585e2 0x88e1118130843b)) (q (w 0x8b2113c2270261 0xbf41cb422d85fa 0xbbe1c7813085db 0x4c2178c9bb0261) (w 0xbf454a42f3950e 0xbee1dc813085f3 0x4c2186c72d0261 0x2894098431186f2)))))) (q (q (q (q (q (w 0xc565d881308627 0x4c218bcbcb0261 0x2adc0984319967a 0xc9e50b8130863b) (w 0x4c21a1cb650261 0x2e4c098434d973e 0xd965cb813086b3 0x4c21b9c2fd1781)) (q (w 0x2584098437597e6 0xdee5c1813086f3 0x4c21bfcbbb0261 0x344c0984381951a) (w 0xe2e67c8130870f 0x4c21c7c7f90261 0x36bc09843938f32 0xe5e28a8130872b))) (q (q (w 0x4c21ccc2fd1d7d 0xbf4536439b8e32 0xebe7878130874b 0x4c21dccf1d0261) (w 0x26c409843bf90b2 0xf7678481308797 0x4c21f2ce8f0261 0x24c09843ef8b82)) (q (w 0xff628581308127 0x4c2210c5a70261 0x326c098442996b6 0x110e2cc8130887f) (w 0x4c222cc9510261 0xbf42c1445b88b6 0x926124813088bf 0x4c2123c2470261)))) (q (q (q (w 0xbf460f446190f6 0x118e2cb813085fb 0x4c223acbd70261 0x2fc0984481925e) (w 0x125e39b8130817f 0x4c224ccc690261 0xcf4098449f952e 0x12f64568130867b)) (q (w 0x4c226bc86d0261 0x2bd409844db8b2a 0x14163f8813089d3 0x4c21c1c3830261) (w 0x1cd4098450b95aa 0x144e28981308a1f 0x572098c1570261 0x119c46741578256))) (q (q (w 0x145627b825a88cf 0x35c2293c2e51a31 0x1b45a4452f81f2 0x14f64e48bd08a77) (w 0x14fe33a85eb1a3e 0x27f22a7cd37192d 0x34c432e89ed013a 0xf3c3fe8d5500de)) (q (w 0x1f416381bb038e 0x119c01988d680df 0xf360ec83cc879f 0x16c22b0c5571c4d) (w 0x13a106c36b041a 0x3794467404f819e 0xcc61d40cf8c62 0x15b62a18c308ac7))))) (q (q (q (q (w 0x15de4e1897719b5 0x113c22b852d03f5 0x188c235810483f7 0x160466741058a86) (w 0x19ec46f452d8b96 0xd4c1b083630ffa 0x160e65688dc8afb 0x8162e585ed0409)) (q (w 0xacc0ac81af04f1 0xd641b2823d051a 0x994130805b00ae 0x193c3288db7061a) (w 0x23542ea8393043a 0xc46b8827040a 0x230c46e86670636 0x16042e38cb080b7))) (q (q (w 0xc3646e800311ae 0x1e8c02387851d85 0xd8c3388a410f4e 0x1346e943938576) (w 0x1be40238a21009b 0x330429c404781d6 0x157c3368c0f0c5a 0x11c3b087790f4e)) (q (w 0xaec1c985f30bea 0x236418684a70b96 0xc46b813d114e 0x2374461805b06c6) (w 0x11e449858311a6 0x2804211802507e9 0x2aa42418a691982 0x175446a8581186a)))) (q (q (q (w 0x25dc48c89dd0c96 0x71c2b487570eaa 0x235c2e584a711b2 0x8745f7405b8006) (w 0x1ff41fe82ef0326 0x160c46988dd00b6 0x19742ae8a32861b 0xe4e32d86730cea)) (q (w 0x1be42b4806f0c55 0x1dbc3dd87570f02 0x129c68f8cbb0ece 0x235c2e5858311a6) (w 0x1be20388dd0006 0x1bc29cc5eb0725 0x1ff432585d511aa 0x209c18682e500b6))) (q (q (w 0x2374449858311a6 0x2372023c04711be 0x11c6e5805b8c9a 0x230a023c8dd027a) (w 0xca446a406f840a 0x71c25389d1080e 0x1edc12e430d81d2 0x3cc3b182410666)) (q (w 0x1f4413812b02ae 0x8b22c5c11703ce 0x19646e385d5061e 0x1d8c120833305ea) (w 0x45c095815701e6 0x1ff40f388270b16 0x4f46e5807d061a 0x224c023887f00b6))))))))) (q (q (q (q (q (q (q (q (w 0x45e46e858311a6 0x29ac55384230641 0x12420abc4071552 0x25dc54f8a6b0802) (w 0x204c31785eb0eae 0x73c1b18a1f1482 0x2ecc751422d8952 0x209c2e58cbb0bd6)) (q (w 0x224c46e800311ae 0x160c46981170f76 0xc3e023887f0256 0x23542ea82190459) (w 0x1d5c4bb8ea314d6 0xd8c50f88130c5e 0x209c095830f11be 0x16c6e5804710fe))) (q (q (w 0x224c0e7813d11ba 0x234c08b87bb0952 0x48c6cf41178b06 0x45e023887f022e) (w 0x372c08b830d0ff9 0x160c469813d00b6 0x26ba02dc8dd1126 0xa1407e84db0256)) (q (w 0x12f409582fa822f 0x11c43f805b022e 0x1cfc3b58a8880b7 0x237208bc40714d2) (w 0x1bc46b412b8652 0x237409588d50006 0x1bc77e88de80df 0x6aa02dc05b104e)))) (q (q (q (w 0x16c427406f838a 0xd8c6058a9e80b7 0x8b624c82de8257 0x222a16fc16b02cd) (w 0x1a62186c7f306da 0xeec19a430f86da 0x12461dd867e8643 0x216a25ecd6b0461)) (q (w 0x88c11444db8096 0x69466882fe8447 0xbf217fc16d03a6 0x211a17ec08900ee) (w 0x17ec756458384e6 0x2dac4a085530a9a 0x203442d804b16ce 0x31ec6158eac8b17))) (q (q (w 0x13d41d58573090a 0x32b442d44858a86 0x198426185168ae7 0x164e24e86208987) (w 0x12122cac2a31c75 0x216c2c588510296 0x12160018bd28297 0x211450889230179)) (q (w 0x107c2b987cd018a 0x213442784b90ac6 0xf4423800310aa 0x2dac42d804b10a2) (w 0x37bc2b1404b8296 0x15ec2b68eac817b 0x31627a80030756 0x16cc00ec01d02e5))))) (q (q (q (q (w 0x3144278b6b0ac6 0x211c3f7884910ae 0x1f34207884d007a 0x193201ec84d0ae6) (w 0x12c2a5803d0ae2 0x52e02c81b6807b 0x351201ec03d10b5 0xa720b9c54109ea)) (q (w 0x195453184790b96 0x25dc49684cb1e62 0x13843a687470e2e 0x12e46b08a1101a6) (w 0xe041dd40d3883e 0x213c069884506fe 0x203442b804102e6 0x146c756847d1092))) (q (q (w 0x148c42e82f90a42 0x21341e387cd0096 0x40a0b9c00310aa 0x217417c82850716) (w 0xf1c3e6804b0a46 0x40e42681730006 0x21140698485084d 0x212442b884f0206)) (q (w 0x148428d8ead08fa 0x217442d800310aa 0x1f34025803d0a46 0x312069c84d0ae6) (w 0x216c069854103b2 0xf4290851b1d5a 0x144201ec5830096 0x316229803708e2)))) (q (q (q (w 0xf4428866709b5 0x1f3434f862081a7 0x2f4c65285eb0c12 0x216c0018995141a) (w 0xbbc7568553094e 0x2144025851d0a4a 0x158c427885d007a 0x9cc423884d01a6)) (q (w 0x113c2ab8c7c8207 0x12c00183ab0a52 0x158c427885d007a 0x216c081884d01a6) (w 0x71c4b18a568207 0x5ce1398847109a 0x6dc4d3818505fd 0x6ec3e6809d024a))) (q (q (w 0x204c2b48a590f62 0x129c2a98273108e 0x18845198ae8830b 0x28345e986090582) (w 0x1e1442d80031526 0x154c25381850eb6 0x1fbc28e85251d5a 0x12c406810302e6)) (q (w 0x213c42e803d10a2 0xf642680d30ac6 0x8a2025cd7b0ebd 0x31844c040d3950a) (w 0xc2ec864a8207 0x29c201ec03d10b6 0x2d9a0b9c4b901ba 0xc1d58c7d19d6)))))) (q (q (q (q (q (w 0x9ce0e38aae830b 0x18dc31786651bf5 0xa7657c89d309a2 0xf2167c2cf0079) (w 0xddc01e42f99a42 0xbfa1bbc83d05ff 0xe943ec42ff9046 0x86c11843a59bda)) (q (w 0x30bc1ab8d5a8757 0x2b6c3dc80fb0ff6 0x21e4575870d0d7e 0xcc46581110636) (w 0x121c21382331596 0x14fc54c40fb883e 0xd5e2e4865b1a4e 0x22dc37f80fb1186))) (q (q (w 0x103e00183cf0b92 0x103c229ccad1035 0x3ea207cb43182a 0xcc60a84670b9a) (w 0x22dc01988911036 0x1ac4ae882e88e3 0x65c2ff814f0212 0x21e45e887430d92)) (q (w 0x16042e481bf0636 0x374203800311ae 0x22dc44988c30a7a 0x23543fe87db11ba) (w 0x103e20782ef08e2 0x103e2078cad1685 0x1ff2063c111018d 0xd4c519891f119a)))) (q (q (q (w 0x230c3ed83571a4a 0xc1e788b7008e 0x114a023c00b1686 0xf3c2e4804701f6) (w 0x1bfc60a8b430006 0xf4023c40f116e 0xd5e41b88bc81f7 0x103e33a8bf90ced)) (q (w 0xf221fc43f0079 0x86401e438f871e 0xf761ee803c88a7 0x347a121c2430079) (w 0x43434344718b92 0x1be44de44858212 0x15a40ce8761090a 0x1216071831b10f2))) (q (q (w 0x15a2062c0c50335 0x24b448a419b838a 0x7d40fc44cb92ee 0x1f401e44d189ee) (w 0x113c22b852880fb 0x6860d0887e88af 0x7341498539034d 0x2ac429d41a7878e)) (q (w 0x16c3ed82e5060a 0x1eec3fe8bad0342 0x69c44980af14ce 0x209c5a988d3094e) (w 0x235c2e5805b0fb6 0xadc304827504da 0x19e432d867f057a 0x14341a985310006))))) (q (q (q (q (w 0xe7c0d0c7511526 0x247c20085da834f 0x2eb4461857d0b46 0x148c2ea85fd0432) (w 0xf402d87db01f6 0x36141e1887f0d52 0x196c0d08827078a 0x2fdc649854e8433)) (q (w 0x1d841aa87051186 0x234c0e68a590152 0x21fc13d82e50432 0x23640d083c30d52) (w 0xc46b8827114e 0x2a60d3805b0fb6 0x69e0548aa31125 0x31ec28683df0341))) (q (q (w 0x2a44498eb1034e 0x196c01e8003104e 0x21fc02384fe8153 0x2a432684430652) (w 0x11e01e805b104e 0xa72054c4ab1ca9 0x3f413341a181d2 0x86610d803c834f)) (q (w 0xf210dc2650079 0x13e447442658756 0xf20d3c05b034e 0x16c07e81a709a2) (w 0x7d41ca818a834f 0x64c01e418b89ee 0x62c65288e884eb 0xf20c5c05b034e)))) (q (q (q (w 0x69e0b2807580ea 0x175401e42938252 0x13e40ee8292853b 0x916122803c8527) (w 0x217c1bc84771329 0x87610e803c856f 0x62c02d829311d1 0x7d427b81a68527)) (q (w 0x16c0c581290526 0x69e32285b68317 0x6d2149c4a51065 0x385a1aac0f50372) (w 0x89c19e43df83ba 0x184c30a8434867b 0x287a23bc68509e6 0x1dc3e181c50952))) (q (q (w 0x12a44e844d187be 0x4a445e44db880e 0x1da45b7411f823e 0x97401e44f9931e) (w 0x8fe11f803c84bb 0xd34322812508ed 0x194c317899111e6 0x201c00380fd09a2)) (q (w 0x2e6c3e14477994a 0x194c50f81bb038a 0x129c23b811f0d02 0x8841d6881106a6) (w 0x233c1078807107a 0x155c42f8497194a 0x103a23bc05b0316 0x125c32d8995052e))))))) (q (q (q (q (q (q (w 0x20b214bc20b0d3a 0x103e24b865b056e 0x56420785ed0add 0x13e43d082970462) (w 0xa5e4798967080e 0x15a40e2837b0f85 0x103e40384a7107a 0x330447d81310079)) (q (w 0x2774585875f0c66 0x103c3ab875512ee 0x10447f80cd02d6 0x233c19e8505117a) (w 0x4c41c3803c8263 0x16c65288cf052e 0x16a098c4770316 0x3f413242978aae))) (q (q (w 0x1d5c4bb8b0a84cb 0x360c25b840f02c6 0x141414b88bd09da 0x4c4132811f0a1e) (w 0x32940c58477119e 0x69c277413180b6 0x16c094816300a6 0x1c8c48c8ec88317)) (q (w 0x10642178aab11f6 0x82c322840709e6 0x8c42db88f312ce 0x129c01e8129070e) (w 0x13dc47488cf0aae 0x16da094c05b0316 0x6e40ba418b8c7e 0xeb44148011134a)))) (q (q (q (w 0x62c0c983ab126e 0x5d601e82310406 0x854110883d176d 0x69e0ba803d195a) (w 0x6e60ee883d07c9 0x59c116802f00fd 0x26dc1f08be7198a 0x854110883d075a)) (q (w 0x13540d384fd02ea 0x23ba03fc1b90262 0xf4194802b1426 0x4c403f864b0b8a) (w 0x1fe0ba885f092e 0x8540d3c9a50079 0x5d403f8823136e 0x19c412f8dac80ff))) (q (q (w 0x6e647f802a82eb 0xf2015c02b0079 0xf9401e42038736 0x7d409e84a5042b) (w 0x19340ac82148443 0x4f4252807f119e 0x1e14622802a842b 0x8b62e589430e7e)) (q (w 0x172c11688e50055 0x8840988215019a 0x118442d402b80fe 0x3f447d85c512ce) (w 0xf210ac02b00fe 0x6e609882150372 0x6e60dc802b08cd 0x66c3e04215995a))))) (q (q (q (q (w 0x19340ac82251746 0x25dc3ab821511c6 0xa4c46488031286 0x5ac01581b90006) (w 0x4f4098807f019a 0x19b43c98ca68057 0x1e944bb875706da 0x3a425c84cd13a6)) (q (w 0x1fe001877d0056 0x1fc40181510079 0x1fe001813d0526 0x2c3c29881dd1501) (w 0x12e409e80030526 0x544400413180fe 0x4f400182930652 0xfec2938a288337))) (q (q (w 0x1be449189090a62 0x1a8c3a18739020e 0xac1b680e9099a 0x6e6098807f0972) (w 0x4f400182931501 0x101c54442159cfa 0x1d1c48c803d0336 0x6e410a85311212)) (q (w 0x1fe25c807f0262 0x1fc098cca500b5 0x1fc2b1813080ff 0x4c6298856480ff) (w 0x3bf20cdc07f11a1 0x66c09e80030526 0xca401e419b807a 0x1fc65688c48373)))) (q (q (q (w 0xb6c0e287b8842b 0x1fec1b689b71b2a 0xc149821502a2 0xac0cd803d027a) (w 0x1fe03f81b9118e 0x48400881f90079 0xc3c3ab41518236 0x7e631686a48337)) (q (w 0x8a210ac2610079 0x64c179422181fe 0x8b604b8ce88327 0x287a0b4c4f702d1) (w 0x9407742618382 0xcbc11d831081df 0x3352149c2851ce2 0x1e3c1df8083005e))) (q (q (w 0xee40968313063a 0xa141bf82a9065e 0xc5c3d586bd0786 0xb840dd81c7039e) (w 0xb462e402f878e 0x1f9c3258d1d0b8a 0xb61e187e3050a 0xa141348b9d19b9)) (q (w 0x1f6c01687d884d3 0xaa401787dd026e 0x25d2016c3170786 0xa4c135402f850a) (w 0x1ffc79683c310a2 0x8ec0c983be84d7 0xa141498e71065e 0x9a20c9c03d0786)))))) (q (q (q (q (q (w 0x1fec403864b0d42 0x643fe8805078e 0x240409b8133025a 0xbc13581930786) (w 0x6601681cd037e 0x6600c83c3087d 0x1f72016c469007d 0x1ef2017c6bd0b1e)) (q (w 0x1f72096c7ab039a 0xf20c9c1c9039e 0x9a600882418482 0x9ae40381bf0fcd) (w 0xa4e2a68553002d 0x4b214bc5551a89 0x171c212412d8326 0xaa62f0845e8327))) (q (q (w 0x14ba09cc1e70271 0x13dc082407780ee 0xb8659d8a98820b 0x31ea194cb2f0ac5) (w 0xa843e5433d8006 0x5600a85128543 0x158a1c3cb0b119d 0x1544196439b887a)) (q (w 0xeae2e68732865b 0xcea1d6c1e110c5 0x2c1c9433b895a 0xee60f085e88727) (w 0x29a1f0c0e3191d 0xdb40d040a78502 0xa061728c768343 0x18fc18e886b0315)))) (q (q (q (w 0xb5616a803c8317 0xf216bc2d70079 0xb6c01e4217842e 0xb46168803c85b7) (w 0xf203dc07b0079 0x1cc01e407980f2 0x8ee11d803c80e7 0xf211ec23d0079)) (q (w 0x96401e421f843e 0x946128803c84b3 0x14fa01ec2630079 0x8742cf42638b92) (w 0xf961218334863b 0xcd41f1823b16a1 0xc6c09b83b113de 0x12842fc8a40881f))) (q (q (w 0x761b4801c884b 0x10f61e286130d05 0x1aa40d2818f0115 0xefa045c0ff033e) (w 0x3fc0f184990aba 0x13846da869281ff 0x1f8403f8898833f 0x1644f441a58006)) (q (w 0x78e65a81b70c7a 0x10fe0e981250aae 0x117e3e188b3167d 0x315a230c60b0b25) (w 0x1a54398871d093a 0x11a60358067161a 0x11de1208f450669 0xd623d80350b41))))) (q (q (q (q (w 0x84a23dc0750021 0x1f40b24497804a 0x12964e587d08943 0x49e093811d0021) (w 0xd601a8227007d 0x89e10582c704b9 0x23820a5c14b09e1 0x158c17c84ad9322)) (q (w 0x852268c8c50972 0x87c158c21b0562 0xa7409181211b72 0x41c0aa8c7311c2) (w 0x1344462800311c6 0xccc5b1803c89e3 0x8ec13c44f9866a 0x223c1dd82f5066a))) (q (q (w 0x25c417b82688a0b 0x11cc53e426992ea 0x238414e859d063a 0x238c32181a3040a) (w 0x3c13888c50006 0x10044ea8928801f 0xa440d885a31e7a 0x68e14e821b051a)) (q (w 0x101c54e89df1511 0x1d400781a311c2 0xc471822f049e 0x13544c5807f112a) (w 0x13c446284b90ac6 0x3b2007c88104da 0x141c7238363004e 0x18346d48c0f1892)))) (q (q (q (w 0x35a4054847f1b42 0x1e2413b8a531d8a 0x29944bb892d1246 0x12ac22387230e42) (w 0x1e443de80b5059a 0x22ac031807500fa 0x12e420f813d11ca 0x225400188e30b96)) (q (w 0x9e462856300fe 0x1ef4054c4071695 0x97414e82d711c2 0x22040078027042a) (w 0x225400188e304d2 0x13c4462856300fe 0x2d611d8a4a801f 0x15c52985310301))) (q (q (w 0x5743778ef51246 0x3cf43ff8edb1252 0x3b625c856312da 0x6d40d88159035d) (w 0x8f402b8279056a 0x15c1aa879080af 0x2204354802701da 0x1fc44a882b016a)) (q (w 0x231400188e3083e 0x15e00784f109a2 0x1d410a829d0959 0x12e42b183550022) (w 0x2382076c057118a 0x3cf414e8929138e 0x9c03f8895042a 0x13c446284b90ac6)))))))) (q (q (q (q (q (q (w 0x2202013c0ed00ae 0x3c02b80270642 0x33c2007c4f11056 0x23840208c731e4a) (w 0xa1417b84530022 0x220419a83330776 0x12e400188e31056 0x34ac40b40278416)) (q (w 0x238418185810b92 0x9d4229836305ca 0x27c00840578416 0x6cc0db816d02de) (w 0x14c4076c6a9013f 0x3b6c377892314a6 0xb944b683030ffe 0x1fc44a882b06c6))) (q (q (w 0x12e400188e3083e 0x2dc440b416f8ac6 0x87447085810b92 0x1fc44a805702de) (w 0x158c25c800311c6 0x3c10584f1118a 0x3cf467888e080af 0x2d413a845302df)) (q (w 0x15c440802704a2 0x238c415800f0416 0x13c446284b90006 0x86410f816e801f) (w 0x12e400188e30416 0x3c03d84f1118a 0x15fc5a78d3e804f 0x1ef42ce84010956)))) (q (q (q (w 0x8bc16b829102fa 0x107c14e82150436 0x15e00188e30b96 0x8520b7ca130ac5) (w 0x238414e8057016a 0x1ec462882b02de 0x238202bc027001e 0x15c158829d02de)) (q (w 0x3c003807b004e 0x23a4007c003118a 0x9641aa8010804f 0xdfa02bc07500f6) (w 0x86413a80110776 0x5f626a898a816b 0x8520c0c0731901 0x146400b41a389f2))) (q (q (w 0xbfc44841af8a3e 0x6be0d78b66836b 0x198c30982d504f1 0x93e340868307d2) (w 0x2ab20fbc1f70449 0x5c309827908a6 0x1a0443086830cc6 0xfaa128c5850016)) (q (w 0x145400b425985b6 0x5a082c10502d2 0xb5c14f41698a92 0x42138c453010e) (w 0x234a13bc07500f6 0x4dc2dc4027804e 0xa1a146c5570786 0x94026427f84fe))))) (q (q (q (q (w 0xf410e85d6850f 0xc1c00b403d84ba 0x33406242918402 0xdc54f84d306a6) (w 0xfb217fc9770802 0x152c181cb070246 0x148c2448578860f 0xc862a18b111852)) (q (w 0x2c40448099002d 0x12bc00b409996c2 0x26604c837f8962 0x6dc31e80591b7d) (w 0x33021f6c543196a 0x25fc2b6447f8c66 0x14aa256cb111aea 0x77c18344af9982))) (q (q (w 0x12c609080a2860f 0x13461cf893d1929 0x1fa2278c3b7087d 0x12943f444f99806) (w 0x141e0058d78894b 0x1a041f48663034d 0x1e400841a7876e 0x61c0c083ad07d3)) (q (w 0xb6c1f183b90312 0x352c230418783da 0xeb626180168313 0x3ad2138c5fd04e1) (w 0x34a1dcc04d0bda 0x168c2ce84010c86 0x17cc33840d38bd6 0xfca286cc0f0e62)))) (q (q (q (w 0x16a41ae836f14fe 0x3214269862f0976 0x7ac16f435d81ba 0x25dc4968a7285bf) (w 0x40616d81008a1f 0x95a288c20307b9 0x95e0f883eb059e 0x1e1c14f846d0965)) (q (w 0x1f72236c0870166 0xb5c2364027804e 0x14402e81a288db 0x161419b8b411896) (w 0x180400b40518486 0x9dc0b2405d877a 0xef60f483e28347 0x167c01d84730979))) (q (q (w 0x161419b821d0b3a 0x144e15a81b0897b 0x75404382d70165 0x1f40f38e168a2b) (w 0x17ac20084ca83cf 0x35ca18ec59d063a 0x116411844cb8486 0x16742cf803b08e6)) (q (w 0x11662c28337043a 0x93a0d7c543035d 0xedc6e089b71172 0xcdc128424f8a96) (w 0xf0440a8df884a3 0x32e4195451984da 0x146419a83310d0a 0x17ec4a0432b8c7e)))))) (q (q (q (q (q (w 0x148632b83f28a3f 0x149e00885031a81 0x11d20c7c18f0445 0x6ba111c20f08c6) (w 0x78a23acc29091e 0xac3ef41e3824a 0x14a61ad8c20891f 0x2bda247c48f112d)) (q (w 0x27424486a905ae 0x2c63d86810cfa 0x1ce03983e8813b 0x1aa4188827508d9) (w 0xf21f4c00b078a 0xf621a805f00a6 0x14e005832b0661 0x36543ef405f826e))) (q (q (w 0x2c52195c7dd0fd2 0x4dc150443586c6 0xfe209bc2d5059e 0x21c07642a18016) (w 0x20fa076c00b0106 0x1be41af43f983a6 0xf0c02f435f8e2e 0x94473405f8006)) (q (w 0x288449483a10596 0x1be471983db1926 0xb941b187170e0a 0x10f62ab843c804b) (w 0x9c2236c3c5087d 0x20c00842718722 0x1cc0f787870132 0x2cc04480168723)))) (q (q (q (w 0x1cc0f78a070722 0x151c73b805c8723 0x130c2a183211aea 0x263202ec00b03b2) (w 0x7ac27b8209164a 0x2c5b343218016 0x7ce0f984a08a5f 0x19fa168c2d11dd9)) (q (w 0xcc419a863f12ae 0x2c2ab8cde866b 0x14e6601889e8943 0x36920ebc1d7081d) (w 0x1122207c7c31166 0xb541d444498812 0x37321d4c00b16da 0x99e1fc826700ea))) (q (q (w 0x7a4483838907ed 0x47a1fbc00b113e 0xc3c55043f980f6 0x70460189070a77) (w 0x1f9c40380db11d2 0x222409b81d68a7b 0x75e69b8484826f 0x295a242cc791b61)) (q (w 0x233c2538ad703ae 0x4bc0c341d78fce 0x72c3e18557076e 0x241c29e87e703ae) (w 0x4dc00588e91806 0x1ac5ed41378a7a 0x27e468141878812 0x1a4c23c82e883af))))) (q (q (q (q (w 0x53c2ff810900d6 0x129c0e6819d06be 0x29643b086c90e2e 0xcfc05c8b7280d7) (w 0xf6c0ce814f054a 0x36c64680ad02f6 0xa2056c1cd06c2 0x53c02180bb0c6e)) (q (w 0x274467784cd14d2 0x1be44bb88cf01c6 0x29643b087570d92 0x23a444f81cd094e) (w 0x201a014c7e7026e 0xa41bb8907133a 0x21c422440b9919e 0xd4c0d340bb8812))) (q (q (w 0x233c07185430d36 0x7c41bb89070fce 0x2c014889f0172 0x4de00582788173) (w 0x29720d3c00b14cd 0x2c51942798016 0xba60058310854b 0xeea188c00b16a1)) (q (w 0x2c5df435f8016 0xc9e00583268777 0x2e2a224c00b1799 0x2c59c453d8016) (w 0x15060058b168a7f 0x337a22ac00b08a9 0x2c15f45498016 0xefe00583be857f)))) (q (q (w 0x10821f7c00b07dd 0x2c58f44218016 0x110e00584428a9f 0xb4a2a8c00b0d51) (w 0x2c15942d38016 0x1556005895a8567 0x8921bdc00b06f5 0x2c24842258016)) (w 0x61600581848923 0x23020c5c00b0315 0x2c05745658016 0x15f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,15101075613),(4,38552257109148477736890652134115524640),(5,163),(6,968379483135443008),(7,1121519462786007127),(8,9798992004),(9,119860593524871),(10,8191075030988949168180),(11,14631420108),(12,100609676443681),(14,309517049491808622240015261716),(15,1159776240518442114298472364321075334329073680),(17,1315106069726666765),(18,589389830844690020983135183968880331849753),(19,123159664394264),(20,1117015867319844917),(21,12953264180),(22,63173937978606307440132229),(23,1008892088639037473),(24,186922815889476),(25,16979255381),(26,567044849865560249573038923828),(27,1613965),(29,1044961022799282325),(30,9150621001737286582324),(34,8191210156572640805006),(35,139104932773974),(37,983027153798351774229889196038),(38,262473513872351470606270898180),(39,3468379716619109343251),(40,127008962691255),(41,8486502191233922162838),(43,128103373414452),(44,15436669071),(45,14362550358),(46,139103322169501),(47,136904097587383),(53,262472607214889254981667594260),(55,37782510914157413711192081),(56,557140121031258947366996328593),(57,9799082121),(58,10268778631),(59,7231862353554964619397),(60,9731907717),(61,10268778629),(62,10268844169),(63,16711688345),(64,1207024624592855044),(69,7047385905618480046132),(70,981897979001675909),(71,614084758006532751171349880980),(72,8412728729034286047332),(73,1139532762522484788),(76,557138910629564697202163515527),(78,9224407986825600409745),(79,549702807765550169408197017732),(81,131401304367238),(83,2211045117290069552543044051877937),(84,4612149944720049053713),(86,3568538506834219486358845488346547792426278937),(87,106115624288401),(90,824249452390924340),(92,1117010915288940597),(93,3837305617282056224773),(94,47834460495901),(95,127008962437172),(97,864776898751397949),(98,623989486914594007525918670988),(99,28412966809694823700963348),(100,51177428023221085793878941840665903110),(101,1013429776952729684),(103,74958013056127568376668189),(105,841869352861051788079726764084),(108,139103321694260),(118,8191075030989150494861),(119,25388807397082652425232390),(120,207993875794555024665588318212),(122,84122639949876),(123,86321663205428),(125,1139536065151549495),(126,84122639835188),(127,7637690725925622161460),(128,869299194304897169),(129,5131915126614441909421162986242080),(130,1035951623783325849),(133,72241545438258660578295840),(135,138555177050236),(139,563006585048834068),(140,8412399913480097513496),(143,1117010915356762244),(147,100615582834820),(148,74960337481010839531733044),(149,126039077015468332544434229),(150,1008889889078911009),(151,118210453282963),(152,1535850074990051360),(155,12483674284),(156,7969700589106730508421),(159,2535563670042060114983016477171734),(160,1000349550337225756706098249781),(165,69521425955105634350530710),(168,972865490711142548),(171,59157542094168722112458350963619790852),(180,123710025187532),(181,86321931657268),(183,6778708053),(185,3210116310531607601177),(186,7708187196957802591970401326579741),(190,139103254085719),(192,792721505079361671),(194,9335174020764450611356),(195,436895895045480453),(196,4103756365176978314007176140495918689687846918),(197,138000387440692),(199,8449410521610939695156),(200,51177306289149382257757807293560307716),(201,1612345298226176079),(202,544756791260619565993779429509),(203,10330469431197724491796),(204,3800277004653611393031),(205,1589839391495528468),(206,3579028655863706599444),(207,122416283404793580322078724),(208,4612068861783472250909),(209,972865490711134354),(210,136896043286552),(211,12953452701),(213,37782510914157413711216669),(215,1139534415212953762),(216,103366039732276),(218,139103321096256),(220,2040037),(225,1441220604597608465),(235,4612235490570967359508),(241,8486502191233921974425),(243,968360241816305809),(249,1013428673683046545),(251,1013416029903265844),(252,59485447805278895799877930666456203308),(253,9298172441826921021596),(254,7449862207),(255,9187491980683064377497),(256,968387732090126486),(257,869298644213579828),(258,68726389776469),(259,563005485268844629),(260,123709488152729),(262,563006585048571949),(263,106115556941876),(264,1315079681447600132),(265,1315106069726666756),(266,127554490237064),(267,11611185285),(268,11074052148),(269,127555161325704),(270,15369281588),(271,15369281669),(272,6936777502618954014772),(273,1031430428077113396),(274,106113610686516),(275,91268592312357),(276,846774597487591476),(277,10268893316),(278,9150292210923317878916),(280,103365100077108),(283,3210116290738384977937),(284,16711950555),(285,12282355879),(286,11745419399),(287,15503581351),(288,12282290311),(289,15503646887),(290,15503515783),(291,76473007717344430653481012),(292,59243416400315122732539956),(293,886467830734173181430481453062),(294,65965028594442885849791366539604541461),(295,8523409178083716235417),(296,1040457422903820478),(297,1121521665903616084),(298,124830814715678308998627350),(299,1013416031782453405),(300,106115624075409),(301,126458535805143),(302,96768164659336),(303,193520556761167),(304,37783433305404295186980889),(305,626473224678568031429828255769),(306,103364361756724),(307,9150557956289902911641),(308,12282151044),(309,1116978479695929377),(311,2089328375840462830992616904319001),(312,1139536611417235601),(313,3579051193655737163796),(314,11611185204),(315,10268852361),(316,16845750444),(319,1657381842846195757),(320,8194355942810861777646657154154518),(321,1261037034399776773),(322,12282388532),(323,262473513872351470606270898197),(324,9298010295745312423989),(325,9335174022963137814628),(326,1761463),(327,126456722956352),(328,7933018790483434119318),(329,14967038156),(330,17614360242809067532637432951517421589),(331,118761685901447),(333,103915862532148),(334,16712016101),(336,16980345047),(337,1657381842846081063),(338,139100905914525),(339,124832438029156795909070902),(340,1711473419906539573),(342,13208337187766832455727),(344,8560325178182092259462),(345,12819341489),(346,12550823988),(347,139101979811892),(348,1035932929870848134),(349,562996687028002836),(351,67103500263154165560295572),(353,103064763508823717417771046),(354,16913186940),(359,12953460911),(360,788217905451991176),(361,8117436684477601554572),(362,12953460909),(363,11879686289),(365,12953460881),(366,37782510824070575877685256),(367,8302007697010741805108),(368,1139547610023165980),(371,3568538477255042852988783921808678113652244500),(372,103915527053364),(374,1135012671898484789),(375,139100905775156),(376,1139548159443443764),(377,103366375276596),(380,16711983320),(381,100615381483572),(382,343039356096065238184764990541848325955637),(383,1032518163355671513023814541397),(385,1035949972368130201),(387,126458938187929),(388,4612068857384620294164),(390,9297978754047796494389),(391,1878069767647240212),(392,106115557081245),(393,100616321007668),(394,106115154231348),(395,12282175540),(396,139100100599860),(398,1032512118911171487201105715252),(400,1013430876867109017),(403,139100905914420),(404,549486988999696413),(405,76170739359909133003522072),(406,1035948323570450589),(410,1035941176745058454),(411,15638257893),(413,436900845264011281),(414,137455665397966),(416,155039394127890),(417,9150431837905331732532),(420,7895769460784471908377),(421,549711270947254737214635131022),(422,1031422181135917108),(423,564538440757156519435548680217),(424,120410953269398),(426,90170222338100),(427,74961592161353975825744004),(428,124807187562548),(430,34714656182820390759772017784667847259467005796377),(431,12819292332),(434,124805576818740),(439,208915598254109),(441,1135011021691519029),(442,118208037281844),(443,139104865755329),(444,139102986444852),(445,12953198644),(446,68007870329103000978653317),(447,123709689569425),(448,1031424931592904756),(449,1139536063003525172),(450,56826646992936343495517341979530248214),(451,186933620940882),(453,1031422181739896884),(454,12282175572),(455,125906363514932),(456,74961702832821664457310353),(457,16980476061),(458,7969961801733610037300),(459,1031424930250530868),(460,8264825944947502260245),(461,31133418946813200335077414),(462,3800421137435417001991),(466,85772107948053),(468,869299743725191325),(469,4612140935872332218436),(470,1013428127484444829),(471,6752192925954107408407),(474,999895335282360465),(476,63140865363446896119340665179350540292),(477,139101174472878),(478,7121298999746992775321),(479,95669055627316),(484,4694451154981720122096879808084199672020934678),(485,103364630306868),(486,8302034736750716412046),(487,139103657705574),(494,125906699345972),(495,968380033025605768),(496,3210116308882340356121),(498,127006345191574),(500,67706893275317652606222388),(502,8486515702032804085910),(503,783716505653289012),(505,33551491928950896100589612),(506,32039670540121858879045636),(507,1116979029519335488),(508,1117010915356762249),(509,122058744193174),(510,1139500876215558196),(511,463918596079878212),(519,614061784652414411177441099801),(520,11953940565911451246596),(522,13691822212),(523,548888),(528,139103590686772),(530,4612122909926467412000),(531,3837386685925652897799),(532,139098758209588),(534,999917328870793351),(536,13208337187768711438383),(537,53330676531217),(538,864776898751209525),(539,1139531665762648237),(540,563005484463005721),(541,4612172460519565484112),(542,15503909039),(543,1035946124547170457),(545,139104932519988),(548,14899593388),(550,15053020595190753755202),(552,4612140928724499865629),(553,15369347237),(554,113809252466820),(555,123160135065756),(556,127008962519092),(557,106115154108468),(558,37782843009596685596155929),(559,12102181084232870838297),(560,1657384043480408143),(561,86321663098932),(562,13577299091389214728261),(563,835668),(564,3657466509564589082139235100140513023316082697),(566,1035946123540537497),(568,1603340847884836949),(570,9335065929974877012118),(571,1116997173474549892),(572,14905446628856175190060),(573,84122438541444),(575,196819494264911),(576,9335083949869669654580),(577,1878058225996832804),(578,517290344743201197535299123143143969996844),(579,31435871731111196889497625),(582,8486475169637499846790),(583,1026875694917255192),(584,137454926880940),(587,1315106069726666773),(588,137999716352052),(591,116009483796532),(592,14429986973),(594,8301904111468586385432),(598,792358098187249703814976512060),(599,7261412156064148412021915855044654),(600,1076444433715691663),(606,138553969123380),(609,123709756727453),(611,562996686692458521),(612,122609909522578),(613,15503646898),(616,1022606478364464115884413673527),(619,138546787024920),(621,3726679198784576192529),(624,14942245541958624911366),(625,468427692258361352),(626,999917324843245639),(628,671110017394835484),(629,7969961782488666480725),(632,1035946124748497049),(636,968380032958300184),(642,100616857993366),(643,15101255873),(644,71946493676246669305866396131615981574),(645,1878104405485199412),(646,119697676230352540327755836),(647,1878069769794977812),(648,1031430429822173236),(649,103366643712052),(650,936843840786145416),(651,1126023616599310493),(652,9224371936589111378070),(655,139103590645965),(656,309522188385939323180166955052),(659,614085967522769793689597395076),(660,208915598368821),(661,37782953658532082238308398),(662,4612149944720048955421),(663,16980361436),(668,139104865673280),(669,4612122896730448699412),(670,869298094457749649),(671,106115489857681),(672,14429986976),(675,139103724904655),(676,14899749021),(679,9335043388883103547537),(680,1564844),(682,127008090284164),(686,16778911919),(688,118761685827737),(689,8322211925),(690,122058744250528),(693,123709890871453),(698,8302034751047588880529),(699,1878047777884643348),(707,15436906723),(714,911232072313289886909969596463),(754,32644834507279763107266628),(767,1261038133911388167),(769,138554371768524),(770,37781330218940160975044630),(771,138554371571884),(779,131407076245678),(794,26296350433634148407255060),(796,16980304062),(814,139103053660317),(820,14499438108649850052614),(837,1769950938648330244),(838,1787965337157812228),(839,136354543108289),(840,1751958533056086060),(841,1823994134176776196),(844,1878069768117198868),(845,562996686692458516),(849,463918596079403028),(851,59489890207579535826670932935758250000),(855,3318029),(857,3481873),(859,1540282755446136851),(860,886461786031288140784654999584),(865,3449113),(867,3514649),(868,3547417),(871,3318043),(872,3514653),(873,3547421),(876,3252517),(879,3252519),(881,14499618272979467206722),(882,14942340130748496445506),(883,1783483730447679532),(884,3252549),(885,1819512527466643500),(886,4611978784842451255318),(888,1589839391965487124),(889,1878069768117198884),(892,3547445),(898,3547447),(901,3837238055041308459025),(907,3547457),(914,864775251229179968),(915,3481929),(916,2941257),(920,14610298737421724516418),(926,436900845264027665),(928,12953551005),(933,2109625640725028670359478737354774),(936,16980238526),(943,12544263398417475207174),(947,15385071003414905397316),(949,3481957),(952,37783433363963737478234150),(954,3481959),(957,8376892688969767052951997208797193),(962,3481969),(963,7637744768020833730696),(966,227056332455986),(970,37781330218939061262123040),(971,31133418915285253828640790),(974,37781330218940160975093792),(980,4612140928723358785553),(983,1031448572636463213),(1002,11363577191111229612061),(1003,136354073264332),(1010,84931097580054907558871062),(1013,127008694263961),(1029,1657393389127606289),(1033,193520556580881),(1037,139102583455768),(1039,127008694198462),(1042,16980222140),(1046,76473782489595028256030880),(1048,26296424243129542303227924),(1051,999920074092650643),(1053,68723839180832),(1056,1134986279256268809),(1071,139101174472756),(1075,100615448477828),(1081,12281610264),(1082,436884899660726289),(1084,1491011),(1106,995384038536683655),(1108,1139538264443338925),(1111,11806479192865823432736),(1113,136349105725449),(1133,1531279404348096532),(1144,1121520015158804504),(1148,123622995615119366364069913),(1154,881501563393400308432514744324),(1156,1540287703718486098),(1161,1540282755446382614),(1163,68009752131199995640807559),(1164,3416421),(1166,423386195876323335),(1167,11363577188362450542617),(1169,3383639),(1171,3383607),(1172,11363757335096324431892),(1173,18740379584583234373206036),(1174,3416445),(1183,1396149973036736534),(1185,186922815889428),(1187,84122774044756),(1189,4612235518062315241552),(1190,11363757328498918924313),(1191,11363568183911840456729),(1193,74961665921328464109158536),(1196,1126021966526398639),(1203,16644866153),(1205,16778977473),(1207,31133049881308641494245398),(1208,12282282134),(1210,12282380438),(1211,3416405),(1212,3579091735399373602836),(1213,128105990357056),(1214,138555176222816),(1216,228704928792608),(1217,29319661241973535297241117),(1218,1540282755446136839),(1224,68726255427666),(1225,123709487784083),(1226,16980476092),(1230,68725181423645),(1232,136349710737540),(1233,707149264204234888),(1235,8191061518541202309262),(1237,3023207),(1238,262470492037476332793191841836),(1241,972865490711019541),(1243,12953452697),(1249,3416373),(1250,18135842874288826065534996),(1252,2924885),(1254,1117016417478754461),(1255,19647258416744840498020384),(1256,3579051200253008281620),(1257,3514709),(1259,106115154460822),(1261,4612140928723359014937),(1262,3383655),(1265,15385039467769401614361),(1266,123709555343513),(1273,215421214167891416914290016281),(1277,4612235490570833002516),(1279,7969714102104837128325),(1280,195719848419405),(1281,1589817401732931613),(1282,3449161),(1285,31435650401713008331194376),(1286,16980492510),(1287,32039855025580842439712786),(1289,68726255444053),(1290,7896026187406124949558),(1292,8486502177489288429718),(1293,194072191590460),(1295,4612235510913610252320),(1296,1387141674270367780),(1297,1000349247404609903721661693974),(1299,68726456885333),(1301,139102919516317),(1302,9335097462319832735908),(1306,3121495),(1307,3514711),(1309,886453928013460644046087569431),(1312,4612172460518827065376),(1313,16644882537),(1314,1139532215585316948),(1318,14899667067),(1320,31435023095294520595759112),(1322,19647332235247982129446932),(1323,23623114784),(1324,193520556580889),(1329,1711436586065338413),(1330,3514697),(1335,3121493),(1338,999901932352151702),(1339,4612122919274396909628),(1340,8191340761509778399374),(1341,562996687028002841),(1348,1603350193733673028),(1351,3837359660480470450184),(1352,4612077878327770497053),(1356,139102583488540),(1359,1878069769795043388),(1362,3984965147614192730144),(1363,3837386691424822001696),(1364,454916894383194144),(1369,1387177408666705956),(1372,11363577184513824161817),(1374,122057334718614),(1377,3579091736499086163988),(1378,3579028655863706583048),(1380,864776896871931929),(1382,111527465611576749402406934),(1384,3136315805293932101652),(1387,563005485268770848),(1388,15973703870),(1390,19647258394216945212899336),(1392,7139670653093377646226462816124932),(1395,229256563826773),(1397,15237402456538739040278),(1398,5571353603406752325652),(1399,9260828528287299371040),(1400,137454927200439),(1404,1927609364018274324),(1405,31435023104301719850500104),(1406,16980574295),(1407,3800466180030907809814),(1408,59485062437019035182344139726851096620),(1410,67707446749699107198189704),(1411,9224407986827143938201),(1414,1787965337627672585),(1415,463924094242054226),(1417,8191075030989150511246),(1420,186922681647181),(1421,19647332212727234408218646),(1429,11806479192864883712025),(1430,563005485268369440),(1432,124825649627337670324174870),(1435,1531271707766267929),(1437,16711950551),(1441,16980574422),(1443,1535784652907249672),(1445,4612149944718908203025),(1446,423386199433068564),(1450,1008928926910218396),(1452,272378244514514778272773226518),(1455,257515709270439689015296950280),(1460,15237479035876493942822),(1476,84628017354219986402648089),(1478,106115154460838),(1480,126458199326803),(1482,37782510923150869070585881),(1484,13208364209916567281702),(1490,563005485268607005),(1493,57430728741723228793978967),(1494,7895909108658213396501),(1498,1022627332334852472087108960310),(1500,85772108734599),(1505,1022605571670099404912532643862),(1508,12282380441),(1511,1135032458745126981),(1512,1531279404347662361),(1514,11363649242107861958661),(1516,3136252754899148898312),(1522,8486204919017993150497),(1524,14647012062339038109700),(1527,139103523274924),(1530,1396163717401862163),(1531,1396149973036507155),(1533,136354408882380),(1534,272378244514514778272236494870),(1535,8191322747111268819079),(1537,16980304065),(1539,108207052065629594322788422),(1540,8191210155471317213326),(1541,126039077015468331470692405),(1543,208915598630972),(1544,13577943152317430562896),(1545,122113314174702019414515744),(1546,139103523487844),(1547,122113314174702019078783005),(1553,136353871487108),(1554,11806479192865823432752),(1555,16912449632),(1556,139104194666711),(1558,208915598417979),(1561,16980304055),(1562,3726679198787932004381),(1563,137453852958871),(1564,3456759802611396243640586916833859183545827332),(1566,12101532540045589946385),(1569,14647106643980540108804),(1570,202317321011297),(1572,186923084324932),(1573,8560329705974331129990),(1574,1139547059999326365),(1577,12101532542244747419653),(1579,812186592599971418776158175302),(1581,15089733919008555704326),(1585,13577366645385034596400),(1586,122416283404802379166720006),(1587,12618036868861837647879),(1590,70126220933327874010955926),(1591,2150158273491163044391430960373764),(1592,209464146591841),(1593,463926292795531286),(1604,13134644787616005505101),(1605,137454927142975),(1606,11806353092076257116189),(1609,11437445232199360462895),(1612,730469250420861735095045865478),(1615,7159948112750666827515162131636233),(1617,131407277514886),(1618,16711868569),(1619,23623114846),(1620,12101532543344930578500),(1621,141574580437472461531079393264546506604569),(1622,16711950489),(1623,1540298698834763798),(1626,9224407986827613700246),(1632,196819494387791),(1633,4058752123909030936608),(1635,436899197473046560),(1637,29319661241973536102719517),(1650,272378244514564324466885181462),(1657,1477237856945774609),(1663,563003284903133216),(1665,1387141674270367764),(1666,8818106684264044888144),(1667,1585320400517308441),(1670,10330613566177009647636),(1671,79170474549257),(1672,122057536045206),(1678,15973753022),(1691,1589817399853654021),(1692,193520556285977),(1695,1477237308465479748),(1696,999917878962176135),(1700,1044962122311327951),(1703,138553766576195),(1712,3800421139084684238868),(1714,14027448510),(1716,1657385142991724561),(1722,139103322169534),(1725,14647097636781151133702),(1726,15089819494550180372486),(1731,999917878962077875),(1733,139102583701558),(1734,1878069767647412269),(1735,16040902799),(1738,563005485268566048),(1741,13208364209916567371863),(1745,1540287703248683030),(1747,31133566489222998084861974),(1748,4612240021110173220910),(1749,8264843990133075779605),(1753,623991905946860888497117528197),(1757,136351724019808),(1765,1121515609998917656),(1766,1116979029519540358),(1779,684615317376630808),(1781,6287809439765484010379097906970646),(1782,85765463941141),(1785,6247229765882061438279230744051718),(1787,119687567288493311217205314),(1792,136904231796888),(1813,1441220604597878829),(1821,13208422760010325221414),(1827,1711436586065338397),(1839,1711436585125814331),(1843,2150158272886700103058920860459014),(1850,137453853221047),(1875,14899667097),(1882,1711436585125814325),(1884,435612606965043340591911241923478046261254),(1890,1540278906819895303),(1908,12282380311),(1917,4848065414793214095374973951721618),(1936,9335178522163913654445),(1944,32039855016569794759639046),(1958,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144204fc00b013d 0x2c12b45118016 0x2d600580b484af 0x7da07fc00b01fd) (w 0x2c10141f78016 0x22e005808a8407 0x6ba282c00b0a09 0x2c12741af8016)) (q (w 0x14660058518849f 0x1d7a005c00b08e9 0x271437b810d13a6 0x6bc467847d0faa) (w 0x9ac01488ff05ca 0x201c1b087e701b6 0xb5c05844758172 0x12541af84890ae2))) (q (q (w 0x35d40d7852f0016 0x18c4598543141a 0x1b040cb814f020e 0x11d444488cf0aee) (w 0x1f9c06d826b0052 0x2c605c880706c2 0x33c04080010681 0x1b3c36c802313f6)) (q (w 0xcfc37586e70d5e 0x70c59583d50592 0x1b44387817b02fe 0x241c57c86991076) (w 0x9ac47f85890162 0x201c1b087e701b6 0x3241e840018172 0x2f6438786f900ce)))) (q (q (q (w 0x2f4420389e30e86 0x23fc6ba88cf073e 0x36c13580291176 0x2e440383610fce) (w 0x276c467408191e6 0x44798081120e 0xa2000c7e70172 0x233a000c00100ba)) (q (w 0x2e4000890714f6 0x2b640bb40018fce 0xf8c2da80c1068a 0x14c41db81e30366) (w 0x86c12e83df024a 0x82c03e82db194e 0xc243e181bb0eae 0x3a403781ab0a1e))) (q (q (w 0x129c44f8001119e 0x14e4483880706da 0x280c2b4402991d2 0x129c1b081c7119e) (w 0xa6014880711d2 0x14e2ab83c300a5 0x227c3f581050001 0x100c0fc405d8002)) (q (w 0x391c2948c0f0832 0x241c10481a106de 0x277438787a7095a 0x1f5437789c30df2) (w 0x427b88bb119e 0x23ec02e8a4306c2 0x202ec8070052 0xa402e8889060e))))) (q (q (q (q (w 0xa601480010fd6 0x1f5a02ec49b1951 0x2cc02c846b06a2 0x1644d340818156) (w 0x494262816d09e6 0x58407982768163 0x13c444f40b382ca 0xafa05cc0290002)) (q (w 0x2040558dcd0352 0x3b416b87870302 0x2c413b84330f86 0x4942ab839f0aa2) (w 0xa400081d3087e 0xa2040c8e90172 0x2c644f800104ce 0x27340af82971b99))) (q (q (w 0x7ac27b8321024a 0x9da05cc0010052 0x82405c80591626 0xa40f581250a8a) (w 0xef2040c0010102 0x3e40c1809f05aa 0x4bc0d9827707be 0xa40f48557076e)) (q (w 0x264447940b98002 0x31b425b83370183 0x326122842f09e6 0x23cc2c283370b7d) (w 0x9140648531040e 0x2e444f40c9885e 0xdc18880c48173 0x87c2dd8db30c26)))) (q (q (q (w 0x289a01bc585066e 0x139c01b88f312ce 0x2e40a98155023e 0x7a446783f70cce) (w 0xa4000889f0162 0x10dc00940378102 0x28415281370cba 0xd4421e855714ea)) (q (w 0x10bc1228061085e 0x1860ad8dcd02b2 0x28601481d30001 0xb5c055848b0cb9) (w 0x4dc076854f0a2a 0x149404740b194ea 0x2c2047c2910402 0xe7c21987c300fa))) (q (q (w 0x29d41528137011e 0xa4000843d0aae 0xa403088e90102 0xdc05080010102) (w 0xbf4235835680c3 0x3b428a87870966 0x273a047cdcd05ae 0xb342198d95009a)) (q (w 0x1361728363039e 0x1343e1807d011d 0x222413d82bb01d6 0x10f42ab828d0892) (w 0xf1c050802911fe 0x18448380c9006e 0x2044748001119e 0x3e403d815e806f)))))) (q (q (q (q (q (w 0x401b81d30aaa 0x409280810052 0x82421589cc806f 0x20401480010642) (w 0xe243a04001806e 0x1be436980ac8053 0x1361b68260806f 0x134a030c1b90fbd)) (q (w 0x14c43e4081968e 0x41c601889100d6 0x232c4518003033a 0x25ac4484053894e) (w 0x14e32d8053039a 0xd8c44881ed0a7d 0xc3c34c87fb06a6 0x295c56287571a1e))) (q (q (w 0x1524448406b894e 0x7342ab87fb0143 0x14c468806b0382 0x1b6c1098ab880a7) (w 0x13340cf827f0c6e 0x1be44bb85770f0a 0x1d5c3ad80670882 0xfc420384090ec2)) (q (w 0x129c4e88a57158a 0x1ed404e8ac880d7 0x72c0e68c030aae 0x2b632d80030376) (w 0x2c639f876b08e1 0x2b4000806b00a5 0x6ec2a040b98002 0x342a8809e818b)))) (q (q (q (w 0x252a006c21f08a6 0x12ec2d183f30bd6 0x133420084030c5e 0x37ac5fb409f89a6) (w 0x1be42ff81910212 0x27c3a187050d92 0xdac43b82e5001a 0x2ec4bd889706b6)) (q (w 0xa3c10284c700be 0x226445085571592 0x734062888d1136 0x14c001806b0376) (w 0x3625380b90002 0xf5430483531821 0x1d442a9839f141a 0x1d6c52287170f0a))) (q (q (w 0x224452c82a10ec2 0x23242e580ad0942 0x3652029c4a70006 0x231a02fcb2d0602) (w 0x17e071805f0372 0x17c0e685570141 0x37b4071805311a2 0x182006c001001a)) (q (w 0x129c00089d1080e 0x1fa4102806080a7 0x1ae33384f880bf 0xbc09685570139) (w 0xc32d806b0fa6 0x17e02f802f8376 0x400187e100a6 0x55c030800080a7))))) (q (q (q (q (w 0x15a43ab89771232 0xc3f085cb0fc6 0x3ac02f84a70002 0x343f08dcb00a6) (w 0x427a800309aa 0x6142fe8392801b 0x14e31c85570aa2 0xd4c48f8c331101)) (q (w 0x1dac23885eb132a 0x134c3a1873f0df2 0x1f7402988e1080e 0x23141cc800311c6) (w 0x6e4470405389ea 0x14c475811700bf 0x3446288e30732 0x3600084f50006))) (q (q (w 0x1212029c92d0a19 0x246449687851912 0x1d5c3ad835b06d6 0x16042538a571b2a) (w 0x173447640618bda 0xa1c1ea406b8b96 0x1d5c38b86990de6 0xd8c41d85690ec2)) (q (w 0x28614b8454813f 0x36006864d0001 0x324c6608da91d69 0x18b437e87730f4e) (w 0x24a40eb86990df2 0x45a05cc36305ca 0xea412b40c981c6 0x32444b40cf83e2)))) (q (q (q (w 0xe3443e40c99122 0x34652800081e7 0x15140ef814a8003 0x29ec47e400d824a) (w 0x119469f41059192 0x1ddc4ee8a650efe 0x2d0c483412d8946 0x1a3c474412f8002)) (q (w 0x44409f88ce8297 0x446e88ff1112 0x23ca09fc12f0fce 0x233c25c899100a2) (w 0x4bc00088dd027e 0x72c207405191f6 0x14d4637412f8f86 0x2ec35184030a66))) (q (q (w 0x172c25383ff12f2 0x1404071814b0972 0x23fc45d8051119e 0x227c3f3800111ba) (w 0x2c3462d82dc80a3 0x331c29a8df7089a 0x158a05dc41f039a 0x446e88cf14f6)) (q (w 0x368a028c0510fce 0x4fe25f8c0f146a 0x14dc3a786690171 0x109c1b18111027e) (w 0xb341c887c28297 0x253c26c4153858e 0x1b0435f89c31246 0xb3c1dd83e682ab))))))) (q (q (q (q (q (q (w 0x1444db81dd076e 0xc420abc907113e 0x56e0d38741059e 0x363c16a80450511) (w 0x1a0c4db815b07ce 0x201a022c3b703ba 0x1d6c0b6860d02ea 0x1c9c0d9892d1662)) (q (w 0x111c08d87230e42 0x14445d806304ee 0x446e841f094e 0x1a140e28aee82bf) (w 0x6dc0b680a3100e 0x1f408d87c30366 0x28e028827700ea 0x290c351815f1365))) (q (q (w 0x13f402888dd11f6 0x46e467855b0002 0x86c03782db0f85 0x4846e68039100e) (w 0x28c0b281671342 0x284c479811b066e 0x129c2ad88cf09fa 0xedc02881dd0a62)) (q (w 0x227c0ab800111ba 0x248c657866c8073 0x329c3ab8755125a 0x23740ab803900df) (w 0x29bc01840398002 0xffa08dcf310a1a 0x13f405941219e62 0x157c50d8b0e82bf)))) (q (q (q (w 0x28c4a94165894e 0x77401c81070a62 0x40ab83b7094e 0x28e44f80510ab6) (w 0x106c398804b119d 0x19c431785f309b2 0x25dc49689230cda 0x29dc2af87570eaa)) (q (w 0x23fc45d84a70146 0x237401c811502ae 0x14c450c404b8002 0x446e816513ae) (w 0xf9447d805103ba 0x227c02588890762 0xe60ab8039020e 0x1d5c3d2825f0a19))) (q (q (w 0xc60188a9f13a6 0x12e583853102c9 0x29d434284b11811 0x237448988ce8147) (w 0x41c0af416d8002 0x329c3aa892302da 0x9e409b80a30a62 0xf8c08082cf05aa)) (q (w 0x7a42ad8353076e 0xe40ab836d100e 0xe60288001113e 0x6dc0d981390459) (w 0x40605e88ce8147 0x27a09cc00111ba 0x27e0e384a7174a 0x1b64185802302fd))))) (q (q (q (q (w 0x1a4c37380e517aa 0x26141d183a10596 0x304c64683db0d6e 0x1c5c37c86d31246) (w 0x129c2b387610eaa 0x8e1728361038e 0x233a072cefb15e1 0x23ec75385310736)) (q (w 0x48c4b8822f0486 0x57e0008b4282af 0x14c42538aef0d01 0x5b601c890706c6) (w 0x3bc4e18ae71be5 0x9ec38780490226 0x1e743ca860514aa 0x5b41cf8551115e))) (q (q (w 0x22ec0af890706c6 0xb9409c8051027a 0x446e80391112 0x1d1c7628d7a8093) (w 0x1dc20082ff0062 0x28c47989a1043e 0x13f425c89910576 0x74c47f88bb119e)) (q (w 0x23745a1890706c6 0x1442ad8139100e 0x23a018c0390002 0xb5c0c080ab035a) (w 0x2d0c0188551010e 0x1240e787c300fa 0x74c1e3855b0a62 0x201c00080391112)))) (q (q (q (w 0x37ca018c0510272 0x363406b86f9022a 0xaec3b0875700de 0x233c25c8ca71322) (w 0xc45a1890706c6 0xe445d888905ca 0x55a018c00111ba 0xc40af890706c6)) (q (w 0x446e803900a2 0x93c2a580448063 0x227c1bb805103ea 0x227a01cc03111d2) (w 0x4044034045800a 0xaea024c00111ba 0x37ca03bc563019a 0x248c4e18bf51d8a))) (q (q (w 0x3094386870f124e 0x185a043c36305ca 0xe7c68e8d6504a2 0x9ec0b88153010e) (w 0x12e46888abd057e 0x22ec2a58579106e 0xe400088dd0ac6 0x1240f588cf1112)) (q (w 0x1624028803111d2 0x3b1406b8eb8810f 0x270c51b870d060a 0xc8c37e8703124e) (w 0x158c1b184b905ca 0x654237802c811f 0x87c047839f1aca 0x1dc04381071342)))))) (q (q (q (q (q (w 0x9dc0f585790b12 0x23a445d854b106e 0xe400088dd0062 0x14402488cf1112) (w 0x23742b184b90182 0x1432016c8cf0002 0x45462185090f4e 0x158c1b182e5011e)) (q (w 0x1a4c13d828080ef 0xe7409b810702a6 0x23ec60481b7079a 0x347440f8615092a) (w 0x35c0758077073e 0x146c34d899108fa 0x7ac172802d0ad6 0x1442a584b90092))) (q (q (w 0x23fc01888e91176 0x446e856306c6 0xb646788890072 0x368c6bd80530e8d) (w 0x158c25c82e5073a 0xb40188dba8073 0x113c30b402d80a2 0x1261b68a1e8063)) (q (w 0x1d8438b86c9006d 0x4443f2403794b2 0x18b464f40519712 0x2814353405389c6) (w 0xb2043c92313ba 0x295a047c0011c02 0x107c32d82550eaa 0xcc44840a38b96)))) (q (q (q (w 0xb4000804700fe 0x14bc22b833c8157 0x232c01140c18cb6 0xcc05580c10a62) (w 0x11c047813d082e 0x46c5802d0002 0xcc047838d1532 0x5f40168001008e)) (q (w 0x8e0168001008e 0x237c253819b1a0d 0x402d8bad0fb6 0x1f845ca88fc811f) (w 0x31c0fe892a8157 0x14606d811100a2 0x1fa41b681b90655 0x2ac2e5841f00a2))) (q (q (w 0x27c0d240518006 0x2ae00188f711fa 0x260c060c07f1121 0x178404f40c7894e) (w 0x416284a70092 0xb4028802d018e 0x594298856480a3 0x1f4c1b683b7013f)) (q (w 0x2242055c0ab0fd2 0x71c055807f017a 0x23c02881bb0382 0x132028c02d0046) (w 0x129c0e08d0700a6 0x18a2026c5cb083e 0x17cc053878507e6 0x29043ad86570bea))))) (q (q (q (q (w 0x21dc0e385690092 0x14d402687d100fe 0x129c2e581650a66 0x221c442888b061a) (w 0xc43c808f00a2 0x1652028c023005a 0x1e14660852b07e6 0x195432b85f513ba)) (q (w 0x33fc3aa875b0c5a 0xdb42b480491482 0x237c25385cb0382 0x16c45388d70fb6) (w 0x14e01680030002 0x1f8447e80db0a75 0x21045af408f8006 0xfec2b2810703c2))) (q (q (w 0x23d42c08cab0a62 0xecc20f831b117e 0x353c02640a78372 0x129c18d81b9014e) (w 0xcd2053c0db0b96 0x18242498ce5020e 0x2eac31f8e750cfe 0x2284446804c8157)) (q (w 0x22fc4818036809b 0x1bc46834037894e 0x29c0268361006e 0xde253831b01b6) (w 0x27743c282a30b55 0x1d6c29a852b07e6 0x195c2fa85f30eaa 0x29042b481650c5a)))) (q (q (q (w 0x1fa41b68049198e 0x107c2e58037082e 0x27a01bc4a7011e 0x1fa43e9836d0766) (w 0x6ec0e081c717ca 0x1440168003006e 0x3ca01bc02300a6 0x4f418d81a51996)) (q (w 0x260c0794049894e 0xdc0118053094e 0x12a026c0510636 0x22845e4836d0c7e) (w 0x12402681bb038e 0x1fc02980510006 0xde011802d006e 0x184024c1b91001))) (q (q (w 0xc40185cb0fee 0x1eb41db82588097 0x12c0dd8ac90396 0x14c408383fa8097) (w 0xd1c30b8490809b 0x2bc1b9855905b2 0x14629e856507d6 0x12e404804b0059)) (q (w 0x14cc29a839d1ccd 0x59425c83ff0576 0x129c40287f70ff6 0x1fd4001880305ca) (w 0x20243e3807f086a 0xbdc28c80e480a7 0xf0c091863f05ea 0x59400185311792)))))))) (q (q (q (q (q (q (q (w 0x1fc21a80530fe6 0x200c404804b0f8e 0xc00080370ffa 0x1ef201bc023005a) (w 0x6f41cf889504b2 0x18d4418896f0376 0x36c00188e30222 0x4b4234404b86da)) (q (w 0x1dc45cc81470982 0x8bc35f872116b2 0x4fc5c683291662 0x41c31f86530c12) (w 0xecc1fd8e750d06 0xdb42e5841f01b6 0xc430140538a62 0x86c14f8af1053a))) (q (q (w 0x85c03c80850c7e 0x9a44ba826d05ae 0x41c3de80030a0a 0x2254176896f0e16) (w 0x2394455853100a6 0x238c2e5841f01b6 0x25f402588810006 0x9c46987ff0046)) (q (w 0xc601b802d0002 0x107c00185810155 0x172c44a805f0766 0x12c440800311c6) (w 0xcc4171894c80a7 0x32641e18bb50dde 0x55448e804f020e 0x107c455805312de)))) (q (q (q (w 0x220400188e30b96 0x8c4be80310096 0x401388d30ffe 0x142018c037005a) (w 0x6f444a87bd0766 0x220401881bb037e 0x234c3ff897d0096 0x40118037004e)) (q (w 0x225a011c02d0006 0x1f62018c7df00fe 0x6e446a40378182 0xc46b88c30a5a) (w 0xb4000804711be 0x12c2b181b48097 0xb4011855b12fa 0x107c2e584d0809f))) (q (q (w 0x1bdc4e98b371192 0xc68188310dde 0x220a028c36d01b6 0x221443e852d0372) (w 0xb4027800300a2 0x25f2027c0230096 0x1462ad8563036a 0x23b4351804d1211)) (q (w 0x248c25c800308a2 0x6e41298b370e72 0x13601680db0002 0x2264029c1b90191) (w 0x12c0288003009a 0x12e011804f005a 0x25f402380330369 0x136016855b0002))))) (q (q (q (q (w 0x1f62027c05b0fb5 0x1fc3e882e51522 0x134000804f005a 0xb2026c0230096) (w 0x134011804b11e2 0xc60dc8030809b 0x1fc25288730a5a 0x134478831b034a)) (q (w 0x12e011802d0096 0x235c43f80b912f9 0xb40018001008e 0x13643c80db0ab6) (w 0xd8405e863510f9 0x8c02681bf01b6 0x2674461404d8096 0x156c000804712fa))) (q (q (w 0x6e41294051805a 0x17a030c56300bf 0x1440168001017a 0xbe2026c023009a) (w 0x362c40d80fb09f6 0x42ad802d12fa 0x7fc06584b480a3 0x8e42a589e503f6)) (q (w 0x2f43ec81df09f6 0x8c01680510cce 0x146000804d009e 0xb40008061009d) (w 0x21cc5c8845080c3 0x1f8427d82f911da 0x1e6000802d0006 0x330475a82ab0a55)))) (q (q (q (w 0x27743d28d9b0b5a 0x274c31686550cae 0x3a44a183290e72 0x1e420f85cb10e6) (w 0x184000804f082e 0x134025802300a2 0x6e408b88008097 0x1fec1d280031006)) (q (w 0x403f8a991012 0xb844be404d805a 0x12c011802d0ab6 0x20c426886ee80a3) (w 0x276c02440619a06 0x7cc3d640498ff6 0x31cc20381071696 0x1f1c27d82f91002))) (q (q (w 0x1fec00188030092 0x14401680010ffa 0x12c011804d0fea 0x11e02388de8047) (w 0x8c46880291121 0x401680470ac6 0xc7c39e86a68053 0x248c4ee8b69140a)) (q (w 0x129c2e587550eb2 0x1304010868a8093 0x281448486dd1a7e 0x1d543ac8923054e) (w 0x107c50585670086 0x2ca010c4a70b96 0xf3a025c1d302a2 0x158c46880030146)))))) (q (q (q (q (q (w 0x734000802d008e 0x13fc17c8252809b 0x1340888d8b00a3 0x231409e88d10052) (w 0x401680470ac6 0x18ac1138590809b 0xe4c22385eb00c6 0x8bc39087650efe)) (q (w 0x129c2c08da704aa 0x6e414585c5083e 0x8c32d864d0c96 0xb944688003079e) (w 0x4023856301e6 0x1246534079805a 0x10142058c431bee 0x30542f585810bca))) (q (q (w 0x172c25381b90726 0xf3c0118079083e 0x3cc45188cb0006 0x11c2b188d11036) (w 0x2314026802d0002 0x401680470ac6 0x147c0b440298052 0x21f407d82390a5e)) (q (w 0x43c011852300be 0xb402385630052 0x56c01140298002 0x13600088930093) (w 0xaa2010c02115fd 0x444010407998e2 0x319c570402195fe 0x1d343b080df01a2)))) (q (q (q (w 0x7341b180250c6a 0x64c4d58460804b 0x50c223407f8b96 0x2cc437787211252) (w 0x4440a5849d0c16 0x1042042c5cb083e 0x111c222871d041a 0x28840a18c5b0772)) (q (w 0x1c9c49f82831252 0x1c1436486f9125a 0x137c3a687470e92 0x107c1b18111084e) (w 0x1094373408f8b96 0x37c068868d0176 0x18d40cc826f0dda 0x7341b182e50222))) (q (q (w 0x324c29489ac813f 0x1c8c382892d1b1a 0x37dc3748c570e56 0xb9420f85350a66) (w 0x1e6c04387a08147 0x105c05185f31d6a 0x125c5594087894e 0xb9c15683a70596)) (q (w 0x27741ea83db1826 0x1cac39087170df2 0x1b941b1841f18ae 0x1b6437486e30e12) (w 0x14d42998cff1bee 0x2352051c4a706c6 0x235c461820505f2 0x13fc014802d0006))))) (q (q (q (q (w 0x225a053c001027a 0x8c01682f902b6 0x2ae000813d09fe 0x2242057ca131191) (w 0x2e60888c7302b6 0x236a028c05110f9 0x12e407184711392 0x8c00080b900a2)) (q (w 0x2ac05785ed027a 0xb40018029014e 0x310c12686a2814f 0xc2055c4b905ca) (w 0x29c02780371426 0xc6014802d0002 0x1e445180a30041 0x172c1e38a7b039a))) (q (q (w 0x8417c88e08043 0x860018667020a 0x2314028809f0049 0x844ed88cb1146) (w 0x41420f813d09fe 0xd24333802d0006 0x8600080290062 0x97c6bd85330235)) (q (w 0x1d1c3ab8ec5194e 0xd8c15d812b01ae 0x14c40e98302804b 0x283c26c40378006) (w 0x1d5405b8a9f1246 0x1bc53b89790eae 0x944428037194e 0x2bc25388ed053a)))) (q (q (q (w 0x23dc4648b910fc2 0xd8c011802d0006 0x9c20b80290062 0x960008021009e) (w 0x105c05181cf010d 0x21cc43e81650b96 0x17d475a403786c6 0xc244e982130f4a)) (q (w 0x2c02028c3631286 0x19b429485f50c5a 0x1d2449687751d6a 0x100c2e583630e8e) (w 0x2c3c29984a707fe 0x18b451d406f8972 0x1c8449689dd0cda 0x368c02184470e46))) (q (q (w 0x2ac0288d7d00de 0x37dc22686d90dbe 0x100c20485330a6a 0xdc25c83ff161e) (w 0x172c20f84a700f2 0xc420b8363078e 0x8402780270052 0x288a01bc0250002)) (q (w 0xb946218141041a 0x101443e87310dca 0x179421d82530816 0x107c253820500fe) (w 0x17b42c4802d0002 0xf1c2e380790b02 0xc401280370052 0x840278027082e))))))) (q (q (q (q (q (q (w 0x194c68240218002 0x4cc4338268804b 0x124448403184d2 0xe7c1f08884806f) (w 0x69444c8257019e 0x38c6b040438006 0x12400288768093 0xb401180210086)) (q (w 0x14a024c037009a 0x1340218049019e 0x8c0148021006e 0x3e43924037805a) (w 0x1f4c27d80b30096 0x8c01081d9000a 0xb201bc037005a 0xdc4ed88d50372))) (q (q (w 0x16c3ed88c30052 0x21404740438002 0x304c268870c8093 0x344349804913e6) (w 0x156c213806101be 0x172c45188cb06c6 0x12600188c9083e 0x4024805f10f9)) (q (w 0xa401b8021005a 0xa401b8a7b0086 0xb465687d88003 0x23b2024c0010042) (w 0x1f8427d82f91322 0x35a2025c4b90006 0xffc3058c0b0f02 0xe742e584ab0242)))) (q (q (q (w 0x13606b84b905ca 0x18ec32984790011 0x1eac0e8809d1076 0x1e6a004c2e502f2) (w 0x112c607807709a2 0x162414e8009009a 0x107c2e5855b0006 0x1b5407580d70d26)) (q (w 0x7642a582bb1af6 0xb941ce841706c6 0x2625c81190972 0x24a406b81890071) (w 0x1d343a486f90f0a 0x7ac059810709ba 0xb941ce800909f6 0x172c25c841706c6))) (q (q (w 0x31cc4414009883e 0x7ac05982f9020e 0xaa201cc7d109f6 0xb94004878d0f36) (w 0x1f7a004c4b9078e 0x7bc3d581b90152 0x9dc4ff404d83d6 0x13ec059811d024e)) (q (w 0x1340dc8a130fbe 0x12402580090072 0x8401b80430002 0x601680230052) (w 0x42004c77b0889 0x2f0c57540218082 0x108c03384468047 0xb611d832e8053))))) (q (q (q (q (w 0x4a01bc0970021 0x149428e875f08fa 0x40fb40138082 0x4403d82b08073) (w 0xc9c28981368087 0x86c10a8319047a 0xc9a024c00100ea 0x1ec1328215047e)) (q (w 0xd5402480110086 0x195429040498002 0x33fc50f8cc30bea 0x201c1b481c71482) (w 0x854163823d07de 0x21e402180750436 0xfba025c00111f6 0x12ba026c00108da))) (q (q (w 0x195432b89dd0862 0x15a450f87550c5a 0x201c1b481c71482 0x12f447d8a43009a) (w 0x4253821d09ae 0x2a9419380d2809b 0x86c10a82c7047a 0x8741aa804300ea)) (q (w 0x42b4875712ee 0x15341b282468087 0x4434280fd0aa6 0xb1c12e823d0572) (w 0xd54310862b0c12 0x146000865b043a 0x15fc2a9854d048d 0xae42d580110d0a)))) (q (q (q (w 0x974117823d057a 0x196c10e82c70c36 0x182464540538002 0x1440298cc307ae) (w 0x196c1aa8353064e 0x1d544ee87610e2e 0x23ec2b4875b0f0a 0x201c0e3804300ae)) (q (w 0x4467821d07fa 0x4dc2f5805080a7 0x134c20084810b42 0xd6411882b5019a) (w 0x10c02b80530362 0x1e143ab89771486 0x201c0e385690eb6 0x129c467821d07fa))) (q (q (w 0xcdc02440438002 0x21e4444804d0086 0x1f9c000804f043a 0x3d4010875e8087) (w 0x8600080cd01fa 0x1263f3802b113d 0x59a021c0010086 0x3340b18499186e)) (q (w 0x37dc02b8c430d46 0x12c20484030a62 0x23ec52183ff161e 0xd5427e84bd094e) (w 0x158c25c8879043a 0x2d0c46788ff1112 0x1f9c000855b09aa 0x10e00080490086)))))) (q (q (q (q (q (w 0x190c32082210a4d 0x5a024c00106ea 0x28ac2a883bf12b2 0x28b445480010cb6) (w 0x237417785570092 0x8744678563120e 0x418e40498002 0x2c1404180a08097)) (q (w 0xb1c09b809b05a2 0x11e41b883d90672 0x7543838c1304fe 0x4245f4869304e2) (w 0x134c3e180630882 0x21d456281490bfe 0x156c09e850311fe 0xdd40bc8907094e))) (q (q (w 0x233c69b856311ba 0x1d843648717039a 0x1d6c3c2875712ee 0x1a12026c00114b2) (w 0x149c6a08ca30116 0x155c02484ed1b0e 0x334114863f0c8a 0x21e41778375009a)) (q (w 0x10c09e85031112 0x158c46e89070ab6 0x444f821d119e 0x1a4c38b8c168093) (w 0x296403381090ec2 0x3d340c38ac5033a 0x227c0e68049100e 0x233c021813d10f2)))) (q (q (q (w 0x126253888911fe 0xf4097808905a5 0x14c45fd8c4d0832 0x4d46a0829709de) (w 0x156c09e85030446 0x290c467856311ba 0x217c0d8864508b2 0xf6000821d120e)) (q (w 0x2ee40e08aed0919 0x334322803d100e 0x217c22c82310362 0x10c09e85030092) (w 0x237448384a70ab6 0x410e88cf0ac6 0x24b44ee835c807b 0x1d5446e855712ee))) (q (q (w 0x3d3469c8d610eae 0x23ec521815b100e 0x156c09e850308b2 0x233c47f845d113e) (w 0x10c444803d0002 0x133201ec1b910f2 0x86066802108fe 0x10e00081ed0449)) (q (w 0x1f12023c563008d 0x6c2024c00106f6 0x4118404d8002 0x14e00080f480a3) (w 0x84202dc00101f9 0x4142405f8002 0x19e000829a80c3 0xbba037c00110bd))))) (q (q (q (q (w 0x417840778002 0x1fe00082f280f3 0xba2041c00105f5 0x418940858002) (w 0x2260008314810f 0xc9a047c001062d 0x41a140978002 0x276000834c8137)) (q (w 0xdd204fc00106c9 0x41bc40a18002 0x29e00080f08147 0xe2a054c0010701) (w 0x41ca40ab8002 0x2ce0008396815f 0xeba05bc0011bcd 0x41df40b98002))) (q (q (w 0x2f600083ca8177 0x24a060c00107dd 0x41fe40938002 0x3260008420818f) (w 0x110a065c0010851 0x422d40cf8002 0x34e000824881a3 0x2fa06bc0011209)) (q (w 0x424c40bf8002 0x37e000849e81b7 0x13a2071c00109ad 0x41c140e58002) (w 0x3ae00080f681d3 0x5aa077c0010a15 0x410740f18002 0x56000801481e7)))) (q (q (q (w 0x87207ac00108c5 0x401540f78002 0x3e600082b68057 0x86207ec0010315) (w 0x409441018002 0x660008018820b 0xd52084c00104e9 0x402b410f8002)) (q (w 0x44e000851080af 0xe3a08ac00107b9 0x413241198002 0x47600082de8237) (w 0xd205ac0010169 0x407f40358002 0x486000820281ff 0x12f2045c0010115))) (q (q (w 0x424741238002 0x4ae00083e88253 0x362096c001031d 0xa543af40018002) (w 0x4be12584cc81b3 0x38422284e5099d 0x11c5a140e18812 0x1a40a24133858a)) (q (w 0x298c37582950d26 0x1b0c1918bf70c62 0x8cc11a8927125a 0x2c6c386870f0e22) (w 0x72437682cd07b2 0x4d60e4883a80d3 0x4d423c84e115a1 0x44425c8563084e))))))))) (q (q (q (q (q (q (q (w 0xfe40b041358392 0x13dc07881eb023a 0x24c02d811e823b 0x2e27b85430016) (w 0x4940ef80590695 0x150c12d8561001a 0x2c091899309ee 0x23a407b87e7023a)) (q (w 0x2ea005c8dd007a 0xdfc076851505a2 0x252006c1d900e6 0x2fa420e82af0d62) (w 0x38422f80a51ad2 0x25dc50286b30f0a 0xf6438787110e26 0x22cc3e181c90956))) (q (q (w 0x150c083810d001a 0x16605084c302a6 0x308c05d837d0769 0x1cc1bf800d0a2a) (w 0x130c0ec80a10a86 0x1f0c02c8068801b 0x23fc52188fb001a 0x11e41fa8c6480b3)) (q (w 0x100c20e842312ee 0x2bec00d86c106ce 0x308c0a68add14a2 0x1641cf83ed020e) (w 0x22cc3e181c90956 0x7642618153001a 0x23fc52188fb0142 0x352423983ac80b3)))) (q (q (q (w 0x161419b859d0b3e 0x233c07b887900b2 0x4613800b11ba 0x23a4022803d11d2) (w 0x746134045807a 0x23fc01e88790192 0x4f44678f4d100e 0x166283889e803b)) (q (w 0x23740058045003a 0xd2005c03d11d2 0x5c115841300f6 0xf142ae8517196a) (w 0x27c06f80db0a96 0x3dc07881eb0182 0x1eba00ec0330246 0x843388401013e))) (q (q (w 0x27744bb892d153e 0x572010c70d0e1e 0x1d2c1618107070e 0xf4c163825d045e) (w 0x6dc02d8036806b 0xdbc61c403782ba 0x3541718705125a 0x16c04e874d0e8e)) (q (w 0x8ac6d186a30036 0xd41cf8037020e 0x840e187c300fa 0x201c1b4854b03be) (w 0x290c47d841f003a 0xac0878123113e 0x158c25c80f710f2 0x2c47f88e90066))))) (q (q (q (q (w 0x36200dc03d119e 0x38ac191860b05d6 0x121c213856317fa 0x1d343828717083e) (w 0x12e46d1874712ee 0x245c05d401d8222 0xdfc04c80170a2a 0x1c409d805514f2)) (q (w 0x1cc2ba801d073e 0x764393845f002a 0x107c6d187490a96 0x135443c8a4311f6) (w 0x1f9c08888ff0972 0xc9402586fc802b 0x4b462582e3045e 0x11cc20a8607000e))) (q (q (w 0xcdc2ce803b0b3e 0x5cc40380150b0a 0x23a4019856301ee 0x1f9c08884d50a02) (w 0x2c01e88cf0036 0x54347889e802b 0x1354474801b0a02 0x2e0dc803d0016)) (q (w 0x152c1db81e50ac9 0x2c0dc8888802b 0x2cc08780108017 0x391a00dc00b01ee) (w 0x25dc49684cd0c5e 0x86146800a803b 0x4ca019c1b9119d 0x19b201ac0330042)))) (q (q (q (w 0x274c29887a5149a 0x237447489431586 0x464066811506a6 0xd4010800b0032) (w 0xacc12e40378066 0x6c03a824108ee 0x2c08a80f70166 0x3d41af84768037)) (q (w 0x46403080a90156 0xe145a6403b8016 0xf625c80cd020e 0x8bc1eb861d1c75) (w 0xf41988333073e 0x19c41b785f307e6 0x1e946078c2d0cda 0x274c38787470ee6))) (q (q (w 0xec4038b37003a 0x237447f801b0fce 0xdc2ad88bb11f6 0x4541a980bf00c2) (w 0x2c00c8119019a 0x6e401980350042 0x2c089889e8037 0x572005c1b90036)) (q (w 0x3c40e9810108f6 0x6e09280c70142 0x1f0a010c6db01ad 0xce07881cf03ce) (w 0x1d9c349858d0041 0x35403289190906 0x136c547875701ce 0x101c0e384a91026)))))) (q (q (q (q (q (w 0x4408080508043 0x280458c401181ea 0x10342f78766806b 0x2c477834e806f) (w 0x202406e82728077 0x2c07188d1179e 0x11600588f2807b 0x142025c02b0fcd)) (q (w 0x2bc0d140558212 0x19627b81df024a 0x17a025c04b113d 0x4202fc6910dae) (w 0x1c603b80cb020a 0x108c3ab803707e9 0x2aa4553856901ce 0x101c2e38c3504e6))) (q (q (w 0x3c40384037894e 0x201c0e3803680e3 0x23fc032801b11d2 0x38c46787e70266) (w 0x3124226401b808a 0x25dc48c88f9006a 0x29643b087570d92 0x17201ac1cd080e)) (q (w 0x160401a8cc10e52 0x1d620385c900bb 0xb04403809704c5 0x23a46ba8c290002) (w 0x21e446e88cf00ea 0x222447f801b008a 0x241c57e89070cb6 0x6c10288ce8037)))) (q (q (q (w 0x194474401b808a 0x17c1b38670808b 0x1a2032c5ed1cbe 0xb2034c111026a) (w 0x142016c0610782 0x237203ac0f5010a 0x1f9a03dc01b051a 0x6a03ec01b011e)) (q (w 0x101c00440318062 0x1cfc39385c9083e 0x1d44038b370e72 0x1f401880070202) (w 0x160401688cf00f6 0x6c18d88bb11e6 0x2b9c4c040078016 0x23cc0388033120e))) (q (q (w 0x23740038467094e 0x7a004c00b0fce 0x2440381c70042 0x21e42538467080e) (w 0x2c003896711e6 0x2646e87e7008a 0x2ec00b865d1e41 0xd421e8a2b08fa)) (q (w 0x2b5c483865b00ee 0x23cc47f8879039a 0x2446e88fb1112 0x5e005800708ce) (w 0x241c3d4800d0f85 0x119c00b88e90002 0x2446e800711e6 0x151c0d740018016))))) (q (q (q (q (w 0x3d34203827311d2 0x23ec479890708ce 0x2409e88dd000e 0x360058001100e) (w 0x201c006843908cd 0x1c47980090002 0xb241e440018016 0x17b46ca883b154a)) (q (w 0x73452b8759094e 0x3650981328013 0x119c479816f0001 0x23ea000c00b000e) (w 0x1c00080610996 0x1e07889a28003 0x5e0008ca5009d 0x24c1a985310675))) (q (q (w 0x42c33f401b80a2 0x6c08485510d02 0x5740ed87b9059a 0xb1432d81c7094e) (w 0x3c00387fb174a 0x426a88c7195a 0x2d5419e401b8016 0x196c33b882508ae)) (q (w 0x191c2648d10803f 0x56400f8067012e 0x196c326801b00a6 0x1c3fd8ba5058a) (w 0x3c32585c5118e 0xc2c3801709aa 0x6e0058001195a 0x8600d8125009d)))) (q (q (q (w 0x2004253801d1301 0x1e5a00ec00b11c2 0x20046fb81c71886 0xffc00384090806) (w 0x220c4768b0f094e 0x2c25c887911de 0x5c00785631426 0x465680030036)) (q (w 0x71c2988afe800f 0x135403b8a990126 0xcb407f808c801f 0x1fec069808b03a6) (w 0x38c1d58ba50802 0x16c08d8101001e 0x231c2c0841f128e 0xc01088c9118a))) (q (q (w 0x1c0838001195a 0x494003400f8016 0x19b42a88c06802f 0x24b43ba83530532) (w 0x14c408d8101007e 0x10043a38749019a 0x368c3518b0f0456 0x129c47683ff083e)) (q (w 0x11c25c8a1300d6 0x3c00b804f004e 0x32b40018007020e 0x192a003c00b0002) (w 0x1e000800700ae 0x3e005805517dd 0x40a00bc0070fb1 0xbc01b87c700ee))))))) (q (q (q (q (q (q (w 0x2cec3ee8407094e 0x171c3f1804701c6 0x1f7c00080030fc2 0x1f7c00b82050016) (w 0x400180070fc2 0x155c0c240078016 0x4aa00dc55b002f 0x2b143a887b900c6)) (q (w 0x229452280cd10ea 0x32c03c800f0022 0x129c27f801b00ee 0x1c09e855b039a) (w 0x4468864d0cb6 0x231459d80fa8037 0x443e88d10036 0x2b34622401b8016))) (q (q (w 0x21e420f80090bba 0x444000800300d6 0x8600580070036 0x102c36480a7029d) (w 0x1ee44058b4b0f16 0x231c5d281cd1a1e 0x3f465a40278016 0x1cc076812b05a2)) (q (w 0x41c086802703aa 0x2842ab855b10f2 0x1c00d8ba50ff6 0x232446380211186) (w 0x2c43e80010006 0x171c46588790012 0x232446380070036 0x2c43e80010006)))) (q (q (q (w 0x1cc0958bfe8013 0x21e4013855703aa 0x232401088c30ab6 0x1fec075887d0006) (w 0x2e9400480e50082 0x231c00080070036 0x9f402f40218016 0x164435c8c630816)) (q (w 0x27743c287151512 0x1afc36286c71232 0x843768d0d0d82 0x7342538009019a) (w 0x23242e385811196 0x17b4003887d0006 0x2c000801b118e 0x314c03285908013))) (q (q (w 0x8c3cd87210eca 0x107c243854b0466 0x231459d88c30222 0x16042e385ed0012) (w 0x232443e88cb118e 0x1c00080030036 0x191421640098016 0x19740848293009a)) (q (w 0x1e45f788250022 0x2c32d80770196 0x17200bc0170037 0x23f447a8903179e) (w 0xc00b800b00d6 0x11c003855b10f2 0x1fca010c0010012 0x221444580370036))))) (q (q (q (q (w 0x11c01088871106 0x73400480010006 0xea00dc00b000e 0x220a010c1cd15ae) (w 0x73400d802115ae 0x6e0058009000e 0x11c4be8b3b002d 0x5e00d80090002)) (q (w 0x764048837f0af1 0x5cc03488010f7e 0x2cec11c88d50a96 0xc47788ed11c2) (w 0x238a010c00b10f2 0x1ac0108b3b040a 0x5c000801b0006 0x8e00580070012))) (q (q (w 0x8c1028b911321 0x6c03580170042 0x400180070012 0x2cec50a40078016) (w 0x5c00388831102 0x2c00080090036 0x1fc05e80b4800f 0x26003802d010a)) (q (w 0x234446380c31b29 0x41e380cf0012 0x5e00580070032 0x20c1958101024d) (w 0x33406e8369010e 0x1d5c573801d1002 0x2401e84a70ad2 0x642ad8017019e)))) (q (q (q (w 0x5e0058001000e 0x44628b3b04a5 0x660058017000e 0x2c471820511c1) (w 0x1f7c10287e08037 0x3ba4351401d8016 0x23b440088d501ba 0x200a010c00b00c2)) (q (w 0x740108439040a 0x309c00d8cad1676 0x5c00c80cf0012 0x60008003000e) (w 0x30f2003cc03120d 0x13ac00340098e46 0x227c09e88f30a06 0x233c000804b11d2))) (q (q (w 0x3446e40078016 0x2c46788f3000e 0x360008059000f 0x3446e8111046d) (w 0x12c01c87c31112 0x1c44f8005100e 0x26a002c001119e 0x1404480d10242)) (q (w 0x4a002c001113e 0x442f580cd0162 0x32c03c8995001e 0xc44c889b00ee) (w 0x432d8897000a 0x4c45e840078016 0x2b400387f5030a 0x11c4508ca50fa6)))))) (q (q (q (q (w 0x225c2538891040a 0x225400280031132 0x21da003c00b0002 0x224463981110172) (w 0x32b459d87d31126 0x444b8899000e 0x1e00580050006 0x20b2006c06d0091)) (q (w 0x28c074801f031a 0x1c037865b01f2 0x1a0a007c00b000a 0x155c1db896b004a) (w 0x14003864b0b8a 0x2c46888c70bda 0x231427f84a7001e 0x1c002864d0056))) (q (q (w 0x4a410281a48023 0xac0028001016e 0x60058011000e 0x4ba009c15b000d) (w 0x25dc4ee8a050052 0x295c3ab87550eb2 0x4c40080dd0382 0x171400188ef11da)) (q (w 0x129c00880050c96 0x1f12009c00b0002 0x3cc02180ef0012 0x1c002864b0b8a) (w 0x4c2038001001e 0x3404040098022 0x1714004880901ba 0x3c00380050c96)))) (q (q (w 0x4c2038001094e 0x31427f40018022 0x1c01580050c9a 0x2456b80008013) (w 0x45a000c0110026 0x33cc3de80431b56 0x101c544876d14ca 0x238447187dd184e)) (q (w 0x1714008800f0002 0xac00280030c96 0x1c00a800b000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h20 h28 h36 h44 h46 h56 h58 h59 h64 h79 h92 h100 h106 h120 h122 h123 h127 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722927 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3953,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z849 1) 21),Z1712,Z2799⟩,⟨⟨(R Z270 u5 5),Z4056,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R Z507 u106 106),(R Z4157 u60 60),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1305,(R (R Z2273 u100 100) u106 106),Z3577⟩,⟨Z698,Z1538,(R u57 Z2490 57),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3995 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,(R u36 Z1774 36),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4077,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1129,(R u36 Z2022 36),Z3339⟩,⟨(R u79 Z543 79),(R (R Z1363 u28 28) u59 59),Z2370,Z3652⟩,⟨(R u79 Z757 79),Z1554,(R Z2592 u122 122),Z3876⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z970,(R u36 Z1834 36),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3433⟩,⟨Z570,(R u21 Z1467 21),Z2413,Z3713⟩,⟨Z790,(R u127 Z1597 127),(R Z2645 u123 123),Z3911⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,(R Z1039 u92 92),(R u37 Z1906 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z474,Z4133,Z474,Z474⟩,(R Z1232 u120 120),Z2198,Z3505⟩,⟨(R Z614 u92 92),Z1512,(R (R Z2457 u44 44) u46 46),Z3764⟩,⟨(R u79 Z811 79),Z1646,(R u37 (R u21 Z2720 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),(R u36 Z1727 36),Z2806⟩,⟨⟨Z288,(R Z4062 u60 60),Z288,Z288⟩,(R u21 Z1086 21),(R u101 Z1987 101),Z3318⟩,⟨Z515,(R Z1313 u58 58),(R u37 Z2290 37),Z3608⟩,⟨Z707,Z1542,Z2541,Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,Z1791,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z395,Z4084,Z395,Z395⟩,(R u21 Z1140 21),(R u36 Z2029 36),Z3353⟩,⟨Z547,(R Z1367 u59 59),(R Z2377 u106 106),Z3658⟩,⟨(R u79 Z764 79),Z1580,(R Z2615 u59 59),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z982,(R (R u36 Z1844 36) u44 44),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4117 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u56 Z1191 56),(R Z2112 u106 106),Z3439⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1484 85),(R u79 Z2417 79),Z3721⟩,⟨Z794,Z1608,(R u36 Z2650 36),Z3920⟩⟩,⟨⟨⟨Z152,Z4040,Z152,Z152⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z478,(R Z4138 u60 60),Z478,Z478⟩,(R u57 Z1245 57),Z2214,Z3522⟩,⟨Z618,Z1516,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3778⟩,⟨Z815,(R Z1656 u128 128),(R u101 (R u85 Z2746 85) 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z904 u20 20),Z1737,(R u127 Z2849 127)⟩,⟨⟨(R Z296 u69 69),(R Z4068 u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1997 101),Z3323⟩,⟨Z522,(R (R Z1336 u92 92) u122 122),(R u101 Z2311 101),Z3616⟩,⟨Z717,Z1546,(R Z2563 u58 58),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z953,(R Z1812 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z404,Z4088,Z404,Z404⟩,(R u85 Z1156 85),Z2052,Z3385⟩,⟨Z554,(R (R Z1390 u92 92) u123 123),Z2382,Z3665⟩,⟨(R u79 Z772 79),(R u79 Z1585 79),(R Z2620 u59 59),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4025 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,(R u101 Z1890 101),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z462,(R Z4122 u106 106),Z462,Z462⟩,Z1214,(R (R Z2142 u46 46) u58 58),Z3456⟩,⟨Z593,Z1496,(R u127 (R u79 Z2424 79) 127),Z3753⟩,⟨(R Z799 u15 15),(R Z1627 u28 28),Z2677,Z3924⟩⟩,⟨⟨⟨Z172,Z4044,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z484,Z4143,Z484,Z484⟩,(R u121 Z1268 121),(R Z2221 u123 123),Z3564⟩,⟨(R u79 Z648 79),Z1525,Z2474,Z3784⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),(R u56 Z2766 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3988,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,Z1765,(R u56 Z2862 56)⟩,⟨⟨Z333,Z4072,Z333,Z333⟩,(R u85 Z1110 85),Z2011,Z3331⟩,⟨(R Z534 u15 15),(R (R Z1340 u92 92) u122 122),Z2358,Z3620⟩,⟨Z721,Z1550,Z2580,Z3871⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z959 u20 20),(R u36 Z1825 36),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z417 1),Z4093,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),(R u57 Z2067 57),Z3417⟩,⟨Z558,Z1447,(R (R Z2408 u15 15) u63 63),Z3707⟩,⟨(R u79 Z776 79),(R u79 Z1591 79),Z2639,(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4029 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1031,(R u101 Z1896 101),(R Z3129 u63 63)⟩,⟨⟨Z470,Z4127,Z470,Z470⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z3491⟩,⟨Z604,Z1504,(R u127 (R u79 Z2428 79) 127),Z3760⟩,⟨(R u79 Z807 79),(R (R Z1631 u28 28) u64 64),(R (R Z2696 u100 100) u120 120),(R Z3929 u106 106)⟩⟩,⟨⟨⟨Z179,Z4051,Z179,Z179⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R Z3209 u122 122)⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,(R u121 Z1280 121),Z2259,Z3570⟩,⟨Z671,Z1532,(R Z2485 u128 128),Z3792⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2773,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3954,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1723 36),(R Z2800 u120 120)⟩,⟨⟨Z284,Z4057,Z284,Z284⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R Z509 u106 106),Z4158,(R Z509 u106 106),(R Z509 u106 106)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2275 u100 100) u106 106),Z3578⟩,⟨Z703,Z1539,Z2511,Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3996 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,Z927,(R u36 Z1775 36),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z349 u69 69),(R Z4081 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1130 21),(R u56 (R u36 Z2023 36) 56),Z3341⟩,⟨(R u79 Z544 79),(R (R Z1364 u28 28) u59 59),Z2371,Z3653⟩,⟨(R u79 Z761 79),Z1558,(R Z2593 u122 122),Z3877⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4017 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,Z971,(R (R u36 Z1839 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z441 65),(R Z4114 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),(R u121 Z2102 121),Z3434⟩,⟨Z576,(R u85 Z1475 85),(R u127 Z2414 127),Z3715⟩,⟨Z791,(R u127 (R u79 Z1598 79) 127),(R Z2646 u123 123),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z475,Z4134,Z475,Z475⟩,Z1235,Z2200,Z3517⟩,⟨(R Z615 u92 92),Z1513,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3774⟩,⟨(R u79 Z812 79),(R Z1653 u92 92),(R u101 (R u85 Z2736 85) 101),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3981 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u36 Z1728 36),(R u56 Z2812 56)⟩,⟨⟨Z290,Z4063,Z290,Z290⟩,(R u85 Z1103 85),(R u101 Z1988 101),Z3319⟩,⟨Z516,(R (R Z1314 u28 28) u58 58),(R u37 Z2296 37),Z3610⟩,⟨Z709,Z1543,Z2547,Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,Z1808,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u21 Z1142 21),(R u56 (R u36 Z2030 36) 56),Z3372⟩,⟨Z548,Z1381,(R Z2378 u106 106),Z3660⟩,⟨(R u79 Z765 79),(R u79 Z1582 79),(R Z2616 u59 59),Z3895⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4021 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z983,(R u37 Z1879 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z455,(R Z4118 u106 106),Z455,Z455⟩,(R u56 Z1197 56),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3445⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1487 85),(R u127 (R u79 Z2418 79) 127),Z3722⟩,⟨Z795,Z1609,(R u56 (R u36 Z2653 36) 56),Z3921⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4041,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,(R u57 Z1248 57),(R Z2217 u123 123),Z3524⟩,⟨(R (R Z644 u5 5) u15 15),Z1518,Z2462,Z3780⟩,⟨Z816,(R (R Z1657 u92 92) u128 128),Z2753,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3985,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z906 u20 20),Z1757,(R u127 Z2850 127)⟩,⟨⟨(R Z298 u69 69),Z4069,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1998 101),Z3325⟩,⟨Z528,(R (R Z1337 u92 92) u122 122),(R u101 Z2313 101),Z3617⟩,⟨Z718,Z1547,(R Z2565 u58 58),Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,(R Z1813 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z405,Z4089,Z405,Z405⟩,(R u85 Z1157 85),(R (R Z2058 u100 100) u120 120),Z3395⟩,⟨(R u79 Z555 79),(R (R Z1391 u92 92) u123 123),Z2383,Z3666⟩,⟨(R u79 Z773 79),(R u127 Z1586 127),Z2626,Z3901⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1019,(R u101 Z1891 101),Z3105⟩,⟨⟨Z463,Z4124,Z463,Z463⟩,Z1216,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3458⟩,⟨Z595,Z1500,(R u127 Z2425 127),Z3756⟩,⟨(R u79 Z804 79),(R (R Z1628 u28 28) u64 64),Z2682,Z3925⟩⟩,⟨⟨⟨Z173,(R Z4047 u60 60),Z173,Z173⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z486,(R Z4145 u60 60),Z486,Z486⟩,(R u121 Z1271 121),(R Z2222 u123 123),Z3566⟩,⟨Z651,Z1527,(R Z2482 u128 128),Z3786⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),(R u56 Z2767 56),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3990,Z35,Z35⟩,Z923,(R u36 Z1770 36),(R u56 Z2863 56)⟩,⟨⟨(R u79 Z334 79),Z4073,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1111 85),(R u36 Z2016 36),Z3333⟩,⟨(R u79 Z539 79),Z1341,Z2359,Z3635⟩,⟨Z723,Z1551,(R Z2588 u122 122),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4011 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z967,(R u36 Z1828 36),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z421 1),(R Z4097 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1167 85),(R u57 Z2070 57),Z3424⟩,⟨Z562,(R u21 Z1449 21),Z2409,Z3708⟩,⟨Z777,(R u127 Z1592 127),(R Z2641 u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4031 u20 20) u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1034,(R u101 Z1898 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,Z1225,(R (R Z2193 u44 44) u59 59),Z3495⟩,⟨Z606,Z1507,Z2435,Z3761⟩,⟨(R u79 Z808 79),(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3930⟩⟩,⟨⟨⟨Z181,Z4052,Z181,Z181⟩,Z1076,(R u101 Z1941 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z497,(R Z4151 u60 60),Z497,Z497⟩,Z1282,Z2268,Z3572⟩,⟨(R Z694 u46 46),Z1533,(R Z2486 u128 128),Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),Z2796,(R Z3950 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),(R Z2802 u120 120)⟩,⟨⟨Z285,Z4058,Z285,Z285⟩,(R u21 Z1083 21),(R u101 Z1985 101),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R Z510 u106 106),Z4159,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1311 u28 28) u58 58),Z2276,Z3579⟩,⟨Z704,Z1540,(R u121 Z2516 121),Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,Z928,Z1782,(R u56 Z2882 56)⟩,⟨⟨Z378,(R Z4082 u106 106),Z378,Z378⟩,(R u21 Z1131 21),(R u56 Z2025 56),Z3351⟩,⟨(R u79 Z545 79),(R (R Z1365 u28 28) u59 59),Z2375,Z3654⟩,⟨(R u79 Z762 79),(R (R Z1577 u15 15) u63 63),Z2594,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4018 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,(R (R u36 Z1842 36) u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z447 65),(R Z4115 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1180,(R u121 Z2106 121),Z3436⟩,⟨(R Z586 u28 28),(R u85 Z1481 85),(R u79 Z2415 79),Z3716⟩,⟨Z792,(R u127 (R u79 Z1599 79) 127),Z2647,Z3916⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4037,(R u36 Z148 36),(R u36 Z148 36)⟩,(R Z1041 u92 92),(R u37 Z1911 37),(R u121 Z3150 121)⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,(R u57 Z1239 57),Z2203,Z3519⟩,⟨(R Z616 u92 92),Z1514,(R (R Z2459 u46 46) u64 64),Z3775⟩,⟨(R u79 Z813 79),(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2742 85) 101),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,Z901,Z1729,(R u56 Z2813 56)⟩,⟨⟨Z291,Z4065,Z291,Z291⟩,(R u85 Z1104 85),(R u101 Z1995 101),Z3321⟩,⟨Z520,Z1320,(R u101 Z2304 101),Z3614⟩,⟨Z710,Z1544,Z2548,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4001,(R u65 Z63 65),(R u65 Z63 65)⟩,Z934,Z1809,(R u57 Z2923 57)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,(R u21 Z1144 21),(R u56 Z2031 56),Z3375⟩,⟨(R u79 Z550 79),Z1384,(R Z2380 u106 106),Z3661⟩,⟨(R u79 Z767 79),(R u127 Z1583 127),(R Z2618 u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4023 u20 20) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z459,(R Z4119 u106 106),Z459,Z459⟩,(R u56 Z1202 56),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3446⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1488 85),(R u127 Z2420 127),Z3724⟩,⟨Z796,Z1614,(R u56 (R u36 Z2659 36) 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4042,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z480,Z4141,Z480,Z480⟩,(R u57 Z1251 57),(R Z2219 u123 123),Z3525⟩,⟨(R u79 Z645 79),Z1519,Z2466,Z3782⟩,⟨Z817,(R (R Z1658 u92 92) u128 128),(R u56 Z2764 56),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3986,(R u65 Z31 65),(R u65 Z31 65)⟩,Z920,(R (R Z1760 u100 100) u106 106),(R u127 Z2852 127)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4070,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1108 85),(R u101 Z2000 101),Z3327⟩,⟨Z532,(R (R Z1338 u92 92) u122 122),(R u101 Z2320 101),Z3618⟩,⟨Z719,Z1548,(R Z2567 u58 58),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R Z1814 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,(R u85 Z1158 85),(R (R Z2060 u100 100) u120 120),Z3410⟩,⟨(R u79 Z556 79),(R (R Z1392 u92 92) u123 123),Z2387,Z3668⟩,⟨(R u79 Z774 79),(R u127 Z1588 127),Z2627,Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1022,(R u101 Z1894 101),(R u57 Z3111 57)⟩,⟨⟨Z466,Z4125,Z466,Z466⟩,Z1219,Z2170,Z3471⟩,⟨Z600,Z1501,(R u79 Z2426 79),Z3758⟩,⟨(R u79 Z805 79),(R (R Z1629 u28 28) u64 64),Z2688,Z3926⟩⟩,⟨⟨⟨Z175,Z4048,Z175,Z175⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z488,Z4146,Z488,Z488⟩,(R u121 Z1274 121),Z2255,Z3568⟩,⟨(R u79 Z656 79),Z1529,Z2483,Z3789⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),(R u56 Z2768 56),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3991,(R u1 Z36 1),(R u1 Z36 1)⟩,Z924,(R u36 Z1771 36),(R u56 Z2872 56)⟩,⟨⟨(R u79 Z335 79),Z4074,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1112 85),(R u56 (R u36 Z2017 36) 56),Z3335⟩,⟨Z541,Z1352,Z2365,Z3641⟩,⟨(R u79 Z751 79),Z1552,(R Z2589 u122 122),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4012 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,(R u36 Z1830 36),(R u121 Z2940 121)⟩,⟨⟨Z429,(R Z4098 u60 60),Z429,Z429⟩,(R u85 Z1168 85),(R u57 Z2074 57),Z3427⟩,⟨Z565,(R u21 Z1452 21),(R u127 Z2411 127),Z3710⟩,⟨Z788,(R u127 (R u79 Z1595 79) 127),(R Z2642 u123 123),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121)⟩,⟨⟨Z472,(R Z4130 u60 60),Z472,Z472⟩,(R Z1230 u120 120),(R (R Z2194 u44 44) u59 59),Z3500⟩,⟨(R Z612 u92 92),Z1510,Z2444,Z3762⟩,⟨(R u79 Z809 79),Z1634,(R u37 (R u21 Z2716 21) 37),Z3931⟩⟩,⟨⟨⟨Z184,(R Z4054 u106 106),Z184,Z184⟩,(R u21 Z1077 21),Z1958,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,Z1288,(R (R Z2270 u100 100) u106 106),Z3574⟩,⟨(R Z696 u46 46),Z1536,(R Z2487 u128 128),Z3825⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2797,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3958 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1726 36),(R Z2803 u120 120)⟩,⟨⟨Z287,Z4059,Z287,Z287⟩,(R u21 Z1085 21),(R u101 Z1986 101),Z3317⟩,⟨⟨Z512,(R Z4165 u60 60),Z512,Z512⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),Z3601⟩,⟨Z705,Z1541,Z2537,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3998,(R u1 Z44 1),(R u1 Z44 1)⟩,Z929,Z1785,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,(R u21 Z1133 21),(R u56 (R u36 Z2028 36) 56),Z3352⟩,⟨Z546,(R (R Z1366 u28 28) u59 59),(R Z2376 u106 106),Z3656⟩,⟨(R u79 Z763 79),(R (R Z1579 u15 15) u63 63),Z2604,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4019 u20 20),(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,(R (R u36 Z1843 36) u44 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z449 65),(R Z4116 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1182,(R u121 Z2109 121),Z3437⟩,⟨(R Z587 u44 44),(R u85 Z1482 85),(R u127 Z2416 127),Z3718⟩,⟨Z793,Z1606,(R u56 Z2648 56),Z3918⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4039 u106 106),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1050 21),(R u37 Z1915 37),Z3158⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,(R u57 Z1242 57),Z2205,Z3521⟩,⟨(R Z617 u92 92),Z1515,(R (R Z2460 u44 44) u64 64),Z3776⟩,⟨Z814,(R (R Z1655 u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1732,(R Z2832 u63 63)⟩,⟨⟨Z293,Z4066,Z293,Z293⟩,(R u85 Z1105 85),(R u101 Z1996 101),Z3322⟩,⟨Z521,Z1331,(R u101 Z2307 101),Z3615⟩,⟨Z715,Z1545,(R Z2562 u58 58),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,Z1811,(R u57 Z2924 57)⟩,⟨⟨Z403,Z4087,Z403,Z403⟩,(R u21 Z1145 21),Z2046,Z3378⟩,⟨(R u79 Z551 79),(R (R Z1389 u92 92) u123 123),(R Z2381 u106 106),Z3663⟩,⟨(R u79 Z771 79),Z1584,(R Z2619 u59 59),Z3899⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,(R u101 Z1889 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z460,(R (R Z4121 u60 60) u106 106),Z460,Z460⟩,Z1213,(R (R Z2141 u44 44) u58 58),Z3447⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1490 85),(R u79 Z2421 79),Z3752⟩,⟨Z797,Z1620,Z2675,Z3923⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4043,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1061 85),(R u101 Z1935 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z481,Z4142,Z481,Z481⟩,(R u121 Z1265 121),(R Z2220 u123 123),Z3563⟩,⟨(R u79 Z647 79),Z1520,Z2468,Z3783⟩,⟨Z818,Z1659,(R u56 Z2765 56),(R Z3943 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3987,(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,(R (R Z1762 u100 100) u106 106),(R Z2855 u120 120)⟩,⟨⟨(R u79 Z331 79),Z4071,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1109 85),Z2009,Z3328⟩,⟨(R Z533 u15 15),(R Z1339 u122 122),Z2325,Z3619⟩,⟨Z720,Z1549,Z2568,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z957 u20 20),(R u36 Z1822 36),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z408 1),Z4092,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),Z2064,Z3412⟩,⟨(R u79 Z557 79),(R Z1393 u123 123),(R (R Z2406 u15 15) u63 63),Z3670⟩,⟨(R u79 Z775 79),(R u127 (R u79 Z1589 79) 127),Z2630,Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,(R u101 Z1895 101),(R u57 Z3112 57)⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,Z1220,Z2188,Z3488⟩,⟨Z602,Z1503,(R u127 (R u79 Z2427 79) 127),Z3759⟩,⟨(R u79 Z806 79),(R Z1630 u64 64),(R (R Z2694 u100 100) u120 120),Z3927⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R u85 Z1069 85),(R u101 Z1939 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R u121 Z1277 121),Z2256,Z3569⟩,⟨(R Z669 u69 69),Z1530,(R Z2484 u128 128),Z3791⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2770,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z925,(R u36 Z1773 36),(R u56 Z2875 56)⟩,⟨⟨(R u79 Z343 79),(R Z4076 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1128,(R u56 Z2019 56),Z3337⟩,⟨Z542,Z1358,Z2369,Z3651⟩,⟨(R u79 Z756 79),Z1553,(R Z2591 u122 122),Z3875⟩⟩,⟨⟨⟨Z87,Z4013,Z87,Z87⟩,Z969,(R u36 Z1831 36),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u57 Z2076 57),Z3432⟩,⟨Z567,(R u21 Z1461 21),(R u79 Z2412 79),Z3712⟩,⟨Z789,(R u79 Z1596 79),(R Z2644 u123 123),Z3910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1037 u92 92),Z1905,(R u121 Z3138 121)⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,(R Z1231 u120 120),(R (R Z2195 u44 44) u59 59),Z3501⟩,⟨Z613,Z1511,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3763⟩,⟨(R u79 Z810 79),Z1635,(R u37 (R u21 Z2719 21) 37),Z3932⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4055,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z502,(R Z4156 u60 60),Z502,Z502⟩,Z1296,(R (R Z2271 u100 100) u106 106),Z3575⟩,⟨(R Z697 u46 46),Z1537,Z2488,Z3826⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),Z2798,Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
