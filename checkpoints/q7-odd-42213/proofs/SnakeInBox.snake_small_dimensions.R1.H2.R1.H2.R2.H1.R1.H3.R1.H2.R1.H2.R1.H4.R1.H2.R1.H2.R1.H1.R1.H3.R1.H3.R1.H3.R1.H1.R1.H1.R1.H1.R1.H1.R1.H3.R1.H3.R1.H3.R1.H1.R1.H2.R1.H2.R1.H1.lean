import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2722098 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362575931) (lf 69826572574799) (lf 57349)) (node (lf 1677893651) (lf 6912794631) (lf 2056379) (lf 1677893651)) (node (lf 4093812749) (lf 14430150867) (lf 3260715) (lf 4093812749)) (node (lf 4228243495) (lf 6913040483) (lf 4228243495) (lf 4228243495))) (node (node (lf 13221601413) (lf 69823350956091) (lf 1974385) (lf 13221601413)) (node (lf 99516071190675) (lf 57179973910536) (lf 69826438225983) (lf 99516071190675)) (node (lf 1351717) (lf 990910679573217428) (lf 3342691) (lf 1351717)) (node (lf 62126769446929) (lf 61029808136231) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 13355901063) (lf 35738289143840) (lf 811091) (lf 13355901063)) (node (lf 5838659603) (lf 15906480269) (lf 141304358969537) (lf 5838659603)) (node (lf 11745419399) (lf 9076798001593970114710) (lf 125356405981236) (lf 11745419399)) (node (lf 3959857203) (lf 7584161895) (lf 3959857203) (lf 3959857203))) (node (node (lf 112161729937549) (lf 5167947781) (lf 16712130791) (lf 112161729937549)) (node (lf 17593863929864) (lf 8781650092566125265038) (lf 3211529) (lf 17593863929864)) (node (lf 4094042157) (lf 14832853205) (lf 2031736) (lf 4094042157)) (node (lf 99517749035156) (lf 1117024664621465828) (lf 99517749035156) (lf 99517749035156)))) (node (node (node (lf 1204359) (lf 4362575917) (lf 13503584177088541343790) (lf 1204359)) (node (lf 5704425491) (lf 127008023109831) (lf 17248919773) (lf 5704425491)) (node (lf 14966841505) (lf 14430134419) (lf 3211569) (lf 14966841505)) (node (lf 7449600047) (lf 55531981545509) (lf 7449600047) (lf 7449600047))) (node (node (lf 7231862348606289805445) (lf 8523341871) (lf 508967238281003056) (lf 7231862348606289805445)) (node (lf 117108257235077) (lf 14631420108) (lf 69826371108926) (lf 117108257235077)) (node (lf 1315106069726666756) (lf 52232641470535) (lf 3342703) (lf 1315106069726666756)) (node (lf 16174686383) (lf 495453140528185382) (lf 16174686383) (lf 16174686383))) (node (node (lf 1677795335) (lf 141300197744817) (lf 2056439) (lf 1677795335)) (node (lf 118207768879251) (lf 6375989319) (lf 17248952513) (lf 118207768879251)) (node (lf 15637815461) (lf 136903762026649) (lf 125357211287616) (lf 15637815461)) (node (lf 12550840499) (lf 8121032805) (lf 12550840499) (lf 12550840499))) (node (node (lf 11745222791) (lf 46734412128261) (lf 16577781975) (lf 11745222791)) (node (lf 972865490711134356) (lf 7583965201) (lf 3195173) (lf 972865490711134356)) (node (lf 7315365933) (lf 69825364451415) (lf 139653278580836) (lf 7315365933)) (node (lf 4228177943) (lf 1639370194458083372) (lf 4228177943) (lf 4228177943)))) (node (node (node (lf 2483101701) (lf 12685107381) (lf 140203907735759) (lf 2483101701)) (node (lf 5704458261) (lf 117661570228358) (lf 140754267504860) (lf 5704458261)) (node (lf 2214797329) (lf 46734747664404) (lf 3211591) (lf 2214797329)) (node (lf 16040468655) (lf 486445941139210276) (lf 16040468655) (lf 16040468655))) (node (node (lf 4764803079) (lf 12953575599) (lf 9445818464107210014896) (lf 4764803079)) (node (lf 954846693886673028) (lf 3984911095072614285324) (lf 9445881521099733975230) (lf 954846693886673028)) (node (lf 15369412773) (lf 51682885648406) (lf 105562780467216) (lf 15369412773)) (node (lf 11879686289) (lf 9076843046387410583718) (lf 11879686289) (lf 11879686289))) (node (node (lf 9739988966106397196292) (lf 1153027620231151792) (lf 2056419) (lf 9739988966106397196292)) (node (lf 14429642899) (lf 7449731087) (lf 3187075) (lf 14429642899)) (node (lf 127554490237064) (lf 136354006204568) (lf 1736788) (lf 127554490237064)) (node (lf 29140480991253) (lf 15638257893) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 7674638247921714299016) (lf 125908377182341) (lf 140754200477912) (lf 7674638247921714299016)) (node (lf 12550627475) (lf 131955422757008) (lf 3162407) (lf 12550627475)) (node (lf 15906218149) (lf 140202699612375) (lf 139654083887216) (lf 15906218149)) (node (lf 4161060886) (lf 16175177901) (lf 4161060886) (lf 4161060886)))) (node (node (node (lf 4630814725) (lf 12685058221) (lf 140203773452463) (lf 4630814725)) (node (lf 3556941829) (lf 7047012361) (lf 140753327849660) (lf 3556941829)) (node (lf 10805780625) (lf 121510599237781) (lf 3293515) (lf 10805780625)) (node (lf 8781505959783715618958) (lf 1062975421309026468) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 4765048839) (lf 17114325167) (lf 9445818463007429755056) (lf 4765048839)) (node (lf 47830433718291) (lf 14832738501) (lf 17249067257) (lf 47830433718291)) (node (lf 1368103) (lf 8191327264458147414166) (lf 125354526933016) (lf 1368103)) (node (lf 12953460881) (lf 62129454243941) (lf 12953460881) (lf 12953460881))) (node (node (lf 10268778629) (lf 1153027620096835744) (lf 1859763) (lf 10268778629)) (node (lf 13745439023113) (lf 16040730831) (lf 3260675) (lf 13745439023113)) (node (lf 1433773) (lf 9224371956933029675162) (lf 131955757547606) (lf 1433773)) (node (lf 29140413874196) (lf 136905372803301) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 3025491222364862709779) (lf 5839118407) (lf 8523833435) (lf 3025491222364862709779)) (node (lf 2214764557) (lf 5704933395) (lf 3326247) (lf 2214764557)) (node (lf 1433647) (lf 14967038159) (lf 1433647) (lf 1433647)) (node (lf 12819341499) (lf 1957999) (lf 12819341499) (lf 12819341499))))) (node (node (node (node (lf 141838207991812) (lf 4094124085) (lf 69826572574767) (lf 141838207991812)) (node (lf 29138736029715) (lf 56630687948871) (lf 17114816731) (lf 29138736029715)) (node (lf 6241624085) (lf 14698586323) (lf 3309867) (lf 6241624085)) (node (lf 3154436111) (lf 194620404039779) (lf 3154436111) (lf 3154436111))) (node (node (lf 11074183301) (lf 4362592303) (lf 62129856716849) (lf 11074183301)) (node (lf 117108257235091) (lf 181425459019852) (lf 69827176546398) (lf 117108257235091)) (node (lf 55528894341157) (lf 972894631594852500) (lf 3342701) (lf 55528894341157)) (node (lf 11215908654132681342992) (lf 495453140528414790) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 13356032135) (lf 292768064666468384) (lf 811059) (lf 13356032135)) (node (lf 5838659591) (lf 1695823) (lf 141304358904001) (lf 5838659591)) (node (lf 15503581351) (lf 136903762043093) (lf 126455917625396) (lf 15503581351)) (node (lf 3557187603) (lf 8121032807) (lf 3557187603) (lf 3557187603))) (node (node (lf 112161729912964) (lf 6778691653) (lf 16712130775) (lf 112161729912964)) (node (lf 119307280507017) (lf 1712209) (lf 3162391) (lf 119307280507017)) (node (lf 7315267629) (lf 14832804045) (lf 2080894) (lf 7315267629)) (node (lf 846776247694688404) (lf 1941613) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 9798992004) (lf 4094074925) (lf 140203907735783) (lf 9798992004)) (node (lf 46732801122323) (lf 118211393151111) (lf 17248919741) (lf 46732801122323)) (node (lf 12819030159) (lf 1744981) (lf 3277119) (lf 12819030159)) (node (lf 4058562945784431820814) (lf 59930162274341) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 1105927) (lf 11732696719620923932718) (lf 508967238012370992) (lf 1105927)) (node (lf 117110136316053) (lf 6241787981) (lf 141304358756543) (lf 117110136316053)) (node (lf 12148121765) (lf 52232641470487) (lf 3252619) (lf 12148121765)) (node (lf 106114751783057) (lf 9076870068535266394310) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 1140924421) (lf 106115557105825) (lf 2023651) (lf 1140924421)) (node (lf 10268893319) (lf 7449731143) (lf 141303956250817) (lf 10268893319)) (node (lf 15637717129) (lf 136354006221012) (lf 126456722931776) (lf 15637717129)) (node (lf 12148170899) (lf 8121098345) (lf 12148170899) (lf 12148170899))) (node (node (lf 13892968591) (lf 11953940565911115702276) (lf 2039929) (lf 13892968591)) (node (lf 972861642219094152) (lf 131955422773452) (lf 3227941) (lf 972861642219094152)) (node (lf 11879686309) (lf 69825364418639) (lf 131956831289446) (lf 11879686309)) (node (lf 4161159206) (lf 16175177957) (lf 4161159206) (lf 4161159206)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 140203907735727) (lf 4630585349)) (node (lf 29138736029701) (lf 126457663250566) (lf 140754267504828) (lf 29138736029701)) (node (lf 4362346521) (lf 50583239688212) (lf 3342663) (lf 4362346521)) (node (lf 11745419407) (lf 1062977070778040516) (lf 11745419407) (lf 11745419407))) (node (node (lf 4764852231) (lf 140200686117039) (lf 8892402629997261095088) (lf 4764852231)) (node (lf 954862087049461892) (lf 14027432133) (lf 9445881521099197104318) (lf 954862087049461892)) (node (lf 15369281669) (lf 47834259308566) (lf 1179664) (lf 15369281669)) (node (lf 16174686381) (lf 9076870068535266164902) (lf 16174686381) (lf 16174686381))) (node (node (lf 9731907719) (lf 1153027620231151776) (lf 2056403) (lf 9731907719)) (node (lf 14429642887) (lf 4058707078566841466894) (lf 3195139) (lf 14429642887)) (node (lf 127555161342088) (lf 6376104027) (lf 136353669906516) (lf 127555161342088)) (node (lf 33538661720085) (lf 136905372803303) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 7674638256168252850316) (lf 116561924366468) (lf 136905708339416) (lf 7674638256168252850316)) (node (lf 14698373275) (lf 1728595) (lf 3211559) (lf 14698373275)) (node (lf 15906349229) (lf 14967070935) (lf 15906349229) (lf 15906349229)) (node (lf 1531963) (lf 15906676941) (lf 1531963) (lf 1531963)))) (node (node (node (lf 10000343173) (lf 864795044787683500) (lf 140203773255855) (lf 10000343173)) (node (lf 5704425477) (lf 57179973926980) (lf 2089087) (lf 5704425477)) (node (lf 12953329817) (lf 119311307415701) (lf 3342667) (lf 12953329817)) (node (lf 1450033) (lf 1062977070777794724) (lf 1450033) (lf 1450033))) (node (node (lf 10134560903) (lf 1581121) (lf 1007715) (lf 10134560903)) (node (lf 1677910023) (lf 15906480325) (lf 17249067249) (lf 1677910023)) (node (lf 6912598055) (lf 9076798002144061571222) (lf 126454038577176) (lf 6912598055)) (node (lf 16174817457) (lf 66527500755045) (lf 16174817457) (lf 16174817457))) (node (node (lf 10268844169) (lf 1613893) (lf 1728691) (lf 10268844169)) (node (lf 17593863946260) (lf 14966972615) (lf 3293443) (lf 17593863946260)) (node (lf 1532079) (lf 1810525) (lf 1867876) (lf 1532079)) (node (lf 32988905898004) (lf 16175145189) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 10134659219) (lf 5302181895) (lf 8523833403) (lf 10134659219)) (node (lf 4093911061) (lf 6107619411) (lf 3162411) (lf 4093911061)) (node (lf 3288719399) (lf 17114587351) (lf 3288719399) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 69826572574823) (lf 9224227824150620029082) (lf 9224227824150620029082))))) (node (node (node (node (lf 1106053) (lf 35738221977645) (lf 69826438291503) (lf 1106053)) (node (lf 46730922074131) (lf 56630687883271) (lf 17114816699) (lf 46730922074131)) (node (lf 10805797007) (lf 14295916691) (lf 3326251) (lf 10805797007)) (node (lf 7449468967) (lf 15504023779) (lf 7449468967) (lf 7449468967))) (node (node (lf 13221666949) (lf 8523358271) (lf 62129722499121) (lf 13221666949)) (node (lf 117110136283283) (lf 1695949) (lf 69827176546366) (lf 117110136283283)) (node (lf 55528894275589) (lf 990909030104334484) (lf 3211631) (lf 55528894275589)) (node (lf 12953460911) (lf 495453140528414758) (lf 12953460911) (lf 12953460911))) (node (node (lf 7305658333200028598407) (lf 35738289045536) (lf 679987) (lf 7305658333200028598407)) (node (lf 10256777027746147745798) (lf 5436465223) (lf 17249018097) (lf 10256777027746147745798)) (node (lf 15503515783) (lf 119311441764505) (lf 139650057355316) (lf 15503515783)) (node (lf 483379) (lf 66528037642341) (lf 483379) (lf 483379))) (node (node (lf 9731956871) (lf 5704818693) (lf 17114783975) (lf 9731956871)) (node (lf 119307280490633) (lf 7583965263) (lf 3277079) (lf 119307280490633)) (node (lf 4094009381) (lf 121510666338508) (lf 126459138850916) (lf 4094009381)) (node (lf 103366241058964) (lf 62129722662989) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 132507192058063) (lf 1089541)) (node (lf 1677893637) (lf 127007486173319) (lf 17248788669) (lf 1677893637)) (node (lf 999903581619536014) (lf 50583239802948) (lf 3350935) (lf 999903581619536014)) (node (lf 11879702695) (lf 486445941139456068) (lf 11879702695) (lf 11879702695))) (node (node (lf 1543577607) (lf 12953575611) (lf 508966138500743216) (lf 1543577607)) (node (lf 117110136283269) (lf 6241755205) (lf 9445881521099734106334) (lf 117110136283269)) (node (lf 15369347237) (lf 52232641372183) (lf 3187075) (lf 15369347237)) (node (lf 132504104607919) (lf 9076870068535266394278) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 1677795333) (lf 141300197728433) (lf 2023635) (lf 1677795333)) (node (lf 14429659287) (lf 5302181903) (lf 1157564758855909568) (lf 14429659287)) (node (lf 96768164659336) (lf 119311374647448) (lf 131954281152576) (lf 96768164659336)) (node (lf 12550824083) (lf 132506789404901) (lf 12550824083) (lf 12550824083))) (node (node (lf 2951623176328392572936) (lf 125908377247941) (lf 1153058410315186392) (lf 2951623176328392572936)) (node (lf 972865490711134344) (lf 114912791199888) (lf 3309861) (lf 972865490711134344)) (node (lf 12685025453) (lf 1576312102422495310) (lf 136354877866086) (lf 12685025453)) (node (lf 4161159190) (lf 132507057823917) (lf 4161159190) (lf 4161159190)))) (node (node (node (lf 2483200005) (lf 12953559221) (lf 132507191861423) (lf 2483200005)) (node (lf 46730922074117) (lf 4765294601) (lf 140754267373756) (lf 46730922074117)) (node (lf 4362346513) (lf 117112149942421) (lf 3195211) (lf 4362346513)) (node (lf 16040583343) (lf 1062977070778040484) (lf 16040583343) (lf 16040583343))) (node (node (lf 2617434119) (lf 17114341567) (lf 9445818464107209818288) (lf 2617434119)) (node (lf 1237015) (lf 14832771277) (lf 9445881518900173848766) (lf 1237015)) (node (lf 125906229502117) (lf 51682885550102) (lf 116558433779736) (lf 125906229502117)) (node (lf 106114751766673) (lf 9076870067985174806694) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 10268778631) (lf 9445602264933595480224) (lf 2056371) (lf 10268778631)) (node (lf 1253401) (lf 14027448519) (lf 3227907) (lf 1253401)) (node (lf 127555161325704) (lf 8255168603) (lf 139652204838996) (lf 127555161325704)) (node (lf 32988906012708) (lf 16175145191) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 7674638256168252833928) (lf 125358017388676) (lf 140754200363224) (lf 7674638256168252833928)) (node (lf 2214813717) (lf 5839167571) (lf 3227943) (lf 2214813717)) (node (lf 15906218125) (lf 17114587355) (lf 15906218125) (lf 15906218125)) (node (lf 4228358203) (lf 15906676909) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 1080995317645164718) (lf 11074084997)) (node (lf 5704687637) (lf 57179302821896) (lf 69827243663455) (lf 5704687637)) (node (lf 12953329809) (lf 121510330671253) (lf 3211615) (lf 12953329809)) (node (lf 62126769446959) (lf 1892455) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 11208302727) (lf 35738356162593) (lf 1007699) (lf 11208302727)) (node (lf 47830433718279) (lf 15906611405) (lf 17249067201) (lf 47830433718279)) (node (lf 6912532487) (lf 9076770979996205891734) (lf 131951596797976) (lf 6912532487)) (node (lf 1466419) (lf 7047274597) (lf 1466419) (lf 1466419))) (node (node (lf 95117487743109) (lf 5704884293) (lf 1126035161941164210) (lf 95117487743109)) (node (lf 13745371906056) (lf 16040714439) (lf 3326211) (lf 13745371906056)) (node (lf 12483674284) (lf 6241869909) (lf 1884262) (lf 12483674284)) (node (lf 103366241173668) (lf 16712016101) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 7748434236364146507923) (lf 6912925767) (lf 2089211) (lf 7748434236364146507923)) (node (lf 6241394709) (lf 5839151123) (lf 3195179) (lf 6241394709)) (node (lf 4228259887) (lf 17114587343) (lf 4228259887) (lf 4228259887)) (node (lf 1548349) (lf 62129856897103) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 4362575925) (lf 13503521126143398363182) (lf 1204357)) (node (lf 3556941843) (lf 12027736550504854511622) (lf 16846119099) (lf 3556941843)) (node (lf 12819112087) (lf 14698602707) (lf 3178801) (lf 12819112087)) (node (lf 4228243471) (lf 1876069) (lf 4228243471) (lf 4228243471))) (node (node (lf 13221798021) (lf 8523341883) (lf 508967238281003088) (lf 13221798021)) (node (lf 99516071190661) (lf 1794255) (lf 69827176415294) (lf 99516071190661)) (node (lf 1315079681447600132) (lf 1761367) (lf 3285391) (lf 1315079681447600132)) (node (lf 11879702673) (lf 468430992672604198) (lf 11879702673) (lf 11879702673))) (node (node (lf 1122313) (lf 35738154827808) (lf 67076786634802) (lf 1122313)) (node (lf 10268893331) (lf 6376005711) (lf 17249018049) (lf 10268893331)) (node (lf 126455515504774) (lf 136903762043033) (lf 1572928) (lf 126455515504774)) (node (lf 417811) (lf 7584161893) (lf 417811) (lf 417811))) (node (node (lf 11745239183) (lf 6778560517) (lf 17114783959) (lf 11745239183)) (node (lf 720660063086346376) (lf 7583965261) (lf 3178789) (lf 720660063086346376)) (node (lf 7315234853) (lf 1826911) (lf 131956697071716) (lf 7315234853)) (node (lf 3422871575) (lf 62129722662957) (lf 3422871575) (lf 3422871575)))) (node (node (node (lf 1409359877) (lf 12953559227) (lf 132507192058031) (lf 1409359877)) (node (lf 3556974613) (lf 127008023044231) (lf 15906611389) (lf 3556974613)) (node (lf 1318945) (lf 50583239802900) (lf 3178821) (lf 1318945)) (node (lf 12819243183) (lf 468429893160960036) (lf 12819243183) (lf 12819243183))) (node (node (lf 2617319431) (lf 140200686117051) (lf 132507192107185) (lf 2617319431)) (node (lf 810731505810817156) (lf 7315628109) (lf 9445881521099734106302) (lf 810731505810817156)) (node (lf 12148056197) (lf 51682885648454) (lf 3219847) (lf 12148056197)) (node (lf 12953460909) (lf 8781695141208057757862) (lf 12953460909) (lf 12953460909))) (node (node (lf 1677860873) (lf 869299194305052832) (lf 2023603) (lf 1677860873)) (node (lf 118207768879239) (lf 7449862223) (lf 3162371) (lf 118207768879239)) (node (lf 127555161342116) (lf 136354006220952) (lf 136352327729216) (lf 127555161342116)) (node (lf 1482805) (lf 136904835916005) (lf 1482805) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 117111747289221) (lf 140754200477928) (lf 6493974569610265067656)) (node (lf 972865490711117960) (lf 131955422773392) (lf 3326245) (lf 972865490711117960)) (node (lf 15906250925) (lf 1576329145188302926) (lf 139653412798566) (lf 15906250925)) (node (lf 3355754518) (lf 16175177933) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 4630683653) (lf 12953559213) (lf 140203773452495) (lf 4630683653)) (node (lf 46732801155093) (lf 5436399625) (lf 137454792966332) (lf 46732801155093)) (node (lf 35736342700049) (lf 121510599237829) (lf 3244363) (lf 35736342700049)) (node (lf 16040452239) (lf 1044961022799544484) (lf 16040452239) (lf 16040452239))) (node (node (lf 4764917767) (lf 17114325179) (lf 9445818464106941382832) (lf 4764917767)) (node (lf 1677910035) (lf 15906513101) (lf 9408965512754617893054) (lf 1677910035)) (node (lf 1026919682631049348) (lf 9076798002144061571270) (lf 1245208) (lf 1026919682631049348)) (node (lf 132504104607917) (lf 1908841) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 9731907717) (lf 1153027620231053472) (lf 1859795) (lf 9731907717)) (node (lf 18143619768341) (lf 14966989007) (lf 3252619) (lf 18143619768341)) (node (lf 163831125229612) (lf 14967087323) (lf 1753174) (lf 163831125229612)) (node (lf 32988906012692) (lf 16712016103) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 1204243) (lf 1630279) (lf 2056315) (lf 1204243)) (node (lf 4093911067) (lf 6107603027) (lf 3309863) (lf 4093911067)) (node (lf 8707709976289488437388) (lf 140202699579599) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4501284810151336230938) (lf 1080994217999302828) (lf 4501284810151336230938) (lf 4501284810151336230938)))) (node (node (node (lf 13221568645) (lf 4362592315) (lf 1144046262788145326) (lf 13221568645)) (node (lf 46732801122309) (lf 57179973926920) (lf 69827243532351) (lf 46732801122309)) (node (lf 106113677861009) (lf 990910679573217476) (lf 3318163) (lf 106113677861009)) (node (lf 62126769446957) (lf 56631493189671) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 13355786375) (lf 35738289143856) (lf 1007667) (lf 13355786375)) (node (lf 5838675991) (lf 14832738445) (lf 141304358969585) (lf 5838675991)) (node (lf 1324114368627269638) (lf 9076798002144061472918) (lf 1474612) (lf 1324114368627269638)) (node (lf 434227) (lf 66528037642343) (lf 434227) (lf 434227))) (node (node (lf 112159850864772) (lf 6778626117) (lf 17114800375) (lf 112159850864772)) (node (lf 17593863946248) (lf 16040714383) (lf 3350935) (lf 17593863946248)) (node (lf 3288703013) (lf 6241820749) (lf 1966192) (lf 3288703013)) (node (lf 103366241173652) (lf 16712081641) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 1220629) (lf 5839052807) (lf 2056411) (lf 1220629)) (node (lf 6241624097) (lf 6107586579) (lf 3244331) (lf 6241624097)) (node (lf 7449485359) (lf 1859683) (lf 7449485359) (lf 7449485359)) (node (lf 35738222026805) (lf 62129856897071) (lf 35738222026805) (lf 35738222026805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc22b9c27d065d 0x8cc0ae457585ea 0x10f4253422f845e 0x6fc04b81d68467) (w 0x119c1bb83368aef 0x134427381288af3 0xeb22bdc003099e 0x36a2bec44f08b2)) (q (w 0xfec252457f817e 0x4c409583f68b03 0x116c18a82bb03c6 0x113422984ac862b) (w 0x160e02780de88a7 0xcc22c2c43f03d9 0x6fc0f64587888a 0x162e23e84908b13))) (q (q (w 0xcea2c6c2f5061d 0x2a2c7c0cd08ce 0xcfa2c8c0c70196 0x75a19cc339089a) (w 0x164e103833f811e 0x12422cac4c70a8d 0x8c40ae45978892 0x46c0764599845a)) (q (w 0x16761c083a28b37 0x167e23e84bd0929 0x12522d0c52f0a29 0x8542cf45a388fa) (w 0x169e17a832e8b4b 0x151a236c4b908d9 0x11041c745a98b36 0x16b621e84a28b57)))) (q (q (q (w 0xbd418845af865e 0x16ce23e84928b63 0x156a2dac225094d 0x113c0ef45b78776) (w 0x16ee0d7815c8b73 0x7aa2dec1bf03b1 0x9620c1c1870306 0xf8c24b41878376)) (q (w 0x17061f584988b7f 0x14622e1c4550925 0x55c15185030a3e 0x2940e581de8b8b) (w 0xb3416885ae8b8f 0xb460dd8250859b 0x14122d7c2150929 0xc82282c15709be))) (q (q (w 0x110c1c745c98602 0x163e1bd858e8b97 0x11ba2e6c3fb0951 0xf8c24c45cf8972) (w 0x174e11282448ba3 0x55a2eac4450621 0x117c23845038a06 0x17660a281528baf)) (q (w 0x12522edc1bb04ad 0x8940f845dd8892 0x178611281ea8bbf 0x75a243c48708b9) (w 0x10fc2da45e3888a 0x179e23e84ac8bcb 0x13fc2f4c52b09a9 0x8640ae45eb8006))))) (q (q (q (q (w 0x17a428b45ed8422 0x75228bc2a30006 0x98c18645e9837e 0x17c61f983948bdf) (w 0x7aa2f9c44303d5 0xf1c14d45f5837e 0x137626f84dc8bef 0xe3226fc07f0625)) (q (w 0x17d22fcc30d0882 0x118423745fb844a 0x17fe13185488bfb 0x37a300c48502b9) (w 0x13540014603816a 0xc1c24344d589ae 0x135e0a1815c890f 0x55a302c0970b79))) (q (q (w 0x96c1cb45eb8bd6 0x13fc0ab46078242 0x17de13185f689ff 0x912304c0910625) (w 0x25c0ec460b8342 0x183e262846e8c1b 0xc42308c3f50729 0x10fc253461384b6)) (q (w 0x185e02680e08c2b 0x133e26884cf0005 0x93a268c0bf0665 0x11f42574619823a) (w 0x18760df81ee8c37 0xccc30fc44503dd 0x188e13883968c43 0x11ca310c0bf0c41)))) (q (q (q (w 0xd2423946258686 0x18a61a384728c4f 0x168615185a10a39 0xcca315c2f509a1) (w 0xadc218462d85ea 0x11041d142b7886e 0x5ac0ee462f8666 0x5ae0b7849308aa)) (q (w 0xc42318c3fb0945 0x107a319c2630b56 0x11041d3463585ba 0x18e621d83a28c6f) (w 0x6e076801b01d1 0x94c12c81b50b31 0x125422a81de8c77 0xc34188835b00fe))) (q (q (w 0x18de31b83328c7b 0x124a31fc27d0669 0x9f42ac464187d6 0x191613e83328c87) (w 0xc8a323c03f0761 0x11640ee46498156 0x193617482a08c97 0x1922327c45903c1)) (q (w 0xb0403146498602 0xb0626e800280c7 0x137617483fb0855 0x152a328c3fb0851) (w 0xba4216465384fa 0x9f41c083a68cab 0x2400280b08caf 0x85c107815c8cb3)))))) (q (q (q (q (q (w 0x19761c283aa8cb7 0x124432fc4510731 0x57411b84b08cc3 0x112425a46018c02) (w 0x118c31244b38966 0x18961a28648896b 0x5aa324c3bd0cad 0x47431d416b8432)) (q (w 0xb361b582cc8c77 0xa26ec3c109b9 0x134c00144db89b6 0xe26c800289a7) (w 0x55a26cc4fb02ad 0x14040ab44fb89fa 0x13f628a82a282af 0xa8a280c5190545))) (q (q (w 0x14841c142a38a36 0x138e29684e28707 0x1362278c52d09e1 0x14bc27444d98a5a) (w 0x134e29784d289d3 0x13f227dc52f09f5 0x14ac27544fd8a5e 0x13d629584f489d7)) (q (w 0x55a001c5270005 0x147c26d41578a4e 0x140628f850089b7 0x13e2277c50d09dd) (w 0x7042f544f98a1a 0x6cc10d450d8386 0x126424884390902 0x125228ac3db07d6)))) (q (q (q (w 0x6fc0eb451982e6 0xbf413f84d48a37 0x15a228fc331066a 0xf242b4452184c6) (w 0xeec1e2856a8a4f 0xf1612d838c8777 0x772295c3cb0ca9 0xbdc28b40238046)) (q (w 0x4841c7452d85f2 0x1fc22081e50a5f 0xfda32ac313061a 0xd0232bc2bd02e2) (w 0x17540eb466386ce 0x118c1a184708ccb 0x19a623e84b08ccf 0x6ae0da81ab02b9))) (q (q (w 0x125a0dac0b709a9 0xd9c256466b88aa 0x34403e466d87f2 0x71c0f6407d8612) (w 0x19a2338c0b70cdf 0xdc4154467388ce 0x19de22281ec8ceb 0x19ca33cc4810929)) (q (w 0x8d625e837b046a 0x125233dc209048d 0x20426d42bd857a 0xe041fd83a28cfb) (w 0x10fe21f81ea8cff 0x142a0dac0bb0369 0x55e0fa822b02ae 0x12da0fac21d04a9))))) (q (q (q (q (w 0x5fc252422b88ce 0x12f42d9425582fa 0x5ec21f82548a17 0x12ec2f3425582fa) (w 0x5f40bd81f0887f 0xe9e01b83a68d03 0x1a0e16482cf0745 0xe321d3c035074d)) (q (w 0xabc1c846858702 0x7f412042ad855a 0x1a261f184908d0f 0x1a2e13b83670671) (w 0x16ca346c47b0949 0x168a347c21907e2 0xf1419245a38976 0x1a4625d868e878b))) (q (q (w 0x7b2349c3010681 0x99c14e45e58bca 0xc8c15c82748d2b 0x1c05282758642) (w 0x1a5e2408492800f 0x19cc2f381950c01 0xfc424946998d1e 0x155234dc15d0bda)) (q (w 0xd0c190469d86f6 0x12e42d9469f8602 0x1a8e16a82ea8d43 0x6de0db81ad02b9) (w 0xd02347c68f045d 0xec2352c0b504ee 0x179222bc34108ae 0x8c0ef45e5844a)))) (q (q (q (w 0x1a9e0ca841c8047 0x1a82339c6730bce 0xc2400546a1857a 0xfbc1b1858a8613) (w 0x1ce03380728d53 0x1aae2098239095d 0x6d4356c13d03dd 0x1abe28184ff09b6)) (q (w 0x4fa358c167024d 0xfac24846b38186 0x1ade131829c8d6b 0x175a323c03d0c8d) (w 0xf8c1c644c18982 0x944217850a8baf 0x10be30d84130cb6 0x11c235cc4bd0c35))) (q (q (w 0xb6c14946bb898e 0xec07746bd8676 0x4d41ca46bf81d2 0xe141ca43ed87da) (w 0x1b0e1ec846e8d83 0x1b0a362c3010679 0x1a3c21746c7898a 0x18261318608885f)) (q (w 0x128a347c4c70ccd 0xb3416946c98802 0x1b1a166c40104f2 0xd92169c3eb0b2e) (w 0x98c1c74401854a 0x4740d5824e8b2f 0x1b2e027864c8357 0x1172366c2630621))))))) (q (q (q (q (q (q (w 0x9419046cf870a 0x2442bf431f863e 0x1b4e26385ae8da3 0x79236ac4130965) (w 0x102c25646d78262 0xd142c746d988ca 0x81c0eb458f8602 0x6fc36ec09d0db7)) (q (w 0x1b86234833c8dbf 0x12ca371c11b01d1 0x1b9e20886e586fa 0xcfa374c4eb0251) (w 0x6fc2c946eb837e 0x1bb6112823e8b27 0x94a377c04f01c1 0xb6c19e46f18236))) (q (q (w 0xd0c19d42db8676 0x8e4086433d88c6 0x46402d80e68de7 0x1bde11282408deb) (w 0xcea2bcc2890af1 0xfda020c3370082 0xd0c02046f98576 0xd0237dc4630602)) (q (w 0xfac1ca46fd81a6 0x12b435384b08dff 0x54a380c45f0d4f 0xa2c1a0470380aa) (w 0x1c162cc824e8517 0x1fc383c2070a35 0x1c2e08982408e13 0x10e2386c0cb01cd)))) (q (q (q (w 0xfac34b470f8376 0x1c460c784348d2f 0x7b2389c385072d 0x1c5e0df8715844a) (w 0xba42154719817e 0xf5c239471b8342 0x1c7e1ef84748e3b 0x9cc245802503c9)) (q (w 0x12d41cb83950be2 0xf7c30747218262 0x1c9616c84308e47 0x10c234cc4bb0d31) (w 0xd142e44727882a 0x12ec24845c98156 0x11c2394c47d07d6 0xd6c34444718972))) (q (q (w 0xf4c3074689871a 0x1cae05581e087a7 0x3ae00f802501d5 0x782396c35b092d) (w 0x7ea397c1310142 0xa3c18441fb81e2 0xc2623483390676 0x77219cc191083d)) (q (w 0x16ea19dc1310392 0x11941d5441f834a 0xabc1a982a28757 0x89c11485c48b77) (w 0x22c04f82c08e63 0xf0c1e5856a813f 0x2fc2c381ec8e67 0x5cc0fc815c8b0f))))) (q (q (q (q (w 0x75a0b9c4950922 0xd2c074450d8a1a 0x1ba637484fe8e6b 0x10760cb82df0839) (w 0x30c0f780390665 0x1ce608980da8e6f 0xcc239dc3670661 0x119430d45ad8b5a)) (q (w 0x12fc237473d8816 0xaec13944bf87be 0x1d061b386308e7f 0x1cae313844f0e55) (w 0xcea382c11b0e09 0x444070420d841a 0xeb416e82908e87 0x6ec1ea815285bb))) (q (q (w 0x1d1e10381d48e8b 0xbec3a4c479088d 0x3be02c80ee8e97 0xcf2013c02704e5) (w 0x12ec39e433d8602 0x11c622f84708e7b 0x19fa169c4c505a5 0x11f4350467f8772)) (q (w 0x19ce23386728d43 0x1c82166c36b0599 0x130c217472187ba 0xbc415282ee885f) (w 0xebc22583b285df 0xebe0e5872e85e3 0x1a82003c305000d 0xb9416643b38972)))) (q (q (q (w 0x1a662338698859b 0x76233ec08d0cf9 0xbd42f746a1824a 0x1d3605f85748e5f) (w 0x9a3a7c2bb0931 0xb4c1c983950572 0x2e4199402787d6 0xe9205cc27d05fa)) (q (w 0x5f60bf817d0be6 0xe040bfc27d0745 0x1d4605f80dc8be7 0x1d4e06780c90015) (w 0x2ce00480050165 0x1d5627e851d06dd 0x110412f83e50719 0x1d66163829e8eaf))) (q (q (w 0xc5c01482bf00c1 0xf2c1e485668053 0x4ac20f870480c3 0x2ac0ef81e50392) (w 0x12e42f342bf842a 0x5ec0c2842a8eb7 0x1b2621e86c882f7 0x7b40f580350189)) (q (w 0x11e41b484a2818b 0x16162c284a48947 0x13de26d84f7027d 0x3b23adc45f0eb5) (w 0xe042cb40ed80aa 0x1d7e1be82a88ebb 0x53a3a7c2b90e9d 0xbc200ec153003a)))))) (q (q (q (q (q (w 0x542bd476189ae 0xe423b1c1d503ae 0x98c1e4831103a6 0x9fc04f838283a7) (w 0x48c0ea409f84fa 0x51414783b08ecb 0x145a3b4c4690ecf 0x2b4192476b84ba)) (q (w 0x6fc05f81ec8edb 0x1bf614786fc8edf 0x3723b8c2910769 0x9dc1784773812e) (w 0x13c08880de8eeb 0x1de601282728eef 0x1dee0f7844509a1 0xcc23bec49f088d))) (q (q (w 0x119435c43318182 0x185630a81ea8d73 0x1dfe05f867709a1 0x5fa3c0c207047d) (w 0x1e0e1fd85810876 0x49a3c2c1210e8d 0x117c2e74787802a 0x15ce11985728b9f)) (q (w 0xa1614280c30c6d 0xa4a31bc44f03b9 0xffc2e247898086 0x9f41fd862e8f17) (w 0x98c2d8478d8782 0x18a623186288f1f 0x19fa3c8c12103b5 0x9dc33f479384fa)))) (q (q (q (w 0x1e5e05b80da8f2b 0x1ac61c786b10719 0x8fa332c2630cc9 0x58c2134799833e) (w 0x96c2d8479b8856 0xc4017877a8f3b 0x13ec2794031817e 0xb1c164829a8ef7)) (q (w 0x1dee3bd813e8f3f 0x7c231cc6390b01 0x10ec1d247a18272 0x18c61fd86310f47) (w 0x13523d2c0fd0a35 0x4f414247a78186 0x31400184e4850b 0x139613186548007))) (q (q (w 0x10aa2d5c2630b55 0x8fa3d4c2cf058e 0x12923d5c24501f6 0xa5406e47ad844a) (w 0x1ebe17a83110666 0xb023d8c1a10859 0x145a3d9c2a304fe 0x145a3dac26504f2)) (q (w 0x145e04d835d06be 0x1ede16282cb084d 0x1d223dcc25d0545 0x98c12e87b5013e) (w 0xe6204fc08b05ea 0x19402243f587ea 0xabe15783e88e93 0x14fa3dcc7b90619))))) (q (q (q (q (w 0x1ef62b187bb8b4a 0x19823dfc4bb0abd 0xfac2e081fd0f22 0x97413f87b48cc3) (w 0x1e46264854684bb 0x1ed62b184bd0a8d 0xcca03cc0c100f1 0x11441c947c18182)) (q (w 0x145e04485168f87 0xa82337c0c10cdd 0x3f412047c5801e 0x66c12747c78206) (w 0x1f2e11185028f93 0x151a3e6c7310ea9 0x145c18847bd8f7a 0x1cde0df87368f9f))) (q (q (w 0x8ba3e8c0910a79 0x1f4e1298259035e 0x95a3eac09d0a89 0x83c11787d7883e) (w 0x1f6625e87d3042e 0x1b52355c6ab0c01 0x1f6e2f686d58472 0x1a44355844f03be)) (q (w 0x8e40ae46ab88fa 0x1c4e1e887128fbb 0x7543b1815f047d 0x1f7e1cf813e8ec7) (w 0x1f8629b80970a7d 0x1f8e1ed83eb0735 0x1f96061827f0665 0x1bd43d481a10a65)))) (q (q (q (w 0x1aac2af47e78abe 0x1fa61c0838e8d57 0x17b422782390cd1 0x4c436b87eb83c2) (w 0x193c24583988fdb 0x156c09886d70fda 0x96c03f83670ac6 0xbd4397830f061a)) (q (w 0x12ce1fc84b28e5f 0xc3c04e872f0a7d 0x1f6c2d1472f85ea 0x18ac29b45a38976) (w 0xd4c1af87550592 0x1bcc2f6462b8e5e 0x125c005811900ca 0xf8c05080a70a66))) (q (q (w 0x1ea421387e70342 0x11f42af862d016a 0xb241b387bd0b46 0xd7c3aa82cf058e) (w 0x18ac397835306b6 0xb1e098871280cb 0x14fa164c25b0bfe 0x6cc0ae406580ca)) (q (w 0x2fc3d741b38352 0x14dc315c7e10bff 0x1f62316c065039e 0x1b742a386f38236) (w 0x194316872f837e 0x18b63ef844680cb 0x10d2032c0650ac5 0x8442f681b30826)))))))) (q (q (q (q (q (q (q (w 0xfbc2488493056a 0x1d3429b41b388fa 0x1fc39a474d80ca 0x11ac193830b0b1a) (w 0xb2432947af8236 0x1ebc17a830d065e 0x1692164c575016a 0x1d34164854706b6)) (q (w 0x1d7a164c53f00ca 0x1aac0d9865386ea 0x13fa0d9c7bf0abe 0x182c111821f0cf6) (w 0x43c29981b30342 0x5c39a86f509aa 0x30c187830d00fe 0xc2c2ba80b50182))) (q (q (w 0x1d3423582f5064e 0xb2629f80650592 0xbd413c825d0f9d 0x30c197825d86ba) (w 0xbd416485750182 0x8143b242c980ca 0xb24397874c8cf7 0x96c16385208593)) (q (w 0xcbc13e856f061a 0x145c164806505ea 0x15d4061832f04f2 0x15ba13cc06505ea) (w 0x96c13e8521058e 0x19417a8311065e 0x91213cc2790592 0x1f52355c223033a)))) (q (q (q (w 0xe5a397c2c904f2 0xf441c285bd0242 0x96c13e85210ade 0x1514197872f0622) (w 0xbd403282c904f2 0x9e60c0813e80cb 0x14da164c0910a6d 0x18b2290c2c90bfe)) (q (w 0x7b40f7849f0452 0x17fe023814c8a8b 0x79409785910e69 0x46c23583270616) (w 0x145c16087b88c5b 0x18b610a862c8a2f 0x154065834b0b51 0x11ac193830b0016))) (q (q (w 0x148431680a70142 0x148602a870c8697 0x145e04d80890a2d 0x16621a5c34b0a8d) (w 0x16a63788259035e 0x5321a5c34b0a7d 0xc32316c14100aa 0x13f4269826904ba)) (q (w 0x61401c813f09e6 0xccc2c281f10742 0x3c14e403985ea 0x1daa007c2650622) (w 0xb9c3e246f184ca 0x14a413484070622 0x13cc27c84fd09a6 0xb2c1d08185027e))))) (q (q (q (q (w 0x304254861508f2 0xcbc01b82250b6a 0xde032857505ea 0x9a604280950581) (w 0xc42197c15f048d 0xda401c43a18de2 0x194112866f06d6 0xaae155829a8073)) (q (w 0x542203c4030949 0xc42294c14507a2 0x19bc17a86f10a2e 0x30c1a58065044a) (w 0xd2c1b4836b0072 0xde1a5803700ca 0x1f0a01cc4030851 0xd2e35a83db07d6))) (q (q (w 0x1d9228bc1650251 0x16ec223838303a6 0x60424f822709f6 0x7bc0f684f309f2) (w 0xbd4196827d0a8a 0xa8a0e9c36b037e 0x30416086f10556 0x1cdc0e98333001e)) (q (w 0xdac1b4803705ea 0x1cdc12e400f80ca 0x15d406085a705ea 0x1bc2007c00f006e) (w 0xc34032836906d6 0x3c187808b0e6e 0x169a045c03705ea 0xc34187808b013e)))) (q (q (q (w 0xbd439b81bf001e 0xec2007c03700ca 0xeb201bc3d705ba 0xf5c2fe40658c6a) (w 0x27e09686108117 0x17ba096c40f0759 0x1fc3c741d386b6 0x90e112824284bb)) (q (w 0x10d2155c00f0ac1 0x17b424781a9082a 0xfac1ed839485bb 0x192c308815c8667) (w 0x5540c685ed0676 0x1fac0f2433b82a2 0x15743c9855e86d7 0x12e42eb84908707))) (q (q (w 0x158c131838103a6 0x78422a82f50aba 0xf7c1eb81d38706 0x54402a80368707) (w 0xe0c30781d30286 0x193c0f085ed089e 0x156c12e832703ca 0xe0e0c8870283a7)) (q (w 0x1056090875d0ab9 0xe3a21ac2ab03a6 0x98c193803706fe 0x90c08a8532806f) (w 0x1540a9819b034e 0x17b426b83d7006e 0x4ac09081fd0422 0x131c2a384b90ac6)))))) (q (q (q (q (q (w 0x15f201bc3d708de 0x57426b800b0706 0xdc0ef81c90396 0x10d41eb812f0256) (w 0x105201bc2ab03a6 0x74c01b82ab08c2 0xde2ad825d0556 0x794327848b0729)) (q (w 0x90e098833a83a7 0x16412ec0550015 0xebc1c1c2430677 0xaac01b83dd082b) (w 0x50c0d3814e806f 0x127e3f284f6886b 0x13e61ef84c508e9 0x14da2a2c4610e39))) (q (q (w 0x15142ae827d09a2 0xbd4193830b069a 0x1cfa01bc0370556 0x961cb8395004a) (w 0x7822bac3fb02fd 0x169e225844f004a 0x7940e4812b02b9 0x112423745b583be)) (q (w 0xe92224c4c70da6 0x14fa1d2c3ff0276 0x1a241864037806e 0x106e20d84b687ff) (w 0x11ba08bc1170b05 0x160e1ee81310b4e 0xe0e1d783db0705 0xd922ddc3850665)))) (q (q (q (w 0x192c012435786ae 0x117c25f45d78dae 0x124c1f88598897f 0x7441c745fd84a2) (w 0x3720e8c4470622 0xe3e05e80dd8092 0x12da307c0c309ed 0xe5a086c10d083a)) (q (w 0x6340a3441d8c26 0x18461ee8472831b 0x11ba309c18102ad 0x43c129463587ba) (w 0x7b42bf81fd043a 0x1a260df80bf0aee 0x8940df80b503d9 0x13a627484e08da7))) (q (q (w 0x1f5a378c21f0f95 0x16a410b820f0b32 0x1b7c01b470d8236 0xf44090841c8e3b) (w 0x76a20ec5bd070a 0x1b7c2ca472f8022 0x157239ac2ab006e 0x68426e473f8116)) (q (w 0x74423b83fe89bb 0x74617a82630702 0x14dc2a387350e19 0x25c39a868887ff) (w 0x177431a4689806e 0x15dc2a4835b03fa 0x25c34481d10b1a 0x157401b873507fe))))) (q (q (q (q (w 0x153204bc7350116 0x165423741d18782 0x14ea1ffc097076e 0x85c09b458d8e1a) (w 0xc9c185834c8b2b 0xedc38684c708ea 0x1b322eec4c7012e 0x43c2bf46898122)) (q (w 0xedc01381d08e6b 0x152c1de809683a3 0x1d361ff85dd08c2 0x152c3a681d10a91) (w 0xffc22584610bba 0xaac04bc0970616 0xaae04b856083a3 0x16621ffc74f04e5))) (q (q (w 0x106435c45dd842e 0xeb620c83ac8d73 0xe4a3a6c1310b75 0xccc1f5813307fe) (w 0x1c3429c43ff870a 0x1d3e1db830b07fe 0x1d3c29ec70d0a79 0xad416c82ec8e9f)) (q (w 0x96421c8431023e 0x15940dd83eb0b82 0xedc3a787330a76 0xa4208fc3cb0792) (w 0xfac16a85390e06 0x103c21b84310ec2 0x85c26b81bb0cb6 0x1634193853d041e)))) (q (q (q (w 0xedc1e583c9023e 0x157a08fc2ab03a2 0xaac08f84c90796 0xf0c007411f83a2) (w 0xec208fc11f0556 0x8bc35c406580ca 0x7d20e8c65b042e 0x145c2bb41f5821e)) (q (w 0x35431542178c0a 0x159c1df8564845f 0xb561ad86608523 0xffc218840f0cb5) (w 0x8be117811e85b3 0x175a0dbc697036d 0x43c36842ed8262 0xc2c1768567030e))) (q (q (w 0xedc1e483cb042a 0xbb403043b1801e 0x3c1db83b10992 0xc2c11782150556) (w 0x7f42bb411f823e 0xacc15c8514845f 0xccc1c9813304e6 0x15242a583eb070a)) (q (w 0xf2c1e483c30a9a 0x135c1d642ab876e 0xaaa159c46502ba 0x47c2a7800f0616) (w 0xf2400742ab812e 0x25c08f854f075b 0xe141e1854a8763 0x15241f58131072a))))))) (q (q (q (q (q (q (w 0x153c00783b70762 0xaae1558097023e 0xaac1d8c3cb0a99 0x25c08f854f001e) (w 0x153c00783b10f22 0x57204bc097023e 0x8dc0ae411f87e2 0xfc40b684308557)) (q (w 0xec611b87dc82db 0x86a1ffc3cd0d81 0x99426d41f983f2 0x103e1fe878a8437) (w 0x1ac03481970ee1 0x65e1e3875680d7 0x1942218c37b0d31 0x11a422b43bf877e))) (q (q (w 0x1e60e38078886f 0x9a21cc11b0b51 0x64c035402787b2 0xa618c802880d7) (w 0x1a320bec13b02f9 0xef42f94193844e 0x1e617e807887b3 0x9a1e9c46107a5)) (q (w 0x47a013c6c70896 0x47e24a84990902 0x158a199c1310665 0xedc38e44578b9e) (w 0xc2c013855a89af 0x1572013c78f0abe 0xf042ad853f083a 0x1c743c782f5004e)))) (q (q (q (w 0x3941a64027812e 0x160c2d381d308e6 0x156a0e9c2430262 0xc2c19381d30f1e) (w 0x9e013809709ae 0xd6c12d87c3092d 0x5a60b48428883b 0x16ca013c0270ac1)) (q (w 0x8e420d42bd857a 0x2742a1441b86fa 0x11b622f846c88e7 0x9e29f809d004d) (w 0x1cfc2ad83bd006d 0xc9c0e981cf098a 0xf1c01b45158616 0x74c28a855f0ab6))) (q (q (w 0x9c0e7830b064e 0x16d2013c09709ae 0x9c2b040378bda 0x16c420e830e804f) (w 0x9c00783b705ea 0x16c430381da83a7 0x3c1db809d040e 0x135e293800e883b)) (q (w 0x9a079c0f306b1 0x16dc2ae4515875a 0x9c1d6855a8a2f 0x145436f8540875b) (w 0x107404b4515812e 0x145429f8027070a 0x76c09087e2812f 0x74c18881fd04b6))))) (q (q (q (q (w 0x150a0e9c3eb05ea 0xf0c23942f58786 0x1454013800f03a6 0x3c04b82f5012e) (w 0xf242ad41d3804e 0x96c16485b085eb 0xeb41c181310fc6 0x19e40ae41d383a6)) (q (w 0xeec148441d8bda 0x3c04b87328523 0xb1a04bc02703a6 0xeee1d680970f3a) (w 0x3c1e581d30fa1 0xedc20a83bb004e 0x25c1d68027001e 0x9c0e9800f0e66))) (q (q (w 0x25e0e8859e804f 0x74623e85190b15 0xe620e9c4bb0ac5 0x4da1ccc3f304da) (w 0x4de0a7801d02e2 0x5c61b083630551 0x22a1d6c2e7084d 0x4cc311408b898e)) (q (w 0x8242814133870a 0xb9c15842098402 0xeb2158c3e504be 0xeb625182a307ca) (w 0xeee101820b0a05 0x49435082670b95 0x99e20183ac824b 0x16141fc87750efd)))) (q (q (q (w 0xeb605f87a1017e 0x13427b80f700f1 0x36c28d81810092 0x6fc3b781ef0ea2) (w 0xe7429f8079817e 0x81419781da81ef 0x23c07b85368303 0xcbe173842a81ef)) (q (w 0xc82136c26d0551 0x97c3d94321869e 0x7c212fc2a1053e 0x1dfc2c38329093e) (w 0x3dc29f434f817e 0x19c11c819881ef 0x67427b43f3834e 0x1bb42fd84038186))) (q (q (w 0x95409f44158e2e 0x89426984f30f56 0x3dc29b413f8bf6 0xcc617e833088e7) (w 0xa341da82df0089 0x28c054800a808b 0xa3626d83ba8153 0x81c28d80990829)) (q (w 0x157c1ce87170182 0x99c27b42df8ac6 0x14a42ad86a10582 0x6fc1ce85f50cde) (w 0x1cc2133c1210056 0xb061b484a1065e 0x136c35085290ab5 0xeec0cd82c10662)))))) (q (q (q (q (q (w 0x99c10e8229049e 0x6fc07283cb059a 0x5940fe802b0236 0x1fc2de81210a36) (w 0x46c05480cb01da 0x96c18283248153 0x16417482a10016 0x1bd40738533008e)) (q (w 0x1c12065c3cb0236 0x17c216819b02ee 0x164174864d0716 0x1224299855b008e) (w 0x1c3437a871301ce 0x146c2de81fd0242 0xa3202fc3cb0236 0x1b414f80330306))) (q (q (w 0x39c299804705d2 0x3ec08081bf0dea 0x97a019c0870132 0xba432683890e96) (w 0x39c299855b008e 0x75409086f50e26 0x17c04c80870066 0x6fc0658363062e)) (q (w 0xb341e580a90236 0x12042df852a8067 0x66c0dc841f0a66 0xb04250816880bf) (w 0xcd413f84f680db 0x1f2403640cb8662 0x17a036c21d03fa 0x17e386814d049a)))) (q (q (q (w 0x6bc02f81b90051 0x1b40ea8121029a 0x8a409c800d0196 0x38c0f681ef0016) (w 0xb3401980b5018e 0x46c0df839d0796 0xa405486e28053 0x3bc00540338abe)) (q (w 0x46c0148033018e 0x14842af85470152 0xb7c2a3811b0152 0x14fc2b085630abe) (w 0x5409f402988e6 0x81c0df851b03aa 0x89438b866f0186 0x26426d4033873a))) (q (q (w 0x1c342a3405f810e 0x11cc019806d8f22 0xce29f80290ac6 0x11cc01983490a89) (w 0x17e02f83ba8067 0x2a601380330aa1 0x184a065c20b02ad 0x772071c1ef0416)) (q (w 0x166422a80e58256 0x8540dd82d10bfa 0x11f411c817281df 0x742ca849281f7) (w 0xe4a00ec137029e 0x4061f582d3062e 0x1ad41a5847f04d9 0x4fe1c7850c826f))))) (q (q (q (q (w 0x47a0abc37d0da9 0x7d406d411f8cb6 0xf120bbc0bf0ede 0x157415483810606) (w 0x1c2407d873d0dce 0xbd42c583e30d52 0x7d62a3855b0a7e 0x7d4126c0ab0365)) (q (w 0x10241ec41f58842 0x4f409d84d30a4a 0x87436c85f50aba 0x26404386e706fa) (w 0xb0c23e84210a36 0x151c29f82070ac6 0x7d41b082a9049a 0x158c354855b0842))) (q (q (w 0x7f419f853683eb 0x14fc0df847d092a 0xbcc39d8452849b 0xc9c06d807f0642) (w 0x10742098113017e 0x151c29b81d1049a 0x14fc047857e83a3 0xda126c5470226)) (q (w 0x44c06d807f02ae 0x5c409b425f817e 0x6ec393865a826f 0x48c092813e84cf) (w 0x1bac29b412383b6 0x167c0fe870d024b 0x4fe2a385630f7a 0x2fc3b780e303ad)))) (q (q (q (w 0x6fc3868537011e 0x87425940e38a8e 0xa3605f877f0c5e 0x2ba160c44d0649) (w 0xd9c19a42c380f6 0x186a146c0bf051a 0xe3407d825b0582 0xaaa07dc3e3091e)) (q (w 0x36a0abc6e702ae 0xd8415442ab811a 0x8fc10e86e48583 0x9040cf86f0859b) (w 0xa0c2ce42d1848e 0xc0c079428387fa 0xb4e07f87a481e7 0xb7e16886ab0411))) (q (q (w 0x132438743038a02 0x81c04c851a860b 0x30606087a6862f 0x187a190c20905a1) (w 0x1f02197c7e5005e 0x14427084d305fa 0xa1414d829f0026 0x1324077401384fa)) (q (w 0x110419483a281df 0xcc60df874685fb 0xb7420882d70bcd 0x1ca432081710896) (w 0xb5e25d847d0666 0x1b6410e83670b0d 0xb7623e84bb0e7a 0x8440e4831508b9))))))))) (q (q (q (q (q (q (q (q (w 0x84623e84650566 0x15ea18ac3c30add 0x6040ed81c3017a 0x81c04781d701b6) (w 0x2f439780e0817b 0x1dfa05ec207011e 0x16ca06dc27d044a 0x740d7824b07ee)) (q (w 0x4fc23e87d906c6 0x1e4c09c87b50ac6 0x151c23583e10c92 0xafc036855f0ab6) (w 0x5da00ec5470a6e 0x614047812303fa 0x14fc1c0817f0c92 0x156c2a381bb01de))) (q (q (w 0x3be3c8801d0a2e 0x19fc3da828d0ac5 0x48e2ad855f04fa 0x126c04780cb0a35) (w 0x48c00e40cb8ede 0x111a00ec0ef0522 0xf642b9849d0656 0x19dc32240ef8702)) (q (w 0x48c0f380ee8247 0x7d4077c2250c92 0x74a09fc55b0476 0x3be09f855b01de) (w 0x11f424880fb0929 0x684211801281f7 0x5c410382cc8027 0x16ca09fc70901f6)))) (q (q (q (w 0x5c41fb82cd03fa 0xdc0ac80fb06c6 0x4c09f853f0156 0x157c1c083d907f2) (w 0x145c2ad853701de 0xcb42c240fb803a 0xfec33f82250952 0x3bc2af80fb0ac6)) (q (w 0x3ee2ad801d0a6e 0x141417d81970545 0x1e040f4821f0c8a 0xa0c1ec86490026) (w 0x19ec1c0855f074a 0x14dc077855b037e 0xbec0cb8754827f 0x5660f4863f0c8a))) (q (q (w 0x2d408a86f50a65 0x4c0ac8123048a 0xa0c29b83d90c92 0x157c09f853f0156) (w 0x3bc266849b0ab6 0x3ec235823b0a6e 0x1ab2009c01d0a2e 0x1bc427f84db0182)) (q (w 0xcb41d140ef843e 0x161425284a90876 0xefa07dc3fb044a 0x97c126412382be) (w 0x74c2b181d102e2 0x4fe06a823b08d6 0x56600e801301b6 0xc820afc04d0d29))))) (q (q (q (q (w 0x5de08987390cfa 0xe041d280bf050a 0xa4400e80130abe 0x2f2009c55b02b2) (w 0x99c285401d8226 0xf6c2a38563026e 0x4da05ec1d307d6 0x5660e985630dce)) (q (w 0x16cc208816d03f1 0x8ec2b1813702b2 0xf6c1f581d3017a 0x1ed407140bd839e) (w 0xb9c135829c81c7 0x10b408a805104fa 0x59c270850f05a2 0x134c26784db033e))) (q (q (w 0x146c0ea808701de 0x88c1c38207062e 0x3be0138285037e 0x19bc14282070ec5) (w 0x3bc0acc387037e 0x4c07180bd0abe 0x2f600980bd0e66 0x38e31781e90751)) (q (w 0x1c34264855f07f6 0x13243c1855e81df 0x14dc13e80ef0e1a 0x562077c0bd0a8e) (w 0x3bc05e8013044a 0x2c0c8862c817b 0xc941ba8271096e 0x8e420d81710552)))) (q (q (q (w 0x3bc07d856281df 0xdc227845508b6 0x193c1cc854703c2 0x4c415f80ab0abe) (w 0x14dc29f83af0706 0x2f600983c3017a 0x6ec1828725026d 0x151c1ed83eb0f22)) (q (w 0xe7c194877c81df 0x158c1fd80e30b5a 0x6fc0f7813b0196 0x3bc2af80bf0ede) (w 0x1d4409c85fe8197 0x1b5c03f827d0c42 0x4c41068215083e 0x32e2a380cb0a7e))) (q (q (w 0x7606583870039 0xa14310813b02ed 0xb5c2af827d017e 0x7600e853f0196) (w 0x32c00e80db0ac5 0x4e00980bd0786 0x134c130804d0539 0xb3c1b787550a3a)) (q (w 0x1344317833505f6 0x2e413e80bf050a 0x4e009855c803b 0x2e62a386f30ac5) (w 0xafc05c849b0051 0x4c235853700da 0x6f407240298a8e 0x2e610e859903da)))))) (q (q (q (q (q (w 0x14ca05ec1b90c31 0x2fc05c80bd0eee 0xa406a80f7042a 0x902014c0130a8e) (w 0x147a05cc2210402 0x19a427f83670182 0x2f610e821f0446 0x17d411f840303d9)) (q (w 0xe740fa855f017a 0x158c23284730476 0xa40df867b0026 0x1f3205ec55b0a7e) (w 0x147c39b87a905f6 0x13fc26d82b10182 0x88c37882d301f2 0xc5c11f8247043e))) (q (q (w 0x146c04381bf0cf6 0x1d642e240c1840e 0x7bc17d8197005e 0x30c39b827f0a3e) (w 0xb4410f84db09fe 0x30e0df867b0482 0x8f42fa860f03d9 0x1efc060819d0186)) (q (w 0x156c009839d017a 0x21c18b81bf0ac6 0x14fc01482070a36 0x2f424d80a8817b) (w 0x5240cc40a98026 0x77c22c857d00d6 0x9140fe821d03ca 0x14ca035c143048e)))) (q (q (q (w 0x14ca05ec11507e6 0x66c0d0819900ce 0x2f40d9823900d6 0x2ac01b81430832) (w 0x19e0098465064e 0x37c355803102ed 0x44c09f80bf0abe 0x2a401480670a6e)) (q (w 0x1acc0f640318ac6 0x13fc0de84f50bc2 0x9140fe816103be 0x19e11280b90482) (w 0x534063812f0015 0x14cc02d86f5034e 0x19c08781150a42 0x2ac01b81790286))) (q (q (w 0xd3a033c013073a 0x15fc122808d04aa 0x19bc03385370226 0xc4009839d044a) (w 0xeb2018c0a90052 0xf240184067844a 0x185c26d40318ab6 0x3cc154406b8cfa)) (q (w 0x180425b8489082e 0xe141cc83950ca6 0x8dc0ad846508fa 0xc400981bf0f0a) (w 0x27c29f80330566 0x4c018838507a2 0xebc12e82428067 0x8440338562811b))))) (q (q (q (q (w 0xb1c1ca808d0a6e 0xa4019874d0262 0xe141e88133013e 0xbf2009c0130062) (w 0xd9c3ad864507f2 0x11c2014c0bf066a 0xd9c2544031868e 0x19e206865c8067)) (q (w 0x1352046c5e3061d 0xef434240938126 0x1a9414f40a984c6 0x27428d40b981be) (w 0x105c14483aa817b 0x125c23e84cc8183 0x83c0fd40c38932 0x1a0412240c78902))) (q (q (w 0x71401785ea8197 0x7b40f882ab01be 0xfa2071c6710196 0xcd2077c5050a46) (w 0x14ca079c62f0cda 0x23c39c40f785d2 0x9c009855081f3 0x107c10683e081f7)) (q (w 0x4de0a681510376 0x12da09fc3c70e35 0x16841b6415988fa 0x4f414083a882b7) (w 0x5fe17c830e82db 0x68a0c0c79f0b89 0xe320c8c4fb0a12 0x67e220835b0ba2)))) (q (q (q (w 0x68617382e502b5 0x216042809509b5 0x25636e809d0ba9 0xc820d7c5ab0619) (w 0x70e05b81b380d6 0x19a0e8c0530bb1 0x34c00540678512 0x20c04941d381a2)) (q (w 0x12405d80de8127 0xc3c12d82d483b7 0xdcc13641e78622 0x7e60e9830883eb) (w 0x1c7a002c005015d 0x196c0db40af8996 0x11a403341ad835a 0x6de26186d880cf))) (q (q (w 0x6b2100c3fb0c71 0x9dc1d141ad8992 0x83e1798441066e 0x10441bb8467087d) (w 0x19e1e680668423 0x47a110c28f0dc1 0x1ec005411f8992 0x88203dc6fb067a)) (q (w 0x3c403e422181a6 0x16004800480fb 0x1a9a004c1610489 0x12ec35440f18906) (w 0x5cc0ca85e6846f 0x1a7a0b9c47d0962 0xc041a1831f00f6 0x65625d817280f7))))))) (q (q (q (q (q (q (w 0x166a11ec0d30515 0x4d41fa423f819a 0x90e1368392826b 0x902125c08f0e85) (w 0x9e40f740d781ae 0xbe436641ed83da 0x139c27684cf010a 0x56a042c049009a)) (q (w 0x1f2126c7a905ce 0x84c072407d839a 0x84e08d852081cb 0x1ada063c22d018d) (w 0xf042ba425d8792 0x6be13181ae84bf 0x11ba065c2230195 0x2a130c3df0996))) (q (q (w 0x197c3204267819e 0xd32135c4c907d6 0xb4197427981aa 0x9fe33e8796805b) (w 0xa8428982c5050d 0x36606c8269053a 0x13404284410d61 0x18a042c0e10d9a)) (q (w 0x44c042406382ea 0x51e01e8146810b 0x3720bac04d0541 0xa9c07840dd8176) (w 0x10ac0b1819081e3 0x85429f4163884e 0x836106853e8323 0x9a61c283cd07d9)))) (q (q (q (w 0x11ec0e2822703ed 0x8cc3648730838b 0x3c61b880f083ef 0x101409d817d0315) (w 0x62a0bec2290306 0x195c0f2418b84aa 0x85610a850b0b4a 0x155a113c69b0a7d)) (q (w 0x9c2ab428181f6 0x1184390846e8507 0x78a142c3cf070a 0x14da145c1cb014a) (w 0x15441eb84610c4e 0xf1c272428d8506 0xf5c31485368523 0xa0c2a8428d851a))) (q (q (w 0x99e1338308853f 0x32613380c90611 0x14fa133c0a30015 0x99c07442b18caa) (w 0x46c06682210036 0x77c29f42218602 0x99e25c817283bf 0x9e62a282790519)) (q (w 0x37a142c53f050a 0xa3405d80490226 0xbcc33184a68567 0x2d406c86cd087a) (w 0x98c193839d0bbe 0x36613b8225078e 0x89405a8033086d 0xbc41fc85cf0ac6))))) (q (q (q (q (w 0x19da019c3d704ee 0xb2418842bf844a 0x36409c8033057e 0xa3413180d508c2) (w 0xacc1eb85cf0ac6 0xdfc29740338abe 0x3660a2876902a2 0xb9c172852d0d11)) (q (w 0xa742fb815f0092 0xa342af83c70066 0x156c2a882630a8e 0xce13c83d3050a) (w 0x57e20b83770bcd 0x19213cc3d30abd 0x294325800b028a 0x10d401b85ed015a))) (q (q (w 0x1ce403f803680cb 0x1a1c2e34037834e 0x4bc01b81d10016 0x89408b853300ca) (w 0x44c1eb85cf0ac6 0x2fc2a3853f08c2 0x151401983430aae 0x22c13c8421051a)) (q (w 0xde2c985468067 0xce019828d0116 0xaa2032c171012d 0x10c429f408b86e6) (w 0x111c17f84d4812f 0x74606686e2822f 0x12ba011c0230a7d 0x14fa13cc4130e22)))) (q (q (q (w 0xf4417641cb8396 0x4ae095853e850b 0x14fa0eec1dd0a7d 0x2ac29f41e183c2) (w 0x78e0f1853e8157 0x14fa0f2c1e50a7d 0x29429f40a18142 0x29e053853e814b)) (q (w 0x14fa056c0ad0a7d 0x72429f412f825e 0x4c6098853e8393 0x14fa10cc2190a7d) (w 0x18f429f428d8c4a 0x5ae0b5853e853b 0x14fa159c5ed0a7d 0x1a4429f42bf8c96))) (q (q (w 0x1e003853e858f 0x14fa166c42f0a7d 0x172429f42d38b5e 0xb5e2dc853e85ab) (w 0x2ca176c72b0a7d 0x1db429f40b3839e 0xbce31b853e85e3 0x14fa17dc1cf0fc1)) (q (w 0x112429f42fd8b46 0xc161b5853e85ff 0x14fa072c0e50a7d 0x73c1614137826e) (w 0xc262e3853e8587 0x14fa002c1cf0009 0xa2c29f4135826a 0x9a6134853e839f)))))) (q (q (q (q (q (w 0x14fa10ac2150a7d 0xa1429f428b8522 0x954104870a850b 0xa4608982250ba6) (w 0x56a059c0b30d7d 0x13c12542cf859e 0x56623281588497 0xc5e24281c908b9)) (q (w 0x1c32192c4670d25 0xdc42564329898e 0x78a195c4670906 0x9ac15c84550ef2) (w 0x64426485c10c82 0xae622781e084d7 0x13242ed85dd030d 0x6140c485f4830f))) (q (q (w 0x6260e581de830b 0x99a196c1850949 0x1ac148426788be 0x6440ef42918226) (w 0x260048240865f 0x27436e844503cd 0x17d401a858883cf 0x236103808c806b)) (q (w 0x83a199c4df03c5 0x83e1fd843d0e82 0x1fa219ac07f03c5 0xa1c12e43378242) (w 0x144435880010022 0xbdc15184fd09de 0x972000c4410b2e 0x99a12ec2a1058a)))) (q (q (q (w 0x12e407886730802 0x212078c4630066 0x27429a40858122 0x4bc0f24091811e) (w 0xac40cf829c84cf 0x19c4148419f84c6 0xa1e112811303b6 0x3e2042c2630109)) (q (w 0x8a419640f9817e 0xfec3d185808523 0x2dc05d84ce853b 0x1dcc01781ec816f) (w 0x139c27880b70c3a 0xd92017c1bf042e 0x160205bc2a5054e 0xba43d841ed88ee))) (q (q (w 0x2ac1a281d0842f 0xb3410a42a18aae 0x29c0c88266842b 0x2840e5832e8547) (w 0x3b2151c2a30016 0x3b61a3811b019e 0xf242ae82850ab5 0x4c42ad42a58786)) (q (w 0x7740a480d8854f 0x107c2ad81c904c6 0xa941278055050a 0x6442a880ed0ac2) (w 0xf941ae840e81b3 0x14ac145842b07ce 0x834299855b05d2 0x107c0dc855f03e6))))) (q (q (q (q (w 0x644127819b0376 0x158406c855d0786 0x10e206cc55101da 0x98c19b41498492) (w 0x8340e4855b03ba 0x18c40c3855e83e7 0xd041b384ab0ac6 0x4dc22d81390086)) (q (w 0x57409580e505e6 0x1540a4825903e6 0x10e1ce80ed019e 0x11412487d30671) (w 0x1d1415f814d076a 0x4843194045828a 0x39c2ad807f008a 0x11a41478055050a))) (q (q (w 0x36406780430aba 0x15440768561054a 0x1fc31982a68087 0x18b4090805501ce) (w 0x3640678043031e 0x15440768561054a 0x155c15082a30236 0x72c0f040438322)) (q (w 0x2840c440458142 0x29e05382668143 0x7ea06cc45503bd 0x1c14005841f0396) (w 0x4ac13382130b32 0x3660c881e501b2 0x9c06c80ab0aa1 0x11440db40438086)))) (q (q (q (w 0x22a06cc3770182 0x8a4203408b86f2 0xf041e5856c81cb 0x3b6089853681cf) (w 0x125a09bc47d0579 0x118c39141498cbe 0x31e0e680c68313 0x1c020afc46502bd)) (q (w 0xd14110418f8066 0x7361e4825c836f 0xe5a0efc1210669 0x1d20f9c3db0262) (w 0x1d602e81b100ae 0x7ee11c841902b1 0x1ca106c3db0865 0xf441ca4073834e))) (q (q (w 0x8143cc41a7870a 0x84e1ee8628840b 0x156a110c3dd0969 0x11b211cc3dd0152) (w 0x1af4362424987ba 0x4ce1e8813284bb 0x8062e6868b0401 0x782133c2710519)) (q (w 0x4c417641e18262 0x118c3ca86c4850b 0x976180825c8517 0xee01d803f0d89) (w 0x1e00381cb03c1 0xe04238825f0ac5 0x157a0f0c0330aba 0x7860f082a189f2)))))))) (q (q (q (q (q (q (q (w 0xa8e19487070a8d 0xa820f0c1e10ab5 0x3a408c853309ba 0x113419182710b22) (w 0x9241ee85630c4e 0x1574151807f03c2 0x3a619485470066 0x784124c3dd0509)) (q (w 0x9c2a840e981d2 0x542074c0e903c3 0x7820c6c155031a 0x1582074c0e90692) (w 0x16f2142c0e901f6 0x2a00bc019002e 0x15402c814b008a 0x1b340ef85968033))) (q (q (w 0xacc15a82788297 0x11f41f781370922 0x5c433a8172826f 0x5ce2338211046e) (w 0x15442ad82630129 0x79c2a3828102e6 0xa040b985510a8e 0x5740958154812b)) (q (w 0xb6201ec141007a 0x5ce0d683cd07d6 0x50418c803b0299 0x7240058495044e) (w 0x7940ee80ad08aa 0x6ec0c881cf05e6 0xf540a1812c8077 0x1960af8064825b)))) (q (q (q (w 0x57e1ed81310735 0x151a0d6c2850aad 0x79e2a881df8dbe 0x5340a9813107c1) (w 0x52c15381dc844f 0x7ac0de8443088a 0x7f40cd82270272 0x1ccc2358241048a)) (q (w 0x52c02d85328297 0x14ca0a5c55f0c16 0x8ac08c83f90e36 0x334233855f021a) (w 0x436142855706f6 0x4e429981b10299 0x6f402a81eb022a 0x29c05081dd0016))) (q (q (w 0xec40a582190256 0x1ccc23e810d043a 0x2860f385510a8e 0x14dc16481c30e71) (w 0x14dc2af81db0d56 0x15442a380ed0a8e 0x12ec04a40a18142 0xf0c0078557012e)) (q (w 0x3e05085510aba 0x3a04ac19d0641 0x12c326400f846a 0x154400782828097) (w 0x96c22c8332801f 0x55204bc39b072a 0x6b429b40a18352 0xa0c11a81de821b))))) (q (q (q (q (w 0xcac06c82a8822b 0x79206cc40b0986 0x4c41ca80250916 0xcac1544119870a) (w 0x102c10884bb026e 0x17c433a8304826f 0x4c408c80c1004a 0x77208cc38507a2)) (q (w 0x9ec2fb414b8392 0xb44181842509b6 0x3f4156835d048e 0xe4404d80890206) (w 0x2261318633035e 0xc0c00080fd0d99 0x26e1af835d04c6 0x4fc09384e900a1))) (q (q (w 0x1edc13d82cb07ce 0x73417280110bee 0x65c000401184c6 0x224008809b0bde) (w 0x151c2af855b04c6 0x18406a8327073a 0x600781150232 0x151c29b80850ab5)) (q (w 0x1461e883b70023 0xc1c18b81fb02b9 0x3042f882a906e2 0x11941c28131013e) (w 0x2140308010810b 0x3c08a800100a2 0x45423281368003 0x6140800f0002)))) (q (q (q (w 0x4c4012819103c9 0x362008c38507a2 0x130c20583d5056e 0x6440cf40518376) (w 0x441e5855b097a 0x45400080510abe 0x1d22000c283001e 0xa3c0a2805301a6)) (q (w 0x60008550801f 0x14627f81b502ed 0x121a012c2bf0049 0x163c00040538392) (w 0xa5c3018324810b 0x1e6c028408984ee 0x87c11184b707f2 0x157c23e8467043a))) (q (q (w 0x136c04a405186f6 0x1340288671048a 0xc0423380b90092 0x5da024c37b0abe) (w 0xfe40b683a903d2 0x119c10e8223096e 0x1361bd855f08fa 0x38c0ce80bb0365)) (q (w 0x1343388009048a 0x157c00080490112 0x21429b855d06f6 0x151c04280ed0e66) (w 0x84416081948013 0x22024c467046e 0xfc1134009846a 0xc7a01fc2930f12)))))) (q (q (q (q (q (w 0xd14064857902e2 0xdc29b404d8602 0xde0008009009a 0xdc026c4bd00c9) (w 0x57201bc0010012 0x29403e81cf0256 0x1d4082807080a3 0x157c10b853280cb)) (q (w 0xbac0b7835900ca 0x8400f86f90552 0x2c09982f104de 0xacc06183e300a2) (w 0x119c23581fb0dfa 0x11f401b80090602 0x7e2a3800102e2 0x1ba010c1c302ed))) (q (q (w 0xbbc02b805d0362 0xec406882e10016 0x105c11e81070216 0x56423382890682) (w 0x24180801f082e 0x4004804d0002 0x72c3b3800a803f 0xe5c13684830d9e)) (q (w 0x4cc09883850182 0xdc00f83b700c2 0x418084670012 0x7e0da861c8013) (w 0x76c01bc27f00d5 0x40248008809b 0x46c0c3400986f6 0x8a40c284a88093)))) (q (q (q (w 0x15e1f5820c80a3 0x97202ec0cd0401 0x7d2002c2c3000a 0xc7c002406586f2) (w 0xcc18083430d3e 0x1b4c100400588c6 0x1be1dc806b844a 0xd6c36f80050aa1)) (q (w 0xcc145855c800b 0x157c109855b068e 0x1c6231862707be 0x1d4c038858f0ac5) (w 0xd1c2a88301063e 0x84c332855a80e3 0x14038809d040e 0x151a002c56106b6))) (q (q (w 0x118c00283430d76 0x1d6231861080e3 0x131c24c83e30471 0x11bc11780330aba) (w 0x151c26385370aa2 0x118c002835b00e2 0x4cc00540718ac2 0x21618084690dfa)) (q (w 0x151a044c26502e9 0x1403885610652 0x60c0bd818a800b 0x80c37440718452) (w 0x2f40ec82910416 0xcea04ac1bf013a 0x3342cd81d10146 0x21c04c80028137))))) (q (q (q (q (w 0x18242ad4003837e 0x18d41a185370aa2 0x21e2a38463098e 0x21c048808d0aa1) (w 0x162b08343000a 0x1592043c37b01e1 0x1572046c3c1078e 0x1bc2ad40918066)) (q (w 0x1d404885470ac6 0x158400284630d76 0x142b0855f08e2 0x158c1e0806a800b) (w 0xcc2ae855f0a8e 0x15840028329068e 0x142b0834708e2 0x2c06782da800b))) (q (q (w 0x15840c4800480d7 0x53c0a38154800b 0x95c0d2865a80df 0x2fc3c6407584a6) (w 0x75402f81d88123 0x246048855c80bf 0xcc086855f0ac6 0x2662b080050aae)) (q (w 0x1d603a85dd0c75 0xa2051c0bf01e5 0xf04019855d04fa 0x155c086855f0aba) (w 0x2642b08033000a 0x26600285568053 0x61a052c27d01e5 0x26401485310e6a)))) (q (q (q (w 0x1d608e80748173 0x1d4402780b90a8e 0xa4262808f0132 0x3e404c40298ac2) (w 0x40423a40298052 0x432027c6c30896 0x572002c0050052 0x18c3518073013e)) (q (w 0xc6c08e834100fa 0x2140fc853301a2 0xaec12d80650d96 0xc042348395072e) (w 0x1e40ec85570242 0xf442af83cb037e 0x142ae83850266 0xa62a3855b011e))) (q (q (w 0x7e27f877b003d 0x1ea401c83e502b5 0x394028825506aa 0x1a840b28203003e) (w 0x6fc03c80dd03b2 0x23c00fc0050792 0xa6014855f0ac6 0xe60df818500e1)) (q (w 0xa609280290a6d 0xb9c1b382f703ed 0x5c04481f90622 0x155c0b2802f001a) (w 0x9c2bb860d003e 0x158c17d855d0796 0xd440df855f0aa2 0x14dc002846b0052))))))) (q (q (q (q (q (q (w 0xa606b81d6803f 0x1440bd83550499 0x7fc3bd80e504aa 0x17ec01a82050052) (w 0xf2c11287150e32 0x140df855f0ac6 0x48a00fc01f0a6e 0x5404186af02ce)) (q (w 0x140df85e903ae 0xe0423c8116802b 0x10a407785c50d42 0x58c0d182e505ce) (w 0x141c27f816d0496 0x6fc1e1817d09b2 0x24c00283fb0326 0x5b40df817d09fe))) (q (q (w 0x141fd81930786 0xbe0b081688053 0x5401785930051 0x158c1fd817d0326) (w 0x7c1e181bf0abe 0xa0200ac537000a 0x54002801f8012 0x14423c81a0802b)) (q (w 0x902014c0e50072 0x7fc0e2851b01ea 0x81401a80290ef6 0xa60df85e1044a) (w 0x155c017c0090ac5 0x92c03a85328073 0x164c00a87910a8e 0x146c0b285bc802b)))) (q (q (q (w 0x90c1b0811e80a3 0x19c1c283eb025a 0x14da031c46907aa 0x18c0b94015802a) (w 0x80c0eb40638992 0x242b840718382 0x42aa40738ab2 0x1e617a800480eb)) (q (w 0xcc203ec1ad0029 0x18c2dd85470242 0x157403c807d0abe 0x1b6a031c0050796) (w 0x6fc00a80d50006 0xe4001c225006a 0x157c0368035800a 0xe4014806d802a))) (q (q (w 0x52014c063000a 0x3940c04079836e 0x10f40cb82f703ee 0x27402880710d9a) (w 0x1934299405184c6 0x5202dc04700b6 0x1442a84071819a 0x156c014854700f2)) (q (w 0x1b403e80390aba 0x252014c063000a 0x9cc188800d087a 0x4842f8839704b6) (w 0x15441c3809d0b7a 0xe1401a8547036e 0x6b401c855d07a2 0x3600a80050052))))) (q (q (q (q (w 0xa6002802f00f9 0x151c03e83270005 0x26c03e40038052 0x5b42bd4029802a) (w 0xfec028807704ca 0x6c2af800b00b6 0x7640388049047e 0x2cc05e809d0416)) (q (w 0x5408d80290aa2 0x1f4193800d037e 0xabc0d183be8037 0x4a400b83130096) (w 0x13ec27585230a12 0x1440b284ff0a0a 0x64c02f80bd013a 0x1242af83fb02da))) (q (q (w 0x5400d83450aa2 0x340df817d0476 0xf0c002807d064e 0x1f41938005001a) (w 0x1403e83270072 0xffc2b740038006 0xae403540058ad2 0xd140558131000e)) (q (w 0x5c400182670602 0x155a003c00305aa 0x922003c0070026 0x1e00385610006) (w 0x9b40ae800300a5 0x9a4033812d03e6 0x360018469070a 0x14da00ac4c90075)))) (q (q (q (w 0xc740f14017800e 0x90200dc003092e 0x7f42a3822501da 0x114422c801b0322) (w 0xfac0af83db0dfe 0x15a014c0030262 0xa6c1d182e307f2 0x1940e9834104ee)) (q (w 0x6a40148005062a 0x96c138801b0566 0x112c228845906fe 0xf6c00686ff02be) (w 0xc04098838707d6 0x158a002c0030012 0x2600b8009050e 0xfc09a81a502b9))) (q (q (w 0x10411e83410636 0xc04235808b01a6 0x72415f839905e6 0x794056800b03ba) (w 0xc0988191039e 0x5143238150801b 0x2b4005800d07a2 0x73c15f82f303ca)) (q (w 0xc09885470322 0x155c0048007000a 0xc00a40058026 0x141108560800f) (w 0x1600285608013 0x361ee84c5009d 0xcc00680910abd 0x140048557002e)))))) (q (q (q (q (q (w 0x117c25c86348013 0x1600280090ac6 0x25a004c3c30039 0x632006c0030e5a) (w 0x57200ac00b00b2 0x5ac0a082b30296 0xc02a815502a2 0x5440a182b2802f)) (q (w 0x2c00a8059014e 0x5e0018045002e 0xafc02a80a10565 0xf6c2dd86ff002a) (w 0x560018131008a 0xc002802503c9 0xc09883dd0037 0x5600a8536803b))) (q (q (w 0x792012c00303b9 0xc05640298006 0xd600181c8805f 0xa3201dc0030321) (w 0xc15f403f8006 0x11600182b08083 0x1eea024c003058d 0xc011404b8006)) (q (w 0x13e00182d28047 0xbca028c00305ad 0xc17e40538006 0x15e00182fe80ab) (w 0x1ac202cc0030611 0xc09a405b8006 0x18e00180aa80bf 0x4c2032c00304d5)))) (q (q (q (w 0xc02140678006 0x1ae00182148087 0x4ba036c003065d 0xc09540718006) (w 0x66001801880ef 0xf203cc0030f0d 0xc008403d8006 0x1bb407f82448007)) (q (w 0xe9c1d04011844a 0x110c22281c70d06 0x4e40f881eb0c2a 0x1f1c008819b029a) (w 0xc4a008c22506ba 0x1eac104817f0436 0x4f40a6819b0dda 0x1f611281390276))) (q (q (w 0x6a00ac0150abd 0x69c1e880170916 0x7f4006401b80ce 0xf6c37f84510e16) (w 0x8941f5855100ce 0x3600280010ac6 0x342a3806700c9 0x3600a855f000a)) (q (w 0x15842af84630d8d 0x140f0400d801a 0x129a006c00d0aae 0xa7200ac47906a6) (w 0x157400c801100fa 0x133400d80170796 0x108403382130ac2 0x3400285510936))))) (q (q (q (q (w 0x14dc0218547044a 0x109a00bc2870023 0x16641f181ab01ee 0x96c1ad805f0292) (w 0xfec1078311061e 0x742ae80e706a2 0x9403f80350006 0xec020802900a6)) (q (w 0x3403380170a8e 0x4406a80050aa2 0x154a001c005053e 0xe42b0400d80ea) (w 0x3401380030023 0x115a002c003000a 0xe00283dd0006 0x1629b82850021))) (q (q (w 0xd1406680eb04e9 0xc1808063007e 0x661128200802f 0x155c14380170a6d) (w 0x1eb200bc5470aa2 0x1b3421e8233059e 0x8941af80150f8e 0x31427184e6802b)) (q (w 0x111417c816700f2 0xc3418985f9035e 0x156c1e4801504c6 0xa1c00b8003044a) (w 0x5e01e8152802b 0x562a380150ac1 0xec0dd84c904a1 0x6c03b85988037)))) (q (q (q (w 0x1c40144007800e 0x166403b806e803b 0x3c12783e10462 0xbc00e40278372) (w 0x1e6c281400b8016 0xba41fc80370326 0x1a429981990222 0x6ac0bc81a50282)) (q (w 0xd403b859902ba 0x14dc01d806d0052 0x5a00ec02b0086 0x3c12783e1045a) (w 0x14cc023811d0372 0x10c29b86ef01c2 0x9c299400f8006 0x1fc007810f0222))) (q (q (w 0x10c29b803b003a 0x2c00180610abe 0x1e01d8059000e 0x1542005c0590015) (w 0x92003c015000e 0x166403b83f10b86 0x3e01d84c90036 0x31c03680230161)) (q (w 0x5e01d8043006a 0x941c683e30cd5 0x1b341ad81210882 0xb2413186090c66) (w 0x1c01d800f00c2 0x5402185370ab6 0x1e2b085570006 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17114497145),(1,229),(2,16644030488),(3,16644038742),(4,567520080415088665),(5,14295728262),(6,136353669955668),(8,16644030550),(9,14295179351),(11,14228660411),(12,534855082268683806469490794561),(15,2089081),(16,4169256919925052874758),(18,12617924772),(20,12617810068),(22,5838544903),(24,140204444410009),(25,2040039),(28,8456708182),(29,1581245),(33,1581209),(34,6936444201607549853764),(36,17114734765),(37,17114562753),(38,27179352089),(39,140754267373761),(40,16577429652),(42,140203907596508),(43,136904768716993),(45,10773366968939539103748),(46,534855082379364270911748104254),(53,1148553160212095124),(57,1080933187922559062),(59,1417381),(61,1121518367771648213),(67,1148554810285023444),(70,126459138941033),(81,5192928283521803164900275335512089),(82,633902378359595112902865641494),(84,59380540940373),(87,136905372664001),(91,14832795855),(101,35737282281494),(109,572013783363887129),(116,16711360599),(118,10201079841),(120,9408961005855381840084),(125,991319),(134,1753112),(171,1153061708514320556),(184,14832804046),(199,77380661420850671200747726),(240,1736791),(246,1130473333042503742),(283,140203907522765),(303,572019281996038231),(304,136905708413121),(321,1753173),(341,17593863946245),(366,1148550411633483801),(367,222108932644896),(427,122610379292876),(473,140204444328124),(527,12953534641),(568,17114800344),(607,17114800369),(608,140204444418241),(616,47834259308569),(619,9371972879436846129237),(635,3763342978061292322820),(716,12953575596),(754,69825297129494),(801,1080981565830127687),(812,116558434312327),(819,140754200223957),(830,222652782518278),(839,136903627808961),(846,1004420928631717972),(891,69823350931488),(893,1121518367436087431),(913,16712122609),(924,35735805804564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2722098,get4 s2722098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2722098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1bec03d848d0015 0x7b424b400b8cce 0x156c1dc805c801f 0x15741a382250006) (w 0x118c391855f0066 0x3c1ad8044802b 0xd9c05a85e4801f 0x15741a1800b0032)) (q (w 0x156c2af83c70066 0xc2a384630e46 0x1bdc0fe800e8017 0xf1c11280a907c6) (w 0x3b4005855104c6 0x151c2ae855f002a 0x155c23187230ab6 0x2e00180070066))) (q (q (w 0x13c1a080b70525 0xa422a845b0cb2 0x41c0848077004a 0x107c12882590b32) (w 0x118c0218033002e 0x1c34784c70076 0x142003c5570016 0xf7c01d80570632)) (q (w 0x432005c261015e 0xcc2ae832701b6 0x3e00380fb0ac2 0x157c007800b0a8d) (w 0x97c00380fb0ac2 0x1584019855d0702 0xc003855b01f6 0x14003c00703c2)))) (q (q (q (w 0x2e0038038800b 0x5c4154837500a9 0x8dc25d804902ae 0x14004800a801f) (w 0x1c0084009800e 0x2600485608017 0x3600380130019 0x34001800709ad)) (q (w 0x3c039400b8016 0x4089804d05be 0x600380050016 0x159401082dd0acd) (w 0x134414c829500b6 0x13b40f78443088a 0x204016867d09ee 0x1ce406f80cb0556))) (q (q (w 0x400480bf0226 0x158400180050016 0x1600385628003 0x400280310aad) (w 0x2e07480008013 0xecc05b8357031d 0x3625c847d092a 0x2629b800b0011)) (q (w 0x199c2ab86430145 0x15ac25c83bd08fa 0xc22f80330ace 0x157405f80a48017) (w 0xd0c23e84b90aae 0xcc005808d08e2 0x1425f845f0012 0x3c2005c0030002))))) (q (q (w 0x3541a680070d3a 0x142388009097e 0x158a004c00b0002 0xa0c2318723010e) (w 0x1c004830b0002 0x158400f80048003 0x60008546800f 0x117c025831900d5)) (q (w 0xc00080070982 0xec0064003800a 0x1c0008005097e 0x6) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h20 h28 h36 h44 h48 h58 h59 h62 h64 h78 h79 h91 h92 h100 h112 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u84 := (R (R (R Z4025 u20 20) u48 48) u112 112)
  have u27 := (R (R (R Z4056 u48 48) u91 91) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722098 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u14 Z1503 14),Z2814,(R u1 Z3 1)⟩,⟨(R u14 Z460 14),(R u36 Z1775 36),(R u126 (R u121 Z3138 121) 126),(R u14 Z460 14)⟩,⟨(R u14 Z688 14),(R u121 Z2093 121),Z3522,(R u14 Z688 14)⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1557,Z2859,(R u65 Z68 65)⟩,⟨Z488,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3231,Z488⟩,⟨Z883,(R Z2166 u122 122),Z3774,Z883⟩,⟨Z1202,Z2613,Z1202,Z1202⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2926 57),(R u65 Z129 65)⟩,⟨(R u27 Z528 27),(R u101 Z1941 101),Z3297,(R u27 Z528 27)⟩,⟨(R u84 Z968 84),Z2222,Z4042,(R u84 Z968 84)⟩,⟨(R u57 Z1242 57),(R u36 Z2653 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u36 Z1725 36),(R u121 Z3027 121),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2009,Z3352,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1078 21),(R u126 Z2361 126),(R (R Z4138 u48 48) u112 112),(R u21 Z1078 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2694 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u14 Z1514 14),(R Z2830 u53 53),(R u65 Z25 65)⟩,⟨(R u14 Z466 14),Z1808,(R u126 Z3198 126),(R u14 Z466 14)⟩,⟨(R u79 Z760 79),(R u121 Z2106 121),Z3546,(R u79 Z760 79)⟩,⟨(R u21 Z1144 21),Z2551,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z87,(R u27 Z1571 27),(R (R Z2881 u64 64) u184 184),Z87⟩,⟨Z500,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3236 u59 59) u64 64) u191 191),Z500⟩,⟨(R (R Z906 u17 17) u20 20),Z2181,Z3825,(R (R Z906 u17 17) u20 20)⟩,⟨(R u84 Z1215 84),(R (R Z2619 u59 59) u179 179),(R u84 Z1215 84),(R u84 Z1215 84)⟩⟩,⟨⟨(R u36 Z150 36),Z1641,(R u121 Z2935 121),(R u36 Z150 36)⟩,⟨Z542,(R u37 Z1969 37),(R u126 Z3305 126),Z542⟩,⟨(R u84 Z1028 84),Z2265,Z4071,(R u84 Z1028 84)⟩,⟨(R u121 Z1268 121),(R u36 Z2661 36),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u79 Z343 79),Z1730,(R u121 Z3039 121),(R u79 Z343 79)⟩,⟨(R Z614 u92 92),(R u36 Z2030 36),Z3489,(R Z614 u92 92)⟩,⟨(R u21 Z1085 21),Z2394,Z4147,(R u21 Z1085 21)⟩,⟨(R u27 Z1358 27),(R (R Z2778 u53 53) u62 62),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z1533 126),Z2840,(R u1 Z38 1)⟩,⟨(R u14 Z472 14),(R (R Z1813 u97 97) u100 100),(R u126 (R Z3205 u122 122) 126),(R u14 Z472 14)⟩,⟨(R u14 Z788 14),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R u14 Z788 14)⟩,⟨(R u85 Z1159 85),(R (R Z2567 u58 58) u178 178),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1587 79),Z2907,(R u1 Z92 1)⟩,⟨(R Z507 u78 78),(R Z1931 u166 166),Z3260,(R Z507 u78 78)⟩,⟨(R u84 Z924 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3903,(R u84 Z924 84)⟩,⟨(R u84 Z1220 84),Z2644,(R u84 Z1220 84),(R u84 Z1220 84)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1654 u92 92),(R u121 Z2939 121),(R Z162 u20 20)⟩,⟨(R u79 Z551 79),(R u37 Z1974 37),Z3318,(R u79 Z551 79)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z2275 u100 100) u112 112),(R (R Z4115 u48 48) u112 112),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1296,(R u84 Z2677 84),Z1296,Z1296⟩⟩,⟨⟨Z402,Z1758,(R (R Z3101 u92 92) u122 122),Z402⟩,⟨(R u79 Z656 79),(R (R Z2063 u100 100) u112 112),Z3498,(R u79 Z656 79)⟩,⟨(R u85 Z1109 85),Z2420,Z4164,(R u85 Z1109 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u126 Z2794 126),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z1544 126),Z2850,(R u1 Z45 1)⟩,⟨(R u14 Z476 14),(R u36 Z1828 36),(R u126 (R Z3210 u122 122) 126),(R u14 Z476 14)⟩,⟨(R u79 Z808 79),Z2156,Z3668,(R u79 Z808 79)⟩,⟨Z1180,(R Z2592 u122 122),Z1180,Z1180⟩⟩,⟨⟨(R u1 Z104 1),(R u79 Z1599 79),Z2911,(R u1 Z104 1)⟩,⟨Z516,(R u101 Z1936 101),(R u126 Z3291 126),Z516⟩,⟨Z936,Z2218,Z3932,Z936⟩,⟨(R u84 Z1225 84),Z2648,(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1658 u92 92),(R u121 Z2943 121),(R u84 Z181 84)⟩,⟨Z567,(R u101 Z1987 101),Z3323,Z567⟩,⟨(R u85 Z1060 85),Z2325,Z4129,(R u85 Z1060 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2684,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z429 u137 137),(R u36 Z1770 36),(R u57 Z3117 57),(R Z429 u137 137)⟩,⟨(R u14 Z682 14),(R u57 Z2074 57),Z3506,(R u14 Z682 14)⟩,⟨Z1129,(R u79 Z2426 79),Z1129,Z1129⟩,⟨(R u85 Z1475 85),Z2806,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u14 Z1506 14),Z2815,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z462,Z1782,(R u121 Z3143 121),Z462⟩,⟨(R u14 Z690 14),(R u121 Z2096 121),Z3524,(R u14 Z690 14)⟩,⟨(R u21 Z1141 21),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u21 Z1141 21),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1558 27),Z2869,(R u65 Z69 65)⟩,⟨Z489,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3232 u59 59) u64 64) u191 191),Z489⟩,⟨Z901,(R Z2167 u122 122),Z3817,Z901⟩,⟨(R Z1203 u20 20),(R (R Z2615 u59 59) u179 179),(R Z1203 u20 20),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1630 u64 64) u160 160),(R u57 Z2927 57),(R u65 Z130 65)⟩,⟨(R u27 Z532 27),Z1958,Z3299,(R u27 Z532 27)⟩,⟨(R u84 Z969 84),Z2252,Z4043,(R u84 Z969 84)⟩,⟨(R u57 Z1245 57),(R u36 Z2655 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u36 Z1726 36),(R u121 Z3028 121),(R (R Z298 u69 69) u78 78)⟩,⟨Z600,Z2011,Z3422,Z600⟩,⟨(R u21 Z1080 21),(R u126 Z2372 126),(R (R Z4140 u48 48) u112 112),(R u21 Z1080 21)⟩,⟨(R Z1339 u122 122),Z2753,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u14 Z1517 14),Z2837,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z469,Z1809,(R u126 Z3199 126),Z469⟩,⟨(R u79 Z767 79),Z2117,Z3610,(R u79 Z767 79)⟩,⟨(R Z1154 u151 151),Z2560,(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z88,(R Z1577 u15 15),(R (R Z2884 u64 64) u184 184),Z88⟩,⟨Z501,(R u37 Z1907 37),Z3247,Z501⟩,⟨(R u84 Z920 84),Z2183,Z3854,(R u84 Z920 84)⟩,⟨Z1216,Z2641,Z1216,Z1216⟩⟩,⟨⟨(R u36 Z154 36),Z1646,(R u121 Z2936 121),(R u36 Z154 36)⟩,⟨(R u79 Z543 79),(R u37 Z1970 37),Z3308,(R u79 Z543 79)⟩,⟨(R u84 Z1031 84),(R (R Z2270 u100 100) u112 112),Z4072,(R u84 Z1031 84)⟩,⟨(R u121 Z1271 121),(R u36 Z2664 36),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1737 u33 33),Z3052,(R u79 Z346 79)⟩,⟨(R Z615 u92 92),(R (R Z2058 u100 100) u112 112),Z3491,(R Z615 u92 92)⟩,⟨(R u85 Z1103 85),Z2399,Z4150,(R u85 Z1103 85)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u126 Z2790 126),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,Z2841,(R u1 Z39 1)⟩,⟨Z473,(R (R Z1814 u97 97) u100 100),(R u126 (R Z3206 u122 122) 126),Z473⟩,⟨(R u14 Z789 14),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3651,(R u14 Z789 14)⟩,⟨(R u85 Z1167 85),(R Z2588 u122 122),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1588,Z2908,(R u1 Z101 1)⟩,⟨(R Z510 u78 78),(R u101 Z1932 101),Z3261,(R Z510 u78 78)⟩,⟨(R u84 Z925 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3909 u48 48) u112 112),(R u84 Z925 84)⟩,⟨(R u84 Z1221 84),Z2645,(R u84 Z1221 84),(R u84 Z1221 84)⟩⟩,⟨⟨(R u84 Z173 84),(R Z1655 u92 92),(R u121 Z2940 121),(R u84 Z173 84)⟩,⟨(R u79 Z556 79),(R Z1983 u167 167),Z3319,(R u79 Z556 79)⟩,⟨(R (R u84 Z1040 84) u92 92),(R u37 Z2278 37),Z4121,(R (R u84 Z1040 84) u92 92)⟩,⟨Z1305,Z2678,Z1305,Z1305⟩⟩,⟨⟨Z403,(R (R Z1760 u97 97) u100 100),(R (R Z3102 u92 92) u122 122),Z403⟩,⟨(R u79 Z660 79),Z2064,Z3500,(R u79 Z660 79)⟩,⟨(R u85 Z1111 85),(R u79 Z2421 79),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1447,(R u126 Z2796 126),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1547 u78 78),Z2852,(R u65 Z63 65)⟩,⟨(R u14 Z477 14),(R (R (R u36 Z1839 36) u44 44) u164 164),Z3211,(R u14 Z477 14)⟩,⟨(R u79 Z809 79),Z2158,Z3670,(R u79 Z809 79)⟩,⟨Z1182,(R Z2593 u122 122),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z116 65),Z1606,(R u57 Z2923 57),(R u65 Z116 65)⟩,⟨(R u27 Z520 27),(R u101 Z1937 101),(R u126 Z3292 126),(R u27 Z520 27)⟩,⟨(R u27 Z954 27),Z2219,Z3933,(R u27 Z954 27)⟩,⟨(R u84 Z1226 84),Z2649,(R u84 Z1226 84),(R u84 Z1226 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1712,(R u121 Z2944 121),(R u84 Z184 84)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u101 Z1995 101),Z3325,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1066 85),Z2329,(R (R Z4133 u48 48) u112 112),(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u84 Z2686 84),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z1772 36),(R u57 Z3118 57),(R u65 Z434 65)⟩,⟨(R u14 Z683 14),(R u57 Z2076 57),Z3517,(R u14 Z683 14)⟩,⟨(R u21 Z1130 21),(R u79 Z2427 79),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1496,Z2811,Z1496,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1511,Z2824,(R u65 Z19 65)⟩,⟨Z463,Z1785,(R u121 Z3144 121),Z463⟩,⟨(R u79 Z752 79),(R u121 Z2100 121),Z3525,(R u79 Z752 79)⟩,⟨(R u21 Z1142 21),(R u121 Z2516 121),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u27 Z1560 27),Z2875,(R u65 Z70 65)⟩,⟨Z495,(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z495⟩,⟨Z903,(R Z2168 u122 122),Z3820,Z903⟩,⟨(R u84 Z1213 84),(R (R Z2616 u59 59) u179 179),(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨Z139,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z139⟩,⟨(R Z534 u15 15),(R u37 Z1959 37),(R u126 Z3301 126),(R Z534 u15 15)⟩,⟨(R u84 Z972 84),Z2253,Z4049,(R u84 Z972 84)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2658,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1727 36),(R u121 Z3036 121),(R u79 Z331 79)⟩,⟨Z606,(R u36 Z2017 36),Z3427,Z606⟩,⟨(R u21 Z1081 21),(R (R Z2377 u78 78) u112 112),Z4141,(R u21 Z1081 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2765,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1527,Z2838,Z35⟩,⟨(R u14 Z470 14),Z1810,(R u126 Z3200 126),(R u14 Z470 14)⟩,⟨(R u79 Z775 79),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3613,(R u79 Z775 79)⟩,⟨(R u85 Z1156 85),(R (R Z2562 u58 58) u178 178),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u79 Z1582 79),(R (R Z2885 u64 64) u184 184),(R u1 Z90 1)⟩,⟨Z505,(R u37 Z1910 37),Z3258,Z505⟩,⟨(R u84 Z922 84),Z2188,Z3866,(R u84 Z922 84)⟩,⟨Z1217,Z2642,Z1217,Z1217⟩⟩,⟨⟨(R u36 Z156 36),Z1647,(R u121 Z2937 121),(R u36 Z156 36)⟩,⟨(R u79 Z545 79),(R u37 Z1971 37),(R Z3315 u112 112),(R u79 Z545 79)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z2271 u100 100) u112 112),Z4075,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u121 Z1280 121),Z2674,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R Z375 u136 136),Z1755,(R Z3099 u122 122),(R Z375 u136 136)⟩,⟨(R Z616 u92 92),(R (R Z2059 u100 100) u112 112),Z3495,(R Z616 u92 92)⟩,⟨(R u85 Z1104 85),(R (R Z2404 u15 15) u48 48),Z4151,(R u85 Z1104 85)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2792,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z1539 126),Z2842,(R u1 Z43 1)⟩,⟨Z474,(R u36 Z1822 36),(R u126 (R Z3207 u122 122) 126),Z474⟩,⟨(R u14 Z791 14),Z2152,Z3663,(R u14 Z791 14)⟩,⟨(R u85 Z1170 85),(R Z2589 u122 122),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u79 Z1589 79),Z2909,(R u1 Z102 1)⟩,⟨Z512,(R u101 Z1933 101),Z3262,Z512⟩,⟨Z927,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3929,Z927⟩,⟨Z1222,Z2646,Z1222,Z1222⟩⟩,⟨⟨(R u84 Z175 84),Z1656,(R u121 Z2941 121),(R u84 Z175 84)⟩,⟨Z565,(R u101 Z1985 101),Z3321,Z565⟩,⟨(R (R u84 Z1041 84) u92 92),(R u37 Z2290 37),Z4123,(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u84 Z2680 84),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z405,(R (R Z1761 u97 97) u100 100),(R (R Z3104 u92 92) u122 122),Z405⟩,⟨(R u14 Z672 14),(R u57 Z2067 57),Z3501,(R u14 Z672 14)⟩,⟨(R u85 Z1112 85),(R u79 Z2424 79),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u21 Z1449 21),(R u126 Z2797 126),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R Z2855 u117 117),(R u65 Z64 65)⟩,⟨(R u14 Z478 14),(R (R (R u36 Z1842 36) u44 44) u164 164),Z3225,(R u14 Z478 14)⟩,⟨(R u79 Z811 79),Z2161,Z3752,(R u79 Z811 79)⟩,⟨Z1191,Z2594,Z1191,Z1191⟩⟩,⟨⟨(R u65 Z117 65),Z1614,(R u57 Z2924 57),(R u65 Z117 65)⟩,⟨Z521,(R u101 Z1939 101),(R u126 Z3294 126),Z521⟩,⟨(R u27 Z956 27),Z2220,Z3936,(R u27 Z956 27)⟩,⟨Z1235,(R u36 Z2650 36),Z1235,Z1235⟩⟩,⟨⟨Z285,(R u36 Z1723 36),(R (R u121 Z2945 121) u122 122),Z285⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1996 101),Z3327,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u14 Z2336 14),(R (R Z4134 u48 48) u112 112),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u84 Z2688 84),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z455,(R u36 Z1773 36),(R u126 (R u121 Z3132 121) 126),Z455⟩,⟨(R u14 Z684 14),(R u57 Z2080 57),Z3519,(R u14 Z684 14)⟩,⟨(R u21 Z1131 21),(R u79 Z2428 79),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1500,Z2812,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u14 Z1512 14),(R Z2829 u53 53),(R u65 Z21 65)⟩,⟨(R u14 Z465 14),(R Z1791 u33 33),(R u121 Z3150 121),(R u14 Z465 14)⟩,⟨(R u79 Z756 79),(R u121 Z2102 121),Z3545,(R u79 Z756 79)⟩,⟨(R u21 Z1143 21),Z2541,(R u21 Z1143 21),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u27 Z1566 27),(R (R Z2880 u64 64) u184 184),(R u65 Z71 65)⟩,⟨Z499,(R u101 Z1895 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z499⟩,⟨(R (R Z904 u17 17) u20 20),Z2170,Z3823,(R (R Z904 u17 17) u20 20)⟩,⟨(R u84 Z1214 84),(R (R Z2618 u59 59) u179 179),(R u84 Z1214 84),(R u84 Z1214 84)⟩⟩,⟨⟨Z141,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z141⟩,⟨(R u79 Z539 79),(R u37 Z1960 37),(R u126 Z3303 126),(R u79 Z539 79)⟩,⟨(R (R Z988 u81 81) u91 91),Z2259,(R (R Z4070 u48 48) u112 112),(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u36 Z2659 36),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1728 36),(R u121 Z3037 121),(R u79 Z334 79)⟩,⟨(R Z612 u92 92),(R u36 Z2023 36),Z3488,(R Z612 u92 92)⟩,⟨(R u21 Z1083 21),Z2382,Z4144,(R u21 Z1083 21)⟩,⟨(R u27 Z1355 27),Z2766,(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z1530 126),Z2839,(R u1 Z37 1)⟩,⟨(R u14 Z471 14),Z1811,(R u126 Z3204 126),(R u14 Z471 14)⟩,⟨Z777,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3632,Z777⟩,⟨(R u85 Z1157 85),(R (R Z2565 u58 58) u178 178),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1583,Z2889,(R u1 Z91 1)⟩,⟨(R Z506 u78 78),(R u37 Z1913 37),Z3259,(R Z506 u78 78)⟩,⟨(R u84 Z923 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3868,(R u84 Z923 84)⟩,⟨(R u84 Z1219 84),Z2643,(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1653 u92 92),(R u121 Z2938 121),(R u36 Z159 36)⟩,⟨Z547,(R u37 Z1972 37),Z3317,Z547⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R Z2274 u100 100) u112 112),Z4076,(R (R u84 Z1037 84) u92 92)⟩,⟨Z1288,Z2675,Z1288,Z1288⟩⟩,⟨⟨Z400,Z1756,(R (R Z3100 u92 92) u122 122),Z400⟩,⟨(R Z617 u92 92),(R (R Z2062 u100 100) u112 112),Z3496,(R Z617 u92 92)⟩,⟨(R u85 Z1106 85),(R (R Z2406 u15 15) u48 48),Z4153,(R u85 Z1106 85)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u126 Z2793 126),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z1541 126),Z2849,(R u1 Z44 1)⟩,⟨Z475,(R u36 Z1825 36),(R u126 (R Z3209 u122 122) 126),Z475⟩,⟨Z794,Z2154,Z3665,Z794⟩,⟨(R u85 Z1171 85),(R Z2591 u122 122),(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u79 Z1595 79),Z2910,(R u1 Z103 1)⟩,⟨(R u27 Z515 27),(R u101 Z1934 101),Z3263,(R u27 Z515 27)⟩,⟨(R Z934 u81 81),Z2217,(R (R Z3931 u48 48) u112 112),(R Z934 u81 81)⟩,⟨Z1223,Z2647,Z1223,Z1223⟩⟩,⟨⟨(R u84 Z179 84),(R Z1657 u92 92),(R u121 Z2942 121),(R u84 Z179 84)⟩,⟨Z566,(R u101 Z1986 101),Z3322,Z566⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2304 101),(R (R Z4124 u48 48) u112 112),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u84 Z2682 84),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z406,Z1765,Z3105,Z406⟩,⟨(R u14 Z674 14),(R u57 Z2070 57),Z3505,(R u14 Z674 14)⟩,⟨Z1128,Z2425,Z1128,Z1128⟩,⟨(R Z1470 u157 157),(R Z2802 u117 117),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u27 Z1554 27),(R Z2856 u117 117),(R u65 Z65 65)⟩,⟨Z479,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3227,Z479⟩,⟨Z820,(R Z2164 u122 122),Z3756,Z820⟩,⟨Z1197,Z2610,Z1197,Z1197⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2925 57),(R u65 Z118 65)⟩,⟨(R u27 Z522 27),(R u101 Z1940 101),Z3295,(R u27 Z522 27)⟩,⟨(R (R Z959 u17 17) u20 20),Z2221,(R (R Z4041 u48 48) u112 112),(R (R Z959 u17 17) u20 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2652,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u36 Z1724 36),(R u121 Z3026 121),(R (R Z295 u69 69) u78 78)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z2000 101),Z3328,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1077 21),(R u14 Z2347 14),(R (R Z4137 u48 48) u112 112),(R u21 Z1077 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u84 Z2691 84),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z459,(R u36 Z1774 36),(R u126 (R u121 Z3137 121) 126),Z459⟩,⟨(R u14 Z687 14),(R u57 Z2083 57),Z3521,(R u14 Z687 14)⟩,⟨(R u21 Z1133 21),Z2488,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1501,Z2813,Z1501,Z1501⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
