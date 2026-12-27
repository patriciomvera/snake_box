import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17047576702) (lf 57349) (lf 57349)) (lf 15906218125) (lf 14966972559) (lf 17114816699)) (node (lf 112710479093893) (lf 1098981675319574676) (lf 778331) (lf 3195205)) (node (lf 5838659591) (lf 8523358271) (lf 8634112179769926238370) (lf 12080021539)) (node (lf 125905424130181) (lf 56630687948871) (lf 69826572574823) (lf 131953610063926))) (node (node (lf 1335443) (lf 12819226767) (lf 16174948557) (lf 1153061708313116862)) (node (lf 7674638256168252850312) (lf 104465886920854) (lf 6510256157) (lf 3277139)) (node (lf 1476558856) (lf 864796144299327662) (lf 9003074083391570215076) (lf 15301640227)) (node (lf 127005875314855) (lf 13960265924) (lf 140203773452495) (lf 14362894422))) (node (node (lf 11074183301) (lf 132503030833321) (lf 14295916691) (lf 3293443)) (node (lf 1220629) (lf 35738222026781) (lf 6510338127) (lf 10939924496)) (node (lf 846763051944411276) (lf 869299194305052832) (lf 127008761233574) (lf 14228455508)) (node (lf 96768365985928) (lf 1794255) (lf 1085498367919390896) (lf 123159530176596))) (node (node (lf 13356032135) (lf 12282405043) (lf 134154714382484) (lf 3227943)) (node (lf 117108525670533) (lf 103916399665309) (lf 140202699579599) (lf 98966515908636)) (node (lf 417827) (lf 55531042086981) (lf 2056427) (lf 125356405981236)) (node (lf 1053944579064430754) (lf 1062963875027648652) (lf 2056403) (lf 15033262176)))) (node (node (node (lf 155655) (lf 4228259887) (lf 53331750412305) (lf 1007677)) (node (lf 1171471) (lf 1499191) (lf 16846151899) (lf 3162439)) (node (lf 5838659591) (lf 4228309039) (lf 59930430971973) (lf 12885426211)) (node (lf 6641602578041397330052) (lf 14430101703) (lf 69826572574767) (lf 116561118134336))) (node (node (lf 1409359877) (lf 35737416622097) (lf 16175079633) (lf 141304358772929)) (node (lf 3422724115) (lf 4094124083) (lf 696397) (lf 3342687)) (node (lf 10404369013426366930962) (lf 35738289143856) (lf 57731273252903) (lf 1925155)) (node (lf 6715398561535624495238) (lf 13960265864) (lf 9372026984762365821102) (lf 15302418532))) (node (node (lf 1105927) (lf 132504104607913) (lf 8043744303020015894674) (lf 3211529)) (node (lf 1946329093) (lf 35738221977645) (lf 8523604059) (lf 105562780467216)) (node (lf 51678791516174) (lf 1153027620231053472) (lf 7047274597) (lf 15436415078)) (node (lf 876591) (lf 1053962173398220994) (lf 1007715) (lf 15772319828))) (node (node (lf 1140924421) (lf 12282388627) (lf 51682885648406) (lf 3244331)) (node (lf 954848892909928580) (lf 103915996946589) (lf 1843297) (lf 13087506460)) (node (lf 1466531) (lf 14295867589) (lf 7584194637) (lf 131953475846196)) (node (lf 7315267629) (lf 7449747535) (lf 1728691) (lf 126459138850916)))) (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 62128917192721) (lf 69826438225983)) (node (lf 113261375774854) (lf 30239925518358) (lf 1126021967331868826) (lf 3342663)) (node (lf 118209782145159) (lf 96114251527134608856891438) (lf 486445941139456036) (lf 1335363)) (node (lf 56628540203047) (lf 14430036103) (lf 110621361578709332567638062) (lf 126456722931776))) (node (node (lf 4630683653) (lf 62126769446929) (lf 8855446076609906966672) (lf 141304291655872)) (node (lf 10403094675) (lf 12819341499) (lf 1826911) (lf 3309933)) (node (lf 119857237680274) (lf 4362567728) (lf 495453140528414758) (lf 16107462768)) (node (lf 92919941079177) (lf 876623) (lf 62129856946225) (lf 1925187))) (node (node (lf 2617434119) (lf 8855301943827497320592) (lf 46734747664404) (lf 3211535)) (node (lf 5704425477) (lf 4362575917) (lf 8523604047) (lf 117657408552976)) (node (lf 123705863938193) (lf 581699) (lf 1925227) (lf 17047027838)) (node (lf 1417379) (lf 630853) (lf 811059) (lf 125358687682646))) (node (node (lf 9731907717) (lf 33538661834789) (lf 118211661586583) (lf 3211569)) (node (lf 1237015) (lf 35738356244535) (lf 123709957996704) (lf 125354795368476)) (node (lf 55528894275589) (lf 14295801989) (lf 110016382146554406048989228) (lf 13087719478)) (node (lf 11879686309) (lf 7449862223) (lf 16443416757) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 11879702671) (lf 14027448465) (lf 69826371108926)) (node (lf 44533509398537) (lf 105015642742935) (lf 745557) (lf 3260747)) (node (lf 117659959222406) (lf 140200686117047) (lf 1099008066820260036) (lf 14362001443)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 132507192058031) (lf 139650862661696))) (node (node (lf 13221568645) (lf 132503030849705) (lf 5839151123) (lf 3195139)) (node (lf 14161207443) (lf 16845889723) (lf 53332690001999) (lf 3252619)) (node (lf 1286173) (lf 141300197744817) (lf 131407143526599) (lf 12215189558)) (node (lf 96768366002340) (lf 1679555) (lf 508966138500743216) (lf 16107724912))) (node (node (lf 11208302727) (lf 3557187603) (lf 117112082825364) (lf 3227941)) (node (lf 99516339626131) (lf 4094009373) (lf 123710025162959) (lf 139647641436176)) (node (lf 123156108116112) (lf 1630403) (lf 1007723) (lf 13087703092)) (node (lf 1532079) (lf 15906513101) (lf 2007267) (lf 131955757547606))) (node (node (lf 9887797121271134789636) (lf 29140413874196) (lf 118211594469526) (lf 3178813)) (node (lf 188423) (lf 4362592311) (lf 140752589553824) (lf 131951865233436)) (node (lf 95119098552453) (lf 125907840311429) (lf 1080994218402152620) (lf 125356540198966)) (node (lf 12684992677) (lf 14966989007) (lf 1007675) (lf 139653412798566))))) (node (node (node (node (node (lf 155653) (lf 139654083887216) (lf 155653) (lf 155653)) (lf 8707709976289488437388) (lf 16040714383) (lf 16846119099)) (node (lf 112711552966797) (lf 1098977826827436180) (lf 745555) (lf 3227973)) (node (lf 5838921751) (lf 4228341815) (lf 1876069) (lf 12080930868)) (node (lf 99517413499013) (lf 56630687883271) (lf 62129856897103) (lf 139650191573046))) (node (node (lf 1597587) (lf 16040583343) (lf 14027432081) (lf 1148555359906676926)) (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 794701) (lf 3178845)) (node (lf 180232) (lf 1144019871287689390) (lf 1099008066820014244) (lf 15302156388)) (node (lf 127004935774343) (lf 114362498449544) (lf 140203773452463) (lf 15033172035))) (node (node (lf 13221666949) (lf 106114751766673) (lf 14698602707) (lf 3326211)) (node (lf 1946329107) (lf 4362575931) (lf 8523620447) (lf 11275468816)) (node (lf 846764701413179532) (lf 1153027620231151792) (lf 130857387475110) (lf 14362673238)) (node (lf 385069) (lf 1925327) (lf 9445818464107209818288) (lf 125358553464916))) (node (node (lf 7305658333200028598407) (lf 12550840499) (lf 1761367) (lf 3309863)) (node (lf 117110136348821) (lf 106115557138605) (lf 1008928926708973774) (lf 100066027552796)) (node (lf 811043) (lf 55531042021381) (lf 1941613) (lf 126455917625396)) (node (lf 1417261) (lf 1695823) (lf 2056371) (lf 15772418144)))) (node (node (node (lf 286727) (lf 7449485359) (lf 62127843434513) (lf 892989)) (node (lf 1140973575) (lf 34638307680295) (lf 14967070875) (lf 3211591)) (node (lf 5838921751) (lf 69823216672815) (lf 57731139018789) (lf 12886237248)) (node (lf 8412490009117514285188) (lf 15503843527) (lf 69826438291535) (lf 117660629778496))) (node (node (lf 2483101701) (lf 62126769446959) (lf 15101206673) (lf 141303419248833)) (node (lf 5570207763) (lf 8254890043) (lf 696349) (lf 3211625)) (node (lf 102814874558611) (lf 4362584124) (lf 56631493189671) (lf 1335403)) (node (lf 8486285992611741450374) (lf 13960249480) (lf 9372022478413690945710) (lf 15435874371))) (node (node (lf 1543577607) (lf 132503030800529) (lf 1744981) (lf 3227913)) (node (lf 3557007381) (lf 35738221977629) (lf 69825364418639) (lf 9664225296)) (node (lf 51681207468054) (lf 1153027620096835744) (lf 7584161895) (lf 1376363)) (node (lf 876603) (lf 1679437) (lf 1007699) (lf 131955623329876))) (node (node (lf 1188959098322862084) (lf 12550824083) (lf 47834259308566) (lf 3309867)) (node (lf 954862087519248530) (lf 864795044787617948) (lf 6510329936) (lf 116558702215196)) (node (lf 1859747) (lf 15369609413) (lf 7584194605) (lf 139650057355316)) (node (lf 4094009381) (lf 6375989319) (lf 1126034062429536434) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 12396716465226540220432) (lf 69827176546398)) (node (lf 1187857) (lf 34088551759894) (lf 6510305365) (lf 3162443)) (node (lf 100065692762246) (lf 106115691405495) (lf 468429893160960036) (lf 1597603)) (node (lf 56628540137479) (lf 15503777927) (lf 110621361574202983892762670) (lf 12885778496))) (node (node (lf 4630814725) (lf 11216124835161333678124) (lf 1728595) (lf 141303352131776)) (node (lf 14161191059) (lf 12685107355) (lf 53332690034775) (lf 3211631)) (node (lf 119859250954395) (lf 106115691421873) (lf 468430992672604198) (lf 17046683683)) (node (lf 97318121824393) (lf 745539) (lf 508967238281003088) (lf 1597547))) (node (node (lf 4764917767) (lf 1466419) (lf 117112149942421) (lf 3277077)) (node (lf 5704687637) (lf 4362575901) (lf 105785658228184424664186958) (lf 125353990062096)) (node (lf 123708011454621) (lf 680003) (lf 893035) (lf 100067638165556)) (node (lf 1532077) (lf 7315497029) (lf 679987) (lf 126458199326806))) (node (node (lf 11342520453) (lf 33538661720085) (lf 122609976533143) (lf 3309873)) (node (lf 188435) (lf 4362592315) (lf 140752589668512) (lf 126454307012636)) (node (lf 10773132750418740527108) (lf 15369543813) (lf 132507057823949) (lf 116560447045686)) (node (lf 12685025453) (lf 7449731087) (lf 2056315) (lf 15435915366)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 132506252353743) (lf 1153061709118554334)) (node (lf 216182128902242312) (lf 104465887019174) (lf 745501) (lf 3293515)) (node (lf 1476558856) (lf 140200686117039) (lf 1099008066820260004) (lf 14362632278)) (node (lf 96218610196615) (lf 14027382981) (lf 140203907735759) (lf 14227767363))) (node (node (lf 10000375941) (lf 106114751783057) (lf 102157552558725185994768402) (lf 3227907)) (node (lf 12013756563) (lf 9224227824150620029082) (lf 69825498701911) (lf 3187075)) (node (lf 4093878293) (lf 141300197744801) (lf 131407143297191) (lf 12886278208)) (node (lf 792726454291169416) (lf 1794253) (lf 132507192107217) (lf 17046683715))) (node (node (lf 13355786375) (lf 3959873587) (lf 134154714497172) (lf 3309861)) (node (lf 117108525670547) (lf 95507501207548606221221916) (lf 140202833862871) (lf 10469269532)) (node (lf 1335331) (lf 1728707) (lf 1941739) (lf 116560312827956)) (node (lf 1925295) (lf 15906480325) (lf 2007251) (lf 139652339056726))) (node (node (lf 86321394720901) (lf 32988905898004) (lf 122060220711062) (lf 3211583)) (node (lf 450583) (lf 69823350956087) (lf 1859683) (lf 139648446742556)) (node (lf 125905692598437) (lf 125908377182341) (lf 1080994218401956012) (lf 126456051843126)) (node (lf 11611185293) (lf 16040730831) (lf 8523833435) (lf 16107044971))))) (node (node (node (node (lf 286725) (lf 1433647) (lf 1712209) (lf 1007725)) (node (lf 918828891648401540) (lf 9002857884217955877012) (lf 1007707) (lf 3293509)) (node (lf 5838659603) (lf 69823216705591) (lf 59930162520101) (lf 12214255651)) (node (lf 125906229502117) (lf 12027664488512300269574) (lf 62129856897071) (lf 12885450816))) (node (node (lf 873787397950718084) (lf 16040452239) (lf 132506252353741) (lf 141304358904033)) (node (lf 1204243) (lf 1531963) (lf 6510190621) (lf 3277149)) (node (lf 163848) (lf 1144019321196298414) (lf 1892455) (lf 15435874339)) (node (lf 127005875364007) (lf 114362498449544) (lf 9372026984762366017742) (lf 15033983072))) (node (node (lf 13221798021) (lf 132504104607917) (lf 14430134419) (lf 3350935)) (node (lf 3556941843) (lf 4094124085) (lf 69825364451415) (lf 98965710602256)) (node (lf 6375858199) (lf 1153027620231151776) (lf 1071983720075411622) (lf 15033761888)) (node (lf 483373) (lf 1794243) (lf 1153054011731607728) (lf 126458065109076))) (node (node (lf 1122313) (lf 12148170899) (lf 52232641372183) (lf 3162411)) (node (lf 117110136283269) (lf 106115557138589) (lf 1144037465621479630) (lf 105563585773596)) (node (lf 1351843) (lf 11953868503918561476612) (lf 7584194661) (lf 12080472116)) (node (lf 3288703013) (lf 5436465223) (lf 1859795) (lf 131956428636256)))) (node (node (node (lf 548871) (lf 4228243495) (lf 62128917192781) (lf 8188166204)) (node (lf 9961593105863934074886) (lf 34088551858214) (lf 14698569883) (lf 3227975)) (node (lf 47832446984199) (lf 8523341879) (lf 59930162274341) (lf 548899)) (node (lf 8412526040113556504708) (lf 13893165191) (lf 69826438291503) (lf 123158187999296))) (node (node (lf 4630585349) (lf 35737416605713) (lf 16174948497) (lf 141304291786976)) (node (lf 5570224147) (lf 4228341811) (lf 630813) (lf 3228009)) (node (lf 120407060603027) (lf 35738289143856) (lf 61029808136231) (lf 1925283)) (node (lf 8486322024707295297670) (lf 876621) (lf 1974385) (lf 15436636262))) (node (node (lf 2617319431) (lf 8855301943827497320616) (lf 5704933445) (lf 3326217)) (node (lf 5704491029) (lf 4362575925) (lf 6376054863) (lf 13087408144)) (node (lf 51681207435278) (lf 1597507) (lf 7584161893) (lf 1925288)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 1007667) (lf 139652204838996))) (node (node (lf 11342520455) (lf 6863008549520194945170) (lf 51682885550102) (lf 3326251)) (node (lf 954862087049461892) (lf 851282596235411612) (lf 123710025113761) (lf 117658213859356)) (node (lf 1351717) (lf 13758931077) (lf 7315693645) (lf 105565330604086)) (node (lf 7315234853) (lf 7449731143) (lf 16443547861) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 11879702695) (lf 15101206735) (lf 69827176546366)) (node (lf 26939175854089) (lf 279253416822489110) (lf 794715) (lf 3195211)) (node (lf 117657878806662) (lf 140200686117051) (lf 486444291670442020) (lf 14227767331)) (node (lf 10846928735012479320070) (lf 127008023109831) (lf 140203907735783) (lf 15772155968))) (node (node (lf 10000343173) (lf 11216124826914795126800) (lf 5839167571) (lf 3162371)) (node (lf 10403111059) (lf 16845873339) (lf 69825498701915) (lf 3285391)) (node (lf 981886983818403986) (lf 141300197744829) (lf 495453140528185382) (lf 17046986878)) (node (lf 97318121808009) (lf 12175328519692063703106) (lf 508967238281003056) (lf 1925315))) (node (node (lf 4765048839) (lf 3691421747) (lf 134704470204565) (lf 3293467)) (node (lf 46732801122309) (lf 4094074925) (lf 123710025195735) (lf 9664552976)) (node (lf 123708011454609) (lf 811075) (lf 909419) (lf 105565196386356)) (node (lf 1925293) (lf 893005) (lf 67076786634802) (lf 14362173526))) (node (node (lf 11342585993) (lf 32988906012708) (lf 122060220809414) (lf 3227955)) (node (lf 3691175955) (lf 69823350956091) (lf 1153045214564843680) (lf 10469859356)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 132507057823917) (lf 117659958689846)) (node (lf 11879686285) (lf 4058707078566841466894) (lf 1040507) (lf 15772467302)))) (node (node (node (lf 1335431) (lf 12819226791) (lf 123709085573265) (lf 1153061709118554302)) (node (lf 360314359609671688) (lf 104465887019158) (lf 6510256205) (lf 3342667)) (node (lf 1476558856) (lf 140200551866551) (lf 1062975421309026468) (lf 15033172003)) (node (lf 127005338443943) (lf 13356277897) (lf 140203907735727) (lf 14228676692))) (node (node (lf 11074117765) (lf 132504104607919) (lf 14430150867) (lf 3252619)) (node (lf 14161240211) (lf 1548349) (lf 6510338135) (lf 3219847)) (node (lf 88521223397517) (lf 106115557105825) (lf 130857387704518) (lf 1376323)) (node (lf 92919873962120) (lf 1925325) (lf 1153054011731837136) (lf 17047249022))) (node (node (lf 11208417415) (lf 3691405331) (lf 1098995421161226388) (lf 3326245)) (node (lf 117110136283283) (lf 106115557187765) (lf 140202833862863) (lf 10940022812)) (node (lf 303139) (lf 1859779) (lf 1958123) (lf 117659824472116)) (node (lf 1532067) (lf 13758931085) (lf 2007219) (lf 125359358771296))) (node (node (lf 112710479126669) (lf 846776247694688404) (lf 999917328870719638) (lf 3350935)) (node (lf 712727) (lf 4362592303) (lf 6913040483) (lf 1376291)) (node (lf 99517145063557) (lf 8412670172895966150788) (lf 1067481769849749676) (lf 12214689846)) (node (lf 15906218149) (lf 16040714439) (lf 8523833403) (lf 16108052592))))) (node (node (node (node (lf 548869) (lf 3288719399) (lf 62128917192783) (lf 8255283261)) (node (lf 918828892453707908) (lf 1098981675319459988) (lf 8255168603) (lf 3342661)) (node (lf 47832446984211) (lf 8523341883) (lf 55531981545509) (lf 12215148598)) (node (lf 125906229436549) (lf 12027736546106338197510) (lf 69826572574799) (lf 13087801408))) (node (node (lf 1089541) (lf 1450033) (lf 123709085556881) (lf 141304358904001)) (node (lf 1543675923) (lf 4228358203) (lf 794653) (lf 3318163)) (node (lf 1269787) (lf 1581121) (lf 61029942616135) (lf 15436374118)) (node (lf 127005875298439) (lf 13289160840) (lf 8855513644349823500462) (lf 15301640259))) (node (node (lf 7231862348606289805445) (lf 106114751733905) (lf 14698569875) (lf 3178761)) (node (lf 5704425491) (lf 4094124061) (lf 6376087639) (lf 100065222246416)) (node (lf 34086605471758) (lf 9445602264933595480224) (lf 62129454243941) (lf 15302197348)) (node (lf 483375) (lf 1925339) (lf 1153054011597390000) (lf 14227955796))) (node (node (lf 1140924423) (lf 12550856883) (lf 51682885648454) (lf 3195179)) (node (lf 810733704834072708) (lf 106115557073053) (lf 1144036915530088654) (lf 10469531676)) (node (lf 1368227) (lf 11953940561512599404548) (lf 62129722662957) (lf 15772057652)) (node (lf 4094042157) (lf 6376005711) (lf 1859763) (lf 139653010145376)))) (node (node (node (lf 548883) (lf 3154436111) (lf 62127843418129) (lf 2089087)) (node (lf 113261375783055) (lf 34088551858198) (lf 16846119067) (lf 3293511)) (node (lf 118209782145171) (lf 8523341871) (lf 486445941139456068) (lf 1597475)) (node (lf 1368103) (lf 15503909063) (lf 110620845065368920025317422) (lf 125357211287616))) (node (node (lf 2483200005) (lf 62126769446957) (lf 132506252353681) (lf 141304291786944)) (node (lf 10134659219) (lf 8254906427) (lf 12839366270349736509468) (lf 3178861)) (node (lf 102265051635858) (lf 4362584112) (lf 495453140528414790) (lf 16107044899)) (node (lf 97318121824421) (lf 647235) (lf 62129856946257) (lf 876611))) (node (node (lf 4764803079) (lf 8855234388183685070992) (lf 5704818709) (lf 3293453)) (node (lf 3556941829) (lf 35738221912093) (lf 8523604055) (lf 116557896908816)) (node (lf 106113677893777) (lf 565315) (lf 1621357445551800420) (lf 16107503728)) (node (lf 1433773) (lf 663629) (lf 811091) (lf 123159664394326))) (node (node (lf 92918464454789) (lf 1482805) (lf 423386199232135190) (lf 3178801)) (node (lf 954862087519248516) (lf 1564735) (lf 140752589668560) (lf 123155772080156)) (node (lf 55528894341157) (lf 15369674949) (lf 7315693613) (lf 12214362166)) (node (lf 7315365933) (lf 5302181903) (lf 16443547829) (lf 131956697071716)))) (node (node (node (lf 1335429) (lf 12819243183) (lf 16174948559) (lf 69827176415294)) (node (lf 44531361898505) (lf 105015642841239) (lf 6510305309) (lf 3244363)) (node (lf 117659959222418) (lf 106115691372719) (lf 486445941139210276) (lf 14228414548)) (node (lf 10847144907794593103878) (lf 127008023044231) (lf 132507192058063) (lf 131954281152576))) (node (node (lf 11074084997) (lf 106114751783081) (lf 6107619411) (lf 3187075)) (node (lf 12013723795) (lf 12819325083) (lf 6510338139) (lf 3342703)) (node (lf 119859250946194) (lf 106115691323553) (lf 495452590436827174) (lf 12080971828)) (node (lf 792726454291169416) (lf 1695949) (lf 508967238012370992) (lf 16107044931))) (node (node (lf 10134560903) (lf 3959857203) (lf 134154714497220) (lf 3178789)) (node (lf 83418980840616371454885892) (lf 4094074909) (lf 140202833862875) (lf 15771762704)) (node (lf 105563922071696) (lf 1614019) (lf 876643) (lf 12080144436)) (node (lf 1433763) (lf 14027432133) (lf 2056437) (lf 15772336214))) (node (node (lf 756683911430455428) (lf 32988906012692) (lf 122060220809366) (lf 3309875)) (node (lf 5838659603) (lf 35738356211759) (lf 1153045214564843680) (lf 15771861020)) (node (lf 99517413531813) (lf 117111747289221) (lf 132507057627309) (lf 123157516910646)) (node (lf 15906250925) (lf 14027448519) (lf 1007707) (lf 131956831289446)))) (node (node (node (lf 1597575) (lf 16040452263) (lf 15101206733) (lf 1153061709118423230)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 794709) (lf 3178833)) (node (lf 180244) (lf 140200551833775) (lf 1099004218327990436) (lf 15033720928)) (node (lf 100616656707719) (lf 14027366537) (lf 132507191861423) (lf 14362001475))) (node (node (lf 13221601413) (lf 106114751766697) (lf 14698586323) (lf 3260675)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 69825498701903) (lf 85771570872336)) (node (lf 846764701413228692) (lf 141300197728433) (lf 130857387704486) (lf 1597608)) (node (lf 96768366002312) (lf 1695939) (lf 1153054011731837104) (lf 117661971955796))) (node (node (lf 13355901063) (lf 92484965266054652776169490) (lf 1098995421161226388) (lf 3211559)) (node (lf 99516339626117) (lf 106115557187741) (lf 140202699612375) (lf 11275567132)) (node (lf 319523) (lf 1613893) (lf 1925347) (lf 123157382692916)) (node (lf 1925307) (lf 15906480269) (lf 2056419) (lf 126458870415456))) (node (node (lf 95118293049477) (lf 1098981675319574692) (lf 1794139) (lf 3178821)) (node (lf 3691175943) (lf 69823350956079) (lf 15504023779) (lf 1376419)) (node (lf 125906229469349) (lf 1630279) (lf 1957999) (lf 15772074038)) (node (lf 15906349229) (lf 16040845519) (lf 17114816731) (lf 17046683755))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x119a402c2f90655 0x1e02403c3810972 0xa1a404c77b0a96 0xba413ec27d0bba) (w 0xa720c1c0df0306 0x5f413e428784c2 0x17d430b480b81be 0x11a2407c30d101b)) (q (w 0xc6c0f04811886a 0x172c30b4813862a 0x205e31484f8902b 0x11b2042c3dd0109) (w 0x34c13b4819897a 0x11d240ec2551037 0x130c407481f89c2 0xf761ee81409043))) (q (q (w 0x147628e85d90a45 0x47a291c5e70a7d 0x178430d48238206 0x209e2e6828e904b) (w 0x1162414c5d308d1 0xa3a22cc4610bb6 0x20ae085846184aa 0x11a2416c10b08d5)) (q (w 0x20be21a810b099e 0x20c626c838908f5 0x20ce072837108b9 0x206241ac0cb04ed) (w 0x13f4297481981fa 0x20e635e8694906f 0x119a41dc42909dd 0x152c2db483d886a)))) (q (q (q (w 0x21060d08540907f 0x1cec3c8876d071e 0xe3c2a048438f16 0x211e1c78478908b) (w 0x184a424c5f50c25 0x2136233884b8b96 0x1142427c36908ad 0x17d430a4851886a)) (q (w 0x5fc3f681e090a7 0x11ea42ac16502ee 0xbec30b48578722 0x215a42dc5f510b3) (w 0x15243ee485d89b6 0x21860bb81e090bf 0x9e2431c23f03c1 0xda422c486584aa))) (q (q (w 0x21a6124834a90cf 0xcba435c42909f1 0x1a9c34d486d85de 0x21be0e683b50cd6) (w 0xa02438c19f053d 0x21d606e887384ca 0xfce1f783f31099 0x92426c2490685)) (q (w 0xbbc14e48778722 0x734322866c90f3 0x21ee2c086188cdb 0xea243ec2610501) (w 0x78243fc3a707ae 0x36c22c488183e2 0x9a4012488386d2 0x221e0d08542910b))))) (q (q (q (q (w 0x782444c1990541 0xd6443b488b863a 0x5940b381bc90ef 0x215e26a8856911b) (w 0xa7a447c5fb0c2d 0x174c22848918bd2 0x19ae33581cc9127 0x171244ac1a3037d)) (q (w 0x38c14048978c56 0xe4c442829e9133 0x4b424848858342 0x5dc0e0489b888e) (w 0xa7c383489d847e 0x6fa44fc16702d2 0xdbc28f48a18492 0x180e30185ea9147))) (q (q (w 0x1aca452c4bd08cd 0x163c359c3b51072 0x229e180832e9073 0x4433486b90c75) (w 0x147c0fe857a9153 0x7f40e048ab8a32 0xa0a456c57b03ee 0x95413a486190c2)) (q (w 0x22c635c8696915f 0x119a459c5c90a21 0x1bc0e048b58976 0x22de17d832e80df) (w 0x190a45cc2550519 0x99c2f546438c8a 0x21ce06c88728c8b 0xd1245dc26703c1)))) (q (q (q (w 0x15943c048bd8626 0x15dc1e448bf8ef2 0xd642e285bf07ee 0x17140fb85bc9183) (w 0x23162de857d1187 0x11b2463c60103c1 0x15ac30648c98206 0x233620884ea9197)) (q (w 0x42467c0cd0dc1 0xd0a31dc63d0c76 0x15f231ec21d042a 0x23462df85c507b2) (w 0x9fa469c4430c05 0x6740f048d584c2 0x2366069886491af 0x2352454c8a90399))) (q (q (w 0x19a40e648db830a 0x237617786228cd3 0xed246fc5c90a1d 0xb740f046978d2e) (w 0xba417081e091c3 0x178c15a886091c7 0x3ec08f48618ac2 0x239e449827891cb)) (q (w 0x9e2474c1f90501 0x34c46748eb81a6 0x21662e68858919f 0xa4a476c35f08a1) (w 0x18d400848ef81f6 0x30414046358c6e 0x23be18688ee8c6f 0xd02478c0b90bd5)))))) (q (q (q (q (q (w 0xc6430e48f3857a 0x23de177828691eb 0x23aa463c561118d 0xa4247cc15d02c2) (w 0x99c15d48fb81f6 0x23fe060811e91fb 0x1b8a480c2f90525 0x95414849038942)) (q (w 0x241e25e87da920b 0x242623585d30521 0x492485c37b0a3d 0x12f4275490d819e) (w 0x24461bd8458921f 0x244e3a184bb0ea1 0x245622082690bd5 0x183248bc43d08ed))) (q (q (w 0x238248cc56b05aa 0x7e417548e185c6 0x112605c84489237 0x247628f83db0a35) (w 0xcc248fc35f08b1 0x10f422e4921859a 0x249616983309247 0x249e26783010c2d)) (q (w 0x24a62e283d90b7d 0x157c3da84490bd5 0x452224c561078e 0x14ba495c021003a) (w 0x2382496c46b0b9e 0x24be1a483450476 0xd141a582431025 0x24ce2f385209263)))) (q (q (q (w 0x45249ac5810c25 0x78249bc0150026 0x7cc12749398b46 0x24ee1a483450436) (w 0x11d249ec4d908e9 0x11e249fc44309aa 0x250e0878941888a 0xc644a2c4db0c3d)) (q (w 0xb7c17381e0928f 0x252e27e85309293 0xd2a340c6bd0d01 0x18414f494d82a6) (w 0xff42d4494f80be 0x162c2c6886e92a3 0x25562e7853292a7 0x6aa4abc4ff0a7d))) (q (q (w 0x17a4448829d043a 0x256e2c0894a92b3 0xd224aec4cf101d 0xc5c4a4495f847a) (w 0x22f24b0c3490696 0x91411e81e11292 0x172429748bd92c2 0x259620f84f892c7)) (q (w 0x18324b3c4d509e5 0xdfc2a249698aca 0x25b6177880c92d7 0xa0c14082b11235) (w 0x25be10a83489237 0x11aa4b8c1a50535 0xc4c0f0495592aa 0x25d61af83a292e7))))) (q (q (q (q (w 0x9f24bbc3190535 0x251a4bcc035006e 0x1dc1d449478c52 0xa6402e81a892f7) (w 0x133c406497d843a 0x2606060827c92ff 0x1502440c2171101 0xc941a0498380b6)) (q (w 0x261e2678810930b 0x26262ec85e704fd 0x179c141498b8a36 0x10a42e2498d8bb2) (w 0x190e3218010931f 0xa6a4c8c4db08f5 0x23d24b7c31712de 0x69c14f49938bae))) (q (q (w 0x265e1588322932b 0xa0a445c31f1115 0xa6a4ccc5ef030e 0x87414f499b843e) (w 0x265c4cec261050e 0xe4c1d44997850e 0x23a64748282933f 0xa824d0c4db08ed)) (q (w 0x16d24d1c18f05de 0x85415049a58b02 0x26a64458286934f 0x249a4d5c4fd0a65) (w 0x265c14049278bea 0xc64143499784c2 0x26be463861c935b 0xa0c22e836f0315)))) (q (q (q (w 0x26ce21483a89363 0x45e08c801b022d 0x4660e781d905d9 0x14f2176c5e30c39) (w 0x269c1a449b589fe 0xe4c4d949a7862e 0x26e616986e2936f 0x188430f859d118d)) (q (w 0xa3c177861e9377 0x1a0a4dec5cd0be6 0xd9c458c3b51162 0xb8c122834a937f) (w 0xf40fd818a9383 0x21601f80849387 0x270a4bec16712f9 0x5a413649c382ca))) (q (q (w 0x16ae2ae85aa84db 0xe622d2c55d0b49 0x15742d3439986b2 0x14061ae85008b4f) (w 0x6a21bec35706f9 0x59c0d641a982ce 0x6ae0b381aa835b 0x15ea2d4c55d0b51)) (q (w 0x156c2bc457b8ab6 0x15f62ad857c8af3 0x6220c5c1650315 0x5940c6418982ca) (w 0x22060b28880831b 0x15c24a8c55d12a1 0x57c0ca45718aa6 0x65e0af8196832b))))))) (q (q (q (q (q (q (w 0x10ea12fc16104bd 0xd3c1b3443b86a6 0xe161a8838486cf 0x5ca1c3c351070d) (w 0x15542c8417382ba 0xd961a783648b23 0x163a2c9c5550b25 0x5740ba458f8aaa)) (q (w 0x2256036889482eb 0x242a451c5ed1145 0x42c480490b8bda 0x23060ea88c09203) (w 0x22b2430c5d710c1 0x151c4ad48ad8ab6 0x22161ac888492b7 0x254a1f9c4cb07e5))) (q (q (w 0x190400849538aaa 0x18e631c80108c83 0x732008c63f0021 0x199c0e6463f8cca) (w 0x199633a825e839b 0xed212fc67704bd 0x1a541da46678d26 0x19de34c83b48ceb)) (q (w 0xed2349c69b0769 0x1a8421d43b58d3a 0x1a2635d86888877 0x199a31fc6bb0c7d) (w 0x1af431c46678d76 0x73635e81cc8c73 0x192a33ac6bd0ce9 0x1ae432c464b8d72)))) (q (q (q (w 0x198635c86608cb3 0x1a32341c6b90d05 0x1ae4356468d8d72 0x199635c86648d2b) (w 0x19da008c6b50021 0x1a9c32746778d6a 0x195635386548c9f 0x1a3a342c6a70d09)) (q (w 0x1a9c320468f8d4e 0x1a4e35386928c83 0x193232ec67d0cb9 0x1ed4012464d8cfa) (w 0xefe1df80248cfb 0x921adc35b0049 0x1c3c012435786ae 0x1a6e3d980248d33))) (q (q (w 0x921a6c34d0049 0xd74012435986b2 0xee61dc802486bb 0x921e2c3c50049) (w 0x1ea4012469d8e7e 0x1a9e3ce80248d43 0x92356c7870049 0x1ee401246b58f7a)) (q (w 0x1aee3d080248d73 0x9235ec7710049 0x1e94012470f8f5a 0x1d663ac80248e7f) (w 0x92366c6cd0049 0x8c1e440258dd2 0x1ba638983c88047 0xf2200cc0190791))))) (q (q (q (q (w 0x1cb4374401f803e 0x19f6396867c8793 0x1a62280c16b0a01 0x1cac34d469982b6) (w 0xd36388834c8d37 0x1a721aec16b06b9 0x1c8c350469d8dfe 0x1a9e38b86a68d43)) (q (w 0x1ad2356c70b0d59 0x1cc435c46b58e6a 0x1aee38d86ba8d73 0x1c3a35ec7070d79) (w 0x1c7c39f46e98e4e 0x1c4e38187588e1f 0x92360c6c10d99 0x174413c40258dba))) (q (q (w 0x96412b88a88d9b 0x10a41b783aa8e7f 0x10a41b983aa8eb3 0x1e1e085828e8ee3) (w 0x137400f479d85f2 0x7c40c647a189ae 0x1e960d18895037a 0x180447482eb0501)) (q (w 0x95413b47a98bc6 0x5fc13282828f5b 0x1ed6445829c8f67 0xb2c3dcc3010655) (w 0x7a41e9886e8f7b 0x271628885130aa6 0x1a4a4e3c5950b7d 0x1d8a4e4c4cd098e)))) (q (q (q (w 0x1e0a4e5c7690b02 0x1e724e6c30105f2 0x8c419749cf84aa 0x274e0be828293a3) (w 0x27563b4854d0ec1 0x275e3f8854d1005 0x27663bc854d0f01 0x1f2a3d4c5d70f51)) (q (w 0x1fda4edc7c30a9a 0x1b824eec5490a9a 0xd6a4efc2cd05a6 0x13ba4f0c891033e) (w 0x20124f1c4dd0836 0xb2c40249e585a6 0x279e0d0853e8597 0x25ca4f4c4ff0b2a))) (q (q (w 0xd2c1a2823b0486 0x27ae020827e92e7 0x50a4f6c67f06c9 0x9da4e1c27d1386) (w 0x3d431d48939126 0x12d625a888e93df 0x1036203840d0769 0x22a2447c0d90d4d)) (q (w 0x15542da48a984b6 0x33408f49f18aa6 0xa3a4fac0fb13e7 0x27e607a89f784ba) (w 0xed24fdc0c108a1 0x3cc08f49fd87e2 0xa3a500c0c713ff 0x443294a038ba6)))))) (q (q (q (q (q (w 0x374072834c8023 0x2816071845a8ca7 0x1902503c389103d 0x16042974a098186) (w 0x1ab2506c4fd1417 0x283e00c801f0046 0x200400c801f0d69 0x1ec03880a29423)) (q (w 0x285618386169427 0x175250bc5110fe1 0x14443904a19889a 0x27ba50dc15d02c6) (w 0xe3c37949ef81fe 0x287e08886b4943b 0x143a510c0fb051d 0xd543d38a238aca))) (q (q (w 0x15643064a25869e 0x17d44b44a278aa6 0xb6e33c82da9453 0x175233cc3190c45) (w 0x17c44194a2b84b6 0x82410586149067 0x8241058618945b 0x104c333869e945f)) (q (w 0x1a7e1c784748827 0xc41b286430d0d 0x19943344a31869e 0xb8c4dd42ad855a) (w 0x189c18c8a338686 0x28de2e88532946b 0x28e610482070525 0x14ca008c01101ad)))) (q (q (q (w 0x81c4a540d780a6 0x13f42884a3b8416 0xfac1f8852e947b 0x35e02880d6947f) (w 0xd92520c0fb0245 0x16542e24a43879a 0x291e27e850e948b 0x145a524c3190685)) (q (w 0x184a525c3d107aa 0x28c2526c5590aaa 0xf542874a4f889e 0x294e1c7853c94a3) (w 0x184a52ac4fd01ad 0x295e25f84eb07d2 0x29662b781e70c19 0x281252dc2f50655))) (q (q (w 0x1752502c5f1087a 0x1832282c6050a0a 0x1141ab460591be 0xb0c179832a91bf) (w 0x15bc4598a5894bb 0x8c00f86a094b3 0x16543194a5f8032 0x211a530c61f0c46)) (q (w 0x130c4064a63887a 0x299e2ca854294cb 0x117a534c4b11019 0x237a535c43d01c6) (w 0x1e5450748df82ca 0x29b617e832e941f 0x29be2a985570a1d 0xd62538c5fd0c29))))) (q (q (q (q (w 0x1ac42b84a738046 0x1adc2c74a758d26 0x29e620283a894ef 0x296a53dc5950a7d) (w 0xbfc1974a5b8586 0x16640d2853e94fb 0x28d412289ba94ff 0x1aea51ac6270632)) (q (w 0x1f5c0118019003e 0x2a0e2ef86229503 0x99406e88e91361 0x11e24d8c8330be2) (w 0xe8a542c3910222 0x19440464a8786d2 0x194642c828e811b 0x216631388131375))) (q (q (w 0x91411e8813135d 0x38c43e49af8c4e 0x2a2e2f882e51513 0x16544d785951251) (w 0x10f434f4a8d8c4e 0x2a463488384951f 0xea2549c2ef0685 0x8c5084a95871e)) (q (w 0x8f40f04a119002 0x186c4004a97848a 0x59413f4a998ac2 0x157454c4a9b82d2) (w 0x2a762f182829533 0x2a7e07180e50049 0x29ca550c2e504f9 0x1ae2539c3890722)))) (q (q (q (w 0x2a8e3fe8023003e 0x20ca552c0dd06b1 0xdb41d54aa7887a 0x3c41c7847a9553) (w 0x2a7e06e8a9e9557 0x6a2328c2fb0ca1 0x6a62a0853d043e 0xe82280c55f0a01)) (q (w 0xe82556c3a90072 0x37422e4aaf86fa 0x27ae4f582809563 0xe8a559c2230b4d) (w 0x44423d4ab580ae 0x11141ad4ab78722 0x2aee1be83a29573 0xa0255ec59b1189))) (q (q (w 0x16a255fc0e311c6 0xaf413e4ac187f6 0x29b61148a6c9587 0xa3a562ca3b065d) (w 0x13aa563c0fb05f2 0x1541c24a3f947e 0xd9c34286b09593 0x64414646b18ae2)) (q (w 0x64c1484acb85ee 0x19a432089ef159b 0xf942974acf8cd6 0x28fe51f8ad187d2) (w 0xa6a569c227037d 0xcc256ac199063e 0x13042754ad7845a 0x2b6e0cc829a95b3)))))))) (q (q (q (q (q (q (q (w 0x5ca56ec4df08e9 0x5f40e04adf83da 0x2b8e166860c95c3 0x13da09bc0b5026d) (w 0x16044244ae5882a 0x2ba62b2860495cf 0x260a4d7c595135d 0x15cc2e3498380b2)) (q (w 0x2bb61668ae895d7 0x2bbe3a3854d0e9d 0x18410f853b0355 0x2bce448847895e3) (w 0x16e257ac05b0d39 0x204c1a24af78822 0x42c4084af99382 0x2bf64c6851e95f7))) (q (q (w 0x2bfe31a867f06cd 0x62e14188e90315 0x1d24580c54b0e9d 0x2c1617383409607) (w 0x2c1e2ba81850a35 0x11e24cdc2231335 0x36434e4b09887a 0x2c361ff85a69617)) (q (w 0x2c3e2b184050b85 0x184a588c05d0355 0xfcc1fa4b138b0e 0xfd621e845687e7) (w 0x188430f899b118d 0x130c3a84b159116 0x2c661b78456962f 0x6aa4c3c0fd130d)))) (q (q (q (w 0x10a42e34b1b842a 0x2c7e06f8998963b 0x2c8627e85470a21 0x22a2585c0df1615) (w 0xa4c14789f90322 0x57c0b0828c9153 0x19ac32a8128851b 0xcbc04a822d028e)) (q (w 0x54c09186cb0f0a 0x4a6373870d02a2 0x19561a983511059 0x2c8e3d3854d1449) (w 0xd3c1a980d308a1 0xd1415b8880964b 0x21a439e48818696 0x127c3d1862b02a6))) (q (q (w 0x114406686e705ca 0x1d5c1a783530f6e 0x17d43dd4b27964a 0x2cae27986291653) (w 0x2cb622b804308b5 0x2392597c0b50225 0x32c08f4b3181a6 0x2cd6228879a9667)) (q (w 0x13aa59bc2f9065d 0x189c5944b398986 0xd4c59187b70baa 0x127c3cd4b2986aa) (w 0x1eac2a4852e9677 0x1eec30d857f0b2a 0x2c8c3db85d50bea 0x1e9c1aa835306a2))))) (q (q (q (q (w 0xd4c59585d4967b 0x122c2794b2b86aa 0x15ec4998284967f 0x1fc01e803f0bde) (w 0x54c1a681431646 0x334373812d05ca 0x2c9c2d684510182 0x1fe1dd834f06a6)) (q (w 0x116a499c6550f3d 0x1e6c3298b418be2 0x1fe246807f1687 0x115c058804301cd) (w 0x2cca5a2c48d08b6 0x2d263738b4781f6 0x2d2e12a8b2b02a6 0x3845a6c37108b1))) (q (q (w 0x1fc5a58756969f 0x11da03fc76f0916 0x122c246812d0226 0x17b45948b3c9697) (w 0x2d165a58b449653 0x2d125a5c0fb1379 0x19543cd879f1652 0x123c1378255164a)) (q (w 0x1eea247c76f0916 0x2162594c5f51696 0x1c4441087bb11d2 0x127c5a14b458f62) (w 0x1e8c2478757091a 0x1534287407f80fe 0x13d2247c355069e 0x15942474b43885e)))) (q (q (q (w 0x2d462fa85d49697 0xb440e680950119 0x297451c8123028e 0x1c341d7832f0656) (w 0x3ec17c800d0f5e 0x256093876f011b 0x23203fc07f0f0a 0x14f21d7c785024e)) (q (w 0x9f21c5c5a10716 0x165430d4b5382fe 0x2d5e32a876e96ab 0x28aa5acc17f0371) (w 0x28ae1aa83530556 0x2d6e2fa84db0f75 0x2d7626c841509e1 0x2d7e1a9835108d5))) (q (q (w 0x166c5b0c4dd0c41 0x8c00c834c96c7 0x1cf25b3c41b16cb 0xdbc22e4b6982fa) (w 0x1ece2f787b296d7 0x4d615982e50269 0x2d9a5b6c1fd0311 0x220413e4b67884a)) (q (w 0xacc17281329103 0x1cf2440c7b11102 0x2da41a64b5396a6 0x2dbe0bf873c96d3) (w 0x18ac5b8cb4b0f6d 0x54c159813296e7 0x4ce5b988810502 0x4cc159c4a70f45)))))) (q (q (q (q (q (w 0x1e9c14082e50dce 0x54c4fa86e68267 0x127c3d18b731102 0x2ec09985f10f36) (w 0x1fc5b78b690f4e 0x4d413e41338ede 0x2da612481b89103 0x26ac3db873d031e)) (q (w 0x1e9c1a88549144a 0x2dbc42387aa96df 0x220405e80b51266 0x2f409a8b52817b) (w 0x4d63b7807f0266 0x17bc09a80bb0505 0x1dbc03f8133017a 0x3043298b3480ff))) (q (q (w 0x1fe1a7835300fe 0x15243d58b2f108d 0xb5c3d640bb887a 0x143c2828512817b) (w 0xd4c1aa87a7069e 0x2c943cf879b0176 0x1d5c3b782550caa 0x2aba05dc7a700fe)) (q (w 0xbbc1474133955a 0x3841a6413581f6 0x53c05040b18162 0x101439e86cb0492) (w 0x13ac044809700ca 0x12c407d81490246 0x17d43dd86271652 0x17b421e8b6a8113)))) (q (q (q (w 0x19543cf80b10293 0x32c16b82768163 0x1e6c05886e71103 0x1d5c12a80bb164a) (w 0x1dbc1d7876f00fe 0x2c627f88a280ff 0xa0205dc36f0a39 0x107427b43af8ca6)) (q (w 0x2abe12a8a2089ef 0xcaa594c8210f75 0x2cd617c8b2f859a 0x2d9a5a9c0970245) (w 0x216c3dd4b678f62 0x2dbe1868aae90b7 0x11da27ac15309e9 0x187a5b9c47500be))) (q (q (w 0x1462559c61b1566 0x17b45b54b7586de 0x2dde21e845a96d7 0x2ddc2f88b350ead) (w 0x3045ab879f1676 0x1eea5bcc76f023e 0x17b458c4b7b861a 0x1e6c5bfc43d16fb)) (q (w 0x2dea5c0cb23093e 0x1e145c087b70c4e 0x2dcc258814a96f7 0x2dec24f879b087a) (w 0x1e7c03f812716f2 0x1dbc07d876f16ae 0x2d5e24581308297 0xd4c5bcc2550ba9))))) (q (q (q (q (w 0x105c1d54b7b86aa 0x2e0e246845a9703 0x1e7a5c2c59b0c41 0x47c32a80c116ee) (w 0x2240984b8781f6 0x2cf45bd87b70916 0x1d5c3d382551696 0x49c2eb85f10bda)) (q (w 0x22659d801b170e 0x1fc044808d0f09 0x2263b781270296 0x1e82046c5e116e5) (w 0x18a440b84f3083e 0x2cee07889f28297 0x45c21e8b5716e5 0x1fc00d8b3b0f36))) (q (q (w 0x215c4994b3b8dce 0x1e8c00d8b3b0262 0x4c63b7807f0112 0x1eec42bc4b1101d) (w 0x1e7c1c8885d08f6 0x107c278485d8caa 0x1d5c5b787ba9677 0x54c3d88a050296)) (q (w 0x107c1b583a28297 0x2c9c5918b5d003e 0x54c0a5879b0f62 0x2c9e2c088528297) (w 0x122c5b94b3d861a 0x17c08b814b091a 0x1e14098885d00ae 0x1dbc04487a3012a)))) (q (q (q (w 0xb9409f407f80fe 0xaf4402408982a6 0x2243734095827e 0x2c9406080cd0eae) (w 0x1e6c1a7835308a2 0x4c60bf8282822f 0xcaa0a5c0c110a1 0xbe40a0848d857a)) (q (w 0x54c0a88785010a 0x47c06080cd0dce 0x2163b7807f01f6 0x147c04288a30f35) (w 0x1cf40bf851b0aea 0x216c3c240858bde 0x13e4258862b0c4a 0x7c5b3485b89e2))) (q (q (w 0x2d2e214885a90bb 0x2d2a5abc36f08b1 0x4a2042c76f010a 0x201453682f91456) (w 0x1b9c0a886cb01f6 0x45c2288785019a 0xd3c00787af06a6 0x112c3b7807f0766)) (q (w 0xece3b78b4b0253 0x17941d98b190f35 0x13ba042c5ef010a 0xa940f043b389b6) (w 0x195c12082390c7e 0x15fc10881730b82 0x14bc299856303da 0x152439e85130a1e))))))) (q (q (q (q (q (q (w 0x19543cf8a950f56 0x1c343d8871106a2 0xd541a780070f5e 0x116a003c42904de) (w 0x17c432982a58882 0x1c34094879a8e1b 0x216c036870d869a 0x1e9c00380390852)) (q (w 0x1e39e876f010a 0xeac03680730e19 0x10a442d80070e7a 0x7c5b240078ede) (w 0x106c3d8885c8073 0xe63d88038810b 0x1b9a100c2010af5 0x45c0668785012a))) (q (q (w 0xd3c1a9812908a2 0x256225876f00fe 0x25208bc4ff0a3d 0x2561a7835313f6) (w 0xd441fa882d0f3d 0x2543cd836f06a6 0x1e9a04ac76f0bde 0x1e003809516e2)) (q (w 0x1d5a04ac42510b5 0x4a6003879b164a 0x1e7a1fac2fb0651 0x12c45bd846716b6) (w 0x9541a983511656 0x1c3459a87848e1b 0x1c3600387570ede 0x1e1442ec231166d)))) (q (q (q (w 0x1c340a881530d96 0x2b1c3c246cb8ede 0x119c3cf470d82a6 0x17cc24884b109aa) (w 0x1fc1a9835116f6 0x25442d8085087e 0x1c3ab82550e1a 0x4a436587b70ede)) (q (w 0x135c2ff8490810b 0xfe41fd8620812b 0xfe621f80948253 0x1c3ab80851691) (w 0xd4c5a840078ede 0xe3c2a1408586aa 0x1c3616888ca8d97 0x2dca42dc2fb051d))) (q (q (w 0xb3413a48cb8886 0x1c24f87a293f7 0x2c6620b85c49457 0x17cc3068b0f09d5) (w 0x167442c861d0962 0x1c440e7823d0636 0x20d2587c7bb0f62 0x25243ab86e704aa)) (q (w 0x1c4415e8b0f11c2 0x1c3d187850f62 0x1c15948358ede 0x204c2ee82ba8567) (w 0x20c49188c703c2 0x47c060814107ba 0x137c27080fb0072 0x1dbc03f87b10e22))))) (q (q (q (q (w 0x17c45a243dd8f76 0x2dec2ea875704a6 0x3ec08f89bd0182 0xd4c15986e707ba) (w 0x1e14515879b06aa 0x1e8c32a879f0f76 0xace41a876f000e 0x5021eec0c111c9)) (q (w 0x1b9c2e180c107be 0xe42538405023e 0x137c27084eb01f6 0x8f42ce88590962) (w 0x1eec41a82b3039e 0x1e1403f87b10e22 0x1c3d186550f3e 0x1c3d188210ede))) (q (q (w 0x189c59442b38ede 0x1e8c3b787850566 0x12341d742b3800e 0x1dbc17c8ac704a6) (w 0x28ac3cd85f10566 0x12c40468490875f 0x101420b84eb0072 0xe44036887f0752)) (q (w 0x10f400387a300fe 0x1cf41d78a2b0f36 0xaca01cc76f1266 0xe43ab8255158e) (w 0x2dfc3cf40398ede 0x1dbc24f86550f36 0x13aa003c0070f46 0x1c591407f8962)))) (q (q (q (w 0x11da003c0390f6e 0x2db428c40398886 0x2362ed85e50a3e 0x2292159c4290755) (w 0x6f21d7c35306a2 0xbbc194448d8342 0x20d610885908edf 0xa7a452c5e90539)) (q (w 0x89c19449238342 0x17bc141493385de 0x186a563c2611457 0xd445054b0f89b6) (w 0x7ec0c4435586aa 0x111c09680be9417 0x2b1e0bf8ac69647 0xdf2594c0730379))) (q (q (w 0x2cae1d08aad07b6 0x18941db841b1579 0x2d164148290957b 0x7c00c80230d4d) (w 0xe5c55c4b498f92 0x9fa55cc47b08ee 0x218a5a5c17f04c6 0x8e40df4863846e)) (q (w 0x10d42354b51833a 0xff402d839896b7 0xed25b2c3a10756 0x21ba5b3c3d50902) (w 0x652182c3050616 0x2db629785330422 0x7a5b8c4ff1081 0xa3a5bdc415083e)))))) (q (q (q (q (q (w 0x2a8a5c3c1031052 0x9da551c7fd0032 0x110c56e473f8e7e 0x2e2607e846895bb) (w 0x100c2d34b8b886a 0x178c4b74225844a 0xa4402a846a8807 0x5844fd496f821a)) (q (w 0x1bf25c6c70102ba 0x14044784b8f96e2 0x2e4618b8ada91e3 0x14c25c9c4c31269) (w 0x3944e94b958b02 0x44443849d38be2 0x2e66169832a972f 0x1a625cdc5651435))) (q (q (w 0x22c45214b9d833e 0x2e7e177897e9163 0x25fc25884770e31 0x1c244d68733101a) (w 0x2e8636d82ef1732 0x2e825d1c0650249 0x2e8614380b301b2 0x37c38a84ab0db5)) (q (w 0x67c5d0869913a6 0x47a5d0c261053e 0x3045d08ba581e2 0x2e9e18b88889743) (w 0x6842f888f10229 0xa7414d871500ba 0xcac08f82ef019a 0xaf443088e30db6)))) (q (q (q (w 0x2b1c130872902b6 0x218607e84631742 0xaec0cf80b50229 0x222c0f088f18536) (w 0x9f42eb81771352 0x1ca40ad88610502 0x1ccc2318ba104c2 0x249c3998ad5124e)) (q (w 0x5f40dc486184c2 0xa6c08782170d32 0x9845cb8199133a 0x47c06686da933b) (w 0x5f438a827d11c6 0x3c4087869913a6 0x9845cb872902b6 0x2e844308719133a))) (q (q (w 0x2e6447186da9353 0x56c0be8ad584fa 0xbbc4ce8ba10e52 0x218438c89a9050e) (w 0x7840bb8ad49753 0x1a6422280bf056e 0x26a414382ef1752 0x218438c8b97133a)) (q (w 0x2e84130872902b6 0xa6c05a8b9c856f 0x78418982bb050e 0x9f42eb817d02ee) (w 0x1ca40ad88e10502 0xadc3848ba104c2 0x98415b87091722 0xaee2588468856f))))) (q (q (q (q (w 0x6944ab48618c46 0xade15b86fc92af 0x1a62425c84b08d1 0x17a4141499d8032) (w 0x5840af82909353 0x262a5cec0fb15ab 0x40c56a498b82fe 0x2e8627f8a5295ab)) (q (w 0xa3221dc6770875 0x5dc0dc428d861a 0x2eae10d85229753 0x24d24cec01f1339) (w 0x57c5ca4bad8962 0x12ec3094b9582c6 0x15345cd4baf8bea 0x11044d84bb18e42))) (q (q (w 0x2e6e5cd87209363 0x2d2e2f782dd1695 0xade15b8b9d0e09 0x2704470881312bd) (w 0x15b41b2495f95f2 0x57400285130a22 0xadc5c6400582c6 0x2be62198b6a9383)) (q (w 0x144a5c6c01f0d31 0x175457c8721123e 0x58413c80c102c6 0x1c5415b870102ba) (w 0x21042ec845a95f3 0x1bf40d088a1073a 0xdbc39085490e4a 0x17542198af908b2)))) (q (q (q (w 0x3044e0870902c6 0x1c040ae816104f2 0x2ec257cc715056e 0x2be45cec72f16d6) (w 0x3040b185d50866 0x5740b0871504f2 0xa4257cc2b70e02 0x57c57c87050206)) (q (w 0x247c28a4af982c2 0x152439289c70ac6 0x58c0ae8b6b0e42 0x17d439982490c4e) (w 0x2ed65b587209767 0x2ecc5dbc72f0a9a 0x2c625d9c9c10e12 0x6045c64b198b36))) (q (q (w 0x152439088a30ae6 0x17142e385950e4a 0x110421f85e50e52 0x10844ce4b8d9632) (w 0x9243138b19171a 0x2676220843f0e52 0x1a640d183930a81 0x1c9439088a30302)) (q (w 0x2674397854b0a9a 0x9e24cec5e50882 0x1c244ce8bb30182 0x1c040ae81611382) (w 0x1bf42fa8733056e 0x14c45c78724933b 0x11ac430837f0afe 0x3f418c816302be))))))))) (q (q (q (q (q (q (q (q (w 0x181c50d8ad50e0a 0x1c040ae816104ea 0x1ccc2e585f3056e 0x2704384899d0bea) (w 0x7024cec71515f2 0xf6428c4a1b82f2 0x2be6133829a95ab 0x26725c6c60110c5)) (q (w 0x267615b870111f2 0x1c040ae816104f1 0xaf41a14b8f856e 0x2ee620284ea9767) (w 0x136c2794bbb8962 0x2e562a58b94977b 0x21aa452c8a508ed 0x27043848bbf82a6))) (q (q (w 0x57413a82d70db6 0x1b6e15b870102c2 0x9242618a931019 0xaf44e087090dfa) (w 0x1b6c38e815d04ea 0x1b6e0b082b70e02 0x14c421e85491769 0x2e3c06080d30e2a)) (q (w 0x18742bf85950e4a 0x1b6c399816302be 0xadc380899d0e32 0x2a4e47d87048e3b) (w 0x2ed60b0815f0632 0x5740b08bb304e9 0x180454b82b70e02 0x1b6c3998bb50e3a)))) (q (q (q (w 0x2704384872902b6 0xadc47c87008db7 0x23e61c78b708e3b 0x18725d9c99d0e32) (w 0x1ccc18c8343171a 0x152c2988b950afe 0x56c0af8bb30e4a 0x2ec437e81630e52)) (q (w 0x9d415e89c10e12 0x1c040ae86db0e5e 0x57c5498161056e 0x1a2433f415b82c2) (w 0x26ac00283ed070a 0x2c0af85491296 0x1cc34c4005933a 0x298c0d0810f1142))) (q (q (w 0x2a1439080050e4a 0x1c6438a843d16d6 0x2e3c06080d3133a 0x10f45ce82b70e02) (w 0x267438c871d0e2a 0x1c12002cb8f0182 0x1c22002c005051a 0x2e6a002c0051382)) (q (w 0x1c5421e8b6b176e 0x3044ce87190e3a 0x1c040b0815d04f2 0x1c24313872f056e) (w 0x14399815b1382 0xf7c10040058dfa 0x56e31289e28017 0x26aa0aec5f114d5))))) (q (q (q (q (w 0x15244a5415f8a92 0x58e2a48a5482c3 0x2832100c55316cd 0x152451e428d8a8e) (w 0xf7e01089b0856f 0x262a344c3c31579 0x4c3d246998bde 0x1bf62f88abe8db7)) (q (w 0x288a380c62712bd 0x79452c47058a9a 0x3ac00a80ee8e13 0x3be03686da81d7) (w 0x250236dc3bd1519 0x227c4f04715815e 0xed238cc94308f2 0x282238ec493093a))) (q (q (w 0x2bfa390c0050192 0x18945a14725800a 0x10e407b846a8e53 0x6441538ace8e5f) (w 0x1cce0028291051e 0x297a3d2c1030241 0x1340ca49418fda 0x48c0538a3092bf)) (q (w 0x11a2053c005024a 0x12cc21b898b81ee 0xd9433f86670c6a 0x54c27c499d800a) (w 0x27063158bbe9363 0x116c4f1c0e51549 0x2836221847c9413 0x190c511c4990769)))) (q (q (q (w 0x9741484a3d800a 0x130c4834a55820e 0x29662b28b20920f 0x22ce2b288b312d1) (w 0x24e252fc4a70dd9 0x1b0249cc5450aba 0x1b5c00f80190046 0x81c10885b694d7)) (q (w 0x2a4e2e58b12951b 0x11ea552c1a112ed 0x24fa55ec05700b6 0x13143094abf871e) (w 0x133c42545fb8bf6 0x131c2344aff81fa 0x209c30a44c781fa 0x2c4e3488386904f))) (q (q (w 0x1426284cb10dd 0x206e12b881a9687 0x2d9e2ec85e508bd 0x254a5c6c0fd0245) (w 0x144e24953800a 0x18d60028634938b 0x190a31cc0050c71 0x1431d4643800a)) (q (w 0x190600286408c77 0x19b2335c0050cd5 0x14334466d800a 0x18fe002863e8cd3) (w 0x21ba0e6c0050399 0x14156486f800a 0x293e0028a4e855b 0x28c2008c0050021)))))) (q (q (q (q (q (w 0x144f74a31800a 0x2b3e0028ace93df 0xc12454c0051151 0x1439f4305800a) (w 0x1cfe06d869c800b 0x2e3e3208663032d 0x19aa5cac30114c9 0x195c0ba4b9b8c82)) (q (w 0x104c116886e973b 0x42608484689763 0x279a5d9c3011019 0x18d43234bb589fe) (w 0x19840ca4bb780d6 0x7c38741958cd2 0x2efe3f180230032 0x25325e0c6430769))) (q (q (w 0x1744298494d9292 0x43c23b4bc38522 0xdc0dc4bc5888a 0x32c3754bc7837e) (w 0x59c46b4bc981a6 0x199c35184ae91af 0x184c1f385b29797 0x9cc28b4bcd8b0e)) (q (w 0x12e42598696979f 0x163e105858e97a3 0xa843da81991175 0x2f4e44586229177) (w 0xdc422c80350745 0x2e262678b8897ab 0x2f5e3fe82490e99 0x42c12a818f0529)))) (q (q (q (w 0x136c3bf853f0fae 0x12c440688010632 0xbbc2af855d09e6 0x16f214ac3370672) (w 0x2f662ad855d0852 0xa545edc49f177d 0xa561e383c3077a 0x157c2ad85ed16e9)) (q (w 0x2004483880c96eb 0x2f7623182ef0632 0x2f745efc82b0efd 0x3c45314bdd85de) (w 0x20025f0c255051e 0x2efc177831914ca 0x2f8e1e383bd0786 0x2a045f18be10efd))) (q (q (w 0xa543e482ef17ba 0xf1c1de83c3177e 0x2f864d0832497bb 0x1dfc12a828f01e2) (w 0x176c17781df03b6 0x200453484f297c7 0x2f8e1778be30632 0xc645f2c97f1001)) (q (w 0x2f7e5ef87d705de 0x2f8e1778be30fae 0x2f7e177846317bd 0x76c13680b717c1) (w 0x29a423b426d83be 0xc6414b880117c3 0x2a0421e85eb04da 0xef42b08be317be))))) (q (q (q (q (w 0xbbc2af83c70786 0x1f2419b8bdd04de 0x1fb2136c339052a 0xdfc2a1429596ea) (w 0x14fc030853c97bb 0x99422e88df17bf 0x157413e82810bd2 0x2f7a5f1c5f10abe)) (q (w 0x19f45efc55f0aba 0xccc5f180dd01ca 0x19f25f1c26d0ece 0x27ac14085eb0166) (w 0x20b25f3c55f0ac2 0x294c3eb8be9886a 0x157c2ae853d06fe 0x2a025f1cbe30f92))) (q (q (w 0xef425884cf08ee 0x14fa5f5c3c70786 0x20044068beb0532 0x176c5f1877f0632) (w 0x157c2ae8bdf17ce 0x9b43b3833305de 0x1a5c346838697bf 0x157c2ae8a5297c7)) (q (w 0x2fac3c387d697d7 0x2f7c12982610efe 0x9b6177826d0ece 0x2f5a3c3c54b17ad) (w 0x15ac2884bd7964e 0x6f4454816d10aa 0x1ff4091806500d2 0x64c123824914d6)))) (q (q (q (w 0x1d9c2e8874d031e 0x3ec5578a210526 0x77c0ed83190efe 0xf1c17787b10aa2) (w 0x9b43fa83bd0786 0x22a45eb88009153 0x1e1c13687f505de 0x254a136c26d0fea)) (q (w 0x1e1e30a880d0992 0xa72454c56b10dd 0x1f22588c29b1622 0x18725ebc81116ea) (w 0x188a5efc5610aba 0x2efc20884eb0962 0x91c5358bdf0c52 0x1ff41de83c70786))) (q (q (w 0x1574136874d0492 0x13bc3f1426d8ac2 0x20fc25884050822 0x2f7e2fa8581126a) (w 0x157c2b0843d0bd5 0x20025f5c5f104c2 0x9243fe826d17be 0xf1c1e1824714d6)) (q (w 0xef6113874d077a 0x34c535c145023d 0x2dd434c87c90ece 0x18544d285650fda) (w 0x16042ad854b126a 0xcfc40087fd0bea 0x1d34124826d077a 0x55427c426d844e))))))) (q (q (q (q (q (q (w 0xef63218b12867f 0xdfc3bf81031211 0x14fc29e818f0342 0x15742af8a530fae) (w 0x1fd4589c74d0d33 0x41c234426d84da 0xea4215825097bf 0x17ac2f887c897db)) (q (w 0x157c2b08433086a 0x12ec081865097df 0x1fb442a851a8ca3 0x157c2ad81df03b6) (w 0x157c2ae89e690ab 0x40c501882c93cf 0x2fc631188009407 0x2fb25f9c89108ed))) (q (q (w 0x89c45b4bed9366 0x2fd6113832e916f 0xaf40818637023d 0x1e5411383308c6f) (w 0x9b43ca82cd04da 0x158426d862297ef 0x5f433e4bf98aba 0xed4082864297f7)) (q (w 0xf441f488610212 0x16d42e585f70066 0x1c144b48b210b72 0x138c31287fd0aca) (w 0x158430e86230962 0x15441e383c30aba 0x13f43eb82270f62 0x1dbc58987f50a92)))) (q (q (q (w 0x4261368795044e 0xf1e13689330f29 0x1dfc271c2610535 0x42440083c707ea) (w 0x1d9c1368795044e 0x17bc42a410997ee 0x249c3ca43c78fda 0x42c43043f584da)) (q (w 0x15742b0877f0642 0x200413681df03b6 0x1dbc436829a8edf 0x89c2ee8bef07ea) (w 0xfd63b3826d0f2a 0x11244a78453074d 0xa7c5f385eb036a 0x1584130887d11aa))) (q (q (w 0xd7c38244498abe 0x1dbe017817288a7 0x1dfc31b82530f39 0x42415e83f50892) (w 0xf1c13687950fae 0x1442084cbf70ece 0x2cda1fac1eb03de 0x11261368795044e)) (q (w 0x9845cb8bfb0379 0x1dfc130829f021e 0x4245fb87670892 0x112607881228213) (w 0x1dfa31bc261053e 0x4240328637166e 0x1e541138bf70ece 0x152414a410984da))))) (q (q (q (q (w 0x15742b08b0e852b 0xafc164866c8c6f 0x21862ee829a90ab 0x1a42499c5ed0a35) (w 0x21ba587c3850c86 0x3c41514b3785a2 0x4344aa4bef85de 0x4243a649558706)) (q (w 0x5cc32c86688213 0x2fee24c8a4297ef 0x6ce02c81b30355 0x157c2ad81af0a35) (w 0x12c45d94bfd8212 0x30062f68bfc97ff 0x7540af837f17d9 0x76c0d9818f04da))) (q (q (w 0x2fb658987f50212 0x1644601c66d0d6d 0xcbc15383f50426 0x75412885ad0662) (w 0x13f4113855103b6 0x1e540af894b07da 0x30043f6829504da 0x63c58987f50e9a)) (q (w 0x114c1d342518212 0x57c1bf81db0366 0x92c3fe8109031e 0x30043f684fd04a2) (w 0x94658987f50e9a 0x18444a982c30659 0x13ac0f6848107aa 0xd7c20285130a1e)))) (q (q (q (w 0x89c3d883a70752 0xdfc27e81db0366 0x9b43ca894b02be 0x1fb4084818f052a) (w 0x2c4c3fa82511802 0x26cc3f144538e9a 0x16041bf87fd08a6 0x1fb4128894b02be)) (q (w 0x63c3a68c01052a 0x1fd40ed81090366 0xdfc4d942519626 0x6cc0c787f502be) (w 0x114e0ed8b130212 0xf1c22880d30ecd 0x18429981ab0b9e 0xacc1d4835f06fe))) (q (q (w 0x6cc0c7842908a6 0x2c4c3fa81db0212 0x1472229c2510f92 0x18bc2774591835e) (w 0x172420289350962 0x1ff42c085310b6e 0x4240c7822708a6 0x9b43078b130fea)) (q (w 0x43c43c832888a7 0x6b41cc867d059a 0x26cc3b885dd00c2 0x1fb41e38bfd0ece) (w 0x152c2a487fd0e9a 0x6cc11383c308a6 0x2c4c3fa81db0212 0x2f620d9c26d0f2a)))))) (q (q (q (q (q (w 0x2fb43f143c38c4a 0x34c166889288a7 0xf1c2c8876706be 0x76c0ea83c3049a) (w 0x42413687950ab6 0x6cc40082510f92 0x42622987ed0fc6 0x1f220d9c16d04e9)) (q (w 0x424128824d893e 0x9462c2886e8213 0x2672136c5f50c19 0xc0430c43c38066) (w 0x156c2ae85be878f 0x161631384538212 0x16462ae856111e9 0x33c3b8c0c5159d))) (q (q (w 0x114e22987fc91eb 0x4242e084051671 0x1614400855b0aba 0x1ff43ca862b0fc6) (w 0x144c56f850e8b0b 0x26ce12b8274933b 0x12fe25f858b0c25 0x1902229c58508a5)) (q (w 0xb343dc458582c6 0x1abe31f86ae9627 0x188c3b382ef165d 0x2f662ae8561140a) (w 0x58c232810316d9 0x31456f4bed89fa 0xd9432185130a1e 0x48c08f802900ce)))) (q (q (q (w 0x1a0c5ec87d717da 0xed434b865b0cc6 0x1fb427e8a3f0d26 0x1f2437b829516ea) (w 0x127c25184a70962 0x1ec42a884eb092a 0x2b7e34c87f4852b 0x1f8c31886d7052a)) (q (w 0x17042028429085a 0xc9c084855b0aba 0x16fc22987fd0e9a 0x1ff4084855b0aba) (w 0x114e52387ec852b 0x19b22adc0d31125 0x10ac27845bf8422 0x13ac24a840c8daf))) (q (q (w 0x3dc08086428ffb 0x1d9c2f885ea97b3 0x2884557825317db 0x158424f87c9087a) (w 0xb143064bfd8abe 0x279c3fa4c018bf2 0x1d3414a854b180b 0x30260f3886e980f)) (q (w 0x13c21c80290021 0x11a408f82cd05a6 0x2e3407e833108da 0x18ea605cb8b0f62) (w 0x47c02784390052 0x3f4334846d08d2 0x1ec42a88b8d14ba 0x302c14a822b045e))))) (q (q (q (q (w 0x164631485909817 0x279c3fa8ae71002 0x1e5414a87e30e9a 0x150c3fa4c0b9816) (w 0x63c14a855d126a 0xcc3994c0d8b96 0x1c1428885b503ce 0x14b43f6856512d2)) (q (w 0x24e43fa854b17ae 0x173c21c8c0d1002 0x20a40c7837f0b96 0x40c5a2846d08d2) (w 0x1cb40ea8c0b0efe 0x1ec42af855103be 0x24d46024733852a 0x20042fa82950e9a))) (q (q (w 0x1f5c3f182ef17f2 0x2f1433e4c058e66 0x1bdc130880b172e 0xaf416682d30ece) (w 0x136c4a387950656 0x1d342b0880d1002 0x301439987d70fc6 0x12642b58304980b)) (q (w 0x1ec42a8860d0952 0xbbc08488f30bea 0x203c3bf48f3852a 0xbbc5fc8801180a) (w 0x302e39987d70fc6 0xa3c129825517d9 0x158421e891701e2 0x8bc1944bed8abe)))) (q (q (q (w 0x18a41904c0f85a2 0x2034400863717f2 0x1f5c3f181df03b6 0x1cce6058c050e66) (w 0x15742a58a530fe9 0x279c3a64a538abe 0x30161af885093cf 0x143c29780550785)) (q (w 0x154415b84fd1296 0x125445843c38f62 0xcc27584a3147e 0x159427e8b210e0a) (w 0x127c3e48b750fda 0x1ec42a889e70fea 0xf0a458c2950e66 0xe043f685650946))) (q (q (w 0x24e43fa8bd70a5a 0x63c1bf8c0d1002 0x40c5a2846d08d2 0x77c39681d5093e) (w 0x1dfc14a87330abe 0x114c3fa41d59162 0x15ac34c8b7f1486 0x1a5c43780290d06)) (q (w 0x47c0918495080e 0x3ec18184eb0946 0x154424f87c90612 0xa54399874d0f62) (w 0x7543eb88b10efe 0x1dfc0ea87d717fa 0x1f5a0eac7331162 0x2dd452987c915f6)))))))) (q (q (q (q (q (q (q (w 0x153460387ed0efe 0x133c0eac1d5052a 0xf3c1ea85b28787 0xcc41178b4308a7) (w 0x154430882ff05ea 0x157e0ea82950f62 0x21ba341c4cf1001 0x13448446998456)) (q (w 0x1cce081872d809e 0xd0431482ef17c9 0x12040ea48b18696 0x19740b985169273) (w 0x132c38683b5089e 0x7543d885510bea 0x279e14a856501a2 0x29741978c0f0d31))) (q (q (w 0x200431182ef099a 0x15442ae856113ce 0x24e40ea84b10f62 0x30456387ed0952) (w 0x1a6614a87670e9a 0x1e5417281531161 0x1bdc3b381090d32 0x12a434b4699819a)) (q (w 0x48c1f587330c76 0x1a643bf8103105a 0x1ec42a880c701a2 0x1a6649c843503aa) (w 0x1a64458c0fd023d 0x22ca34cc7d70fc6 0xa0c15e87ed02da 0x1d34130887d158e)))) (q (q (q (w 0x73432f49e7852a 0x294e177832a9487 0x3c4169819f0542 0x37408f86f70cfa) (w 0x279c4e980c101c6 0x279e2f8874d04c2 0xcac4fc82d30021 0x48c014873305f2)) (q (w 0x279c3bf8103023e 0x279e3b387c90f62 0x2a625bac0c11161 0x1e541e188010c52) (w 0x754258869913ce 0x1a0a1e1c7d70fc6 0x246418245918b22 0x132c262861108a6))) (q (q (w 0x7543d885510bea 0x2fc2182c82b052a 0xb3419582ef0abe 0x754258855d0ac2) (w 0x1e522afc3c30fae 0x1f8c0ea855f0b22 0x6cc0db455f8fae 0x18843148795059a)) (q (w 0xbbc400818f00ca 0x20ac18282910246 0x157c3bf82550206 0x4242ae87d70786) (w 0x1f8c0ea84b10e9a 0xb9425586f68367 0x77c0ed8985060b 0x1fd21e1c60f0212))))) (q (q (q (q (w 0xc0414d8b270342 0x77c0ed82610646 0xc9c30782950e9a 0x8ac254886e8abf) (w 0x1ec42a88939065e 0x1f222c8c2950e1a 0x18542c3859117da 0x296c2af877f05f2)) (q (w 0x17d414a81d50962 0x2c9c49187f48abf 0xd0433e82ef021e 0x12ac37b81531016) (w 0x2fac5cb87c9060a 0x1d3414a810904c2 0x54c4fa86f6860b 0xf0e3bf87e30786))) (q (q (w 0xf0c3e4830d17d9 0x157c3ca83050efe 0x6cc3f181d50962 0xfc42b285b2860b) (w 0x17bc26987ed07ce 0x8ac3368be70d52 0x303c52e8939057a 0x9845cb832b065e)) (q (w 0xa540ea874d0aa2 0x1e545fc82ef08c6 0x20040d986370c52 0x18a419087e3060a) (w 0xc14400863717f2 0x6cc3f181df03b6 0x23cc3058bcc83b7 0x65a0efc5f5052a)))) (q (q (q (w 0xa3c02885891486 0x77c45c8615164e 0x154440e82d5058a 0x14612a82950bea) (w 0x77e0ed8b130ecd 0xa7415e825304ed 0x2b7a084c1090682 0x1d3408482ef164e)) (q (w 0x54c069811f01e2 0x12ac37b81df0f2a 0x1f8c0ed8767052a 0x424028877e8213) (w 0x1bdc0ef879502a6 0x76c3b387e30956 0xc1c229886e80a3 0x1ec42a88611061e))) (q (q (w 0x75426484d1052a 0x2c9c54787f48213 0xa540ea84b10212 0x17d402889190f92) (w 0x76c3b381b3052a 0xbbc597879480a3 0x200431b8bf90c52 0x6cc0ed876700a2)) (q (w 0x130c0ea40518fc6 0x9320d9c0510213 0x94c06082810be2 0x1dfc07d8a21023e) (w 0x18cc19a82ef0632 0x6cc400861b0c46 0x12c42d6855d0ac2 0xa5402884e903aa)))))) (q (q (q (q (q (w 0xbfc17a866a83b7 0xbbc0848bf083bf 0x754258855d0ac2 0x158433c405180a2) (w 0x2abc3bf41098aba 0x1e540d988010212 0x76c3b38051165e 0x2b7a028c1d50962)) (q (w 0xa543a680510a96 0x4262b7886e80a3 0x14720d9c0e11221 0x63c14941d5873a) (w 0xfe01f814283b7 0x160449a85c90a61 0xa561f4886e849b 0x12f408588290f39))) (q (q (w 0xc160c9895485eb 0xc8610682130a61 0xe7606f80d90d41 0x2f64321838308d5) (w 0x134e1b08a508787 0x21222a8c4850ba9 0x1576265846707da 0xed22afc64d00d5)) (q (w 0x3f42358381098e 0x10d427e83c309a6 0x1832269c74b0e7a 0x13c5c645618ade) (w 0x11ac1f583bd0b23 0x10d426980fd1022 0x22c439e80c701a2 0x188e5ec871c89a7)))) (q (q (q (w 0x1d1231bc2ef10a5 0x17e4306464d897a 0x19e617d86148bf3 0x26fa33ec02d0e49) (w 0x11ac09083eb005a 0x11441e888110902 0x1d2c39e80fd086a 0x14b414944d389a6)) (q (w 0x2e3403283a68d07 0x3f4235837f06be 0x16443214699886a 0xfac3a5873d076a) (w 0x344254848108d6 0x3f440884d3018e 0x61c34e44d3886a 0x1bde305827a8d53))) (q (q (w 0x9ea12fc64104bd 0x22c2386c2c902de 0xb442b0471d81a6 0x1d3621483a08ac3) (w 0x17e23b3c41f1545 0x268c43d477f8586 0x69c2a04795849a 0xc5c0b381e08f3b)) (q (w 0x14414e829f0626 0x15642ab85d48f63 0x1f5e53787ea8f93 0x1f8e1f283ed0b65) (w 0x26d23f6c5fd1429 0x1c2c44547f58b2a 0x1a5a400c0510632 0x26ca45cc4a90932))))) (q (q (q (q (w 0xbf433448f3858a 0xf44392491185e6 0xf4505493988a2 0x5a40b3829a92ab) (w 0x268e2ca861c930b 0x29ea4d9c9530a69 0xc6430f49e789fe 0x41e08389f69417)) (q (w 0x204a4fbc4ff0a31 0x1440f0481380a2 0x234602888d083c3 0x22aa471c05111c5) (w 0x14447048ab80a2 0x2526028894891c3 0x2582462c0511189 0x144445496180a2))) (q (q (w 0x24be028892e9117 0x623dac0510f69 0x1444b9401980a2 0x24c6028893092e7) (w 0x8a00fc051003d 0x1443d0402380a2 0x216602888588f43 0x2a5a37ec0510df9)) (q (w 0x1443804a1580a2 0x26be02889ae8e03 0x29ca45ec0511179 0x14458a4a4380a2) (w 0x218e028886294a3 0x2532539c05116f5 0x1445e9494d80a2 0x235e02888d6952f)))) (q (q (q (w 0x1c9a028c0511175 0x1c8c39a873113ce 0xb9443e48bb82ce 0xd0254cc7770dde) (w 0x643894adf844e 0x2dee17b866a962b 0xb6a5e9c9770d79 0x266c54b42db8c7e)) (q (w 0x6401186bc97af 0x8c00f86e897cb 0x189c3f24be78032 0x15fc2e24beb8c52) (w 0xb940a9886897db 0x2fc6171881290d3 0xd125fcc3490696 0x8dc11f88e11026))) (q (q (w 0x7c58a4bf997f2 0x8fc4094bfd8046 0x146a603c3450696 0x1c8a605c17b0aea) (w 0x28ae0b481651456 0x5c00e816717a5 0x26ea5e9c02102d2 0x8c34e4c0d9002)) (q (w 0x218c1a44c118032 0xc4c4314c139026 0x1d4a60ac34b068a 0x99c4784c1781a6) (w 0x2db2478c05103c2 0x1ec0234c1981ae 0x190c027846a9837 0x307e2e68274983b))))))) (q (q (q (q (q (q (w 0x31c07e8c1d1719 0x19aa60ec3b5086a 0x1b7a610c2bf0592 0x34c3af4c2385a6) (w 0x196c3428366984b 0x5941414c2782ea 0x13f42894c2982d2 0x30b606987689857)) (q (w 0x1882617c0d30ec1 0x34460e4c318afe 0x30ce2408c1d9162 0x2fe261ac4cd000e) (w 0x30d261bc62902a6 0x159428b4c358952 0x1c1261dc16d1873 0x5fc08b4c3d89f6))) (q (q (w 0x18a45fc4c3f8bde 0x222c5eb88f097f3 0x21f413e85d702ee 0x222c56d48f184c2) (w 0x98447882e911c6 0x59c495829e85d3 0x134c5ba82e891e3 0x30d413088f10962)) (q (w 0x1b9c60e42e988c6 0x12ac25484cd05d2 0xb9c60942e98902 0xb7e3148c0705be) (w 0x30ca269c0670245 0x12a43ab892b899a 0x9040f042e985d2 0x3f45994adb8472)))) (q (q (q (w 0xc644c282de97af 0xb7e0a982de980f 0x2352174c71d05d1 0x2db238ec5ef02fe) (w 0x1eec4954c1389fa 0x2c12174c2e90952 0x142495c051047e 0xba45c540519116)) (q (w 0xcb651d832c85d3 0x146a57ec17f15f9 0x89c4364b058bce 0x30ce0198938983b) (w 0x2f92608c01f1821 0xc4c0f04be5803e 0x310625586fa986b 0xcba621c2611245))) (q (q (w 0x2102622c2f70456 0x31264918c478bce 0x312e12a82cd04ed 0x41c626c20d032d) (w 0x133c1744c4f94aa 0x2f641f283b485d3 0x34427584930946 0x1ba2628c3510976)) (q (w 0x68414d4c539082 0x9245b2898e98ab 0xba61748b8a98af 0x21a2126c18f0499) (w 0x218c0e048698c56 0x228262cc17f1696 0xc5c61a4c5b833e 0x31c0688642986b))))) (q (q (q (q (w 0x314e1ae8c5298bb 0x2ed262fc5890c29 0x9d2630cb7112a2 0x163c1944c6383da) (w 0x18ac45e458f8c2a 0x31965168328917b 0x3122633c5890b69 0x7ac0ba4885910a)) (q (w 0x2b7c4f84c6984ee 0x1564267861295bf 0x14c43f94c6b8aaa 0x155c2aa818f0342) (w 0x1fac060813098db 0x1faa098ca6f08a2 0x1a6453781310bde 0x155c2ac85d504a6))) (q (q (w 0xba43b284350e96 0x1a6602a89008263 0x18543fd82ef15bd 0x25dc0a987ff117a) (w 0xb3424f87930fc2 0x12ac30686f5057a 0x15542ac872b0aa6 0x9543be874b18da)) (q (w 0x155c2ac85d504a6 0x4c617484350262 0x30544b082371291 0x24064a8853e85d3) (w 0x1f9a56fc94f0a81 0x2c0234c6f920e 0x222a638c51d0017 0x31ce14d81b703e6)))) (q (q (q (w 0x148c150822312a1 0x248e0d08c491246 0x10d44088c5108cd 0x107c1b683a292a3) (w 0x31d65c888e098a3 0x22225cfcb9f0535 0x98463a4c77986a 0x31e61cc83a498eb)) (q (w 0x28ca63dc5990a7d 0x2042519c6270492 0x16044b14c7d8976 0x31fe0a7834092c7) (w 0x16d2633ca2d18cd 0x5dc0f04c8183ca 0x320e140827d04c6 0x22a263ec10318f9))) (q (q (w 0x1ecc1ab48a98ad2 0x16d257ecc2915fa 0x1142642c5b907d2 0x2e3a643c121005a) (w 0x54c1744c89809a 0x167411c898e9917 0x15cc1b5851c991b 0x32462588b54991f)) (q (w 0x2342649c4ab0ddd 0x32564a482e70b3a 0x306217fc2ff18c9 0x15fc2a14c198fc6) (w 0x132c1c0846c98cb 0x6041b9851c992f 0x6041b9800b1933 0x326e01988928017)))))) (q (q (q (q (q (w 0x6b24a7c94f06b1 0x63c1484c9d842a 0x328611385b6993f 0x328e254849910dd) (w 0x15c2283c50708a1 0xce457c45718d5e 0x18ec488433990c6 0x329621085c68d5f)) (q (w 0x171a595cb2b1639 0x19845e84ca78aea 0x264c0cc8b0c9953 0x17742eb89771416) (w 0x5940b381b8961b 0xe0c1c08bc09957 0x32be0c98b9a995b 0xa82632c37f18c9))) (q (q (w 0x6845da8c610446 0x9e416481749963 0xd8c3114cb384ee 0x2bda311c43508a2) (w 0xbc45bd4af78462 0x21ee180887a96f7 0x30ce4498c3304f5 0x1e5623480f10f29)) (q (w 0x2c4265ac0af053d 0x147a65bc29b0c7a 0x150265cc373030e 0x218c0df4cbb80ba) (w 0x15343ee488d911a 0x168c29f4cbd8fca 0x330610d85a6997f 0x1502476c0c111d9)))) (q (q (q (w 0x96449c4cc39202 0xd4441e4939964a 0x32ae1248caa907b 0x1d92662c5490e91) (w 0x152c3f44cc796f2 0x235c65f4cc98fde 0x10242754cbf83c2 0x30861158c209997)) (q (w 0x9424abc5a312ad 0x137c50642518b06 0x293e1e88a4e941b 0x32e2603c153180d) (w 0x10dc2634cb98bde 0x26962a589a4898f 0xef2392c34f0e49 0xd4433e43bd86a2))) (q (q (w 0x23c60b488f08cfb 0x2a45ec1531179 0x1894646400b80e6 0x320e54d8c82991b) (w 0x1c62504c5f11411 0xd3c4df47198512 0x2f8e1a88be2937f 0x22a257ec5ef15f9)) (q (w 0xd4465648a98aa6 0x9462aa8250995b 0x3252004c009189d 0x13c33e4c4f8c4e) (w 0x32562f182a28cfb 0x333620f84150031 0x1b7a2c9cc030b25 0x1941d24c03819a))))) (q (q (q (q (w 0x334606686dc999f 0x135c3d080231629 0x8bc115866c8f43 0x33166628746962b) (w 0x32fa669c5e70539 0x2d6a56dcadb1182 0x15243fc4cd586fe 0x15243b14cd78fe2)) (q (w 0x217c3ef4cd98ec2 0x149e293846690bf 0x13ac33e83e50c45 0x127409288b5149a) (w 0x10d4428811f01ee 0x1c9a311c4bb107a 0x1cd241ec7230a92 0x22d60b3816b14f6))) (q (q (w 0x1be24eec9dd1991 0x32fa664c6f10a9a 0x222c14d85e704ce 0x15343914cbf8342) (w 0x88c6304cdb8e62 0x1da42a5876298c3 0x337e26b8aa299bb 0x1c3413d81710009)) (q (w 0x1c360a78960800b 0x11622ccc5990b89 0xdec4858ce18082 0x5a40b3829e99c7) (w 0xcac610832e99cb 0x339e1f583bc9843 0x16e2674c0e708b5 0x782675c1ed03ca)))) (q (q (q (w 0x6044854217842e 0xd741ac884099db 0x31866308bb49083 0xb0616082cf0cd5) (w 0x9da167c02d0a25 0x179c14d4cef84ae 0xdfc2bf82ef0a8a 0x11a4236884b102a)) (q (w 0x15fc4b584669097 0x280a40ac619102a 0x40c413857f17ba 0xeaa0edc10303b6) (w 0x10e45c7496b8856 0x10e43e481cc97bb 0xa9c0cb8b8f0cbe 0x834015873303d6))) (q (q (w 0x20ac14887a50f5a 0xa24003825510ca 0x36c3894cf18206 0x11a41858bdc99e7) (w 0xa240038b87168a 0x7941984bdd8206 0x11b267ac2c904f6 0x4341488cf780aa)) (q (w 0x33e606586de821b 0xf2400f802306ad 0x2f721bac37b06ea 0xdee0818b4519ee) (w 0x327a5eec20d171d 0x4541514cf784aa 0x33f621b846899f7 0x10e45ef4cff898a)))))))))) (q (q (q (q (q (w 0x340611886c297bf 0x340e1eb83fb003d 0x1faa53bc66d14ed 0x17a414d4d058a92) (w 0x56403a81be9a0f 0x5dc13f4d098332 0x73c0e983249a17 0x327e64f8540864b)) (q (w 0x30c2686c4d716a9 0x40c501892d05de 0x343e20a84ee9863 0x39a688c5a70c41) (w 0x107c2774d13815e 0x345e1e4835a9a2b 0x11b268cc1030245 0x40c6188d1b8962))) (q (q (w 0x34761af899c9863 0x2efa68fc4fd147d 0x172c3ca4d2186d2 0x2a6c3814795926a) (w 0xcac1178b7a9537 0x3c414e4d238662 0xe0441b4d2584a6 0x29343ff4d278b06)) (q (w 0x34ae2bf85c09a53 0x119c234805317c5 0x108c20c8c1080a7 0x1b0412381b68833) (w 0x34b618786188847 0x327a691c2c11a45 0x190a64fc37f08ca 0x198a697c0cf018a)))) (q (q (q (w 0x1cc35c4d318d1e 0x5c41674d3380da 0xb428b42cf921a 0xf5c28c4d358056) (w 0x15243c743d787b2 0x152c37c4d378f22 0x641ad4d398de6 0x1e5c2a587909a77)) (q (w 0x22341898af89a7b 0x1e5c2a6878e9a7f 0xb0639082c09a83 0x350e1d5805b0741) (w 0x351620b84210031 0x348a4c5c4391315 0x1b5a691c11f0e42 0xd543db46d782a2))) (q (q (w 0x351e267879486ab 0x23f266fc4dd19bd 0xbec0ed48fd8626 0x138e0d084e29a93) (w 0x260c291821b0375 0x98c1ab88d703c2 0xff42d3421b84ca 0x11f410f853b07fb)) (q (w 0x187c31085e1192a 0x235e26d84748a77 0x29fc29e88c103c1 0x18742ef85ff0c02) (w 0xc643138595135e 0x311e6238aa49183 0x32564a385e111ad 0x352e24f8b7f0f8d))))) (q (q (q (q (w 0x1ffc1c78c470e95 0x311e3f9877d0faa 0x6840be8c7304f9 0x304032874b04c2) (w 0x310c3a54c738246 0x3045d24d4d8fe6 0x354657187929a9f 0x311e2ac8553188e)) (q (w 0x44434d8c73023d 0x1d946a680f1021e 0x1f543be872b188e 0x222a623c7f30ffe) (w 0x1d2c5e387fb0482 0x14bc0c7854b0536 0x155c2aa872b0a6e 0x189430f829718e7))) (q (q (w 0x1fec2a5852e852f 0xdfc2ab8555052e 0x2f145b9869b08ea 0x31ca14bc9a109b6) (w 0x11d41bf82970bc6 0x136c5e28b730d36 0x2fcc0c78536852f 0x155c2aa837f08e2)) (q (w 0x13c12f453789b6 0x280408f812301a6 0x1a6c0138c730baa 0x14dc4c880f10222) (w 0x17a4219843d0f8e 0x72c2ac8bc5052e 0x136c3be87af0aae 0xa5e072899884bf)))) (q (q (q (w 0x20dc636837f15e5 0x14de2aa85490e96 0x14de29b8d4b0fd5 0x34c37a81b30f8d) (w 0x26623d7c11f1666 0x44434d82611a9e 0x3c43d78765021e 0x1ebe08781110d36)) (q (w 0x1d2c4e9849f0f8d 0x43c088869b04c2 0x13c51849998faa 0x3140918a6f106e) (w 0x26643b2811f01a6 0x3c43d787eb0a92 0xeb412f87e10a6e 0x1ffc3ea877d0aaa))) (w 0x8c34d425f988e 0x29bc01f0032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150185501824687082370019671310342),(3,1491011),(4,1324114371378864147),(5,1080989815992909957),(8,207993875794555023565875363844),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(28,122060489285782),(31,7268863929742976516229),(40,9408663730893022838934),(41,262474119405294048980687765580),(55,792726454156796037),(63,14966071376),(66,8523374642),(68,8301904127413720400020),(70,8449559153044570308740),(74,1148541614736162970),(83,378344154771554310),(88,127008962683044),(93,129757741752484),(94,30240126771220),(107,468430992672219143),(117,116560313417877),(119,1040456870329131143),(131,47832917008403),(132,2211045120615058287353740191547438),(134,423386197420032007),(139,1099005318040944804),(140,103915929854108),(148,1153061706366836926),(152,6980034645),(153,1026937277233332422),(154,12818243634),(155,119859250946199),(164,125908511531156),(165,81919455436868),(173,140203907621071),(174,968391031027835037),(175,56631627399206),(176,60480052568102),(177,56631627014151),(185,1315079681447600132),(186,1315106069726666756),(193,99517413433477),(196,810742502202318980),(197,73752887527039391577047172),(198,1026919682631049348),(202,32038674285319895036256262),(203,1324114368627269638),(212,8523413684433464918150),(213,1035923583082487942),(214,1035927981531652230),(217,125908376854661),(230,1769972931565568044),(234,1062975419496824969),(237,1040401338749927479),(239,14905541226988472623148),(240,102266259734690),(256,1837528577726857282),(267,860289795288826018),(269,38386042690662957084099721668462919812),(274,131957436235919),(294,6161784539901053427806),(296,279808000370424893023302664236),(303,69276413902902),(310,8523710524),(318,103366241058964),(323,104465887043734),(326,572019281996062790),(330,2251609936497483573855380341899308),(331,1031441424804364421),(338,134154713989267),(342,262462330902642123870004674578),(345,132506252247176),(347,59380540940324),(349,122601385639958),(352,262463238002875734110222065670),(357,35737819324445),(359,468429893160837125),(365,262462633392378466706752110620),(367,9408852893622244491421),(372,77378373722800370482413725),(374,1153061708312854707),(378,53332152950839),(383,572024227247915055),(386,468430991934283783),(400,468430992672546863),(402,139650796011693),(406,31435871794158843363557423),(412,77680605177708426292412578),(415,1153045213625196689),(422,80273342496835),(426,1080933736537448515),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,1459212463857246212),(435,1459221259950268420),(442,1031444175731146949),(445,4685932413567103328260),(446,1026937276964839556),(450,1468220762757849094),(451,1468229558850871302),(453,140203236540623),(460,1035945575865442438),(462,8412530535465772695652),(471,6510272579),(473,1153061707440644304),(474,15053020595190753755202),(476,923326993851793540),(478,3763487110841554223108),(479,932334193106534532),(481,123616465476733269268643844),(482,986377388634980484),(483,69826371108929),(484,119860593524899),(491,1099004218328096973),(494,1220663),(495,117110136438931),(505,38387453479846891496267846),(506,468429893160902701),(508,1148541614736187546),(510,1080995317645107374),(513,9445863475360914858144),(518,123314603042287727034376258),(521,277330608654923736974124138512),(524,119860794556561),(529,3914923527414523554018344265875472),(541,2150158273189152981948456065581074),(548,1237000),(553,62129789796429),(556,14295793812),(560,34088551882774),(582,1040432130579267720),(583,62129655554115),(602,69825498669118),(607,572024229798355023),(611,745559),(617,1476534279),(625,1040435979809628329),(634,9445746397715199697053),(635,9445746397715132317841),(640,15436906723),(642,490947890223923237),(643,3726688205987186515988),(654,129757741613220),(657,130857387319462),(659,4095650118955552137298),(667,119860593524843),(669,633902377990552206066352316566),(680,53882177339442),(685,46733808074805),(686,69824827506767),(687,1841981044291584004),(688,67076987822125),(696,277331515939669825596911108140),(700,131957302001836),(701,131957301805228),(702,130307430383788),(706,122407539720160235898421252),(711,7423676388582859890083266424193084),(712,5839052807),(713,311994441502579288907440308268),(716,9445818460257039810735),(722,1144046262788341966),(723,1080995317645164718),(724,1144046262788145326),(725,1144045712428351662),(735,15089936610131060293671),(764,7248248891),(765,69826371084375),(769,9003029041896664555698),(770,486445941139210300),(785,572010484829167636),(794,1751936540138848260),(795,12818833518),(796,1769950938648330244),(797,1787965337157812228),(798,1153027620096827559),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,9224471039422762541239),(805,3252489),(806,123156577378391),(807,3318029),(808,572010484829003831),(809,959366236432547907),(810,5839020087),(812,3252517),(814,3350821),(816,3252519),(818,14646976032994075500562),(819,14352044320389790793794),(820,1783483730447679532),(821,1819512527466643500),(822,1842030525603495980),(826,14499618272979467206722),(827,14794766178158820032578),(828,572024230267854903),(830,3689691127350883926025),(832,3219781),(833,4095641094161963606038),(834,3318085),(836,1148550411433287887),(838,3252551),(839,3318087),(841,14942340130748496445506),(842,3252585),(843,14610298737421724516418),(844,391852204606545927),(845,80273342496875),(846,92368775725188),(847,127008492937426),(848,1026900988382969956),(851,954843394345042004),(852,8449424029661579591814),(854,864771401797632064),(855,262463238002884740209226858500),(856,33853944789819434383802372),(857,13540387581146570522690),(858,1143994578694602878),(860,1080944183911415920),(861,963850593599782998),(862,819735405523927094),(864,657604719426961424),(869,130857387614374),(870,54429382639636),(875,123709957578897),(877,9408924972109419520162),(884,1035908187637710950),(891,59926940778516),(894,7859128224801036189853),(896,9408924951217087725728),(898,62129185767492),(900,57181383041069),(902,77378373722804218773086353),(903,1008886589873487968),(905,810728206269186100),(906,118210788761747),(908,7932991765037983121540),(910,1031427681043259561),(912,1823994134915096582),(914,3689691126247949647876),(916,9408924968812025217169),(918,391843405627465735),(919,5839044627),(921,47832446869511),(927,7859069666459330330756),(934,132506252263620),(940,1085493419378909320),(947,8855450585157538005104),(951,1315079681447600149),(952,144296838723706290810587421937615167987716),(959,7248289851),(963,314473646016356425058098823212),(970,55313042229327946379411543),(974,1040455772025577607),(976,77077323039681759478710324),(978,47832446959624),(980,9408969986663605567636),(982,32989040254996),(984,869295345343234198),(985,1031423831812767891),(986,9408663734191759048854),(988,8523358268),(990,69823350874141),(996,7181320242),(1003,125351507066948),(1009,508966138500735047),(1014,8523595835),(1018,1148550411634647238),(1022,15053052129185513586754),(1024,1148522920622260288),(1026,4362567735),(1027,463924093772251215),(1028,1080990366620786742),(1029,846776247090651269),(1030,8523595838),(1031,8523595831),(1032,51682885672982),(1033,1148524020670759074),(1034,69823804758733514997424190),(1035,1148541613997826208),(1036,6510272582),(1037,46733271195701),(1038,46733271162933),(1039,1148536116574019782),(1040,8523620407),(1041,5838921748),(1042,1153061708313116883),(1043,572017629976780822),(1044,51682885394454),(1045,47832917008437),(1046,47834259308599),(1047,69824827531319),(1048,123709488226454),(1049,117112082702469),(1050,13503584177088541343783),(1051,495453140528439366),(1052,2271904730338006202848682145497134),(1053,140753663434974),(1054,126459139350633),(1055,508967237945262128),(1056,69822218352273219801628804),(1057,8338793068526037368886),(1058,127008761372838),(1059,127008023134358),(1060,8523726942),(1061,69822218338743175975985174),(1062,9445818439365111021737),(1063,134154714497229),(1064,47834460618772),(1065,8523726910),(1066,15089914069593136472110),(1067,14966317111),(1068,9408924967160811716770),(1069,571992890495352854),(1070,62126769496081),(1071,1035953273654026336),(1072,134702926586022),(1073,869296994543542434),(1074,30240126828564),(1075,14295867540),(1076,8892344059559182409885),(1077,140753663434912),(1078,12818325552),(1079,262470492037476332793191841836),(1080,824256599686299783),(1081,1098981675319402643),(1082,1098995419684708499),(1083,968383332164452484),(1084,100617260548159),(1085,572019281996005441),(1086,1098981675453816980),(1087,13758939272),(1088,3557179421),(1089,117111746961555),(1090,8523220013705227059332),(1091,1071983718196240553),(1092,855784546259771542),(1093,1148522920622260386),(1094,869296994006646920),(1095,64079746868077093224218708),(1096,116010759012502),(1097,382843355748802580),(1098,127005405552775),(1099,8892402623948336406704),(1100,9002970478057132277917),(1101,1126021967331434643),(1102,869294245496037512),(1103,10939973686),(1104,1085473624411127944),(1105,125909249728676),(1106,999917327528419478),(1107,8523358256),(1108,34156176199688194714189870),(1109,9003092097790079762628),(1110,1080994216388403336),(1111,32989040255012),(1112,712724),(1113,508963939275997220),(1114,132506654630014),(1115,97315302416439),(1116,1783483732259881026),(1117,734156016010969188),(1118,8892344059559316570269),(1119,1080989267109191734),(1120,9408924972108614131874),(1121,1153054011731607725),(1122,9445818464106672947404),(1123,1148555905367113890),(1124,51682885550135),(1125,122060489285767),(1126,62128917299217),(1127,98966516178965),(1128,9445818464106672685228),(1129,9003029041897000100018),(1130,1098981675453816996),(1131,1148541614467727558),(1132,46732935602212),(1133,9003042535651304448173),(1134,1148555359906676799),(1135,108312969494662),(1136,869298644079460514),(1137,851279847053607069),(1138,450580),(1139,382843355278901268),(1140,1098977826827509908),(1141,46732801359908),(1142,108311895253074),(1143,8523276326),(1144,14362796195),(1145,3959857188),(1146,17614360195764928077464284904494039061),(1147,100617461874751),(1148,1040457422433869993),(1149,3691397158),(1150,9224241334949502181530),(1151,1220630),(1152,76775645023140105271230630),(1153,819740900598652982),(1154,30240126844950),(1155,139652338819167),(1156,391851654179504150),(1157,1031448573777313925),(1158,3556835333),(1159,6510272592),(1160,1783483730917580844),(1161,1144031964371361887),(1162,9224471039422963835027),(1163,122060220833942),(1164,67077793030189),(1165,73751559406503730701631636),(1166,1099004218328064164),(1167,14295400517),(1168,4362510384),(1169,9372026980360896454806),(1170,4362469405),(1171,8523538497),(1172,1153054011731583152),(1173,5172492351217068816115931840487574),(1174,4058752127208035762198),(1175,77378373754332164943773841),(1176,77380661164111952100982929),(1177,1062975421309165732),(1178,572024230469492830),(1179,14362534021),(1180,247613700556247612757293187076),(1181,633897844481704544924962390160),(1182,1013428127752904902),(1183,123709756727494),(1184,1026940575633997924),(1185,118210789040275),(1186,9445881521098324631742),(1187,9408965501208202059959),(1188,869298643609600157),(1189,495453140528439334),(1190,77379554359460933263442077),(1191,7342628397935618048132),(1192,38387305919408949462474773),(1193,314470321470415540720478142508),(1194,98967322140813),(1195,1148544913941913775),(1196,69521019978091384634785926),(1197,572019281996062758),(1198,8523538487),(1199,1324087980348203017),(1200,77378373722804218773110941),(1201,4686026999605779816518),(1202,140752589529248),(1203,1153045214363574432),(1204,67077793423420),(1205,123708212650120),(1206,12818833502),(1207,391858251249369095),(1208,1040435979809603759),(1209,77378373745326065200660625),(1210,114362497957957),(1211,1148524020133937318),(1212,103366240837765),(1213,7674737339758034337924),(1214,105014636109975),(1215,8523538494),(1216,103366241058837),(1217,127008760733831),(1218,12752183459),(1219,8523538517),(1220,124807187701924),(1221,6308945939),(1222,124806717800596),(1223,1153054011731746992),(1224,1148541614467629206),(1225,9445881518350417797303),(1226,1040432131183132807),(1227,76775792421428668772040852),(1229,131403921899695),(1230,88255422209552704338296836),(1231,127007552766087),(1232,1148541614467727510),(1233,9445881521099398504638),(1234,572019282331623472),(1235,9445602261084432236694),(1236,1098994319703179412),(1237,468430992873930790),(1238,1148524020133961878),(1239,9408924972108614082722),(1240,1153045213625196701),(1241,21103604058727170984022080847278866470),(1242,130857387729094),(1243,1085494518889906311),(1244,819740898450972726),(1245,77380661380303427791585442),(1246,9445881505698315427862),(1247,32040223973969267557703684),(1248,132506252222621),(1249,68915708509049480019157140),(1250,17282012711237326575327518455906025508),(1251,9445881516151260635312),(1252,14942340133497879494722),(1253,8855473082259450224692),(1254,139650191073343),(1255,47833118335029),(1256,62126769553425),(1257,959366238378991749),(1258,1080989266974941236),(1259,1144046262049292393),(1260,1080989267109158966),(1261,1080989269122424916),(1262,131956832239721),(1263,98966516015165),(1264,63777589254200074196631684),(1265,7859209291242790887558),(1266,4362526749),(1267,1148550411634647206),(1268,9408924972111030050985),(1269,1098981675319574661),(1270,1747442840008957956),(1271,1787965339640979460),(1272,62129588469808),(1273,5704491030),(1274,5704704029),(1275,1099008066954502340),(1276,4161200147),(1277,35737685082148),(1278,123314529255310332684501058),(1279,163859),(1280,696339),(1281,47833453936695),(1282,118211795656861),(1283,140202162667727),(1284,7859258840735571787910),(1285,9445881521098123124919),(1286,1148538315932745878),(1287,981897982156210240),(1288,1144034165945630846),(1289,7674638256169058181253),(1290,1085473625552068770),(1291,76775201828339497806086180),(1292,549493036313780274),(1293,792728653515522181),(1294,968383331761438748),(1295,76774722469722402436710526),(1296,4161200178),(1297,15053020592441974685762),(1298,125351909720131),(1299,876604),(1300,69826572492860),(1301,99516742271076),(1302,69827176046639),(1303,69825296998447),(1304,3099395315889445421062),(1305,631422266007399389527205552290),(1306,77077913330981370322133154),(1307,468430990793400358),(1308,30239858483222),(1309,468430992873758767),(1310,262468980880201814504038776836),(1311,468430992672825423),(1312,450568),(1313,8043748802220791185540),(1314,9445881516150924902576),(1315,486445941273698372),(1316,9445881489759759950000),(1317,57181383270436),(1318,8523702366),(1319,37934560591878),(1320,77380661294713593589498018),(1321,12818325564),(1322,47832447107091),(1323,69827176439887),(1324,62129320009764),(1325,8523358267),(1326,532539),(1327,117658213949526),(1328,77078245412924138787963070),(1329,127008023158934),(1330,8523620414),(1331,1148550411634393254),(1332,14966317118),(1333,6375858196),(1334,4362461201),(1336,69826370846779),(1337,123709689569415),(1338,2271899778577775274351287710793772),(1339,277332120402588641210264829996),(1340,13288669265),(1341,1148550411634622630),(1342,69823350833199),(1343,1085494518957400239),(1344,981902380337037398),(1345,1148548762098712766),(1346,118211594346631),(1347,959381083598143624),(1348,9002970478057266520221),(1349,959372835784401053),(1350,508963937866604583),(1351,127008492937429),(1352,1837515932202229766),(1353,572019281391935567),(1354,127008023117960),(1355,77078245444448234050519202),(1356,604182446138422438739300499484),(1357,134153036390452),(1358,1130537659036631188),(1359,959366236432547868),(1360,869294244891959444),(1361,1080983771162443888),(1362,9408879915220948369577),(1363,118211795656837),(1364,114362967720069),(1365,127008492937239),(1366,13960265861),(1367,4161200181),(1368,9002970490152766840979),(1369,77380661420845722727334094),(1370,936857587298787463),(1371,122060220588167),(1372,8523395679379461947524),(1373,68916594074382001775902852),(1374,122060220211335),(1375,127008694296791),(1376,1144046262788169902),(1377,99516809379901),(1378,3837386693622905684015),(1379,1031424932129874068),(1380,1468220762757849127),(1381,463906499438460975),(1382,463901001544548359),(1383,17614360195764928077450771906454241284),(1384,468430992672694351),(1385,92919873732657),(1386,9003042556543770403012),(1387,35738154803217),(1388,6510215247),(1389,348491517758056674542501813002600841552034),(1390,140202431144134),(1391,8523413676186859257991),(1392,815248300919816325),(1393,67077457584181),(1394,1153045214564835488),(1395,69826572509278),(1396,508963939276062780),(1397,9445818459157528420528),(1398,4169432590549506334773),(1399,131956697530473),(1400,131404995559591),(1402,896308694622478468),(1403,4169450606599229415441),(1404,104466155495590),(1405,51682885673015),(1406,8449424030210194456708),(1407,8523726935),(1408,131952670482535),(1409,131956831748201),(1410,1099008066819874980),(1411,9003096601389706944685),(1412,118211795796118),(1413,815243902068105350),(1414,633902378175100719843279036585),(1415,25994783133581884581265412),(1416,8486358058452854882472),(1417,8523358261),(1418,15089945617330784911409),(1419,139649251811423),(1420,1153061708514320560),(1421,1035925232349929606),(1422,1153054011597529264),(1423,1031423832416821381),(1424,508966138433806372),(1425,8080475631340185878675),(1426,5704802357),(1427,69826572509246),(1428,92919873962117),(1429,633898146307475206246034358448),(1430,134154714497157),(1431,4362584117),(1432,5704704053),(1433,3557007382),(1434,4362526773),(1435,2150158270771006118245676865765422),(1436,8523620432),(1437,123709957972128),(1438,69826572509239),(1439,1153045214363123867),(1440,117112082702484),(1441,2576128491667288936085707345477676),(1442,423386197419933718),(1443,3691421725),(1444,981901280825409620),(1445,1031430430090764457),(1446,14295400581),(1447,14295474309),(1448,1085494515534733448),(1449,44531697459215),(1450,9445881521099398504670),(1451,15369674900),(1452,1031423832282701990),(1453,47834460635158),(1454,123709488226464),(1455,5839020054),(1456,9445881514501254799550),(1457,9445881516150522241214),(1458,1076486769141743812),(1459,124808865546388),(1460,1085473624411127972),(1461,125908377288852),(1462,88859885128367218314625030),(1463,8523276341),(1464,1040457421293019305),(1465,122060220809351),(1466,1220695),(1467,134154848739476),(1468,549493036112338997),(1469,14905446628856175190060),(1470,15369674962),(1471,15369691349),(1472,132505044287624),(1473,1098998719897100436),(1474,9445881516150320914622),(1475,51682885484599),(1476,8523538514),(1477,6308946005),(1478,712712),(1479,30830043577577798159613956),(1480,869295345343258793),(1481,572024230469492833),(1482,8523620417),(1483,968374537145360519),(1484,4362584093),(1485,262463237744553761983627837444),(1486,1747451633954234372),(1487,824256599484784727),(1488,130857387729111),(1489,1122324),(1490,1237012),(1491,869295345141883030),(1492,815248301188522150),(1493,1040429932092973222),(1494,1004372544080191591),(1495,69826371133527),(1496,152464114477142015958780054190553332850734),(1497,8523595841),(1498,1071983720276615337),(1499,2435051291319650533380),(1500,14026547294),(1501,14966988897),(1502,1153061707440644256),(1503,1008926177124515936),(1504,262470492037476332790507159556),(1505,4058752127205888016406),(1506,122060220588179),(1507,96768366002309),(1508,116558701961237),(1509,262472305868963647901279993884),(1510,4686022496006420889679),(1511,32644834507263269157642261),(1512,119687567288493311217205314),(1513,140200685887542),(1514,117111948624005),(1515,5838905373),(1516,1842020080779714564),(1517,1008926177124515925),(1518,30830043654138991824912388),(1519,51682885427219),(1520,968389378672943166),(1521,32040297760945562395926534),(1522,981897982156128310),(1523,1035947774888738918),(1524,47834460635191),(1525,1157565304919687264),(1526,1153054009718079599),(1527,824256599484260375),(1528,9408708777335999340706),(1530,11878801470),(1531,32038674276312695781498884),(1532,77077322904560024413290656),(1533,1459216312483487748),(1534,981897982156111924),(1535,14966317121),(1536,7248240693),(1537,92369446412309),(1538,108307734503444),(1539,9408852893623184072861),(1540,2150158270771006118243477641109550),(1541,9003096601389706879145),(1542,633902378027445676620377243712),(1543,62126769553453),(1544,119860593524904),(1545,88859885128368867582066694),(1546,77378373745326065670439072),(1547,819754093932625941),(1548,5963308230567304116869581374930967),(1549,59243416400319521383055493),(1550,12819243073),(1551,67623992074276),(1552,14905478176593689428021),(1553,92369446248509),(1554,1008905279020638229),(1555,3689691126249694732292),(1556,134152566628500),(1557,468430992873914404),(1558,1080962874132307989),(1559,1026919677798555669),(1560,77380660763244850986926135),(1561,2028451434957260099604201764700166),(1562,869299743725289634),(1563,77077322904560024413290653),(1564,508963939276062756),(1565,743156067903250500),(1566,124802153881668),(1567,1040457421158785193),(1568,139648446742613),(1569,1040432131384615062),(1570,62126769496111),(1572,1040440377856041110),(1573,35737819324436),(1574,1324114369768120326),(1575,631422266228760317861628756125),(1576,1013422629388877957),(1577,59848580340443732211957862),(1578,1040435979809603753),(1579,5192893615155299808382027172421801),(1580,8449478080004202184840),(1581,8892199938872742838407),(1582,1842018981268070406),(1583,572024230469156911),(1584,76775645023141754001875113),(1585,490925348289396781),(1586,127004733988935),(1587,4686022496006420889647),(1588,88255274419400942188396548),(1589,8523702359),(1591,1144037465016746079),(1592,72543998668459206308331653),(1594,7121294493398921978018),(1595,58337423092961339508015254),(1596,69521130771166710578872454),(1597,1085494518957334694),(1598,572010484829167671),(1599,7121298999746992775313),(1600,4169459615997977010213),(1601,9002857884217687482516),(1602,508966138500735024),(1603,382851049779789829),(1604,30830043577577798159638532),(1605,77379554359464781218594973),(1606,1148550411231551657),(1607,132506520756388),(1608,9445881521099398504543),(1609,123155772080213),(1610,9408852905718818807991),(1611,572013783364001814),(1612,129757741392005),(1613,3136216737647807332357),(1614,1035927981732978822),(1615,69823804438955949677797426),(1616,797199263834374224),(1617,32039670517597262464794668),(1618,1153054011597365424),(1619,9445818459157528182957),(1620,89162190343223924555874370),(1621,132504104542371),(1622,262474421489161483201370275844),(1623,17614360195764928077432756408097587204),(1624,76775645023141753464889494),(1625,88255274473445787856699396),(1626,824256599484965011),(1627,633894820470041541673359917224),(1628,125909249466501),(1629,1040455772025315463),(1630,1080989269927731296),(1631,9408879909722651959458),(1632,1080995317645164721),(1633,9372026980363782176934),(1634,126459139391593),(1635,6641377364520427208759),(1636,1080989265364328476),(1637,53332622827537),(1638,123709689569413),(1639,114362498449417),(1640,89620667342869),(1641,124807321936022),(1642,109407246131222),(1643,1144040764491153513),(1644,1035953270701236276),(1645,131956697489513),(1646,1080990366486569012),(1647,9408920465212465315952),(1648,117111143047301),(1649,125909249728645),(1650,12282257558),(1651,3763563672035219521540),(1652,73752334255322668190548100),(1653,508963937866588197),(1654,1031448573777354885),(1655,32989308690452),(1656,459414994439020564),(1657,64381941429492603098791988),(1658,35737685041172),(1659,91812912341014),(1660,92369446150165),(1661,64684541936387269961334918),(1662,51683154124822),(1663,69825095983126),(1664,756683909819277361),(1665,1076480171736342663),(1666,125351507075175),(1667,116011228913830),(1668,67706598199479964506792092),(1669,9002857884217955950761),(1670,77380661420846272550281435),(1671,140752589668559),(1672,633902377990588238712735776942),(1673,810733704968315012),(1674,140752589668557),(1675,65894242622850078675615876),(1676,5838921736),(1677,122601385541654),(1678,88258853317462864477716484),(1679,468430992874152015),(1680,8265123246852460290144),(1681,2292174748450641606618551853170694),(1682,104465885978647),(1683,4169432591651232735311),(1684,17046528094),(1685,1085497266528452719),(1686,69826371108911),(1687,1842008535035191302),(1688,2679079),(1689,1080956829100482672),(1690,486445941138726917),(1691,1035953271506542656),(1692,1080990364875956252),(1693,65894242622850079749456006),(1694,1080990367291875392),(1695,869295344739205256),(1696,1080989267780247616),(1697,13960249479),(1698,132505782591621),(1699,6752080350259759079511),(1700,1040401338749952055),(1703,1237141),(1704,864758205913063477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d923d7c43d08e9 0x2ab434d49999aa2 0x29be55b8389178a 0x13d24dac5971369) (w 0x105453744f58c56 0x2bce2ed847494df 0x29be3be8a6f0fa9 0x47c0a980c10285)) (q (w 0x1a6c18080810f26 0x11625f9c0f10222 0x1bd40708153007e 0xaf4419876505ae) (w 0x202c58f89c2807f 0x34c0a9876504c2 0x12ac08f86f50182 0xc043c9803f0f8e))) (q (q (w 0x3c408884710d36 0x185417788a5057a 0x15542ac85530c1a 0x2fcc37a403f978a) (w 0x214c30682bd0956 0x11ec3e384430a6e 0x154c01f87af08ea 0x97c5e285550ab2)) (q (w 0xfe537877d0faa 0x97c01f84b11499 0x183c2618d28807f 0xfe01f87e104be) (w 0x2b8a12fc0d3023d 0x27bc14844718ac6 0x3cc07c86428a6f 0x8c42dc48a5876a)))) (q (q (q (w 0x174c12c8c3294df 0x5a40b585ea97e7 0x18603082a29867 0x11d2623c4d71415) (w 0x13646874c6d8712 0x31b626c8c6c98e7 0x2adc5e28aad06b5 0x136420a838918da)) (q (w 0x317e1878c5e9a97 0x1d326a6c4d915c9 0x6455183571486 0x15126a8c01f0046) (w 0x11d26a9c4750bca 0xc341494d558bca 0x13de26c84f69aaf 0x14f26acc30d08c1))) (q (q (w 0xd5a6adc5a1072a 0x119a6aec111021e 0x47a233c84918ca 0x23a6afc1230052) (w 0xdd422b408f8802 0x17742f4845a86eb 0x61c4c6890a9ac3 0x1340278532931b)) (q (w 0x104a0b1c1630246 0x2fa114c2290456 0x358e2228269021e 0x2e6a51cca39065d) (w 0x357c091825b009a 0x27e451c828f0526 0x359e2f484749acb 0x35a61ac835b08e9))))) (q (q (q (q (w 0x129c353815d0049 0x4c43c5415d893e 0x35b61338a149ad7 0x6da6b7cb110692) (w 0x9442d94d7182f2 0x54c4a483449ae7 0x35de05781149aeb 0x5b42e684710a39)) (q (w 0x11c6166827b04ee 0x15026bcc8e11905 0xe3c6bdc16702d6 0x2ff26bfc71b1afb) (w 0x19a26c0c4e109be 0x1f8c0f283850d1a 0x15124d2cb21134a 0x1a726c1c16b02ce))) (q (q (w 0x361600e80170042 0x1c5a6c1c38f1b05 0x5944514d878262 0x13841e44d8982d6) (w 0x323c35c4d8b89be 0x5c010854b107a 0x36362928165003a 0x137426b89650791)) (q (w 0x2a6a6c7c62909e6 0x59448e4d918bde 0x247628d857b02d6 0x740b48a9f0505) (w 0x74448e4d9382ca 0xa1248ec16b02ca 0x14ba6cac703153e 0x35fa564c5311592)))) (q (q (q (w 0x361e0b280b11b0e 0x17c41728cd10e2d 0x5940b4828304fa 0x1a1c1b24cd18182) (w 0x17e424f84a30cda 0x1814104822f0062 0x3344356832b0662 0x8400b854d0e56)) (q (w 0x1c0c5618565003a 0x145a2fcc0c102ca 0x8400b86a7123e 0x247c3024ac3803a) (w 0x1a9c561827319a3 0x15342b285f901a6 0x30400e8021002e 0xf0c24a83b484e7))) (q (q (w 0xf2c5b58433100e 0x1c6c37485210af6 0x52405885ed06de 0x34c06780c50d4e) (w 0x7400b802103a2 0x1cac388816b02ca 0x17bc48e45218182 0x9cc39185210e06)) (q (w 0x182413b42738b5a 0x127c38b45218b9a 0x227a2fcc7231b12 0x34d457b8bb701ea) (w 0x47c09280f10096 0x17e42a685650e22 0x594211480784e6 0x74010801702ce)))))) (q (q (q (q (q (w 0x194403870b1b0a 0x201e13989fe8847 0x13ac2d9849513f9 0x190c21184110946) (w 0x47c39587110096 0x17e42a68565100e 0x108e139812504e6 0x15942118d350249)) (q (w 0x9ce13985f90a9a 0xbaa211c4db122d 0x74454d828301c6 0x1c0c0ee816502d2) (w 0xb341698d9483bb 0x59400e8169057a 0x17e648e8cda85d7 0x360c1c788d70b51))) (q (q (w 0x201e2ed8c6d03ae 0x5c01284ab0e2d 0x1c8a48ec01d0042 0x30cc2f9896916fe) (w 0xaf448e85f1087a 0x5a45ba82828be7 0x17c42f9871b02ca 0x336c2f785f8923b)) (q (w 0x17c448e8a9a8bf3 0x17e413781310d4e 0x16b400e8021002e 0x9f42f880e8923b) (w 0x59400b80211536 0x247435d85f304de 0x17ce00e8021002e 0x2eda48ec35f15d1)))) (q (q (q (w 0x49407c8231005a 0x1c44500811f0662 0x27f62b28605089e 0x47c1958bef0d79) (w 0x5c0b38169100a 0xcc24ffc01d0042 0x3045154ac38462 0x27f638b89fd13fe)) (q (w 0x2ef2515cd910e45 0x17d439a8af78c52 0x28ac139871f12d2 0x27f438582e502a6) (w 0x17cc13782730e3e 0xaf41378d9093fb 0x34d45cd4a2b93fa 0x49462280ff01ea))) (q (q (w 0xb0c3958711023e 0x227a619c56505a2 0x9f40608c33174a 0x1a8415e81650d5a) (w 0x30ce00e8021002e 0x18542c088070e4d 0x25dc430873505de 0x1c7c0b381690b5a)) (q (w 0x239435e480784e6 0x201c010801d002e 0x2a6c13e80c10c12 0x30cc15e826f02ca) (w 0x1cd431489448c13 0x201e51082ef061a 0x18264fe8a2b0c11 0x59c2a588450e4d))))) (q (q (q (q (w 0x2814304494582d6 0x1af2304c5f3128a 0x4e46c949fd900a 0x17e409886a70be2) (w 0x84304871b0b5a 0x17ce2f9801d002e 0x8400e82cd13f9 0x294c67d45f9802e)) (q (w 0x1ab416685f902d2 0x59c00b85f30e26 0x17e600e84630042 0x152c39389011af5) (w 0x75c0b581670b5a 0x1c8c2b189328c13 0x5ac0b289690c1a 0x4c435387350bea))) (q (q (w 0x7401080170c12 0x59c0b48b9e8e47 0x184422949018e6a 0xc2c067837b1686) (w 0x240435e882b19e2 0xb5439a872b0e22 0x1c4c3048723058a 0x5c010801d0be6)) (q (w 0x20fc20284f08617 0x114c2588b43145a 0x54c185858115ce 0xb5416b82c50dba) (w 0x1cd42fa86090e46 0x9cc38f872b0e22 0x8400b85f30e26 0x363a185c5f9003a)))) (q (q (q (w 0x1c7c2fc830b02a6 0x2f5c012430b84e6 0x5c2f987130616 0x33c2185c01d0042) (w 0x35f435d437b81a6 0x7401080170616 0x18841fe847c8bf3 0x288440382ef0bc2)) (q (w 0x18a426d81d70226 0x954144801d0042 0x1c4c139871f0b5a 0x5c18586bb0be6) (w 0x17e45e9801d0042 0x34c16689fe87fb 0x1c4c38b83fd0d5a 0x7401080170be6))) (q (q (w 0x32c36b86dc87fb 0x136c56189ff0d82 0x1ab416682730e3e 0x17cc389830b0d76) (w 0x17e60108017003a 0x169c08983190c41 0x740108a8f18da 0x136c48b843d03ae)) (q (w 0x1aec1fe85ad0c52 0x7401080170616 0xff6139871f0bf2 0x1ba45938a6b15cd) (w 0x2dfc38b80d31b0e 0x17cc38983fd0e6a 0x7418586bb128a 0x26922fcc0170042))))))) (q (q (q (q (q (q (w 0xa344a5830f00aa 0x360c3748581164e 0x1cac0eb8b5d0b52 0x1b740a985651802) (w 0x17e4350896905ae 0x17d418586bb128a 0x1c4c2d683fd0e6a 0x8400e80170be6)) (q (w 0x1ab20ebc2730e3e 0x1c4c1fe87351626 0x8400b81d70be6 0xd6446b41d7803a) (w 0xe8a139c1d706b6 0x11e2146c4751776 0xc2e0eb835b06b2 0x1c721fec4b11ad1))) (q (q (w 0x23fc22c45f3857a 0x31c06886408bf3 0x14f410f85a88c13 0xd6430786118a82) (w 0x75c1df85ad06ba 0x16041fe88488e23 0xff60eb87110dd2 0x1c4634b868d1591)) (q (w 0x2502391c5f108ad 0x1cae2d6854d1156 0x153439585ef1281 0x201e63a871c8e57) (w 0x3c409180650519 0xd641ab830b051b 0x1ad426d8bbf06b6 0xee41df83c507fa)))) (q (q (q (w 0xa3423c430b83ae 0xd641858474851b 0x1162185c1d706b6 0x5bc60f43fd8182) (w 0x2a0241fc91905aa 0xee41df830b1162 0x240606081d7078a 0x1162499c6291619)) (q (w 0x24060eb83571202 0x152c629837b0d79 0xc2c54083590262 0x75c1dc83bf078a) (w 0x240648086a70d3a 0x17c42538a9f08bd 0x4c439186a6928b 0xd6c1ab835d0e56))) (q (q (w 0xefc1e2830b1502 0x240438981d70772 0xb64633886e8617 0xb1e256849b058e) (w 0x2dca395c4d916e5 0x2b6c29e490189aa 0x16542ef85ff0c02 0x11aa4d2c62516aa)) (q (w 0x2b5445549fd8b96 0x22a416c860c93ff 0x10bc19f4a2b8cda 0x1744bb433f8c56) (w 0x25a2217c261135a 0x15942fa8bcd058e 0x29ae0628638858f 0xcb627e83210659))))) (q (q (q (q (w 0x1c083882b0021 0x7945fb41078512 0xcc419582af138a 0x13f4001800f065a) (w 0xaac0018bf6938b 0x13f41908ac48557 0xaac30385108643 0x121c4e283f50642)) (q (w 0x31405485d50f92 0xc2a054c4fd023e 0x8c155caa30032 0x2f7a243c41f14e6) (w 0x320a004c0091952 0x26d2303c2811756 0x11467049b5872a 0x8ee11d8948938b))) (q (q (w 0x25a254dc25513f5 0x3145c74ac58b9a 0x1ec413381e095ab 0x2c36065886495b7) (w 0x200c3f889d71165 0x2eae5bf87cc9687 0x6a250fc10f143d 0xe5449e4bbb9976)) (q (w 0x1fe466b8c2a872b 0x10f40b68847127b 0x11da5fbc35f0fe2 0x13961db83bb09ca) (w 0x2c360a08b0d0df5 0x35743c1816d026e 0x1ad2619c0450e6a 0x2c3405a848b16e6)))) (q (q (q (w 0x74c0fc81fb1866 0x5b42f8876b031a 0x11439a8d5d0f06 0x10f45fb845b087a) (w 0x1f345d58bf6961b 0x24f649e87f097ef 0x2fdc07888ff1619 0x2d9a586cbab0f9a)) (q (w 0x6c435a8845015e 0xe3c1d3803700ae 0x4920d8ccd714c6 0x17c45584bf787fa) (w 0x2fde0328bf69563 0x2ac40c681f1037d 0x14cc4e2818f0d6a 0xe3c1c887f909fa))) (q (q (w 0x10f45fb83a706fe 0x1d4458681b10fe2 0x200a0d8c7cd1756 0x7a41984b0d94b2) (w 0x67c35a4bab83de 0x31d414d8bf790ea 0x30d413085f10e6a 0x1d4439a817702fa)) (q (w 0x13fc2a04c338f9a 0x22341338c5498a7 0x2dc35a4ca98342 0x2dc461a805f18aa) (w 0x1d4465dc73502f6 0x32c16b827a99b7 0xd040d7833899c3 0x206267dcc3505d2)))))) (q (q (q (q (q (w 0x54c3f384a3195a 0x62466d87f919f6 0x1bec3ff8735031a 0x1dac263816d19c2) (w 0x13ac1f2869699b7 0x241c25188190c76 0x48c3f386d900ce 0x1eec3ff8153029e)) (q (w 0x7ec0a187db098e 0x338437d80f119b6 0x314060816d0fb6 0x24dc3b58ba5019e) (w 0x806100860c926f 0x29fc12c83c30ff1 0x120410288a91006 0x183423583eb0402))) (q (q (w 0x95c4148b671292 0x9d437d85cd0ba6 0x9c022804119c2 0x1f6c0b687bb0e6a) (w 0x24dc15e876b01e2 0x1163e681b11866 0x11ac1e183eb0401 0x174c12c8829019e)) (q (w 0x1fe413a827b0b9a 0x1140c681891976 0x1dac49b82bd03f2 0x5b43dd80f11866) (w 0x532022c1b10fb6 0x1b6407e84eb16a6 0xd0c386890705de 0x22f43f382490fb6)))) (q (q (q (w 0x32b43fc41898e6a 0x262c25181a11abe 0xa8407e84c71032 0x1f6c3ff833b120e) (w 0xf9404b84128403 0x48c27584a3029a 0x3f426384bd1032 0x624100834105de)) (q (w 0x16b412488bd0fce 0x1f6c3dd87ff0e6a 0x241c46686d88313 0x13a431682e9029e) (w 0x33ea100c8030e6a 0x21c20fdc14303f6 0x36c13c86b504a6 0x54c0fd80c10082))) (q (q (w 0x1cd40c482010fce 0x5b43b58ce10df6 0x7e463b89488083 0x338437d87350082) (w 0x1063a8816d0ed6 0x222415088e117ed 0x1d440bb817d186a 0x1cd402280410be2)) (q (w 0x320a020c1b10f9a 0x262a022c19b11fe 0x1bec008815318de 0x6260d887db0f76) (w 0x30c5c788a11619 0x48c6af80650312 0x81411b82910682 0x3041408c8304a6))))) (q (q (q (q (w 0x5b43dd8045023e 0x1e0c0d887db0206 0x5fc3f8826f0082 0x17c443a86b50092) (w 0xa02022c17d0f9a 0x40c147825316ea 0x1f6c02282ef0be2 0x1f3402087830362)) (q (w 0x6261e98a30808b 0x2d443fc893d056e 0x48c06180650e66 0x1fc4081816d023e) (w 0xaf45a181b10fb6 0x1cd447082e50df6 0x1043c1817f008a 0x1104558404582da))) (q (q (w 0x7ee399812283f3 0xb145678201971e 0x83406280cf05aa 0x20ac1488865115e) (w 0x1ffc022876b04aa 0x1f6c081816d0f76 0x10602087830362 0x1d42022c3eb17c5)) (q (w 0x5fc50b40418082 0x22bc306876b0b92 0x25bc022433b82da 0x172c24289fd08d2) (w 0x116284860d07a2 0xf0e30685c90a29 0x73432f81fb1899 0xa3c17b82f10522)))) (q (q (q (w 0x1141e144858206 0x40c24282d10ade 0x2dec51c40458a92 0xf44168869310de) (w 0x1ffc30685150902 0x1dac0bf87f10f76 0x17343a8816d1536 0x11ac1f5825b0ba2)) (q (w 0x1f6c08188290ba6 0xf0e02087990362 0xaf416988990df5 0x20143b585f10f32) (w 0x1fc43ff804504a6 0x1e6454d876b02fe 0x6c43ed87cd0082 0x28c2022c75102da))) (q (q (w 0x9741e185130ada 0x1dac0bf87f10ba2 0x1d440918733023e 0x114081816d1536) (w 0x1043cc81b10fb6 0x292c0048b8e8a13 0x347c4374009856e 0x242b7856d090a)) (q (w 0xa3c14882f105ee 0x48c6af87330a12 0x40c3dd87ff092a 0x2a6c3b5817f0fe2) (w 0x6c43ed80410f32 0x26022875102da 0xacc5b281b50b81 0x10a4292893d06be)))))))) (q (q (q (q (q (q (q (w 0x15942b78803090a 0x5fc3f887ff0ac6 0x1043cc8a9b0ed6 0x1d440b681b10fb6) (w 0x1212284c0090fce 0x142419d82b705a2 0x1dac0bf87f10ffe 0x1f6c02087991536)) (q (w 0x1143a8816d0362 0xdfc3a688028677 0x144c235856506be 0xcec2e885d30786) (w 0x1fc402280090fce 0x1d4454d876b02fe 0x6c43ed816d0206 0x1172004c0410f32))) (q (q (w 0x1b44f186b50882 0x1cd421482b30742 0xb4c37d40458be2 0x89c11c83310dfa) (w 0x241c275433b8e6a 0x18c419d85c7080a 0x1dac3cc80450fce 0x94c289804586be)) (q (w 0x294c271433b8ba2 0x21f415e833b19ae 0x1dac2f8817d16ea 0x140c3cc87db02da) (w 0x40426982348677 0x19ac0e686410ce2 0xf0e198832b0412 0x96412b827b019e)))) (q (q (q (w 0x1ffc3a8833b059a 0x1e643ed816d0f76 0x1f342b2856f1006 0x243c180410362) (w 0x2724414433b8ac6 0x82433586410202 0xf545d583310656 0x96412b827b019e)) (q (w 0x1d440bf876b059a 0x1eec3ff833b0fe2 0x1e640d887db02da 0x17c4544433b8082) (w 0xaf4169876b0df6 0x173419d860d15c6 0x1e0c02087990f9a 0x2a2437d433b8012))) (q (q (w 0x243c182bd05a6 0xcec4fd876b0be2 0x1f34020879902da 0x117602087990662) (w 0x243c182bd10f9 0x27ec3b580e30be2 0x1043cc816d0676 0x11449e44858f9a)) (q (w 0x5fc0be84e31686 0x98419582ef0ea2 0x5b419d89fb0ed6 0x6c402087990f9a) (w 0x12142b180090f06 0x1fe40328b50808b 0xaf415b8b43171a 0x5fc43e87f10dfa))))) (q (q (q (q (w 0x1cd407180450ea2 0x27ec3b582610be2 0x1e643e6816d0676 0x1e0c0d887db0082) (w 0x1c241e140458012 0x1fc45a18cd70b5a 0x1eec3ff817f09c6 0x1d4419582ef02da)) (q (w 0x29744588d5f0186 0x11437d82d301fa 0xcec4fd876b08ba 0x1043cc80090f06) (w 0x260d887db02da 0x1fc2020c4d50071 0xd7c13d84710a16 0xb34069813110a2))) (q (q (w 0x6c61c7874c808b 0x32641d5841f1159 0x37422d433b86e6 0x291222ec5f10882) (w 0x15dc65244858c4a 0x116438a80e68a13 0x62289c36917aa 0x3372318ca430712)) (q (w 0x187236cc5ad151e 0x28fc38847099276 0x4c073470d893a 0x106c2128bfc8e23) (w 0x25743ca875290e3 0x133c3b1876919ba 0x22262bf88488f2b 0x1e541248899931e)))) (q (q (q (w 0x1e52483c737099e 0x12ba3cac9070c56 0xc3c18384af9456 0x19de1da86770d4a) (w 0x8f42d546a58bea 0xc1c65145bd8b7a 0x1be123806e920f 0x24de2b28547148d)) (q (w 0x24ee30e8cc10685 0xd0a49ec949068d 0x16f42e3496f9ada 0x258411d89728b7b) (w 0x214c0a288488477 0x25862108aea828b 0x2ff24b9c26b017d 0x6c455f89c986d2))) (q (q (w 0x336250bc43d072a 0xdd250bca1716fe 0x15cc4fb43758bda 0x28ae5d183aa93ef) (w 0x2a54521c0650245 0x2ee421e884701e2 0x2dfc66c8a8f0962 0xe5426a83749497)) (q (w 0x1da466e89d50db2 0x10f4525875f142e 0x285e2148cdc8db3 0x2ff21cfc39f08b1) (w 0x22aa525c415157e 0x22ae1b785ed09fe 0x214a544c62716a9 0x2c364e58ab1861a)))))) (q (q (q (q (q (w 0x29ba40fc825103d 0x10ac3b086c50aca 0x20962a5840516fa 0xf1a06bc0d71599) (w 0x130c30943c78986 0x11d41bf852e94df 0x1502566c4330b9e 0x16a41c784ff043e)) (q (w 0x1540ca45a58b4a 0x2d4617c87529687 0x254a386c4930e19 0x21c42774b538fda) (w 0x2f8e1cb847896ab 0x2fde134810f053d 0xdbc22080db08bd 0xe4423c4c338bda))) (q (q (w 0x203c3a94c6f887a 0x2dcc2588a8518ef 0x21fc6c04c83887a 0x15c5b98c830ed6) (w 0x21fe21e839118de 0x2722637c0e119e5 0x272622c84d509b2 0x183428bc1eb0a2d)) (q (w 0x295c24a886f0ade 0x212410983070946 0x17d44e4875f101a 0x11642f6835f0ec2) (w 0x1d943ab84b108b6 0xf124e4c6d9087a 0x18c41b88491016a 0x11dc5b98c83887a)))) (q (q (q (w 0x116c22c85d715e6 0x219c4e4843d0e06 0x183c21e84e49393 0x32960c7815e89cb) (w 0x1d4c151818f1355 0x12c440682ef061a 0x17743b1837f08ee 0x213c423841f0a26)) (q (w 0x13941ba87610db2 0x4e41dd843d076e 0x139643f8c6e86eb 0x353c4e483750dc2) (w 0x13944e443759392 0x144e00d871089cb 0x30408f80f1122d 0x129c37047119392))) (q (q (w 0x2ff2272c4e51357 0x1d7c38884d509b2 0x2aca1bac37509ca 0x10a45fe84e58bfe) (w 0x13bc1fb841f1496 0x1dac26d86290f5e 0xda464143f786ea 0x31bc22d84590bae)) (q (w 0x1c0c48b887f08ea 0x31bc22c4711887a 0x360443fc87f06d2 0xfdc3af89ab0e22) (w 0x35924e4c3750ed6 0x21fc4d54a4b83ce 0x136c3af8d811357 0x2cda637c3750ed6))))) (q (q (q (q (w 0x2974197833105fa 0x26ae4d5875e966f 0x2cb422d80af04e5 0x26ac21e89a116e6) (w 0x31bc1ba876b0ed2 0x1dac3128b5484e7 0x26ac5aacc6f06ea 0x13c2139c3bb04e6)) (q (w 0xd7c2fc49ab82a2 0x1da42b286051977 0x1d7c4d08b5501e2 0x10f437089df094e) (w 0xeec36c83750ed6 0x17b43b089c90eaa 0x1c42139c87f04e6 0x129c3af46d998de))) (q (q (w 0x17e236cc6d90dc2 0x1c0c31885ff1906 0x31bc5b987af04e6 0xdd43b589a101e2) (w 0x16a2139c6d9087a 0x357453142238446 0x103c03c45a986e2 0x193c045809d0136)) (q (w 0xbcc488866b0c76 0x2e6a03cc23105fa 0x22e27e8a3b02c6 0x1a9a04dc0cf14d5) (w 0x103e057803500ae 0x85e15881f3042d 0x29ea327c4450225 0xac43246d98bb2)))) (q (q (q (w 0x1bb2388c90d019e 0x29ae3ae887f8196 0x1aba53dc02d06c9 0x18ea357c0f301f2) (w 0x18fa079c0f301f2 0x1c925aac2fd05e6 0x1e72392c45107a2 0x111c3014c6f8726)) (q (w 0xac6158887c888f 0x2cc15880b9050d 0x2bc14342b18bde 0x17ac15a82b910fa) (w 0x17bc13084ff0562 0x1e2416986ea8563 0x146c0ff88d4856b 0x13fc0d281e1030a))) (q (q (w 0xae615880210bde 0x180e15c82611969 0x61428d81ff0509 0x266c0f0487d8bde) (w 0xae429f860310fa 0x98427f80210562 0xae618088528563 0x59c0d38cb906b1)) (q (w 0xac427f853f0a7a 0x10c63783568c07 0x13fc0c2887d0a3e 0x21f615885ef04c2) (w 0x98427f81a715bd 0x2106420869c95bf 0x13fc65c82b115be 0x214c5f78b5a95bf))))))) (q (q (q (q (q (q (w 0x1c6c38b8d7b06fe 0x2b7c0b381d71176 0x149428186030afe 0x17bc583460384c2) (w 0x147c48583569177 0x1ae618586b89217 0x242e2f7890b030e 0x36246378cb91081)) (q (w 0x180e15884ff0c06 0x15ea3cec3970f39 0xde428d80190b2e 0x17bc27f835711be) (w 0xde4354851e86f3 0x69443e81e111a6 0x15045b8853d1af6 0x1e7415885ef04c2))) (q (q (w 0x180c1c784ff0c06 0xac60eb8730834b 0x17bc61a88e111b5 0x23a43da899686f3) (w 0x37c35c459784c2 0x222c57c460381b2 0x1d0c09887408d53 0x1d6c098875c9083)) (q (w 0x234e4aa83e090fb 0xda446dc4210755 0xe1c6988c4c92ab 0x1d843828768870f) (w 0x11ac1f58386932f 0x17442e7828f0522 0x13de0aa84f6870f 0x1aca56fc0cb0249)))) (q (q (q (w 0x17d4306858f07aa 0x214c40683f10902 0xa04132830a8b1f 0x2be613e85ef030e) (w 0x59c0b28b690dfd 0x2fbe0eb8731160f 0x22d60eb88b50e61 0x1c0a5f7cbef1025)) (q (w 0x2cbc1758c838be2 0x294c3854cb58656 0xbac1668c829983 0x320e3858cc105d7) (w 0x207e2cd8389103d 0x1894660c4290765 0x75e0eb873119b7 0x17bc14288ed0a3d))) (q (q (w 0x5a40988435107a 0x1c7a0b5c16b02ca 0x5ac35d81d7093e 0x8415e82cd0e06) (w 0x183c45a801d002e 0x320c38b870b14a6 0x57c41a883682d7 0x1ca60a887288e63)) (q (w 0xa4c6af8055020d 0x41e0818a031046 0x40c50185290525 0xa3c6268290906b) (w 0x18a426d8d1091db 0x294e5c88319154a 0xb4419481e90c19 0x203410988488653))))) (q (q (q (q (w 0x23e110808e954b 0x21d2110ccab0561 0xb8c68548758be2 0x2636072898c9907) (w 0x2402623c5ff188d 0xc5c1bc49018886 0x29de2aa8a7686f3 0x165a655c3c91aa1)) (q (w 0xbdc51c45979852 0x8a60e482289473 0xcea10dc1690435 0x1534163433b80e6) (w 0x8a61148bb0858f 0x22a0b1c54902c5 0x864048408b8a92 0x2ea2048c0a3013e))) (q (q (w 0x138c1898c3510c6 0x335a10cc2210342 0x88410c831906f2 0x2ec621484849753) (w 0x92458c8aeb17f9 0x285e3148cdd142e 0xb7c560897510a1 0xac422580c101d2)) (q (w 0x1502074c6b900da 0xb7407486070bb2 0x22544468543046e 0x31644ee83930346) (w 0xac409886b900da 0x33240a9834081d3 0x4c414984ab05de 0x238413e81af0206)))) (q (q (q (w 0x2764158818f033a 0xd0609889dd0432 0x30dc303c4ab1991 0x20bc4eb488d8562) (w 0x277410c89d9111a 0x3a400d813115fa 0x181e3038130905f 0x2e9c0ce87a51011)) (q (w 0x218c0f080650372 0x5fc5a58c591906 0x2bc06c86070bde 0x3a4132882f0182) (w 0xd02074c2b10262 0x6f462c86070c06 0x3a4009817d00e6 0x2f1c35c40e98562))) (q (q (w 0x248c64580af0672 0x3bc67889d90342 0x3044ee89d50a4a 0xe9219cc2b105be) (w 0x1a1c20f8bd919aa 0x1cc64c8367115a 0x140c1a7835f004e 0x48433e8b5a8683)) (q (w 0x3f4303c85107a2 0xd0407680a50cfb 0x140c060885107a2 0x3a422580eb0672) (w 0x331c3be40eb8262 0x26fa076c5590aae 0x181c408800307d6 0xd0607e833996b6)))))) (q (q (q (q (q (w 0x4c441189d90a06 0x3b424c845107a2 0x48a076c43501d2 0x1e961de8557809e) (w 0x40c57d882d07d6 0x152c21a80d1018e 0x3b460b8131185a 0x2dc14d40ed81d2)) (q (w 0x6846308c6f06b2 0xac427f8b711962 0x20bc0698cdc905f 0x301c2a68c2f0016) (w 0x26fa446c8cf185a 0x9641f584810f92 0x2d6c30388110006 0x10d422883d101fa))) (q (q (w 0xe0988cdd0a06 0x31bc1ac80b712ed 0x2dc444281a1105e 0x223400182b109fe) (w 0x4c407480eb01da 0x322c19a813e8007 0x2d405b829b02a6 0x22140d08cc90d72)) (q (w 0xc4ee84ab01de 0x3a407580ed0562 0x5e461a40038262 0x2c4ee848d1952) (w 0x4c4076800300e6 0x1e92001c0eb0562 0xfac005c0d1018e 0x40c5ad8afb1046)))) (q (q (q (w 0xc0988b010e72 0xf4424c8340816f 0x69439b80d310a2 0x1d2c5818503016e) (w 0xe098800315de 0x34c05bcc0508e1 0xa04060860681d3 0x327c471825304ba)) (q (w 0xdfc3a8853d0b46 0x40c57d882d1a92 0x1cdc2f781a50e72 0x10d425586df01d2) (w 0x2c0c27f85030562 0xc098873b15de 0x12643c9834081d7 0x140c42880b707a2))) (q (q (w 0xce2076c00301a6 0xf442858bf30202 0x289c13d827710a2 0x350416680d30932) (w 0xc0988b2501da 0x40c62189d881db 0x47c19ac9dd01e2 0x4c407580ed13aa)) (q (w 0x31c2c883bc8683 0x20441f5834101a2 0x2754292833516b6 0x3b4075813113ba) (w 0x12a42c88a3c866b 0xd4442880d1018e 0xd065ad881107d6 0x30fc3a9800b1045))))) (q (q (q (q (w 0x20441f5834106be 0x2d6c1bf8b710a4a 0x2e19a80ed01d6 0xd4425486991479) (w 0x31c563880907d6 0x2d6c09880c101a2 0xf4419c43419022 0xd0442884810673)) (q (w 0x20440058d3d19ba 0x3b400180eb0262 0xe07e83350a06 0x45c142835f0295) (w 0x5fc15e82530fe6 0x289c3e4854b0bde 0xcd400187fb0eca 0x10d409880eb01da))) (q (q (w 0x86c06082828007 0x13fc65c80031176 0x21442f7817f187e 0x19d2005cc3f06be) (w 0x135c4d240eb8996 0x12140d789e681db 0x1dac1bd8782822f 0x34c281867c8297)) (q (w 0x12a426280ea8437 0x1c3b2875315f6 0x96414886bc81d7 0x3ac10d80a501ee) (w 0x63c0d181a10296 0x140c2d6854f0d56 0x45c0c0800b0a4a 0x3de09880030852)))) (q (q (q (w 0x1df445c84cb08cd 0x10d400380eb11b2 0xcd661a8c548437 0x2dc41bf80fd16b5) (w 0x1a54355821b0683 0x4c428185ad0a9e 0x99c19a437b8a4a 0x11453f879903c2)) (q (w 0x3dc1bd876b0296 0x5940b6817b022e 0x13fc29280030852 0x2da43cc40f78016) (w 0x27a40d0876b008a 0x12c44648be4822f 0x26941c580ed06fe 0x22d408b814b0fea))) (q (q (w 0x323c00584ff0a4a 0x2532076c00301ee 0x1db4371862b0492 0x6740b380e90956) (w 0x1aac076800b01d6 0x140c00185ad0a9e 0x34c67885250262 0x1aac00580ed01d6)) (q (w 0x140c00185ad0a9e 0xd9a07bc5250262 0x86c42884a90066 0x1a5407580d301ee) (w 0x16b42a786ab0d02 0x149409885030006 0x2e1a080ed0016 0x3ae2b988d3191d))))))))) (q (q (q (q (q (q (q (q (w 0x1da076c245194d 0x154c4cc40f7806e 0x52e1b589f6822f 0x133c029cd2900a5) (w 0x12a430785250437 0xd0624c84350aba 0x7c00c83590fe9 0x1d421bdca110046)) (q (w 0x13fc001837b0716 0xdee1a088b50016 0xdac0a585ef01d5 0x2c001842906f6) (w 0x18942ff8d0c81d7 0x119e1348b2286f7 0x2734285c2d11ac9 0xc3158799100a))) (q (q (w 0x1e0c08187ff0f76 0x3ac1bd87508b23 0x2e001800b0682 0x2bea075c9cd1069) (w 0xc21484f50962 0x4c407587991882 0x2c4c387f90f06 0x208c1c18c5c81d7)) (q (w 0x12a43c98791076a 0x2bec0818b5b07d6 0x4c417c88348683 0x201417c850a8c0f) (w 0x1c00586070fe6 0x28cc467467d8206 0x20d441186df05de 0xd0427a86f30dba)))) (q (q (q (w 0x10a409884ab0cfa 0x1c23f800b0006 0x22e233ec0eb09ae 0x48c0348a010c76) (w 0x12ac37187290d8e 0x135c3be8003000e 0x3ac5ad83810706 0x3f433e800b0ef6)) (q (w 0x904197873a81d7 0x222c2ba8b1d044e 0x1a06493873a8cfb 0x1fe4254855d0435) (w 0x86e23f800b086a 0x133c293c5271091 0x86e10d84350262 0x2b1c060833908a1))) (q (q (w 0x13d43cc80450ed6 0x1bec07e88110962 0xc21484350956 0x1d44075847f0a06) (w 0x19f210dc21b0ffe 0x135c30f82ef02d6 0x86c3128c470bfe 0x26ea075c00301d6)) (q (w 0x2dc3b6421b9116 0xdfc5f48c170ea6 0xdac12481b5074a 0x164205bcc8f02fe) (w 0x1daa0dac0030c4a 0x181c069879910d2 0x1e0c3fc86fb1046 0xce625580030016))))) (q (q (q (q (w 0x1ab45a580d3142d 0x7c30381e11046 0xf245f280230032 0xce46468b1917ce) (w 0x15d44b080eb0016 0xc21481310b8e 0xd043b644f5836a 0x1a5445c4341800e)) (q (w 0x181c1f587f30a9e 0x10d40988afb105a 0x137443686208a9f 0xd042a78be50b36) (w 0x1c075800b0672 0xc2d685030932 0x13d41138249016e 0x2de0da80030852))) (q (q (w 0x34406384a91959 0x40c24c8b5b1046 0x6d639c87490e96 0x2b5a05bc00b016e) (w 0x133c44c433985a2 0x140e31584f58492 0x6d428189270681 0x2dc00184990016)) (q (w 0x6d62588b8a816f 0x1c9c60680ed0f21 0x166c6478be681db 0x1d8c10d88c3030a) (w 0x18940da80ed01d2 0xc21487270ff2 0x2e05b80eb0016 0x9040f88c8f1821)))) (q (q (q (w 0x15d44618b1d0b36 0x5ac5c240e98852 0x86c6c68bd30792 0x1daa074c28901d2) (w 0x1e6402283310be6 0xc4c782270492 0x1c744718c4081db 0x7c639a80450ed6)) (q (w 0x7c43cc8c8b1881 0x258450843418e6a 0x2c72281c2390b3e 0x3b22a7c5750482) (w 0xc3a883410a06 0x222a076c0b701d6 0x3a20b5cbef02d6 0x3ac00180ed036a))) (q (q (w 0x2e098800b016e 0x1dac11c819916b1 0x1d443cc804503e2 0xc00586250c56) (w 0x149c029400b816e 0x1264254855d099e 0x10d4098800b0c1e 0x4841af8cce8017)) (q (w 0x1165ad837f10a2 0x31741de8d050769 0x12642548123009e 0xfac02280d1018e) (w 0x10a45ad881106a2 0x3f4098800b0006 0x2e4d784848007 0x14fa022c57f15fd)))))) (q (q (q (q (q (w 0x14e2ef88c7042a 0x12ba05bc1e704d9 0x199c35183b50bea 0x2afc1b58caa818f) (w 0x3a62d681b1136a 0x1452075c1e50a21 0x169c54b40ed8aca 0xa6a0dac1d303b2)) (q (w 0xc3c541d9986a 0xdcc28f41f18f12 0xaa4153828e842b 0xd0627f88448553) (w 0xa921f5c4db16e5 0xf9c42442a581b6 0x2f7c00843e787d2 0x48c3968d5f023e))) (q (q (w 0x10d624f84a7097a 0x12be10682130a69 0x2ac4fc82af0ba9 0x195c31f863504b6) (w 0x291c01781ed133a 0x2df2055c4fd1856 0x218c0dc42af887e 0x286a281c17f1696)) (q (w 0x6040e0451580e6 0x164608c863c8a4f 0x7cc3848403049d 0x93e18c8349068a) (w 0x2a72201c6271489 0xe341d4459f8bae 0x181e2a48a468be7 0x34fa31ec30d1441)))) (q (q (q (w 0x218c6b8467d8342 0xed234ac313186a 0x1ff425c84b30946 0x15bc1fa826c8d33) (w 0x16fe2df86b687eb 0x25a2351c6251075 0x2d5c027876113fa 0x2e3433580c10e42)) (q (w 0x8bc17980fd1162 0x1d944928b990456 0x199c4f646ab8eae 0x21bc3428bfa8d6f) (w 0x2ff21e6c3cd0cd6 0x136c26e887d109e 0x264c30e86210bc2 0x1c2618c8629188e))) (q (q (w 0x2c421bbc37708b1 0xf6428e47299336 0x1e960398aa88e5b 0x2ca23fac72f0021) (w 0x2eac13647fd82f2 0x68402285229023 0x1d544ef832a808b 0x6840228b9e905f)) (q (w 0xf32022c76b0e6e 0x18542d9830f060e 0x265c5e6836307ea 0x13ec2fa857f0aca) (w 0x2114443876113aa 0x1d5c3b2838f11f2 0x6843ae83750eb6 0xf363b580450ed2))))) (q (q (q (q (w 0x312241ac38f110d 0x2f1c3898111072e 0xe5e0d0824917ee 0x1d5441a857f0571) (w 0x1143ae83cd072e 0x2212022c7370ed6 0x1c0c02881a10ffa 0x7dc0ea4397808a)) (q (w 0x32fc0bd81b9091a 0x2b4a0eac1a116e2 0xbbc091832f00ca 0x9a44bb8c550eaa) (w 0x3bc65f87fd0e26 0x1c0c1cb80f103aa 0x18ea022c1a1008a 0x1945c640ef80ce))) (q (q (w 0xe5e6af801083ab 0x19121e6c629188d 0x1d7a246c1e1118e 0x1ff626d8645893e) (w 0x652022c0450e6d 0x336427e894b02c6 0x175c2ef8c0b0ec2 0x188430f87370afe)) (q (w 0xa243b282ef05fa 0x1d8c381821b03c6 0x182c3034835808a 0x2c72422c08b06c6) (w 0x89c42287610aea 0x280441a832f0656 0x1d8c3ab876514ba 0x189410d81e3008a)))) (q (q (q (w 0x162c65148358e06 0x17d44298a5d145a 0xc0445387b903ce 0x1d5c3b288350ed6) (w 0x1daa41ac0450ec6 0x20d425884db1766 0xc32248358c8a 0x2372322c8350eba)) (q (w 0x894503832f0bc2 0x284c04f8091044e 0x544215807100f6 0x2444077807880e3) (w 0x1c4362833913a2 0x1b843ab87651402 0x21f43fe87690956 0x1c4c013844b19ba))) (q (q (w 0x127c3af8bc5156e 0x191466e887d0ffa 0xae2038c44b008a 0x1914038876b1396) (w 0x249c3ae4071808a 0x1e6038875b06ea 0xe0c4c584a7072d 0x206425e80fd1162)) (q (w 0x3bc139875c81df 0x1143b1875b0eae 0x14d2077c75f00e2 0x12bc19782070416) (w 0xcc1e886b6844b 0x15942c184811642 0x1da427e88370e0a 0x2df4351876119b2))))))) (q (q (q (q (q (q (w 0x3bc25887570eca 0x1c43ad80790ed6 0x1c121cbc0450ec6 0x1d843b484fd1976) (w 0x1d742328b7d0d46 0x1d8c1cb837f0f5e 0x1dac07784b1008a 0xe5e038875b00f2)) (q (w 0x1c4139c2730eb5 0x12be07e846c88cb 0x12bc1bf81d50745 0x75623283970eba) (w 0x1d8427e86a3132d 0x10a441287688a6b 0x2df429a835f03aa 0x1e43b580710eb6))) (q (q (w 0x756022876301de 0x11b4322cd5f1959 0x2ff407e84c70796 0x262c0ea84d709ba) (w 0x1d8c3b284650eba 0x3bc03c876b008a 0x21c41d44079872e 0x14d43b540ef887e)) (q (w 0xe8c493835f06de 0x11ac1bf843f14e6 0x1d7407884690962 0x1d8c03c8433087a) (w 0x756038875b008a 0x2d3c37089df0d55 0x3bc3b481d50e26 0x3c4235837f0882)))) (q (q (q (w 0x1e4219843d0eba 0x3c452180710eb6 0x4c039895881df 0x1c4c02c889083ab) (w 0x1104022870303aa 0x3bc038875b00f2 0x1c0c4a783a883ab 0x1c4c53981d50bd2)) (q (w 0x1d6c03c843f0882 0x21e441741d580e2 0x17a419381d5169e 0x3bc038875b00f2) (w 0x12540828cac81df 0x57c25e84a308d2 0x1c4c0138ced0ec2 0x1d8c3b2818f033e))) (q (q (w 0x11042f28433008a 0x1d6c03c843d0eba 0x416077875f00e2 0x11a20eac89100f1) (w 0x10cc25e81d501e2 0x1d6c03c843d0eba 0x414077875f00e2 0x262c32240718e6e)) (q (w 0x1e625e881901fa 0x1d94077c4a3092a 0x1d6a082c0450ec6 0x4143ae89c9093e) (w 0x149a082c0710eaa 0x172c15d41d580e6 0x158c0ff860d10b2 0x21c415e85c701fa))))) (q (q (q (q (w 0x1e543b58c471492 0x18ac02287030492 0x4143af80710eaa 0x12ac37042bb8e6e) (w 0x18ac38187371916 0x1c43aa81050ebe 0xaec3ae83750eb6 0x2ff42bb85c6872f)) (q (w 0x303418c86210b36 0x251c3008a1509b6 0x21c438182bb0eba 0x18ac1cb876b188e) (w 0x4143af80710eaa 0xb7c11d824e8577 0x2dc2da423b8c52 0xc1c18788a910de))) (q (q (w 0x2c9c22984c909a2 0x1d8c3ab87651396 0x11415d8cdd0ed2 0x14ec4678ba4816f) (w 0xc6431482df049f 0x1c0c25880b70ed6 0xaec66e844b10fa 0x1d54082875f008a)) (q (w 0x93a05bc73700e2 0xc6431482df09b6 0x1cdc05b8ae70ed6 0x1c43aa87630e06) (w 0x3374225887d0ed2 0x4143af80450576 0x178c1c48a52816f 0x1d52127c947192a)))) (q (q (q (w 0x4143af807107ee 0x1ada16fc0b70eb6 0x1dac4e585fb08a6 0x2c8469389330066) (w 0x1d94382835f08ae 0xb7c3ae8cdd0eae 0x1594022876309fa 0x1d8439b80710eaa)) (q (w 0x1d7c05b875b16fa 0x2de15d8769020a 0x169c3848d470ed5 0x1c43aa87631722) (w 0x11415d8cdd0ed2 0x2dc2f482df0eba 0x11639b81050ebe 0x133c27786290ed5))) (q (q (w 0x10cc07e84690962 0x1d740228415016e 0x1d54082875f05be 0xbdc31f404580e2) (w 0x2de081843480e3 0x1d7c02287530eae 0x1d7c24f8272820b 0x100a082c1050eba)) (q (w 0x2e1c3ae42738492 0x1143a984b109b6 0x1145a842bb820a 0x201407d850a85bf) (w 0xfde02c81ac872f 0x9040bd81b90382 0x119666d8104886b 0x2d9441d83690f41)))))) (q (q (q (q (q (w 0x1d74001875b0852 0x414312859b08ca 0xb7c5fa898e88cb 0x1d5423281050c4a) (w 0x162c3bf8ca288cb 0x214c2b183290b1a 0x22dc3a9450b8bea 0x1702293c755008a)) (q (w 0x1d6c29384290a16 0x4143ab876506ea 0x1143a982fb0ec6 0x142e3aa84650ed6) (w 0x40c42986831405 0x149e02287530eba 0x149c285857f10a5 0x1d8c232876b05f6))) (q (q (w 0x119602287550ea6 0x71c25484991071 0x8445558292838f 0x20341f881c714ee) (w 0x1d6c429832917fe 0x17d40ed875d06ea 0x1d4c3ab876505f6 0x149402287550b5a)) (q (w 0x2fd42e241c788ca 0xdec2ca887105be 0x11940e3876b0c4a 0x343a0e3c1050eaa) (w 0x4140e3862b09ba 0xb7e315883a83b7 0x3132194c105038e 0x10dc1e5865f195a)))) (q (q (q (w 0x11b42348bfd0c72 0x135c15d8bdf168a 0x357c39983290962 0x4143ab87650246) (w 0x27243ae810303b6 0x1143a9876b038e 0x204c122898e83b7 0xaee2cd84dd0c42)) (q (w 0x1d6c0018cc10eb9 0x71c315876b03b6 0x11463b41db820a 0x18ac41d84b103b6) (w 0x18da0e3c105038e 0xe1c23441db8afe 0x265c2b286070b9e 0x11645ab835f0ec2))) (q (q (w 0x48c41187330182 0x40c08280030eb6 0x1d4c0e387690eba 0x303c6b24329808a) (w 0x1d4c3ab876505f2 0xdd60e38769008a 0x2bda1c3c3c109c9 0xca41ba875502a6)) (q (w 0x47a082c76b020a 0x27243ad8105119e 0x41619483750eaa 0x41402280fb0ea5) (w 0x63c0788d56820b 0x1143a98d5308f6 0x1d4c42b857f020a 0xca61948105008a))))) (q (q (q (q (w 0x1d4c1948ab10209 0x1143a98b0d008a 0x1d72194c105038e 0xca41c7810512fe) (w 0x4140228753061a 0x1724186861486eb 0xdfc02287530a5e 0x4144e587630652)) (q (w 0x1160e3837519ba 0x1be2082c3c90c61 0x79c14a40cd819a 0x12d43f684a309d6) (w 0xcbc3dc83c7145e 0x1c0402241c78602 0xa56470804483cf 0x112005c4290015))) (q (q (w 0x10a462b43299696 0x11453587ac86eb 0xaf438d88e11292 0x135c26e8a80878f) (w 0x139607a8ace88cb 0x142e480872b003d 0x22ea018c0310d6d 0x17fc30f452789fe)) (q (w 0x129c24f86ea8a6b 0xe3c2d483a68c03 0x1a0e1848c888c6f 0x24d2355cbe30d71) (w 0x1ea402246c592c6 0x337c5728aa28dc3 0x13e426a87668e07 0xe1a384cd4d09e6)))) (q (q (q (w 0x2574401471389be 0x1cde2bf88d08e57 0x27ba3a9cb6f1005 0x345431847558e22) (w 0x2fac26d88d70e26 0x1d5e21e82b10fca 0x220c35c83910519 0x1d6e21e8b4f06d2)) (q (w 0x17fc26f889b10ed 0x1d6c551875d95ba 0x1d5c44086f9169e 0x1d5e158843d140e) (w 0x1be23afc1530e11 0x1f945f5875f168e 0x9543ab87cb093e 0x13cc20f8cde8eaf))) (q (q (w 0x2d1c37c815309f2 0x1e23afc7e517d6 0x40c23484370946 0x1d5c3ec875f097a) (w 0x1d5e3fd87f70ea6 0x1d865c784bd0219 0x83467880c5019e 0x20ac12a81030522)) (q (w 0x2a8a3b1c5250f6e 0x1d96547875b09be 0x16843b2849f0f95 0x1be4148818f0a86) (w 0x3ec1c782551102 0x1d5e3ab87630fb2 0x17e23b1c15309e5 0x1d5c3af476586d2)))))))) (q (q (q (q (q (q (w 0xf4c35847538ea6 0xa441068cae8d63 0xe23abc25508c2 0x277441b475f89be) (w 0x1c0a3b3c7f70fde 0x1c0e3f28beb12ca 0xc3e580e51699 0x1da422e86b88ed3)) (q (w 0x1d4c02280030f96 0x317425483b48ed3 0x203c0c984d1023e 0x200c3fb80fb11de) (w 0x2a8c314847f157e 0x1edc3fd8b5d0e12 0x2cea23fc45d0f96 0xc342fa86170962))) (q (q (w 0x1be2384c6291006 0x1c2427c476b93ea 0x11fe23f8709883e 0x1e564b38d4d1545) (w 0x1c2441880410031 0x1f6423f86b90226 0x1d4c02282890ed2 0x3174643864288ff)) (q (w 0x134426484a9076a 0x27e4147880f0ba6 0x1e543148803061a 0x1fec50287cb0e12) (w 0x142a384c0fb0f6e 0x1f2c2f8843d109e 0x12402287090ed6 0x1c0c59f83f88e13)))) (q (q (q (w 0x1f2c39584e917d6 0x11fc38487d90006 0x343c55143f98ea6 0x200c5f5876519be) (w 0x10f421f87d912ba 0xe8223fc0fb09d2 0x22c43ec438d871a 0x116c35c80c107d6)) (q (w 0x1c0e2f8883308ba 0x1ae2384c47f1681 0x1f6438480dd0a16 0x213c381880312ba) (w 0x1142f8847f1066 0x1f2c066811e88ff 0xfe40a980fb08fe 0x1edc05b40cd8ea6))) (q (q (w 0x3343f287d90ea6 0x127c50287ca816f 0x1f2c2f88b7687f3 0x1f941fc86f90942) (w 0xfe607d811f0182 0x11223fc4a70df1 0x2dc066875307f2 0xac4403874e816f)) (q (w 0x238419e8d08819b 0x4c43e543f985ca 0x1c0e5fb88750fb2 0x1c0c699889d03b1) (w 0x1c0e15883f904c2 0x5f4405806f02b1 0xbbc532880280df 0x1f640878287135a))))) (q (q (q (q (w 0x1ae443a87cb0262 0xfe4381819f00de 0x1f94158821913ba 0x2dc3c08045019a) (w 0x9a435c406f8e9e 0x2dfc1f4876687f3 0x128c27584970826 0x245c23c84b106fe)) (q (w 0x10f43db87fb14c6 0x32c0ac8093174a 0x1ae2049c7e50272 0x4b431843e9969e) (w 0x36c6b1894310ce 0x2a1404986f907d2 0x2dc3c082b1087a 0x12745a986188127))) (q (q (w 0xc6440184c3096a 0xa743fb81e305de 0x9a408788850f62 0x4b63db82b1002a) (w 0x18c150808f08f9 0x1ae44f0819f0722 0xcdc28a40638562 0x782047c2b1186a)) (q (w 0xa7413388630a2a 0xac45d38063011e 0x18e0a7812d1a66 0x18e03180f104bd) (w 0x18c047c4a10df1 0x1bc3a780930f96 0x18e3f280b70f02 0xf9402780790779)))) (q (q (q (w 0x262c037c4eb0946 0x12540918d5f08da 0x24e25e807981fa 0x1f943fd80630fb2) (w 0x1254037881880c7 0x1be6af8123097a 0x2d3c22c8d5d0ebd 0x1d6c21e8a071546)) (q (w 0x304062806f0fb2 0xac412f811f0f96 0x4b625386f90ff6 0xc6409680f11255) (w 0x1e0415882e90c5a 0x129c37c8063016e 0x1d3a096c74f0fca 0x18b44d388e1182a))) (q (q (w 0x277219bc9ad0562 0x11fa1decaef0432 0x202c04743e59516 0x43c3a786b918ea) (w 0x1f2c09887d90222 0xac406683bd07ca 0x11419b80b70f02 0x2dc3c08063025a)) (q (w 0xef409840638fca 0x34cc4e98c590f96 0x332a047c2610562 0xeaa066c3b517a2) (w 0xdc420f8377006a 0x44408786b8825b 0xa74258896c866f 0xe4435c8269178a)))))) (q (q (q (q (w 0x93c19b88030e32 0xc644bf8802849f 0x9a414e43e585de 0xf94150819f0d72) (w 0x21821f4c24f0fb2 0x4fc15289490332 0x196c68e413f82a6 0x58c6af872103f2)) (q (w 0x1be45eb88b1008a 0x1fbc4ee84fd027e 0x2d462a8b6b0fee 0xac413480b9015e) (w 0xf9400187cb0f6e 0xfa4078824f0fb2 0x116c3e540b98e9e 0x21846838b750006))) (q (q (w 0xf9405c86b9033e 0x2e63a7824f0fb2 0x5b44e288eb0f95 0x99c0228863036e) (w 0x1a5414d825304c2 0xac41bf815f031e 0x30b4228413f80e6 0x10c5c887cb1af2)) (q (w 0x1ebc579843306be 0x136463683a31ace 0x24fc6288aa3082a 0x1fdc09f80730562) (w 0x1be2021c33b0fde 0x1f2c0228b4f17ae 0x10c3ec8003011e 0x2e400a80730cfa)))) (w 0x2dc03187810e9e 0x87 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15100207189),(2,2150185501824687082370019671310342),(3,1491011),(4,139649050722388),(5,9408924972110761697442),(8,207993875794555023565875363844),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(24,262470492258846274375257702421),(28,122060489285782),(31,7181353014),(32,123709756727446),(33,16107708528),(34,1474612),(40,9408663730893022838934),(41,77078282337941328869294242),(48,7342659925882862485639),(55,477434892653871122),(56,117571946960034927953240108),(60,58280626602071),(63,14966071376),(66,8523374642),(68,8301904127413720400020),(69,2150190464162982029997873553358852),(70,8449559153044570308740),(72,62871743399174749788635270),(73,7114334295),(74,1148541614736162970),(77,1769950940997263366),(83,378344154771554310),(84,2109625644956748708408589589594131),(85,144297005627761386033050434917945397387270),(88,127008962683044),(93,129757741752484),(94,30240126771220),(99,172882219891450331054649270457350421430318),(102,8276203598841108847657971733774353),(107,3837386691972967055367),(116,1085494519159070935),(117,3984965149814423953453),(118,508962289807294500),(119,58281029279831),(121,218257487486980),(123,756695456772333702),(130,981902930092851399),(131,391859351230799900),(132,2211045120615058287353740191547438),(134,423386197420032007),(139,105565196861547),(140,103915929854108),(148,1153061706366836926),(150,123709353992325),(152,6980034645),(153,1026937277233332422),(154,12818243634),(155,119859250946199),(162,8523726871),(164,125908511531156),(165,1099010815733571789),(173,140203907621071),(174,64986994743195018181247073),(175,56631627399206),(176,60480052568102),(177,56631627628551),(181,140200551833772),(185,1315079681447600132),(186,1315106069726666756),(193,99517413433477),(196,4021768548371941965830),(197,73752887527039391577047172),(198,1026919682631049348),(202,32038674285319895036256262),(203,1324114368627269638),(210,127008962437301),(212,8523413684433464918150),(213,1035923583082487942),(214,1035927981531652230),(216,1085494518890553540),(217,125908376854661),(218,5172633491494854327308035040927906),(227,4685950429615350104129),(230,1769972931565568044),(234,125905893924997),(235,140202833797283),(236,7121267469051774681250),(237,16040583295),(238,1098995419952996404),(239,14905541226988472623148),(240,102266259734690),(243,9408924951215812640820),(248,1013427578131185728),(252,117111143178387),(253,47832446976007),(256,2069021201088611412086966324445188),(266,1099004218327728261),(267,105016045478050),(268,1040437629077069993),(269,77380661380303427321823394),(272,12953395363),(273,1144046262788145343),(274,468430990793515055),(276,18611342099260499994968268333807779889),(285,631421963886624946462603346077),(294,6161784539901053427806),(296,279808000370424893023302664236),(303,5704687638),(310,8523710524),(313,9408924972109620846761),(318,103366241058964),(323,104465887043734),(326,968389381894733921),(330,869298643609600052),(331,1031441424804364421),(338,134154714062995),(340,33539064520726),(341,8855419053362740609158),(342,262462330902642123870004674578),(343,15369724117),(344,1966243),(345,132506252247176),(346,954868684588482621),(347,59380540940324),(348,8523726913),(349,77380661380305078200049826),(352,262463238002875734110222065670),(355,4685981959761013784605),(357,35737819324445),(359,468429893160837125),(365,262462633392378466706752110620),(367,132506252460225),(372,77378373722800370482413725),(373,117108927635517),(374,1153061708312854707),(378,53332152950839),(383,572024227247915055),(386,468430991934283783),(389,80273342496881),(400,468430992873889839),(402,139650796011693),(404,1031430430090666036),(406,3837386693622905667631),(410,69822587350213886613987490),(411,1080982120351064196),(412,4362444817),(415,132506252222609),(416,127008962699430),(422,80273342496835),(426,1080933736537448515),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(434,1459212463857246212),(435,1459221259950268420),(442,633898146381262183639578845353),(443,117111746887813),(444,8449478085502700003490),(445,1148550411634614491),(446,1026937276964839556),(450,1468220762757849094),(451,9445881515601102094555),(453,140203236540623),(454,114363102429319),(458,1040455223410835663),(459,477417848747573303),(460,1035945575865442438),(462,8412530535465772695652),(463,117112015323273),(471,6510272579),(473,1153061707440644304),(474,15053020595190753755202),(476,923326993851793540),(478,8855464082210779734121),(479,932334193106534532),(481,18611342091828325807745023915065491460),(482,986377388634980484),(483,7896075762191297069111),(484,119860593524899),(486,1148541614736023735),(491,1099004218328096973),(494,1220663),(495,117110136438931),(499,8523489359),(501,1148541614467727495),(505,38387453479846891496267846),(506,572014334059495469),(507,1035927981531652233),(508,1080964527896445060),(510,14295793685),(513,9408924972109620846768),(518,123314603042287727034376258),(519,954846144130785364),(521,277330608654923736974124138512),(524,119860794556561),(529,1148541614467752086),(535,1148524020133961863),(538,72846267165479696074121385),(541,2150158273189152981948456065581074),(547,9003029041895120978067),(548,1237000),(553,62129789796429),(556,14295793812),(558,14295670931),(560,34088551882774),(562,9408852910117939150934),(563,8080498149338322731155),(568,1031432071169875988),(578,9408924972110761820336),(579,1080987620258488526),(582,631423172849414610433667858594),(583,62129655554115),(599,6308945990),(607,572024229798355023),(611,745559),(617,1476534279),(625,1040435979809628329),(626,17614360195764928077450771906454282244),(634,77380144799395825557954647),(635,9445746393866841890961),(640,15436906723),(641,8449478080004202217634),(642,490947890223923237),(643,3726688205987186515988),(644,1153054009516753069),(645,1013428127752880263),(649,98966516703367),(650,96768634462341),(651,3984965149812410785837),(654,129757741613220),(656,8254824468),(657,130857387319462),(659,1085494519158710445),(666,1153061707239350462),(667,14647012062340715954180),(669,633902377990552206066352316566),(679,9445818459158669009065),(680,53882177339442),(683,4764909575),(685,46733808074805),(686,69824827506767),(687,1841981044291584004),(688,67076987822125),(696,277331515939669825596911108140),(700,131957302001836),(701,131957301805228),(702,130307430383788),(706,122407539720160235898421252),(711,314470623812604946517932359740),(712,9445602259435164852380),(713,311994441502579288907440308268),(715,9002875899716178198676),(716,9445818460257039810735),(719,138000857333908),(722,9372026984762030350542),(723,1080995317645164718),(724,8523364153084907806882),(725,1144045712428351662),(734,633902075796053849198806286529),(735,13540410107939457957927),(761,114363101937799),(764,14295793686),(765,69826371084375),(768,14228357217),(769,1080963426908545158),(770,486445941139210300),(771,59380540940356),(772,1824004582758588422),(776,9372026980363782439110),(785,572010484829167636),(792,981902929958592674),(794,1751936540138848260),(795,8523364153083968110728),(796,1769950938648330244),(797,1787965337157812228),(798,8523276338),(799,1751958533056086060),(800,1823994134176776196),(801,1842008532686258180),(802,262474421489161483201370308626),(805,3252489),(806,123156577378391),(807,968389930576437382),(808,572010484829003831),(809,959366236432547907),(810,5839020087),(812,3252517),(814,3350821),(816,3252519),(818,14646976032994075500562),(819,14352044320389790793794),(820,1783483730447679532),(821,1819512527466643500),(822,1842030525603495980),(826,14499618272979467206722),(827,172883715414947216924963805186948201988159),(828,572024230267854903),(830,1040437629076971656),(832,105564391596119),(833,252559717614778690169397649412),(834,3318085),(836,1148550411433287887),(838,3252551),(839,3318087),(841,14942340130748496445506),(843,14610298737421724516418),(844,15053052129185513529410),(845,80273342496875),(846,92368775725188),(847,127008492937426),(848,1026900988382969956),(849,140203907621086),(850,21103786607843057990069491022625783871),(851,954843394345042004),(852,9408681751339047633058),(853,72544072541029182968316036),(854,864771401797632064),(855,32038969482774016138862596),(856,4132561619850535206916),(857,13540387581146570522690),(858,1143994578694602878),(859,262470492258846274375257702404),(860,131951194325124),(861,963850593599782998),(862,819735405523927094),(864,657604719426961424),(866,4685981958661636603974),(869,130857387614374),(870,54429382639636),(875,123709957578897),(876,1148552611329007782),(877,9408924972109419520162),(880,9408969986661927780404),(884,1035908187637710950),(891,59926940778516),(894,7859128224801036189853),(896,9408924951217087725728),(898,62129185767492),(902,2231327531125884027918114534105154),(903,1008886589873487968),(904,3691421701),(905,9445881515601102069975),(906,118210788761747),(910,1031427681043259561),(912,1823994134915096582),(913,117112082825397),(914,30226281806164425760096260),(916,8818579599613347905704),(918,1031439227391869092),(919,5839044627),(920,906210194052755325548975734854),(921,47832446869511),(923,9445818458605624852591),(927,7859069666459330330756),(934,132506252263620),(938,1787965339641225239),(939,17614360195764928077464281604348329988),(940,1085493419378909320),(942,9408825884118638370948),(943,140202431144086),(944,16949624555410747732601525496583438340),(945,1153045214564720797),(946,14295867414),(951,1315079681447600149),(952,144296838723706290810587421937615167987716),(959,7248289851),(963,314473646016356425058098823212),(974,1040455773166428295),(978,114362967990405),(982,32989040254996),(983,122060220833990),(984,869295345343234198),(985,1031423831812767891),(986,9408663734191759048854),(988,8523358268),(990,69823350874141),(996,7181320242),(1003,125351507066948),(1009,508966138500735047),(1014,8523595835),(1018,1764777630602932318445909328314372),(1024,1148522920622260288),(1026,4362567735),(1027,8449478081104519176354),(1028,1080990366620786742),(1029,846776247090651269),(1030,8523595838),(1031,8523595831),(1032,69823350931501),(1033,1148524020670759074),(1034,69823804758733514997424190),(1035,1148541613997826208),(1036,6510272582),(1037,46733271195701),(1038,46733271162933),(1039,9445881516150320980175),(1040,8523620407),(1041,5838921748),(1043,572017629976780822),(1044,51682885394454),(1045,47832917008437),(1046,47834259308599),(1048,123709488226454),(1049,117112082702469),(1051,495453140528439366),(1052,2271904730338006202848682145497134),(1053,140753663434974),(1054,126459139350633),(1055,62129185398829),(1056,117661972627560),(1057,8338793068526037368886),(1059,127008023134358),(1060,8523726942),(1061,69822218338743175975985174),(1062,9445818439365111021737),(1063,134154714497229),(1065,8523726910),(1066,15089914069593136472110),(1067,14966317111),(1068,9408924967160811716770),(1069,571992890495352854),(1070,62126769496081),(1071,1035953273654026336),(1072,134702926586022),(1074,30240126828564),(1075,14295867540),(1076,8892344059559182409885),(1077,140753663434912),(1078,12818325552),(1079,262470492037476332793191841836),(1081,1098981675319402643),(1082,117110606307475),(1083,968383332164452484),(1085,572019281996005441),(1087,963856087936049173),(1088,3557179421),(1089,117111746961555),(1090,8523220013705227059332),(1092,16040058974),(1093,1148522920622260386),(1095,64079746868077093224218708),(1096,116010759012502),(1097,382843355748802580),(1099,8892402623948336406704),(1101,1126021967331434643),(1102,869294245496037512),(1103,10939973686),(1104,1085473624411127944),(1105,125909249728676),(1106,32039854985043497655132164),(1107,8523358256),(1108,34156176199688194714189870),(1109,1080990919531602124),(1111,32989040255012),(1112,712724),(1113,508963939275997220),(1114,15503483006),(1116,1783483732259881026),(1118,8892344059559316570269),(1119,1080989267109191734),(1120,9408924972108614131874),(1121,1153054011731607725),(1122,9445818464106672947404),(1123,1148555905367113890),(1125,122060489285767),(1126,62128917299217),(1127,98966516178965),(1130,1098981675453816996),(1131,1148541614467727558),(1132,46732935602212),(1133,132504910069896),(1135,108312969494662),(1136,869298644079460514),(1137,851279847053607069),(1138,450580),(1139,382843355278901268),(1140,1098977826827509908),(1141,46732801359908),(1142,10847144912743133528070),(1143,8523276326),(1144,14362796195),(1145,3959857188),(1146,17614360195764928077464284904494039061),(1147,100617461874751),(1148,1040457422433869993),(1149,3691397158),(1150,9224241334949502181530),(1151,1220630),(1152,123709756727431),(1153,819740900598652982),(1154,30240126844950),(1155,314468809649004187087177891884),(1156,391851654179504150),(1157,594280438199043157025853948038),(1158,3556835333),(1159,6510272592),(1160,1783483730917580844),(1161,1144031964371361887),(1162,9224471039422963835027),(1163,122060220833942),(1164,67077793030189),(1165,73751559406503730701631636),(1166,887271255979106364),(1167,14295400517),(1168,4362510384),(1170,4362469405),(1171,8523538497),(1172,1153054011731583152),(1174,4058752127208035762198),(1175,77378373754332164943773841),(1176,77380661164111952100982929),(1178,572024230469492830),(1179,62129320009796),(1180,247613700556247612757293187076),(1181,5192928283521582371481575832928444),(1182,633883637795466583818462560413),(1183,123709756727494),(1184,1026940575633997924),(1185,118210789040275),(1186,7859258839086304116833),(1187,9408965501208202059959),(1188,869298643609600157),(1192,38387305919408949462474773),(1193,314470321470415540720478142508),(1194,132505447014536),(1195,1148544913941913775),(1197,572019281996062758),(1198,8523538487),(1199,1324087980348203017),(1200,1153054011127603376),(1202,140752589529248),(1204,67077793423420),(1205,123708212650120),(1207,633898145016045481903590367394),(1208,1040435979809603759),(1209,7748474768760792842387),(1211,1148524020133937318),(1212,103366240837765),(1213,7674737339758034337924),(1214,105014636109975),(1215,8523538494),(1216,103366241058837),(1217,127008760733831),(1218,12752183459),(1220,124807187701924),(1221,6308945939),(1222,125908377051269),(1223,1153054011731746992),(1224,1148541614467629206),(1225,9445881518350417797303),(1226,1040432131183132807),(1229,131403921899695),(1230,88255422209552704338296836),(1231,127007552766087),(1232,1148541614467727510),(1233,9445881521099398504638),(1234,77077913371531361771659426),(1236,1098994319703179412),(1237,1013431975908974737),(1238,1148524020133961878),(1239,9408924972108614082722),(1240,1153045213625196701),(1241,21103604058727170984022080847278866470),(1243,1085494518889906311),(1244,819740898450972726),(1246,9445881505698315427862),(1248,132506252222621),(1249,68915708509049480019157140),(1250,14295539845),(1251,9445881516151260635312),(1254,139650191073343),(1255,47833118335029),(1256,62126769553425),(1260,1080989267109158966),(1261,1080989269122424916),(1262,131956832239721),(1265,7859209291242790887558),(1266,4362526749),(1267,1148550411634647206),(1269,1098981675319574661),(1271,1787965339640979460),(1272,62129588469808),(1273,5704491030),(1274,5704704029),(1276,4161200147),(1277,35737685082148),(1278,67625804152854),(1279,9003092097790079803588),(1280,696339),(1281,47833453936695),(1282,118211795656861),(1283,140202162667727),(1284,7859258840735571787910),(1285,9445881521098123124919),(1286,1148538315932745878),(1287,981897982156210240),(1290,1085473625552068770),(1292,549493036313780274),(1294,968383331761438748),(1295,9371914363979785339006),(1296,4161200178),(1297,15053020592441974685762),(1298,125351909720131),(1300,69826572492860),(1301,13960249364),(1302,69827176046639),(1304,3099395315889445421062),(1306,77077913330981370322133154),(1307,468430990793400358),(1308,35737819275286),(1309,468430992873758767),(1310,262468980880201814504038776836),(1311,468430992672825423),(1312,450568),(1315,486445941273698372),(1316,9445881489759759950000),(1317,262463238002880245957931704342),(1318,8523702366),(1319,37934560591878),(1320,77380661294713593589498018),(1322,47832447107091),(1323,69827176439887),(1324,62129320009764),(1325,8523358267),(1326,532539),(1327,117658213949526),(1328,77078245412924138787963070),(1329,127008023158934),(1330,8523620414),(1331,1148550411634393254),(1332,14966317118),(1334,4362461201),(1335,69827176546401),(1336,69826370846779),(1337,123709689569415),(1338,2271899778577775274351287710793772),(1339,33854018585804027250196524),(1340,13288669265),(1341,1459212463857246217),(1342,69823350833199),(1344,981902380337037398),(1345,1148548762098712766),(1346,118211594346631),(1347,959381083598143624),(1348,9408965510005369061569),(1349,959372835784401053),(1350,508963937866604583),(1351,127008492937429),(1352,1837515932202229766),(1353,572019281391935567),(1354,127008023117960),(1355,77078245444448234050519202),(1356,604182446138422438739300499484),(1357,35737819324452),(1359,959366236432547868),(1360,869294244891959444),(1362,8523595823),(1363,118211795656837),(1366,13960265861),(1367,4161200181),(1368,8523726903),(1369,77380661420845722727334094),(1370,936857587298787463),(1371,122060220588167),(1372,8523395679379461947524),(1373,68916594074382001775902852),(1374,122060220211335),(1375,127008694296791),(1377,62126769537041),(1378,62129185456179),(1379,1031424932129874068),(1380,98531513050719486512644174),(1381,463906499438460975),(1382,8191322703127045267539),(1383,17614360195764928077450771906454241284),(1384,468430992672694351),(1386,252559717245803276298761584644),(1387,35738154803217),(1388,6510215247),(1389,7121267466852751392918),(1390,140202431144134),(1391,3557007368),(1392,815248300919816325),(1393,67077457584181),(1395,69826572509278),(1396,508963939276062780),(1397,9445818459157528420528),(1398,4169432590549506334773),(1399,131956697530473),(1400,131404995559591),(1402,896308694622478468),(1404,8449455562004655816817),(1405,51682885673015),(1407,8523726935),(1409,131956831748201),(1410,1099008066819874980),(1411,16174817443),(1412,118211795796118),(1413,815243902068105350),(1415,25994783133581884581265412),(1417,8523358261),(1418,15089945617330784911409),(1419,139649251811423),(1420,1153061708514320560),(1421,1035925232349929606),(1422,1153054011597529264),(1423,1031423832416821381),(1424,508966138433806372),(1426,5704802357),(1427,69826572509246),(1429,633898146307475206246034358448),(1430,134154714497157),(1431,4362584117),(1432,5704704053),(1433,3557007382),(1434,4362526773),(1435,32039854985043497655476272),(1436,8523620432),(1438,69826572509239),(1441,32039153918684608174850087),(1443,3691421725),(1444,981901280825409620),(1447,14295474309),(1450,1751958533525987372),(1451,15369674900),(1453,47834460635158),(1455,5839020054),(1456,9445881514501254799550),(1457,9445881516150522241214),(1459,124808865546388),(1460,1085473624411127972),(1461,125908377288852),(1462,88859885128367218314625030),(1463,8523276341),(1465,122060220809351),(1466,1220695),(1468,549493036112338997),(1469,14905446628856175190060),(1470,15369674962),(1471,15369691349),(1472,132505044287624),(1473,1098998719897100436),(1476,8523538514),(1478,712712),(1479,30830043577577798159613956),(1480,869295345343258793),(1481,572024230469492833),(1482,8523620417),(1483,968374537145360519),(1484,4362584093),(1485,262463237744553761983627837444),(1486,1747451633954234372),(1488,130857387729111),(1489,1122324),(1490,1237012),(1491,869295345141883030),(1492,58337718276900263681835113),(1493,7315398701),(1494,1004372544080191591),(1495,69826371133527),(1496,1148550411634614448),(1497,8523595841),(1498,1071983720276615337),(1499,2435051291319650533380),(1500,14026547294),(1501,8523413684433464918167),(1502,1153061707440644256),(1503,1008926177124515936),(1504,262470492037476332790507159556),(1505,4058752127205888016406),(1506,122060220588179),(1508,116558701961237),(1509,262472305868963647901279993884),(1510,4686022496006420889679),(1511,32644834507263269157642261),(1514,117111948624005),(1515,5838905373),(1517,1008926177124515925),(1518,30830043654138991824912388),(1519,51682885427219),(1520,968389378672943166),(1525,1157565304919687264),(1526,1153054009718079599),(1527,140200686117036),(1528,9408708777335999340706),(1531,118209782268051),(1532,77077322904560024413290656),(1535,14966317121),(1536,7248240693),(1537,92369446412309),(1539,9408852893623184072861),(1540,2150158270771006118243477641109550),(1544,119860593524904),(1545,88859885128368867582066694),(1548,5963308230567304116869581374930967),(1549,59243416400319521383055493),(1550,12819243073),(1551,67623992074276),(1552,14905478176593689428021),(1553,92369446248509),(1554,1008905279020638229),(1555,3689691126249694732292),(1556,134152566628500),(1557,468430992873914404),(1558,1080962874132307989),(1560,77380660763244850986926135),(1561,125908376854675),(1562,869299743725289634),(1564,508963939276062756),(1565,743156067903250500),(1566,124802153881668),(1568,139648446742613),(1569,1040432131384615062),(1570,62126769496111),(1571,9445881507354026451127),(1573,35737819324436),(1575,631422266228760317861628756125),(1576,1013422629388877957),(1577,127008962560166),(1581,8892199938872742838407),(1582,1842018981268070406),(1583,69827176570927),(1585,490925348289396781),(1586,127004733988935),(1587,4686022496006420889647),(1588,88255274419400942188396548),(1589,8523702359),(1590,123709488251087),(1591,127008761110663),(1592,72543998668459206308331653),(1593,140752589611215),(1594,7121294493398921978018),(1596,69521130771166710578872454),(1597,1085494518957334694),(1598,572010484829167671),(1599,7121298999746992775313),(1600,4169459615997977010213),(1601,9002880402216092803241),(1602,508966138500735024),(1605,77379554359464781218594973),(1607,132506520756388),(1608,9445881521099398504543),(1609,123155772080213),(1610,9408852905718818807991),(1611,572013783364001814),(1613,3136216737647807332357),(1614,1035927981732978822),(1616,797199263834374224),(1617,32039670517597262464794668),(1618,91816133959750),(1621,8302016736099391078512),(1625,88255274473445787856699396),(1626,117108927635518),(1627,633894820470041541673359917224),(1628,125909249466501),(1630,1080989269927731296),(1632,1153061708514468055),(1633,9372026980363782176934),(1634,126459139391593),(1636,1080989265364328476),(1638,123709689569413),(1640,7858979567525727871036),(1641,124807321936022),(1642,109407246131222),(1643,1144040764491153513),(1645,140203907621079),(1648,3557064733),(1649,125909249728645),(1650,12282257558),(1651,3763563672035219521540),(1652,73752334255322668190548100),(1653,508963937866588197),(1655,32989308690452),(1656,459414994439020564),(1658,35737685041172),(1659,91812912341014),(1660,92369446150165),(1662,51683154124822),(1663,69825095983126),(1664,756683909819277361),(1665,1076480171736342663),(1667,116011228913830),(1673,810733704968315012),(1674,140752589668557),(1675,65894242622850078675615876),(1676,5838921736),(1677,122601385541654),(1680,8265123246852460290144),(1681,2292174748450641606618551853170694),(1682,104465885978647),(1683,4169432591651232735311),(1685,1085497266528452719),(1686,69826371108911),(1687,1842008535035191302),(1690,486445941138726917),(1691,1035953271506542656),(1692,1080990364875956252),(1693,65894242622850079749456006),(1694,1080990367291875392),(1696,1080989267780247616),(1697,13960249479),(1698,132505782591621),(1701,1013428127551381666),(1702,1153045214095073440),(1706,124809469681862),(1708,69822679785494),(1709,1148544913740849359),(1710,7932987261437885997188),(1711,180229),(1712,14295654548),(1713,968374535534575763),(1714,32038969482773467121418262),(1716,8191322731717166416004),(1717,963875880353570880),(1719,42540184495342543738152331938033320096),(1721,18777536198221792417160497933645725740),(1722,77379554359468629844836509),(1723,117657878831238),(1724,73751596254952032952402068),(1727,15503482966),(1732,15369674915),(1733,1148540514956050595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7543d285150af9 0x10a43158249163a 0x23e26d821a80c7 0xa1c150859115b5) (w 0x25bc65b40b7986a 0x10a42398aac8173 0x18ac00b88bd016e 0x18ac19e8b1c827f)) (q (w 0xcee1c78aac849f 0x10a46a585ab0b89 0x170c63985aa87cb 0x30d418b833303fe) (w 0x35ba199c4290c56 0xd221f4c23d067a 0x20ea127c62b049e 0x4fe31581ff027e))) (q (q (w 0x18ac19983e9049d 0x18842f18728849f 0xcce18c84db128e 0x5c05c813f049d) (w 0x18c214833b0666 0x28541f240b98c56 0xccc05c8313062e 0xcec03180170c56)) (q (w 0xb5c13640638852 0x142209fc6df0173 0xc3a0424f848a 0x31e2199c7430627) (w 0xedc00980730cfa 0x18c214833306da 0x139c36d839886db 0xeec1b68d1517aa)))) (q (q (q (w 0x5c214862b076e 0xaca1b6c0630026 0xf961b88459006a 0x1f321f4c9790089) (w 0xc4a239c7db0006 0x15f223fc62b09ea 0x92458e851503aa 0xdb41f283330c56)) (q (w 0x1c6a031c04300c6 0x1baa0eac7170006 0x1efa1b6c6ed0006 0xdb423f83e58956) (w 0x322c3a1447f88e6 0xc4c0ea862b08fe 0x754315847f1916 0x2a040018b488627))) (q (q (w 0xc646238b6308ff 0x3042189c62b0626 0x8c005835706ea 0x311c5b183c9003e) (w 0xe821bac62b0632 0x8c1ab849786b2 0x12d621483c9003e 0x62e13085f10315)) (q (w 0x13d602c80570541 0x62c1df8c350eb2 0x17c41ef8c2911d2 0x2f5c022418b84c2) (w 0x270436f8b750316 0x263c1ff883a8317 0x18ac0c585918492 0x2da20c5c313096a))))) (q (q (q (q (w 0x73c0fe85ab0342 0x9244c78b1d0afa 0x2bc44bd44b58c56 0x2354674462d834e) (w 0x150403b85d90036 0x33e408f46958752 0xacc22a80bf01e2 0x1dc0228269122a)) (q (w 0xe4c29c8a09078a 0x7440fe81ff0d2a 0x122421f89c10afa 0x2314316883b0916) (w 0xcfc1e082af096a 0x285205fc4290c56 0x2c7419e88fd11e2 0x10a427c8375017e))) (q (q (w 0x18ac41d848b0912 0x16f40e7857c817f 0x18ac46280bf0b56 0xabc1e083750852) (w 0x1d0a05fc3130316 0xf0462382af096a 0x16443a1418b8c56 0x2fc0c58a810c56)) (q (w 0x2fe03180430626 0x23c1a181190b55 0x201c47c854f186a 0x12d46238630811f) (w 0x352c214862b0266 0x263c6a5808f0442 0x18ac12482211916 0x43c6ae8496811f)))) (q (q (q (w 0xd5c1d041198222 0x104318801f0046 0x1bfc099cd4b0232 0x18c2047c429011e) (w 0x62e08789430082 0x4444808831003d 0x4ce2148132839f 0x31b41e484d51075)) (q (w 0x2fc099808f087a 0x23e03180430c56 0x18ac45e824f016d 0x43c1dc40b7960e) (w 0x2de58380b70222 0x2fe3e980030f89 0x2fc12783350665 0x18ac13480af10ce))) (q (q (w 0x26dc54380be8223 0x4441dc805f00ae 0x10bc08a41118852 0x219c0578d1309ce) (w 0xedc31589c11a2a 0x28d402241338776 0x15c450833283ff 0x2bac595422180ba)) (q (w 0x8841cc83330492 0x10a431581110a4a 0x4cc0ea8133076e 0x93c02885aa8223) (w 0x9244428ba7131e 0xccc028c3b70c56 0x264a099c11103aa 0xa8c42781ab043e)))))) (q (q (q (q (q (w 0x9a422080510db6 0x26b407385130042 0x345443384e70632 0x2dc08881331382) (w 0x18c04783b70776 0x21ba028c0430c56 0x2a2c02240639802 0x4460f6827a811f)) (q (w 0x1d02099c2d504da 0xc3c43741ab8e3a 0xfd4189c3070443 0x13f42a48c97101a) (w 0x1f0c3a082190f8a 0x1e6c3e380fd0356 0x23dc40641ab8986 0x202c5cb86a7021e))) (q (q (w 0x1efc17282610e82 0xb9426181ab1516 0x2a7c22d41ab9516 0xcd62f8843d150a) (w 0x116c22e89c506b5 0x98454f82830be2 0x316a19ec4a70be2 0x1bac19e86df00da)) (q (w 0x129c24a81ab0dba 0x11402184a3093e 0xcf663a87448357 0x86442f433f8e3e) (w 0x17c43e081310e8a 0xcfc4f543758bde 0x1f021ddc37504c2 0xa0463a84ab07be)))) (q (q (q (w 0xeec38780af1532 0xdd438f82610512 0x98438f81d900ba 0xf7e1248ae08777) (w 0x1c3c19f89790e8a 0x1741dd87cf021e 0xcfe38f826103b2 0x1b413e80af0e1d)) (q (w 0x91444e81770a2a 0x11419f874505c6 0xdd45f087ce867f 0x9843d88c830bb6) (w 0xcfc3a2828705de 0x11402880430356 0x21344d78b1a8357 0x25dc19e833f8686))) (q (q (w 0x1f9c18c8beb085e 0x171219ec2610e3e 0x189c3808159085a 0x87c16e8a1505ca) (w 0x6643a8816711c2 0x76216ec16711c2 0xb8c16e89770e6a 0x2ea43a841d984c2)) (q (w 0xdd624f87cc85bb 0x1d441308c830be2 0x23521ddc735186a 0x125e3e680090be2) (w 0x1cd466b88070ea1 0x12d42718750896b 0xf7c3a842dd85ba 0xeec1438a1f12f2))))) (q (q (q (q (w 0x125c16e81310fb6 0x10c02881d9067a 0x25dc4c2833e85bb 0xb7418c8627085e) (w 0x14402181ab03b2 0x11f20d5c04504c2 0x8f41a141d98c62 0x30ac1e98a7a847b)) (q (w 0xfd44a942dd856e 0x128c24a88490fda 0x1d243a384c309fa 0x1d1466287510e7a) (w 0xafc40d433d80a2 0xeee2238022867f 0x14d21e9c5cd15c5 0xa9418543df89ae))) (q (q (w 0xd7c22f4447969e 0x12d6168866c892f 0x8ea273c3d304ed 0xcdc355451582a6) (w 0xc2c0d388908a6b 0xfb453b41a78a6a 0x1bac06f888e87db 0x46608c88468a6b)) (q (w 0x2a82259c4b319f9 0x6229cc04501c6 0x340c1d4437786ee 0x18a2a7c3a70a86) (w 0x16845b040639232 0x24c45f8892e8b23 0x16ae21f845a8b43 0x267a316c56519a1)))) (q (q (q (w 0x5b445746959306 0x1b6e6668aac8d57 0x34ea111c2230a85 0x1b7620f841514e6) (w 0x1c0e1c98983074d 0x153a384c0191a2d 0x26a202ec05700ba 0x153e41980e5138a)) (q (w 0x1bb238ccc230e75 0x21a394c78b05a6 0x21e050809f03ea 0x286011801f0555) (w 0x11ea0fac4271355 0x1c22155cd551776 0x2b740504427803e 0x9ae13583ba8e13))) (q (q (w 0x1f621ddc49f0f7d 0x11a2076c7d101da 0x63c533472b99ce 0xb54631860c8ea7) (w 0x186c1fd84ee8eb3 0x81c0ca475b9566 0x9da02ac5b500aa 0x942103c605089e)) (q (w 0xf3e2da85b9079e 0x81e2b28ac5040d 0x28622dcc0f108c1 0xbec597476784e2) (w 0x1e0456186c68ed3 0xeac22086dc8ed7 0x1e561b782af16fa 0x17ce0508a730be5))))))) (q (q (q (q (q (q (w 0x3042038c2f100e1 0x13cc20f87a189aa 0x11227ccd4d09f2 0x168402247a585ca) (w 0x281c26d8ab28b43 0x9fa3d4c5db0bae 0xb6a3fec18505c6 0xa3c230860d04b6)) (q (w 0xdfc50680f1137a 0x33140b088370322 0x1d2c2b185750e8e 0x1bfc42c81e3064e) (w 0x2a243a4861f05de 0x189c2ff861b0afe 0x58c1078b9a900f 0x51c6af8bc304b6))) (q (q (w 0x13f407d8a2113f2 0x51e3a5873d0a92 0x614101813d0e01 0x78c37f81470e8e) (w 0x114093824505ce 0x110c24886ff10b2 0x2a243a4861f05de 0x189c2ff861b0afe)) (q (w 0xbbc55786df100e 0x49e31385ff0c3e 0x5043a08137122d 0x3ec08f80c1093e) (w 0x2164173808303a6 0x207a041c74f0dfe 0x49c0418c110c4e 0x1d02041c74f0dbe)))) (q (q (q (w 0x304407d849f0eca 0x20e04184e109be 0xda45bf857907c1 0x357c0248bc0824f) (w 0x3ec04884931402 0x49c3a083cb076e 0x53c03e80a30486 0x101420884070d86)) (q (w 0x20c2d6874b0e7a 0x1f63a884a70dbe 0x1a72041c49f0e81 0x10f45a7888316e6) (w 0x127c27587410962 0x1f625386df00fa 0x1f603e80651481 0xaf4172881d0089))) (q (q (w 0x28e4a280448123 0x18c424f87af0e81 0x49e60884e10dfe 0x245c44d88cb0225) (w 0x17fc36f82890106 0x129c03e812709be 0x2f7c037407d8ea2 0x1d0c3a584bd0216)) (q (w 0x1d2c03c406f80fa 0x1d7c318407d897a 0x1a7408789431106 0x1d0c21e8a85169e) (w 0x127c36f874100fa 0x1f639c86ff094e 0x1f2093c9eb0089 0x1d42037c75100de))))) (q (q (q (q (w 0x1d140a9807d902e 0x107c608413780de 0x1d4426b84dd027b 0x1d8a0a0c06f0e8a) (w 0x1bc3a287510c52 0x1d1209bc1370282 0x14ea03ec06f00fa 0x239439c8319174a)) (q (w 0x1d1426d85ad0c52 0x1d0a0a0c75100de 0x1d14314800309f2 0x19aa0a3c75100de) (w 0x2a3402681858e42 0x2394091829304b6 0x78c39c80fb1442 0x1cf417788130632))) (q (q (w 0x4f20e9c6ff0e96 0x74c09484f309ae 0x1b7c03787450c52 0x1d4403e8405026e) (w 0x10541578c10827b 0x4f4101caef083e 0x16b403e81470e82 0x4a203ec06f0e8a)) (q (w 0x4dc36f862903a6 0x1d142d68203080a 0x4ba09ec75100de 0x15fc22e8621062a) (w 0x15945a385b3008a 0x124415787390e8e 0x304462385ff087e 0x18a4101813d083e)))) (q (q (q (w 0x4dc36f85ad0ea2 0x1d1403e84ed080a 0x5043a1413d80de 0x1d040a0c0031806) (w 0x1bc3a28137027a 0x1d1409b8140827b 0x1c0c07b414180de 0xdbc05884ff0756)) (q (w 0x51e5778b0301ef 0xe4c03b803508b1 0x1a520e9c3ab0742 0xd7c1b88077187a) (w 0x4f407b874703a6 0x1bc3a2807d02aa 0x1a72107c1410e82 0x83c1d4839308ba))) (q (q (w 0xdc430282d7008a 0x1d1c2b281d306be 0x51c09b86df01ee 0x55409e81410e82) (w 0x16b4037874500fa 0xb7416c817281ef 0x196c5ab87470c5a 0x19c32186410d0e)) (q (w 0x2e346af80c10186 0x1cf407e8bd71162 0x1d0a0e9c7410d86 0x3dc3a481d30766) (w 0x1b7c2d68629028e 0x1d1403e8155026e 0x5043a0813d00de 0x300c472407d8ea2)))))) (q (q (q (q (q (w 0x21ac0a980510e72 0x1d44314807d0e9e 0x11207bc06f0e8a 0x18a415d41379302) (w 0x135c3b28c10827b 0x3dc3a0813d1076 0x1d3c028873901f6 0x1bc3a2862900fa)) (q (w 0x1d0a037c6ff0ea2 0x14439c806f12ba 0x29a468a407d8b5a 0x14439c806f061a) (w 0x20ea07bc62b0b5a 0x1f431580f70f42 0xea455e807681ef 0x13dc26c8389155a))) (q (q (w 0x18ac214807d01ee 0x1f6410873880ef 0x3de0a784a10dbd 0x4f63a1891300f1) (w 0x101419e833b0231 0x1bfc4108b390e72 0x1dc3a285ad0c1e 0x1d045bf843d00de)) (q (w 0x46403c87428233 0x1dc3a284c30e96 0x1dc3a2849f00de 0x1f603e806e80ef) (w 0x1bfc1c785a90519 0x2e4c3a44119887a 0x1bc03b874f0232 0x17d4307874b027a)))) (q (q (q (w 0x1d1a03ec07d00de 0x173c1e8870516fa 0x1fb423480c70866 0x3f426385890b0e) (w 0x1d2c39e8aff099e 0x1f422580770e9e 0x220c0c5411980de 0xb1c36f8b4f0d3a)) (q (w 0x10f45428b7f0e8e 0x1d2c39e81190e86 0x1bc03b874f0dfe 0x11209ec07d0e8a) (w 0x1a74037845d16de 0x1b7a0a0c13d0e72 0x2a9c5a78045168e 0x50609e87390282))) (q (q (w 0x1d3c0378b270e91 0x304402b8a86828f 0x2afc1ca8a6314e6 0x1bc1c8830d028e) (w 0x1ce403e874500ee 0x1f60a0843d027a 0x1f603e81190e85 0x16941ff838f0555)) (q (w 0x1dc5778b031742 0x1a7208cc06f0c1e 0x1bfc19b81d9088a 0xf0408c879d155a) (w 0x16941ff83fb076e 0x2c0c1c78ba109fe 0x1bc03b860f15de 0x4f655f86da8233))))) (q (q (q (q (w 0x17442e7850711d5 0x3204288414181a6 0x130c36241478ace 0xdfc3a480770e9e) (w 0xe3c420414f80de 0x71a0a7c14f00fa 0x20440ef41c78986 0x766070873e83a7)) (q (w 0x20a0efc22f0e9d 0x21ba107ccc50292 0x83c11282438946 0x1d0c39e84c1096e) (w 0x1d2452e874b0126 0x1034208855e841f 0xeac6718af4844b 0x115c22085e50742))) (q (q (w 0x20da122c5ed06de 0xa361bf839b1a56 0xaae39d87191009 0xe5a15dca050089) (w 0x38c02242d985f2 0x1cec38c82cd01c7 0x3ae2b780ea85cb 0x1d0a132c2650089)) (q (w 0x189427784db1162 0xc5622983b485cf 0xcc457181e5183d 0x268219dc2c91756) (w 0x112059c0b3015e 0x9fc022417782ee 0xa0e141804484ff 0x1120c1c1830089)))) (q (q (q (w 0xa040224287850e 0xb8e17180448503 0x112142c2850089 0x202c022427d84fa) (w 0x39e13780e6867b 0x11206fc0df0089 0x37402240d981b2 0x396072804481bb)) (q (w 0x1121cac5f10089 0x5f4022439b8bde 0x986130804482fb 0x112131c2630089) (w 0x5fc02242e185c2 0x61e0c3804482ff 0x1120c6c26f0319 0x235402243b3913a))) (q (q (w 0xffe47180448783 0x11225bc9ad0089 0x262402244c19236 0x13de3d9804489db) (w 0x11227cc6fd0089 0x270c0224507953e 0x157e58580448a77 0x112044c0890089)) (q (w 0x2c7c02245678ca6 0x236137808c8af3 0x1122f7caa70089 0x282402245f1958e) (w 0x1bf64f180448ca7 0x30921cec39d0089 0x31d4022470184de 0x1d8e13788ce8e7f)))))))) (q (q (q (q (q (q (q (w 0x30b23b2cc430089 0x1c74022479d84de 0x1e865fc80448e3b 0x1123d7c8690089) (w 0x21cc02247b39532 0x202e65c8044900f 0x112271c4e30089 0x5740224811931a)) (q (w 0x204e6bc804482bb 0x11240bc26f1a25 0x1c8c022445d88ba 0x7e60fc80448e47) (w 0x11240dc8750089 0xde4022442f885e 0x45e137811686f3 0x1122cbc5970089))) (q (q (w 0x864022481f9216 0x180e30180448433 0x112137c26f0a25 0xa5c022451395f2) (w 0x6960d28044852f 0x112281c5030089 0xcd4022459f8b3e 0xef61de8044866b)) (q (w 0x11229ac5350089 0x153c02245278a4e 0x1163fe80448a9f 0xb6016802b11cd) (w 0x8523fec8e50ee9 0xf941b6421589fe 0x160456443e582a6 0x319c031482589fa)))) (q (q (q (w 0x17d42b28bcd0932 0x1344264831280c7 0x153425480628627 0x1efc5988774905f) (w 0x13dc22780ec9067 0x13435d86030242 0x18340f581970092 0x19d4454886f0cbe)) (q (w 0xcf43ec8b270992 0x12a41b680910f5e 0xfc42e8825b0956 0x203414782930422) (w 0x1dd43cf87d50c2a 0x1e8423985f50f7e 0xc3438d83e51066 0x20cc3d084730eea))) (q (q (w 0x1dd407d871b07ca 0x326c13d404d8e86 0x301c3a1409181aa 0x1efc255836d009a) (w 0x354016890c81db 0xba43a140d58f7e 0x1c6c3ec862b032f 0x12ac1b6804d07ca)) (q (w 0x3cc45c41eb8f7e 0x7ac2c3814485d3 0x1e7c3ea82e883d7 0x11cc0f580d50f7e) (w 0x1efc069811f01da 0x3b638e874281ab 0x1d944ca86030a75 0x22e434688250fa6))))) (q (q (q (q (w 0x1f441de8565179a 0x12ac1b687a501da 0x9842d6879f0faa 0x12dc23985f507ca) (w 0x7ae3df804d01aa 0x20943e982190665 0x17d45e688b90d1a 0x15942a6879f0faa)) (q (w 0x8663df804d01aa 0xdb410c823b08e5 0x16b43df871b13e6 0x7ac07883e5009a) (w 0xdb43d280ec8433 0x3c410c87d113e6 0x1343df80d503d6 0x12ac0cb836c81ab))) (q (q (w 0x13406a87d90c56 0x13638d87bf07ca 0x263c450821f1025 0x2ccc03280c1072a) (w 0x18ac38d8123023e 0x54c37680fb0492 0x1443ba87d9009a 0xf5408487d081ab)) (q (w 0x140c26884c904b6 0x2dbc136880f1442 0x81418d821d0fb6 0xd2c17782bd078e) (w 0x1c6c3ea80d50692 0x1443ba862b0f3e 0x3563a187d90492 0x15343e988ab0fa1)))) (q (q (q (w 0x3022076c5ad0a96 0x16d424082a7145a 0x2124429826d179a 0x1a92084c5f508a6) (w 0x121a0cbc4c909a2 0xd8449b41eb882a 0x816109859310de 0x2b0a10cc99b0b4d)) (q (w 0xb84142421d859a 0x17945b5423b84c6 0xeac02d86fd103e 0x12d202dc1f90742) (w 0x10f450342a78586 0x9bc01a835885d3 0x2d5c22086dd0742 0xabc5be836f0f2a))) (q (q (w 0xcf63b487908667 0xec1b0c0db0771 0x158c24d83e10dca 0xd821dec70b04da) (w 0x63c4d94361969e 0xc1c2b782a3077a 0x152440680b905de 0xdfc1c787990f22)) (q (w 0x1c5405780b30962 0xb5c09683b9178a 0x1e1438583610dca 0xf2c5428b7f0f1e) (w 0xda43918867083e 0x2ce21e884f0bba 0x1594151824d0fd1 0x277440680b905de)))))) (q (q (q (q (q (w 0x1c8c5bf8051016e 0x10f442785dd06d2 0x2f1425880af002a 0x564338715071e) (w 0x1fc43fc8ca5053d 0x251c2ee8b7f002a 0x2bc21e884f0bae 0x219c38a838f06fe)) (q (w 0x16042b28108802b 0x1bcc37d80510a92 0xe3c00a86e70de2 0xfc5bf88830e2a) (w 0x251c43384630512 0x5621e884f0bae 0x42433e85810de5 0x11642b28035027e))) (q (q (w 0xdc437386f11992 0x1442d6830b169e 0x2dc4a386fa816f 0xc2c5a78b2d0bae) (w 0x2a145bf833500a2 0x118c144803f087a 0x1fc45628880816f 0x17bc2eb82d7128e)) (q (w 0x2dfc028830b165a 0x4fe05b843d150a 0x9365ea893f03d5 0x1fa45738197164d) (w 0x2e42b285690f4e 0xc2c12685ef071e 0x112c27480510b5a 0xfc21e8a8516fe)))) (q (q (q (w 0x4fc05b84630512 0x8400a818a816f 0x32941514015816e 0x1fc43fc832b05de) (w 0xe3c05982cd17fe 0x62c13484db06fe 0x11745e28943021e 0x2de00a8b7f0042)) (q (w 0x2a1466d812d0d71 0x139a096c43d016e 0x1ad401d83e10ac6 0xda439182cd0182) (w 0x2c4c391403b887a 0x2cc096803b06d2 0x2dc20f8867002a 0x13ca01dc43d150a))) (q (q (w 0x10ac0da81570c5e 0xd409783ab0852 0x175c22c84d50922 0x2d3c59683710032) (w 0x5421e8c6d002e 0x35a201ac03b016e 0x20343dc84b105d6 0x1ae466d86b50602)) (q (w 0x10f454280350d5a 0x28200ac0b7002a 0x2afc01accab0b5a 0x10f4636803b002a) (w 0x1fe4315833c802b 0x1dec26a8cdb1076 0xd9201dc015157e 0x27ec576817107a2))))) (q (q (q (q (w 0x1fe431483868167 0x1a140598791061a 0x20fc600820d0cd6 0x1fdc2b284610522) (w 0x3c412a803b13ba 0x142c49f80390ca6 0x1fa43f9843d0896 0x1dec26a872716fe)) (q (w 0x31b201dc015157e 0x215c48b40b3887a 0x543bd8d5901e2 0x2de21e83690e46) (w 0x1bcc3d682d30f21 0x336c3d483610c52 0x30405b87f907d6 0xda4433884f0e46))) (q (q (w 0x1c9c00a877b087a 0x2cc01d8034816f 0x1ae201dc0b7006b 0x93405783a300ae) (w 0xec0d88a63071e 0xd420f836910ce 0xe4455a8b08806b 0x2ce05781128077)) (q (w 0xda401d8867002a 0x2f437d40b7883e 0x14944ee86c50f06 0x200c4078780825b) (w 0x11e4258837f025a 0xd8405b8423122e 0xd400a8b7f0562 0xec43380c10e46)))) (q (q (q (w 0x2de20f8369087a 0x4b64078b470df5 0x1db42b1862b0b79 0x1e0c37187bd0172) (w 0x1ad2096c525025a 0x2d3c06d86bd10ae 0xda401d8867002a 0x4be05b8cdb083e)) (q (w 0x1c8c1db80150259 0xda421e80b719b6 0x245a01ac035083e 0xd406d812f0226) (w 0x107c1b4803b002a 0x2cc48b403590ce 0x219c01d80350962 0xd600a841f06d2))) (q (q (w 0x44c020810508f1 0x5421e8c6d0a16 0x1040114015806a 0x5401a80af1062) (w 0xe405a84908077 0x31b400a802309aa 0xd401d845b0bae 0x17d43c34015887a)) (q (w 0x18ac1248b1c806b 0xee02187968073 0x1efa020cc6d0141 0x137c30d40b392ba) (w 0x1f1c16c40b78bfe 0x1a5a096c79b020b 0x33c097c63b0946 0x4940328a94827f))))))) (q (q (q (q (q (q (w 0x109400a878901a6 0x65e26c84d5141e 0xbbc18684e30ed9 0x1e640cb8a690363) (w 0x16945d0419789b6 0x1e3a126cd41036b 0x6c43b68063176a 0x2124406857f061a)) (q (w 0x1e5c12687930f0a 0x135450783cb032e 0x12c426d879909b2 0x65e39d80150f12) (w 0xe3c23a85e51085 0x6c60cb852508c6 0x9361b585730a31 0xb4e12486271491))) (q (q (w 0x1f3a19aca5710dd 0xcf6225849f009a 0x2e7211ec6270479 0x1074043407180e2) (w 0x5dc5f74087876e 0x189c14a8b690686 0x3140c443658492 0x23ac28888651856)) (q (w 0x62612a84fd0a92 0x2b2456883ef0139 0x190c33986910466 0x1b4435d80a50c82) (w 0x194039807500da 0x5b40b781710376 0x6440c983650312 0x13f40b08837031e)))) (q (q (q (w 0x1dd43cf871b0a92 0x16742bf878b0492 0x2763ec85950fa6 0x304540843f16d5) (w 0x127c08f87bf12c2 0x1bb40a980fb0f9e 0x4d41e383471102 0x1dd412a87d90c4e)) (q (w 0xca421a81e082e3 0x167404e87d102e2 0x92438d859b0b2a 0x297a04ec7d90f16) (w 0x189c5f7884d0f4a 0x9f406087fc82e3 0x1f3c0b8817705c6 0x17120b8c7d901aa))) (q (q (w 0x4d431084b11772 0x3543e7817104aa 0x1e2c3138249013a 0x2763a187750fb2) (w 0x4d638d894914bd 0x4d42ce82ed1721 0xc643e7874305a6 0x1e2c313809d00a2)) (q (w 0x1734306409d8fb2 0x2b7c377413584ee 0x110467180e682e3 0x17b422b84590bca) (w 0x2e0400f40e786de 0x2341ad824d00da 0x6cc15285e5087e 0xdbc2f68d8908ae))))) (q (q (q (q (w 0x105c1c6408d81ce 0xd6c39140e7803e 0xdbc04681f91b12 0x39c2108d428313) (w 0x234408836f0312 0xdbc046872281cf 0x109a046c0e7087e 0xa8a073c441087e)) (q (w 0x6261d2805900ae 0x17aa02fc05f00c1 0x17c0c4406184ca 0x62606e828280bf) (w 0xa820d9c88b0c39 0xcdc14341f986f2 0x17bc06e86b88467 0xcaa126c08d0292))) (q (q (w 0x1f439d41d383a6 0x545ba874285a7 0x257403782aa8653 0xd1e49382d28557) (w 0x26ac26e83658ea2 0xde600a8743083a 0x27c043803d0505 0x13c201ec261083a)) (q (w 0xf620e803d0802 0x824437815b03bd 0x2e6452e84ad0ea2 0x55439d8927124a) (w 0xe540328739007a 0x131c5eb8b8d0556 0x1b7c1f1873d0e96 0x543a1832906f2)))) (q (q (q (w 0x21e3128b62807b 0xd7c61c836f0e8d 0xb9413e845902da 0x1cec5618921057a) (w 0x1d440ad874f1a02 0x1b0c03e873b0d02 0xf600a8743007a 0x543a1815b06c9)) (q (w 0x2bbc1018244813f 0xf601e809f03bf 0x27e00a83470e85 0x304443380c105cd) (w 0x1d4421486a309ae 0xe5204fc03d013e 0xd7c3a3845b15da 0x219c22c8b5701ce))) (q (q (w 0x77c5ba807d0e76 0x1d0c01e809f0e9e 0x12e403c403d802a 0x1e601e87450e96) (w 0x357c091804f0c85 0x12541da80fd08da 0x1cf43a5898b0946 0x12f403c803d0e8a)) (q (w 0x1d4203cc03d0e8a 0x129c3a2407d838e 0x297439d409f807a 0x294045874683bf) (w 0x76434e8d5f16d6 0x245c5b9874901e2 0x1cf43a58a8f169e 0x29603c8743087a)))))) (q (q (q (q (q (w 0x103411484090469 0x12c424a84eb0946 0x18fc336866f014a 0xcc4104833b03be) (w 0xb3404f86df165e 0x1cf43a5806f0e76 0xcd204fc03d0e8a 0x128c24a81e914b6)) (q (w 0xb3457182ff0662 0x27c16980a58bea 0x1d2c39e803d0e8a 0x76626187ec813f) (w 0x27c03c82bb0e85 0x1e425386de80f3 0x1d3a01ec03d0e8a 0x2ecc39d8ae700ee))) (q (q (w 0x20e01e808280f3 0x1b7a04fc4db1a29 0x77e01e87410956 0x33043898c731821) (w 0x9f204fc525013e 0x7a634e855f030e 0xb6439c8bc5156e 0x34045618921057a)) (q (w 0x1cf43a581f50d86 0x1d3c0ef84db0e76 0x20c3a2809f0c4a 0x7d603c875100de) (w 0x13c2101c2d90e71 0x2b0c361815109b6 0x18943a781df0e76 0x2b0c361842b013e)))) (q (q (q (w 0x27c312874f0e76 0x73c5e281e8813f 0xaf4166820302a3 0x1cec39e874b013e) (w 0x7d404fc1df09b6 0x1d1403c875100de 0xc3a140798106 0x20c3a28079039f)) (q (w 0x50a03cc03d0e82 0x2e8203dc07b01be 0x1d120a1c06f1112 0x1d0c00181e9893e) (w 0xf43a0814303eb 0xf40fa87408287 0x6a41b5818a83eb 0x1b6c34a83a10d3a))) (q (q (w 0x1bfc55f80e903d6 0x6a20c5c38f09fe 0x10c20d4c01b1286 0xfec6a280370e5a) (w 0xdcc55683a70832 0x1c0c6818694848b 0x13fc0d482450d3a 0x6a60c5838f1742)) (q (w 0x91603c874903ea 0x17fc506897d14c1 0x9140e3875109be 0xd041c7818b0e8a) (w 0x1d240a1873b03ea 0x1e639e874b00f2 0xe3c258844308e9 0x1bda0a1c0790352))))) (q (q (q (q (w 0x5b4473418b81a6 0x34c28c851b06be 0x29b419c8ca28353 0x1dc39d8a5b09a2) (w 0x1b5c361873d0e96 0x1b7c24f87450962 0x7d601e87410956 0x241a122c4d100f1)) (q (w 0x2c9c2b5824518be 0x7d43a785810212 0x1d0403c873d0e96 0x17d40a18749007a) (w 0x132426883b483eb 0x17243458ac8848b 0xaae5388615039a 0x1ce215cc2b90e75))) (q (q (w 0xed41e58151072e 0xaf41538719059a 0x1ee439d873d0e96 0xc043a282b90b1a) (w 0x12c426184c909a2 0x1cec0a1874900f2 0x18c20a8c1f50232 0xdc1d383ab07ae)) (q (w 0x110c2f285db0a3e 0x2eda01bc6ff06e6 0x35940918d5f045a 0x3c417c8a01065e) (w 0xe4455b847b0e72 0x111401b835b0092 0x1d0439e86ff0e96 0x1cec03c84b1007a)))) (q (q (q (w 0x80a01bc15100de 0x1cec39e874b178a 0x27c10787448093 0xaf404086c315ae) (w 0x61c13e80471836 0x1b7c06080d300ca 0x1e44f9811f0246 0x544037873b0ea2)) (q (w 0x50c3a4803d0e82 0xdcc23a837f01e2 0x1bc23b80490d3a 0x1e4258803716e6) (w 0xc326403782a2 0x1d0401b874300f2 0x2eb45664037807a 0x912023c5810b96))) (q (q (w 0x12a41958617054e 0x17d445388530416 0x1cf43a580498602 0x1dc39d803d0e82) (w 0x189427740778ea2 0x1d14214807709b6 0x8142da40778106 0xcbc19c8499190a)) (q (w 0x34042b28aef14ba 0x1cf43a586d70d86 0xdc3a3803d0e82 0x1bc39d80770e9e) (w 0x19d2037c4db0c1e 0x192427585b307e2 0x34d4249806b044a 0x127408f81250096))))))))) (q (q (q (q (q (q (q (q (w 0x1d0403781e880f3 0x1cf403e806f807a 0x1604386407d8e96 0x17f4110408189fa) (w 0x13ac3098619080e 0x1274249873d0e96 0x1d0401b8747028e 0x1bc3a884c3007a)) (q (w 0x1d3c03e873b0232 0x1bc58b408380ee 0x143c2278078813f 0x27c46684eb0b5e) (w 0x1d1c39e874b0106 0x46403b874f006e 0x1f439d803d0e82 0x8cc29b87388107))) (q (q (w 0x3dc03c807b01a2 0x185c36185af05de 0x1e942e888cd09d6 0x172452b86970282) (w 0x15140c7849d0926 0x20c27d814f0afe 0x1cec08c80810e92 0x1d3c037875100fa)) (q (w 0xdc3a3846300ee 0x1d2c39e803d0e82 0x1724537806f162e 0x1e603787510106) (w 0xbbc11980df0a75 0x12c4407880d0e72 0x1d2455f81eb09e2 0x18c08482bd0b02)))) (q (q (q (w 0x4642b284a91452 0x1d0439e874b02a6 0x1d3c01b8747007a 0x1d14037875100ee) (w 0x3404453403780f2 0x1e43a28bff0dae 0x1dc3a780370e76 0x145a01bc06f0ea2)) (q (w 0x264198406383de 0x1d0401b81ce80df 0xf43a081e9007a 0xc941a1403783be) (w 0x1de11b8036807b 0xda03cc3031055 0x132c1f9407b8be2 0xda03ec3e70b16))) (q (q (w 0x1c7401b408182f6 0x2660d080368107 0x27e26d89a5006d 0x3de07a80ff0c69) (w 0x1dca08cc18f11f5 0x240c3b94143893e 0x1dcc0018774829f 0xe3c46b41518eee)) (q (w 0xa9c5168a7c82f7 0x125434983b503a6 0x2f020c3c5f50946 0x5f401b41a18326) (w 0x7060e0803682fb 0xda0bbc177006d 0x5fc01b41a38346 0x17642f3828082ff))))) (q (q (q (q (w 0x6de0db8036839f 0x1f020cec19d006d 0x5dc5f741d38c02 0x7a639f803683bf) (w 0xda0f7c54b0261 0x228401b41bd837a 0x356c2ef8a8883eb 0xf645df820389c2)) (q (w 0x1c7c4d789c704e6 0xdc2ca8627016e 0xecc0328d18840b 0x118418c877717de) (w 0x1f3c08582ef006e 0x81610283190eee 0x24a42018129177d 0x18742ff871f135e))) (q (q (w 0x4a63138595040a 0x14fc1bf818f1211 0x1d4a102c1030a7a 0xbbc501829306fe) (w 0x165408182051506 0x187460e8928840b 0x3d407f8bb68417 0x1daa107c11f024a)) (q (w 0x29da110c76d1372 0x2e5c01b422587e2 0x67c01b422d84c2 0x15b41e88606833f) (w 0x1fc449b87f8846f 0x4140a842459006 0x103456c4105800e 0x9ce164885510de)))) (q (q (q (w 0xa4e26a84d90791 0x136c15cc0490d69 0xae2169c34d0d36 0x1c2c169883b0c4a) (w 0xf6c1a6869b0072 0x1ae400a86a706fa 0xd215cc03706ae 0x1b0418080358672)) (q (w 0x12a401286d714b6 0x13bc315870b0956 0xdac14981d70d6a 0x10a437486a70572) (w 0xd3435c8d7f002a 0xe2012c46306ae 0x1ae401b808d0afa 0xe61b4835703a2))) (q (q (w 0x1c2c01289270d75 0xf2201cc3570072 0x1ae4351815b09ae 0x1ad20e8c36906ae) (w 0x1a9a01cc1d10072 0x9435d80390006 0xe624f870e804b 0x20f20e8c6a7004a)) (q (w 0x35fc1ab42b99afe 0x59c46f8b6885a7 0x11d2172c3570d72 0x61c14687351b16) (w 0xbac51f8331044e 0x158c1b482e50e16 0x1ba427e8a47006e 0x1a6c35c82b905a6)))))) (q (q (q (q (q (w 0x1c3c1ab835f069a 0x1aec21e86a1004a 0xb9401b402583a2 0x40c1518706830f) (w 0x5a60b3816901e2 0x5a409180650375 0x32d419882ef044e 0x237c0c3870b05d6)) (q (w 0x940e8835702ce 0x36240e84025806e 0x7aa012c357004a 0x141c29a41698852) (w 0x6ee26d8464830f 0x7720e8c5471a4d 0x156408b41dd872a 0x7ae0708376822f))) (q (q (w 0x153a022c39b0089 0xc6c11e428d872a 0xa8e2a98570847b 0x20e20aec02502b9) (w 0x154c53a42d38aaa 0xb9e1a786b685cb 0x139a018c34f0061 0x12ec4a842eb859a)) (q (w 0xc6e2a4873085ff 0x1f20d3c337034d 0x344016407d8702 0x58e27e8162805b) (w 0x984144889f0f69 0x8fe11f8036864b 0xda120c241006d 0x91c01b417982f2)))) (q (q (q (w 0x9261248036848f 0xda125c24b006d 0x8e401b41af835e 0x1d603a80368473) (w 0xda036c06d006d 0x66c01b41998332 0x6060c080368337 0xda039c073006d)) (q (w 0x6fc01b41b98372 0x229c52587b8806f 0xe820dfc2fb01f6 0x5fc28f432982d2) (w 0x2f6c35343358736 0x1ae4012808d0652 0xefc1e283b906b2 0xce604c85408653))) (q (q (w 0xd6c1ac844908f1 0xd6401283a700ca 0xd3e2f6851e868f 0x28a1abc3d313f5) (w 0x28e387802506b6 0x1a6c1a380930d75 0xa6a1b2c70f02ca 0xb7c35642ed85da)) (q (w 0x127c387829308e2 0x59428e857301a6 0xa4e35c80250652 0xae623182b9068d) (w 0x165445a83590a79 0xb7e35a835d0d72 0x62c286860b0ab5 0x17d43b3826c8653))))) (q (q (q (q (w 0x1c3c1a381d70d6a 0xca4288850f093e 0xa4c35082b90282 0x5940b381b883af) (w 0x59635c8249068e 0x1ab20b3c1991291 0x314097416582ca 0x58c51f82cf000a)) (q (w 0x125416f86e909fa 0xae4198832b0412 0x2941b2834f0d42 0xd342748165059a) (w 0x1a9c1ae80250d36 0x5438740a583ae 0x2960eb86a7014a 0x1aec0128b7508b1))) (q (q (w 0x128c066412f814a 0x18ec3218671046a 0x1406780c50136 0x2cbc10482cd092a) (w 0x1aec0018038800b 0x4bc35380a50073 0x185c1778286814b 0x12c426d86b50bea)) (q (w 0x33941ad40cd814a 0x290435e80cd08fa 0x3346728358819b 0x290435e812301e2) (w 0x9415986b8819b 0x1c3a066c0cd00ca 0x4be05280cd02ba 0x257435d40398072)))) (q (q (q (w 0x7741ac415d825e 0x57435e81ab0672 0x152437482df02bb 0x1a9c052835d0616) (w 0xc2c0ae41658072 0xe435380a506ba 0xb9c4ce415d85be 0x1dbc015812483af)) (q (w 0xb740534287814a 0x75c00082871856 0x1a4c333865b0cfe 0xe4052869b069a) (w 0x1f411b84fd07ea 0x1aec0b2815d0dd2 0x40c1564001825e 0x1634234880d1316))) (q (q (w 0x10dc2fd84c50baa 0x1a6c2fa83f50002 0x57437484fd014a 0x609786bb02ca) (w 0x29e09784c70d75 0x97441682370c89 0x1ba4053869b0ba6 0x4bc35d810302ba)) (q (w 0x128c01880aa83af 0xe043a6870f1046 0x9434d834d06fe 0x29c35c8039014a) (w 0x75c1488191060a 0x5940ae86e90206 0xc6a0ebc12f0d76 0x11b41f882370d66))))))) (q (q (q (q (q (q (w 0xd3408181d7125a 0x4053830b0d36 0x1aec0b2815d0dd2 0x1d340514001825e) (w 0x1af40d581dd06b2 0x9435c830b0002 0x1a8401c86a7014a 0x941ae80a5066a)) (q (w 0x48401582788003 0x174c49c4025819e 0x11441e883668147 0x5ac0bc81bc814f) (w 0x5e461a412180e6 0x7820aec1bd0536 0xda0b2c2410472 0xdcc63841798132))) (q (q (w 0x2644bb41d78302 0x20b4295890483bb 0x2ca11cc5cf0206 0x179c40a425d8006) (w 0x3c4150829f05de 0x5d213cc0991096 0x36c0004287805e 0x2070c0e10527)) (q (w 0x16941fd8695155a 0xab61c78ba109fe 0x10f4542829308b1 0x1c3c05784588527) (w 0x2be1d3806d00e6 0x122c2f584551ac5 0x140413486310912 0x16a423b870f1612)))) (q (q (q (w 0x1c7c1b883691aba 0x1d7215cc43d150a 0x32f457442cf969e 0x25ca16ec7dd0fca) (w 0x89c0db412b8256 0xe4c0d185428617 0x1eb4060862c869b 0xd6627f8ce2869f)) (q (w 0x5241ac8817108d 0x10f42a58cbd0fbe 0x13c587435d8b5a 0x9c29885330b06) (w 0x3c419b818f0236 0x174412c829d12ee 0x18dc3ef827704a6 0xd743d687770632))) (q (q (w 0x1c7c3d180cb05ae 0x46e2d684630dde 0x1c8a119c3190465 0x10f456e8bbf06d2) (w 0xe44329425985d2 0x96621e871f04b2 0xd7612c811b0f19 0x187c3bb82ef155d)) (q (w 0x2efc26f85ff1416 0xd743f28beb12aa 0xd76174878d04b2 0x2b745848d21015d) (w 0x2dfc3ee40af85d2 0x11e02385d486cb 0x6340f0826702b9 0xdc0de823f00ee))))) (q (q (q (q (w 0xdac46d415d8132 0x70464e81bc831b 0xa840cc81e086e7 0x99e3da888b04ce) (w 0x9e21bbc2410381 0x8fc01b4379899e 0xb161628cee86fb 0x314a13aca3704e9)) (q (w 0x85c0dc43878132 0x5bc288438d8536 0x2343f243978ade 0xe963ef885f0a96) (w 0x2b3c16a86ab036d 0x48c18180c500ca 0x9240c7820d11ca 0x1e8c2308905004a))) (q (q (w 0x1f7c07d82550fc2 0x9241a143ab8252 0x4de09b88e48767 0x9241a18bef02ee) (w 0xc641d943ab8756 0xede59887888767 0x216402b85751575 0x21dc00f84df141a)) (q (w 0x4e2dd801b0026 0x6e036819f03e9 0x6e21dcc5950699 0x66417643bd82ee) (w 0x67463d42ed8b3a 0x15d412085c6877f 0x20dc2df831a878b 0x230c029431b82be)))) (q (q (q (w 0xf1e2ca8053890a 0x2821e4c1550b41 0x35821e9c59107be 0x9a44a3811504de) (w 0x77428a82a10bc6 0x9be18c82b10132 0x24f21eacb470de5 0x6400043d782a6)) (q (w 0x106c00cc023003e 0xdec12484031252 0x15dc2e1401f8b2a 0x740524023884a) (w 0x6da1ecc021002e 0x135c00c43df89ea 0xf864b284f309ba 0x18841c785e30431))) (q (q (w 0x136c18c8c95128e 0x4c0d681b88433 0x136c42c824f03fa 0x2c6458e83d90016) (w 0x10a412485c50b3a 0x7dc0fe81c08027 0x7de0be8282835b 0x1e220fec25f0f11)) (q (w 0x4c43ba424f9ad6 0x2c541da43e58ee6 0xb621f7cb3707d7 0xfee14483f3800e) (w 0x1542200ccf509c9 0x3ac19844158906 0x1c42c28756882f 0xcec19582f116f6)))))) (q (q (q (q (q (w 0x1bba038ca9b059a 0xe34255819907fe 0x98438f817f0106 0x8b4301807a8833) (w 0x107645987c28837 0x33220fc4ab0dc5 0x3360108017003a 0x9f2210c7f307f5)) (q (w 0x2fbc1a24423830e 0x54c3d2834b047e 0x182c6b943458c52 0x2b621a5c4950946) (w 0xfac1984407880e 0x308417e82f304e6 0x2c9424e84070d26 0x29b433542738926))) (q (q (w 0x3e40168641176e 0x97c500812519ea 0x9cc3ce83eb867e 0x9ce231803f164a) (w 0x49434b802d01e5 0x7f42498407093a 0x1e5c0fec0d3164a 0x9ce231803f04e6)) (q (w 0x12c35789d1176d 0x47c67a8a01005a 0x1f943808b25024a 0x118c01f82730f1a) (w 0x2edc536866884e7 0xb450080f901e6 0xca40f686b0884f 0xbac048855b04f6)))) (q (q (q (w 0x127c3c68701059a 0x109a139c2730b5a 0x34c67a833f164a 0xca60698125023e) (w 0xec42aa8ac90fe5 0x1a440a0832f16f6 0x190c3208cb3044e 0x12c07a86570382)) (q (w 0x33d407b816d00ca 0x1c4446c8125023e 0x1c12a846301a6 0x1fcc5bd433f8512) (w 0x32cc1138549065e 0x19432b86410382 0x3dc0b680ff01ea 0x236412f8cf5024a))) (q (q (w 0x95419f80d30e22 0x6da07ac289000e 0x3d41db40f7831e 0x1c3aa811e81eb) (w 0x3d413940ff8512 0x118c01f832881eb 0x7b42868c2684e7 0x24413d88930952)) (q (w 0x24606982cd05d6 0x1c920f6cb3504e5 0x9c31c865f1826 0x1db455b8bc5068e) (w 0x10cc472878507b2 0x3c44c889a106fe 0x49408f8a0100ce 0x12ac37286d70d92))))) (q (q (q (q (w 0x1e4406984db1a7a 0x3d426d81ed0d46 0x7b642e86ce81eb 0x47c01580f900d5) (w 0x9d2139c12504f6 0x48c0ba895f009e 0x33c32080f30116 0x19643308273018a)) (q (w 0xbcc488866b0c96 0x1b345b6408b8412 0x22a139c02b070a 0x248419d82759586) (w 0x1f1c19fc2cd165e 0x1f143e5854b0f36 0x1dc21d8c0f50f12 0xcc43d682f1045e))) (q (q (w 0x1c4462282550656 0x19a406280fe876f 0xedc16482bf159e 0xec412a8c450e22) (w 0x1e243cd87c70f96 0x1e2207fc0f50f8a 0xac07943b1859a 0xb1413d811f0cd2)) (q (w 0x134c31d402b824a 0x244404586af04f7 0xac06280cf076f 0x2cbc490833b0412) (w 0xae3e3879b059a 0xec413b80c500e1 0x1f1c01582550e22 0xbaa015c7890f36)))) (q (q (q (w 0xd5a038c2c50546 0x2444151865902ea 0x1c4067833b14ba 0xcc419582090946) (w 0x1f1c038c2cd0676 0xac2a485ad0f82 0x3d43e2878901fe 0xac66d80fe8057)) (q (w 0x3d63ea83288057 0x7c407fc49f0f19 0x1dca151c02b0122 0x3141db4329939e) (w 0xcec4908d5f0656 0x1f1c16680fd1162 0xb643e287bf0f36 0xa8c3c4879b0f8e))) (q (q (w 0x19bc11a43578056 0x8a45aa82090812 0xcec4908a5d0656 0x1f1c48784a3092a) (w 0x1efc16687c10f36 0x6bc35442298f12 0x11fc4b08c8f02ca 0x5ac10d808709ae)) (q (w 0x21e2148625078a 0x1f2c3e182290652 0x1efc1ab854b0a92 0xac15187890f8a) (w 0xe145b6402b87b2 0x1dda0b5c4fd02c6 0x198c60c41af8286 0x190c320811f076a)))))))) (q (q (q (q (q (q (w 0x1c1424c8363089e 0x159425484fd02c6 0x4c401f841b0fba 0x280464987a30b5a) (w 0x86e01581af093e 0x86c114c49f0fbd 0x8d624f87e48437 0x3c465181e30649)) (q (w 0x317451141e3823e 0x58c19084a903c6 0xa8e0bb837683c7 0x47c03280f1064a) (w 0x113c4ce4325824a 0x344194c6090cb6 0x1f7427e8163064a 0x6bc24f87a30832))) (q (q (w 0x8a410d802b046a 0x127c3f083fa8437 0x86e07f821b046b 0x86c098849f0f9d) (w 0xd5e3ea83fa8437 0x202c6a585a71505 0xa6c0cc80cd09b6 0x85c0e0437784c2)) (q (w 0x1cc066808306ee 0x182c1e7437782fa 0xb4416182310932 0x1b5c003876b0d8e) (w 0xe21d8c5ad0836 0x136c1168bc506ee 0x1dec1d8841e876f 0xec62d684db076e)))) (q (q (q (w 0x9f454b899b07fd 0x98430181830b3e 0x102636b876a878b 0x94429780550a61) (w 0x12643bf840905a2 0x107c45f84a909fa 0xfc2d6877b0ef2 0x304a02aca250262)) (q (w 0x18e40f1865f0fc6 0x15940b18a0114ba 0x5f41e286f30de2 0x8b45e28347004e) (w 0xec451284ab00aa 0x33426d8131007e 0x8c436a40558b5a 0x8c636b83fb13e2))) (q (q (w 0x12ac11886f507f5 0xac10d84db00aa 0x8c625586e480ab 0x2f141a3817d078a) (w 0x33426d876d045a 0x63c18543b18b5a 0x160c2058bc30b6e 0x194033863b1172)) (q (w 0x3ec5008d5f0246 0x1e4c3c286d70d92 0x113c472430b82fe 0x1b94185878f126e) (w 0x1543c883b10956 0x15610d84db0056 0x2f141a3817d0789 0xb643c0430b845a))))) (q (q (q (q (w 0x1fec25586f90616 0x33426d87970f6e 0xac26d80550d46 0x6641ff40558436) (w 0x9840bf8083071a 0x160c0a3866a819b 0x58c27e81e30c82 0xd8c2b2877f0642)) (q (w 0x3343e88a01126e 0x51e098879f0faa 0x51c0f1c3fb07c9 0x1f540ea84ab06da) (w 0x13f419441478262 0xc943e8816301a2 0x4c43cf81d5010e 0x1f6409887d503c6))) (q (q (w 0x15412787d3028e 0x15601581310436 0x6ba068c49f10bd 0x7401c4147846a) (w 0x70201cc021002e 0xcc4092822700ca 0x1ec15e80c103ab 0x3440f1c17f0106)) (q (w 0x3fc0158055028e 0xb642a587fa81a3 0xedc00388090842 0x15401586a313ba) (w 0x34f20a3c0d109b6 0x154068814719b6 0x21c16c8150828f 0x152c2a487d90fa2)))) (q (q (q (w 0x7c405f87d50f3e 0x51c06884e90006 0x1dca02ac0550072 0x1f1c3c4808785b2) (w 0xb9a068c0550f36 0x128c15b8033147e 0x159427e8705092a 0xac068841b0f86)) (q (w 0x1f143e5854b0f8e 0x1f0430080550f82 0x1b5c0f640d180aa 0x1c5c18587730f96) (w 0x5cc20e414789b6 0x2f14000802706ee 0x2d543b98657045a 0x2494195822f100a))) (q (q (w 0x136c0a386eb056a 0xac3e5854b01a2 0x1543e287c70f12 0xa9c548831a81a3) (w 0x12540758242828f 0xb440a341738662 0xc840b18a3f02e6 0x3343e18a5d09fa)) (q (w 0x1e24307812d0ee6 0x118c3e2879b0f8e 0xac38b80d10b5a 0x21a0a3c60100aa) (w 0x1e6c3e38789019a 0x15243e1802b0e2e 0x180402a87c5028e 0x34466d80550f82)))))) (q (q (q (q (q (w 0x3360668772810f 0x4421c80a917bd 0x58c08188231abe 0x158c582828481a3) (w 0x89c19885b5057a 0x1cbc0c7852d036e 0x304008806514aa 0x5fc4118d5f0246)) (q (w 0x152c18281030736 0x1f2c3cd8717019a 0x2a44c540cd8272 0x22c46af80110872) (w 0x744054c16301fa 0xac09c80cd0f86 0x21c3df879b0f12 0x1543e287cb0a96))) (q (q (w 0x17dc25682e6819b 0x22cc4b4803303a2 0x13f42a587c70e0a 0x85c0db41478f86) (w 0xbdc6b241ed8532 0x40c1828d230386 0x78c0a341c38a96 0x1bac0e18773056a)) (q (w 0x1e2401587cb019a 0x1efc3e2879b0f8e 0x1efa066c055010e 0x3dc52a41c385ea) (w 0x4e411d801102ca 0x30403287330052 0xe6c08f81230c02 0x40c3cd871702fe)))) (q (q (q (w 0xc425280d08023 0x1ccc05584b3147e 0x47c091854909fa 0x1e2400887c31472) (w 0x46081879b0f8e 0x1dcc00881050f11 0xe043fa40118f7e 0x4e407e80a91abe)) (q (w 0x1efc0b185490f36 0x3ac48840a98f86 0xb0431d83310656 0x2a437580c30192) (w 0x13f419281630642 0x440f187c30a92 0x1e6c3e28087019a 0xac02a87890f8e))) (q (q (w 0x1ddc38088e48023 0x124c452402b893e 0x1f3a02ac25f080e 0x2682043c7df03de) (w 0x1d8c3ad85e1174a 0x13426d8bbd02a6 0x4401586290006 0x2a61238c7e8057)) (q (w 0x1274092802d00a9 0x34c1448463007e 0x6a202ac043164a 0xa7466981ad0bba) (w 0x494078806504ce 0x59c01b40ab823e 0x2a612380750152 0xac402a87010155))))) (q (q (w 0x156008802b0632 0x81c13885211431 0x13f42b28705056e 0x127c3ef87010fba) (w 0x180464940ab93ba 0x10c02a80aa8193 0xe2410c40558022 0x4402a8629192a)) (w 0x2b8056 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,15100207189),(2,152464114700288138399919715764014019870726),(3,1491011),(4,139649050722388),(5,9408924972110761697442),(8,140203169317056),(9,5192928280800945807475753027551285),(10,15101255893),(12,14631420108),(13,132504104657031),(15,9445881516150925041857),(17,77380144857960215316136109),(18,29140413759493),(21,77077876473534116495269941),(22,46732801024005),(24,32039855012066195602448405),(26,314467902622544039043173662737),(27,11812520072),(28,1335381),(29,16107044928),(30,77380624270623806024188077),(31,7181353014),(32,8855450585157940691148),(33,16107708528),(34,1031430429486719028),(35,532352604789000800607461457970),(36,572015432497119297),(38,1013427578131193942),(40,123708011634800),(41,5192928283823850755915923607650466),(45,72543998745044592450879540),(46,1040451373978804359),(47,7674728344656025108615),(48,9224471039422762213428),(49,468429891147636781),(54,1122439),(55,364827307971584009),(56,4132548109053532315701),(57,1122437),(58,1187977),(59,12953460911),(60,47832715681845),(61,125906363514932),(62,69825901289551),(63,14966071376),(64,15369347237),(65,125906699345972),(66,8523374642),(67,8486511197878252994645),(68,8301904114219379490868),(69,1182081070101911382618074608782429706846044176),(70,16175112405),(71,959372835784204340),(72,5704785973),(73,7114334295),(74,1148541614736162970),(76,15503646887),(77,1769950940997263366),(78,1148535560240545856),(79,9408924972110761877666),(80,131956026753228),(81,30226281675577079130800132),(82,80273342496821),(83,11953940566461273767940),(84,7121298996997274181777),(87,9408848402120198111328),(88,127008962683044),(89,963886877013344311),(91,1153061708313092311),(92,69826236555293),(93,129757741752484),(94,30240126771220),(95,1035951623716372582),(99,172882219891450331054649270457350421430318),(100,123159530668117),(106,1013427576855461974),(107,3837386691972967055367),(108,86321663205428),(110,117107988783156),(111,86321663090740),(112,117108525670534),(113,117108525670452),(114,117107988668468),(115,117112150016204),(116,1085494519159070935),(117,468429893160804397),(118,7896165842426088202326),(119,58281029279831),(121,218257487486980),(122,963817604962066485),(127,123158187909184),(130,7896161326730691903553),(131,391859351230799900),(132,38387564232380474408632386),(134,423386197420032007),(136,490925348289355796),(139,12885778485),(140,11207630898),(141,42373686157774010736737660209032069173),(144,1148522920622211205),(147,1098981675117879348),(148,9408924972110694588512),(149,7748474770410060284051),(150,116553870221367),(151,118207298977924),(152,6980034645),(153,69822545502228),(154,59377654865940),(155,103365099315252),(158,1040455223410737285),(159,2150175605558407359383108061380614),(160,55531981676597),(161,116560447152182),(162,8523726871),(163,564564735152001059954631344157),(164,125908511531156),(165,1099010815733571789),(167,954863187030450230),(168,963886880704430134),(173,140203907621071),(174,69823878667337790664015925),(175,56631627399206),(176,60480052568102),(177,6913040391),(178,132503634845858),(180,15101280465),(181,807225765499196308102884999222),(184,1008892084880842760),(185,144297005587189147950666345398975712411694),(186,1315106069726666756),(187,11611185204),(188,127005875372168),(189,1148544913673740498),(190,11074052148),(191,15369281588),(192,15369281669),(193,95118292983860),(194,262463237744553761984366157830),(195,671110017394835484),(196,9002970472558433034292),(197,59929088401444),(198,132506520756360),(202,32038674285319895036256262),(203,8523409194579947683904),(204,12282355879),(205,11745419399),(206,15503581351),(207,12282290311),(208,17614360255192095367082411884791611396),(209,15503515783),(210,127008962437172),(211,72544072541014339292790897),(213,106115153920052),(214,15906218120),(215,123159530881078),(216,8523409190180356620342),(217,77380661420844620061180066),(218,9372026980363983839438),(219,96768164659336),(220,11812520100),(221,1148541615004549206),(222,11141415048),(223,572015431222042679),(224,11812503688),(225,7896161280000642261047),(227,572015433302425665),(230,1769972931565568044),(231,124807187431476),(232,508963389520404559),(233,123159530668116),(234,90164316045332),(235,1080989814583525509),(236,8523620411),(237,16040583295),(238,1148544911525994674),(239,1148524020670701620),(240,102266259734690),(243,9408924951215812640820),(244,869298644213579828),(245,981901830580838533),(246,57733181580107307937882248),(247,62129319895125),(248,1013427578131185728),(250,132504104517768),(251,1098976175546474548),(252,69218124440399974285623348),(253,47832446976007),(254,524944609265784334308493230133),(255,77077913330981370321977396),(256,2069021201088611412086966324445188),(257,9408924972110090723521),(258,9408924972110559502391),(261,77380661420846273019879489),(263,297267813318524932),(266,1099005318040682629),(268,633902377990565716866308251831),(270,62126769479697),(272,8855301946575068201014),(273,76775645023129110087983270),(274,33854018585813373099032620),(276,126458870415445),(278,118209782014004),(280,105563585945664),(281,77077876405968025511034932),(283,6913040461),(284,463925193283657781),(286,1148550409084174511),(287,12953460909),(288,16174686381),(290,9372026979814160187460),(292,16174817457),(293,16174686353),(294,1031442526463115316),(296,279808000370424893023302664236),(300,9408848402120197275700),(302,8301998720046311596087),(303,5704687638),(304,12282388532),(305,12550823988),(306,12013690932),(309,9003029034749436321939),(310,8523710524),(311,631421964108130007029948801077),(313,3635421656706043842045700279838135323577073669),(314,1260136400722607882226091577840274811526717484),(316,1040432127760121943),(317,14647012044196626440196),(318,103365100077108),(319,1098981675118133300),(320,1098981675118002228),(321,1098976176620339252),(323,1315106069726666773),(326,14295277620),(329,7933059326180158840964),(330,869298643609600052),(331,1031441424602669108),(337,132502762094644),(338,134154714062995),(340,33539064520726),(341,21103725760616665366321801553984733228),(342,9372026980363983839378),(343,15369724117),(344,1966243),(345,132506252247176),(347,59380540940324),(348,68917036827769915932336224),(349,118211795460148),(354,3959857172),(355,4685981959761013784605),(357,35737819324445),(359,9408825884122060963997),(361,277332120254960645426268094510),(364,58278545989687),(365,262462633392378466706752110620),(366,8855464099247370567740),(367,1040411787265081470),(368,103916399468596),(369,106115557072948),(370,277331515718263861816842534956),(371,32039855012066195602448388),(372,140202162692303),(373,59377990410260),(374,9445881516148173234351),(383,4685950429614880497685),(393,38387305910391853193617452),(394,1010193228270035552549118525506),(400,468430992873889839),(406,3837386693622905667631),(409,8449622212783994273845),(410,125909249589300),(411,1080982120351064196),(412,127008761233591),(413,4362510381),(414,117660696887381),(415,279806489250102404181783920693),(416,127008962699430),(418,1148541612990898228),(421,2292169807874229000754477482328108),(422,15973802119),(423,64379469327069552522485813),(426,1080933736537448515),(427,117653516066871),(428,127008962683013),(429,950348591616016516),(430,631417127814501663619108569152),(432,7859236302394859102342),(434,1008924528325984352),(435,1459221259950268420),(438,1013427578130890780),(441,1035927980860309638),(442,139652204839009),(444,127005874970711),(445,1148550411634614491),(446,106114483273864),(450,1468220762757849094),(451,127008962560183),(453,140203236540623),(454,6973693516461695598754),(458,16443416628),(459,468429893160837165),(460,1035945575865442438),(461,16443547700),(462,8412422444675662381108),(463,117112015323273),(466,1035951073892573280),(469,633902378027454689318263324727),(471,6510272579),(473,9445881516148374601911),(474,15053020595190753755202),(476,140203907670151),(477,117661972045910),(478,96768634437684),(479,132506655146159),(480,1098981675453677620),(481,18611342091828325807745023915065491460),(483,633902378396466152879324528802),(484,77380661308229888955785268),(486,1148541614736023735),(487,2292179711696996144665214555914284),(489,77380661375804778315612350),(490,1035913683047735349),(491,633893309312767016789217656989),(492,1335349),(494,1220663),(495,7010587003509603074183),(496,140754602959008),(498,963886880704495670),(499,8523489359),(500,103363288014900),(501,3911092585882997661716),(502,33854018585800178959499308),(503,279806488733480985624857550906),(505,100062672199735),(506,572014334059495469),(507,1035927981531652233),(508,1080964527896445060),(509,7114072119),(510,14295793685),(511,851275997957562420),(512,1182079702824743918615802531526479991309238276),(513,9408924972109620846768),(515,7584096335),(518,123314603042287727034376258),(519,954846144130785364),(521,277330608654923736974124138512),(522,6577414194),(523,3837377684774383484973),(527,100066027806774),(529,6936714435726596800540),(535,1148524020133584948),(541,2150158273189152981948456065581074),(547,1098995417603948657),(553,62129789796429),(556,14295793812),(558,14295392308),(560,34088551882774),(563,8080498149338322731155),(569,1144038014773264510),(575,8302016735550037934284),(582,631423172849414610433667858594),(583,62129655554115),(587,1098995421160833093),(599,6308945990),(607,572024229798355023),(608,73751559406502079957729332),(611,745559),(630,124807187562548),(636,7859114711802325475380),(640,15436906723),(642,490947890223923237),(644,1153054009516753069),(649,8449455543861774262324),(650,77077876451004021784985757),(656,8254824468),(657,130857387319462),(659,1085494519158644788),(668,959372834509135924),(683,4764909575),(686,69824827506767),(688,67076987822125),(691,959348643239321652),(700,1031422181739896884),(701,131957301805228),(711,314470623812604946517932359740),(715,9002875899714097807412),(716,9445818460257039810735),(725,134155117174932),(732,83017289097269),(759,118211795263540),(761,8855450585157201887367),(764,14295793686),(768,14228357217),(769,1080950232232017972),(770,486445941139210300),(771,59380540940356),(776,9372026980363782439110),(785,572010484829167636),(790,7858979570274506940476),(792,981902929958592674),(794,1751936540138848260),(795,8523364153083968110728),(797,1787965337157812228),(798,8523276338),(800,1823994134176776196),(801,1842008532686258180),(807,968389930576437382),(808,572010484829003831),(809,7859258840734296490036),(810,5839020087),(812,3252517),(814,3350821),(816,3252519),(818,14646976032994075500562),(820,1783483730447679532),(821,1819512527466643500),(822,1842030525603495980),(826,14499618272979467206722),(827,172883715414947216924963805186948201988159),(828,572024230267854903),(833,252559717614778690169397649412),(834,3318085),(836,1148550411433287887),(839,3318087),(841,14942340130748496445506),(843,14610298737421724516418),(844,15053052129185513529410),(847,127008492937426),(849,140203907621086),(852,9408681751339047633058),(869,130857387614374),(875,123709957578897),(876,1148552611329007782),(877,123709689479301),(880,9408969986661927780404),(894,7859209280796557885492),(896,1008859098793811989),(898,62129185767492),(900,9408920459713766326470),(904,3691421701),(905,9445881515601102069975),(906,118210788761747),(912,1823994134915096582),(913,117112082825268),(916,963875883843239997),(917,252566065176379990021716885508),(921,47832446869511),(923,9445818458605624852591),(939,17614360195764928077464281604348329988),(940,67073766473773),(943,140202431144086),(944,16949624555410747732601525496583438340),(959,7248289851),(978,106115556941876),(982,32989040254996),(984,869295345343234198),(985,604182446138273791361476362268),(988,8523358268),(996,7181320242),(1003,125351507066948),(1009,508966138500735047),(1014,8523595835),(1024,1148522920622260288),(1027,1098981673708707892),(1028,1080990366620786742),(1029,125909249073204),(1030,8523595838),(1031,8523595831),(1035,702644564997996597),(1036,6510272582),(1037,117110606028852),(1038,46733271162933),(1040,8523620407),(1041,5838921748),(1043,572017629976780822),(1044,51682885394454),(1045,47832917008437),(1046,47834259308599),(1047,38387564214362226198855733),(1059,127008023134358),(1060,8523726942),(1065,8523726910),(1067,14966317111),(1068,9408924967160811716770),(1069,571992890495352854),(1071,1035953273654026336),(1072,134702926586022),(1075,14295867540),(1078,12818325552),(1079,262470492037476332793191841836),(1083,968383332164452484),(1085,572019281996005441),(1087,963856087936049173),(1088,3557179421),(1089,117111746961555),(1093,1148522920622260386),(1099,8892402623948336406704),(1105,125909249728676),(1107,8523358256),(1108,34156176199688194714189870),(1111,32989040255012),(1112,712724),(1119,1080989267109191734),(1120,9408924972108614131874),(1123,1148555905367113890),(1135,108312969494662),(1138,450580),(1139,382843355278901268),(1141,46732801359908),(1142,10847144912743133528070),(1143,8523276326),(1145,3959857188),(1146,17614360195764928077464284904494039061),(1149,3691397158),(1151,1220630),(1152,123709756727431),(1154,30240126844950),(1162,9224471039422963835027),(1163,122060220833942),(1164,67077793030189),(1166,887271255979106364),(1167,14295400517),(1168,4362510384),(1170,4362469405),(1171,8523538497),(1172,1153054011731583152),(1178,572024230469492830),(1179,62129320009796),(1181,5192928283521582371481575832928444),(1184,1026940575633997924),(1185,118210789040275),(1188,869298643609600157),(1193,314470321470415540720478142508),(1194,132505447014536),(1195,1148544913941913775),(1197,572019281996062758),(1198,8523538487),(1199,1324087980348203017),(1200,1153054011127603376),(1205,123708212650120),(1208,1040435979809603759),(1211,1148524020133937318),(1215,8523538494),(1221,6308945939),(1223,1153054011731746992),(1224,1148541614467629206),(1233,9445881521099398504638),(1240,1153045213625196701),(1243,1085494518889906311),(1244,819740898450972726),(1248,132506252222621),(1254,139650191073343),(1255,47833118335029),(1260,1080989267109158966),(1261,1080989269122424916),(1262,131956832239721),(1266,4362526749),(1267,1148550411634647206),(1271,1787965339640979460),(1273,5704491030),(1274,5704704029),(1276,4161200147),(1277,35737685082148),(1278,67625804152854),(1279,9003092097790079803588),(1280,696339),(1283,140202162667727),(1294,968383331761438748),(1295,9371914363979785339006),(1296,4161200178),(1298,125351909720131),(1300,69826572492860),(1301,13960249364),(1302,69827176046639),(1304,3099395315889445421062),(1308,35737819275286),(1309,468430992873758767),(1310,262468980880201814504038776836),(1311,468430992672825423),(1312,450568),(1318,8523702366),(1319,37934560591878),(1320,77380661294713593589498018),(1324,62129320009764),(1325,8523358267),(1326,532539),(1329,127008023158934),(1330,8523620414),(1331,1148550411634393254),(1339,33854018585804027250196524),(1340,13288669265),(1345,1148548762098712766),(1346,118211594346631),(1351,127008492937429),(1353,572019281391935567),(1354,127008023117960),(1357,35737819324452),(1362,8523595823),(1367,4161200181),(1368,8523726903),(1369,77380661420845722727334094),(1372,8523395679379461947524),(1374,122060220211335),(1375,127008694296791),(1377,62126769537041),(1378,62129185456179),(1381,463906499438460975),(1383,17614360195764928077450771906454241284),(1384,468430992672694351),(1386,252559717245803276298761584644),(1393,67077457584181),(1395,69826572509278),(1405,51682885673015),(1407,8523726935),(1417,8523358261),(1420,1153061708514320560),(1424,508966138433806372),(1426,5704802357),(1427,69826572509246),(1429,633898146307475206246034358448),(1430,134154714497157),(1431,4362584117),(1432,5704704053),(1433,3557007382),(1434,4362526773),(1436,8523620432),(1438,69826572509239),(1441,32039153918684608174850087),(1443,3691421725),(1447,14295474309),(1450,1751958533525987372),(1451,15369674900),(1453,47834460635158),(1455,5839020054),(1459,124808865546388),(1461,125908377288852),(1462,88859885128367218314625030),(1463,8523276341),(1465,122060220809351),(1468,549493036112338997),(1471,15369691349),(1473,1098998719897100436),(1476,8523538514),(1478,712712),(1479,30830043577577798159613956),(1482,8523620417),(1484,4362584093),(1489,1122324),(1495,69826371133527),(1496,1148550411634614448),(1499,2435051291319650533380),(1502,1153061707440644256),(1506,122060220588179),(1508,116558701961237),(1509,262472305868963647901279993884),(1510,4686022496006420889679),(1511,32644834507263269157642261),(1515,5838905373),(1518,30830043654138991824912388),(1525,1157565304919687264),(1526,1153054009718079599),(1527,140200686117036),(1531,118209782268051),(1536,7248240693),(1560,77380660763244850986926135),(1561,125908376854675),(1562,869299743725289634),(1564,508963939276062756),(1565,743156067903250500),(1568,139648446742613),(1573,35737819324436),(1575,631422266228760317861628756125),(1576,1013422629388877957),(1577,127008962560166),(1583,69827176570927),(1586,127004733988935),(1587,4686022496006420889647),(1588,88255274419400942188396548),(1589,8523702359),(1590,123709488251087),(1591,127008761110663),(1598,572010484829167671),(1608,9445881521099398504543),(1609,123155772080213),(1616,797199263834374224),(1617,32039670517597262464794668),(1630,1080989269927731296),(1633,9372026980363782176934),(1642,109407246131222),(1643,1144040764491153513),(1648,3557064733),(1653,508963937866588197),(1656,459414994439020564),(1658,35737685041172),(1659,91812912341014),(1663,69825095983126),(1667,116011228913830),(1677,122601385541654),(1682,104465885978647),(1686,69826371108911),(1687,1842008535035191302),(1691,1035953271506542656),(1692,1080990364875956252),(1696,1080989267780247616),(1697,13960249479),(1701,1013428127551381666),(1711,180229),(1722,77379554359468629844836509),(1723,117657878831238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c02ac49f010d 0x132043c02b0022 0xac04380ab8006 0x281c384402b8022) (w 0x202c2f4836b10ee 0x13b4403827f066a 0xe6c0bf82b10f4a 0x33603a81c0810f)) (q (w 0x4401580870191 0x3de3d2813681a3 0x1594288816d1926 0x1f7c3bb87dd09fa) (w 0xac02180d1093e 0x21c69c40d18022 0x152c4ee87df0942 0x44015804301a2))) (q (q (w 0x9f406f80c8810f 0x21c0f4823302fa 0xae008802b0562 0x136c389816909dd) (w 0x4401580878c52 0x4402180550057 0x3260f4808280ab 0x4401580ab00a9)) (q (w 0x23ec20381a08057 0x1044388820e80ab 0x1eb416282d50696 0x95402a40d18a96) (w 0x4de08c81b680ab 0x34406780c500a9 0x1f1c02ac4950946 0x1f1400880430f36)))) (q (q (q (w 0xac3b987c10056 0x9dc692811e81a3 0x1a5c079827a82cf 0x68606780c5080e) (w 0x47c092806901e5 0x128c20386970342 0x1b3c3cd87c7092a 0xac15883190152)) (q (w 0xac3e080110086 0x78e25386ea8353 0xac3e080d10352 0xd2403b8d7481a3) (w 0x114c5e541a982a6 0x83e2968207882a 0x30c411c82910702 0x54c5de87bf0206))) (q (q (w 0x1f1c12a88810dd6 0x10c3e2854b0f36 0x44068862909d2 0x352c10c42178056) (w 0x14545e488b1009a 0x34431482170ee6 0x346008802b0562 0x5b40bf8a590f85)) (q (w 0x34401587c50086 0x3dc30042178022 0xac06887c1042e 0x1f1c07742178022) (w 0x66c14a42198f82 0x5fc1b9827d037a 0x66c09d81468337 0x208c09180c100ca))))) (q (q (q (q (w 0x1bac04387bf0206 0xac43b98217068a 0x4406880430f8a 0x12940c340878056) (w 0x5b4019827d05ce 0x15943828b21092a 0x10bc3e381610b06 0x13f41308977031e)) (q (w 0x137449d41478f86 0xd0c11f88c714a2 0x6640a387c10c52 0x9840f480c912ee) (w 0x1f1406880870632 0x4415880430056 0xbbc2dc875e8057 0x6426f85ff0c3e))) (q (q (w 0x189c1248b1912c2 0x7041fb81b8810f 0x346124823d0193 0xaf4313849f0755) (w 0x4401581af103a 0xaf40698166828f 0x189c0a383190766 0x4a0a3c0110056)) (q (w 0x16b40a380ab00a2 0x51e008802b0c4e 0x152427e8397159d 0xa443e1820d0606) (w 0xa40628087155e 0xac07d8123023e 0x1f143cd87c70022 0x21e0a3877304aa)))) (q (q (q (w 0x1f1404382190f7d 0xf5c3754087828e 0x16744158b4705de 0x10a400985c50f7e) (w 0x189c1248773010e 0x51c1ec80110056 0x1f044a481e28027 0xc6402883b305da)) (q (w 0x16b41ec81470026 0x4e008802b0c4e 0x9241a181df01a1 0x21e2d681ab0c4e) (w 0x17144c7842d02b1 0x189c0f382950b3a 0xe438b40d18f4a 0x92406880868073))) (q (q (w 0xe4008802b0026 0x1e5c0fe878c8023 0xd6a009c0910f26 0x264436d844500ba) (w 0xae55f838f02f6 0xc01c801101ea 0x4c01581f10026 0x3fa009c0110072)) (q (w 0x90401140878122 0x177c30d81b30376 0x18942ca80990a7e 0x89c436861c8047) (w 0x16542148bb1078e 0x4400980870c4a 0x21c04f81f10072 0x4e00880390026)))))) (q (q (q (q (q (w 0x21e0ee85e70671 0x1ddc12a81190681 0x2de2048c38f010e 0x5043828521089a) (w 0x1ddc38080910fba 0xe3c0218087093e 0xdf2048c0130022 0x168c16f848d00e6)) (q (w 0x179c13485230726 0x77404388611a0e 0x183c0a183190132 0x3d600980110072) (w 0x179c0788cd50671 0xc6404c81dd0542 0x4407a87770f9e 0x1f3a07ac0910026))) (q (q (w 0x3d424f870119e2 0x24600885250122 0x189c05b82030031 0x127c09440b78b2a) (w 0x4c008809101eb 0x46601c802a8123 0x4400980910156 0xa6c09082de8027)) (q (w 0x98404c8bf7045a 0x4c008860f035e 0x1b403982de8123 0x1f8416c878c8243) (w 0x2441448007093e 0x6741ff81ce8123 0x4a62ca8a670a7a 0x6f413e806d1aed)))) (q (q (q (w 0xa6c4458177071a 0x5061308099053e 0x6940a1c3fb0eed 0x1e343e78131197a) (w 0x4c008849f0fc2 0x9ac16f41478122 0x8541df838b03c2 0x149c0bf839b0296)) (q (w 0x52e1dc860f09fe 0x1ddc57d84b10409 0x51c24f87cf0282 0x4c00880390122) (w 0x51e13081dc8123 0x147c1c583db0e11 0x13fc0bf839b0a36 0x24a405b4159871e))) (q (q (w 0x2de12486270b2a 0x3042278c3b04f9 0x12ac37787a511ca 0x1ddc0ac87dd197a) (w 0x51c05b849f0fca 0x56600880130122 0x1140d682650241 0x146c28f83db0af6)) (q (w 0x11627f817f0736 0x127c3e78131197a 0x24400980110c1e 0x4404880f502b2) (w 0x24408c80108123 0x4401c814081eb 0xd5c0a840138026 0x3d40f8801309d2))))) (q (q (q (q (w 0x52a009c0910006 0xac05540f58072 0x4401c80910026 0xbf420381728027) (w 0x276c27d832b05e6 0xe3c1a083390f86 0x1e6c3e380110132 0x1b3a015c0130f96)) (q (w 0xcc45618227019a 0xac3b98a9b02da 0x1e243e587c1059a 0x1594143402b8026) (w 0x19b43bf88f3058a 0x1a6419d822b0cba 0xac3df82cd0662 0x1f043cd87c70f12))) (q (q (w 0x572015c0130f96 0xe409180650682 0x452048c0f10132 0x179c134809118de) (w 0xc6404c81dd0542 0x31434140918022 0x3ec47d8d5f0246 0x33612a88e5155e)) (q (w 0x1dcc3cd80110a4a 0xae009802b0122 0x314482820d0ec1 0x246081882b019e) (w 0x165408ac0990d95 0x33da0a5c0110056 0x89c33481b913de 0xcc419d82f705e2)))) (q (q (q (w 0x312c0b6802f165e 0x1dcc017c2cd1536 0x1f1c05b87890296 0x4401580130f36) (w 0x2a0c0808d1a816f 0xcac19d82ef000a 0x1f0c1bf8921059a 0x1e244f38a670a7e)) (q (w 0x1f1c01c88c10132 0x16542d687c10f36 0x2dc3df80110056 0x4345ee40058026) (w 0x12c406780c5120a 0x81467881031056 0x1efc002877304aa 0x4c3cd8525016e))) (q (q (w 0x464002c0110056 0x174c4fd402b8022 0x13c0db846b02da 0xcc40328bb7044e) (w 0x22c45c68d5f018a 0xb34561879b01fa 0x1efc00880990f96 0xdb205bc0130056)) (q (w 0x25dc0d482531102 0x2dc3c486290632 0x4401c80990056 0x80205bc0050026) (w 0x33c0628905041a 0x1efc4158cf10206 0x149405b87730056 0xae009879b0022))))))) (q (q (q (q (q (q (w 0x1a242ef820b08fd 0x1dcc04c89e70a7e 0x1efc1bd8595139e 0x189400f8789013e) (w 0xe400880050056 0x60c30040058026 0xa6c14f888b066e 0x4401c82610132)) (q (w 0x4b43b9402b800a 0xae00987c10056 0x128c0b680311871 0x276c0e980f7092a) (w 0x101c08f80450f86 0x1f2c3e3860f01f6 0xac3c481470ee6 0x4c3e08011000a))) (q (q (w 0xac04987be8057 0xae00987c70f82 0xcdc0c18b990dd5 0x264130829b05de) (w 0xa7c3c4888b0282 0x98404c81470536 0x4c00280110072 0x4408c802a816f)) (q (w 0xac274810481ef 0x40600980f7016e 0x198c476813b1589 0x1ccc02287210f86) (w 0x1efc0818123023e 0x1e241a286eb01ee 0xac05b87730202 0x44292860f0f96)))) (q (q (q (w 0xae00280130f36 0xee41c781870251 0x27c3e086010272 0xe400880050056) (w 0x5941de40458026 0x26414d831d1116 0x1140e1409f84c2 0x14015809f0ee6)) (q (w 0x4c3e080390022 0xf1c6488828816f 0x42c17c8425051e 0x189407a868908fe) (w 0x1143df80b706f6 0x14015809f0ee6 0x2de00980390022 0x10143e0807f0409))) (q (q (w 0x9243138403003e 0x1143df80b70f12 0x14015809f0ee6 0x1600980390022) (w 0x144a008c499079d 0x268a009c7a50c06 0x10a4312859500a6 0x2b2c200811e803f)) (q (w 0x12541f7402b84aa 0x1e0401f840714ba 0x2841e5800708c6 0xe600282e90e26) (w 0x2841b4843d0e45 0x45c1fd8038808b 0xe631981170286 0xe43b683dd10cd))))) (q (q (q (q (w 0x18cc38980a1008a 0x2cb201cc00505d2 0x245c55983370bae 0x141748633087a) (w 0x1fe5a7829280a7 0x11e4373808b1439 0x1bc2538b2f0662 0x47c09282cd01e2)) (q (w 0x1164060836119ea 0x118c144803f09d6 0x1be1b4843d150a 0x1b92045cb7f13b9) (w 0x22c03784a700fe 0xda402984b10562 0x18cc38980450142 0x14e002803905d2))) (q (q (w 0xe943ef833f0f19 0x11402987a30fca 0xfc17486330e26 0x118c00280390512) (w 0x14e16586ee8073 0x1c443d682bf0055 0x5c00e80008057 0x129c37140178042)) (q (w 0x282010c777003b 0xba416781131106 0x152037c017000a 0x2ccc01083d50dea) (w 0x1bc003804301e2 0x5401c843d16e6 0xd9202ac005122e 0x1ddc37782d7069e)))) (q (q (q (w 0x245c0378055074a 0xe4021843d16e6 0x1bc202ac005002a 0x101c5b582e7126e) (w 0x47c06084950946 0x3c422584a7143a 0xa2401f843d08ea 0x1cc08d802708c6)) (q (w 0x2d3c00a80390086 0x1448b8055066e 0x17fc28080608087 0x17bc022824d10ee) (w 0x2dcc23a8043072a 0x5c002843d05d2 0x1cc0c081c08087 0x1563f08142808b))) (q (q (w 0x1861138065036d 0x10e0028a8f0085 0xb3c43b88830c61 0x1b8a037c017169e) (w 0x1fe25386e5166a 0x1fc3bb80530f19 0x1421e847500de 0xbbc230802080a7)) (q (w 0x18c403785ff0c3e 0x245c284847501e2 0x14c124862710b2 0x5c0028043087a) (w 0x2dcc32984748043 0x140108017087a 0x7141728c008043 0xdc42fc800480a7)))))) (q (q (q (q (q (w 0x2dcc5e280f1014a 0x84002843d122e 0x165c37e847c80ff 0x22e00b8395087a) (w 0x43c00080e503ed 0xe54130822d0116 0x14010807f03fe 0x1400a80170086)) (q (w 0x31407c813e8043 0x28aa021c1250246 0x13ac20284590182 0x137c00c83690962) (w 0x1fe002802109c2 0x1cc1cf8361102d 0x298c1d383a100ba 0x17600b8369071e))) (q (q (w 0xa4c06088e50eed 0x141b4886703d6 0x1fc27084df0032 0x2e8a045c02109b6) (w 0x22c377835d0196 0x6402e8039064e 0x136c03f84e109be 0x5c201cc0050042)) (q (w 0x2bc4aa806f00ca 0x137c00c84db00fe 0xe4002802109c2 0x8426d807f04b2) (w 0x19e401f4021800a 0x71a01cc5590aaa 0xe40e3405d807e 0x254c696886e8073)))) (q (q (q (w 0x1fe1b4801880df 0x2182045c0170a29 0x27e00b8099186a 0x782050c07303ad) (w 0x5c14a40a5802e 0x2de00b84f8815f 0x2ae2065c0170c61 0x5c61a40f5802e)) (q (w 0x3e600b8c4e81ef 0x2a080c0171a95 0x5c199400b802e 0x16e00b805a820b) (w 0x2a2085c01703f1 0x5c06840a9802e 0x43600b83d681a3 0x18da089c01703d9))) (q (q (w 0x5c0ae4119802e 0x4a600b81648237 0x7a2096c0170791 0x5c1c6413f802e) (w 0x8e00b80228283 0x7a0a1c0170d51 0x237c1594017802e 0x7e00080730382)) (q (w 0x25aa09ec38f0279 0xfe20a3c35f00ea 0xc5c03b8971008a 0x26427f8c6f1986) (w 0x486090811a808b 0x52e30781dd04d2 0x4320acc4a30061 0x116a086c62b0b32))))) (q (q (q (q (w 0x26436c853f0bca 0x18a41f0415d8b2a 0x1cc036800082c3 0x59e1dd87ce82cb) (w 0x5c61d08d430731 0x1e420b9c3fd0589 0x2c943cd417b8362 0x14bc5a185308303)) (q (w 0x61e0cc829a8307 0x1e0a04ec09d0fb5 0x1f4a0cdc7750042 0x620cec7f90042) (w 0x84c16941a989aa 0x2124406849507ce 0x6be2618b390946 0x9b20d8c43b0a09))) (q (q (w 0x4320d9c2d50ade 0x43631585c503b6 0x6f62aa8baf0fc1 0x70e3cc80210f15) (w 0x7163e780210fcd 0x74e3f980930fbd 0x14a0ebc25511e9 0x23cc60084950362)) (q (w 0xc3c429405384ae 0x843ff41b18b1a 0x843dd41db8faa 0x44409a41dd8f3e) (w 0x9a43d8411185aa 0x13f41cb41df821e 0x47c025812483c3 0x79e5fb812083c7)))) (q (q (q (w 0x11d41d4844502c9 0xe3c55f8169032e 0x2afc0b48a94832f 0x1fc401087d083d3) (w 0xd64619800083d7 0x1f64010880283db 0x59408c879a83ef 0x1e7c1c78943164a)) (q (w 0x1dca0fcc0070f56 0x2fdc0b241fd870e 0x7f43e1411b8236 0x7fe02287d083fb) (w 0x7b627f8c6f03d9 0x3861dc80e102b9 0x287a07bc0f70535 0x1ce531811900e6))) (q (q (w 0x52c0a189570149 0x28fc0b541198132 0xafc0eb414389fa 0x2b2c14480070592) (w 0xbc40eb415d84aa 0xcc419588af03ca 0xa24003802b02ba 0x23aa015c2551596)) (q (w 0x28e06980a318d2 0x18d434280ad014d 0x34c05186570cb6 0x2db42c583848147) (w 0x197c335868f0306 0xe943e040a7839a 0xb402580a2815b 0x12e069811f024a)))))))) (q (q (q (q (q (q (q (w 0x843f380150f99 0x128c24a886e8147 0x101c62f803f1232 0x7e45b781af03b2) (w 0x6f4049415d8bea 0x576274815d035f 0x6f637d80210dd9 0x79a066c1f90199)) (q (w 0x52a0f2c0990682 0x7943ed800503da 0x6740e180cd0336 0x336253815d037a) (w 0x1ce01080730f99 0xbac24a84070061 0x128c2b2854d0c0a 0x3840f687d903d6))) (q (q (w 0x66c03981670fb6 0x334166849f005e 0x7e40ce81db037a 0xbe0ae84a709d2) (w 0x95467886550121 0x52c04080b080e7 0x143e640818232 0x1ffc1bf80868123)) (q (w 0x74c40c81170efa 0xbc27480730126 0x45c049402f82ba 0x35c3214073864e) (w 0x1d6467585c9081a 0x152c144800704aa 0x7ac046803a810f 0xb54457816f010e)))) (q (q (q (w 0x47c0c881d7018a 0x288418184950e22 0x1c12a80fb11f6 0x21e41081db0512) (w 0x2084043800506e9 0x4cc0338d2e810f 0x1bc02183b50826 0x76424a84a315ce)) (q (w 0x32a021c4c31672 0x6540af40b188ce 0x1bc1a8800d0f4e 0x158c12485c08197) (w 0xb540d9826d0f1e 0xec2bf808d0196 0x128c5738849080a 0x130c59c81d9092a))) (q (q (w 0x12fc043803f0362 0x10a065c02f0bea 0x17d425f80cb0302 0x10e0178087007e) (w 0x4940f1827301e5 0xc6405440cb823e 0x6840a487db0da2 0x5ac0f580cb0182)) (q (w 0x19d434b86630d16 0x152c20384a30d26 0x66c25381bd03ba 0xfc24f8091092a) (w 0x36c05889428153 0x2d3c0978a1f1106 0x27401d80210036 0x66c24f80910152))))) (q (q (q (q (w 0x21c02181bd0386 0x14a00dc02f094e 0x152427e8565147e 0x5b42b180bb03d6) (w 0x23cc60080c50946 0x10e04881dd058a 0x50a029c54b04e9 0x197c02980710a92)) (q (w 0x10c33581cd0d1e 0xac1048b9503ba 0x2cbc08b83310676 0x6c19382cd093e) (w 0x13a40d7401b805e 0x28c45b587d68057 0x14a44c584330182 0x12f41d687c91046))) (q (q (w 0x24140c980931032 0xac04882550206 0x20a40124043893e 0x19ec188814c80a7) (w 0x13ac5db809b012e 0x357c08f83831316 0x12f40e581c90246 0x24c07e8819075e)) (q (w 0xbc00d802b0086 0x1e2a00dc01b00e6 0x1dd2015c7cf01aa 0x204002402f83fe) (w 0x1f7c3c687e70eee 0x1e2402881508087 0x264629811a80e3 0x1e343e78777071e)))) (q (q (q (w 0x159405c40738fbe 0xbe01787d28103 0x543e2838f03f9 0x21c017878a810f) (w 0x14fc2ec8446805f 0x1bb43ba834d0132 0x1dca043c0150fa6 0x21c3e287bf022a)) (q (w 0x153404081090afe 0x16b4307802f0aca 0xbc417804a805f 0x7e400d8b6f00e6) (w 0x2061248896805f 0x21e3c881970f15 0x25e3ba80150ee5 0x25c255810d0dc5))) (q (q (w 0x21c02882490ef6 0xec5b780730852 0x24d2017c01b005e 0x114c48c83550626) (w 0x16b42c0854b164e 0x58c05340738bea 0x1f740b984fd03c2 0x1f04056808d0572)) (q (w 0x1ddc0d887cf0a4a 0x12a41b3409b96de 0x5b40c588e7056e 0x34c032802d0382) (w 0xb143368687024a 0x92404d80d30222 0x1cc01d878d0362 0x1e2c00a87888137)))))) (q (q (q (q (q (w 0x1b8a04bc09700a2 0x10a4028862b1362 0x239c0af8174814f 0xacc1d4835f06fe) (w 0x10a4032802d12be 0x1964330812501a6 0x4440d882c50cd2 0x26c5b7809701a6)) (q (w 0x6c01780730076 0x1bb443f80bc805b 0x28c3ed816102a6 0x6c07d825f038a) (w 0x13413787da805f 0x16b4017819b03ca 0x2caa039c01b038a 0x10a43158015071e))) (q (q (w 0xec04e824901d2 0x6c0e281c300e6 0x159405d81ea80e7 0x338409a816d0ac6) (w 0x22c376887f05ae 0x71405180910fb6 0x60a04dc5ad0036 0x126400882511476)) (q (w 0x152c27e85650952 0x34c08882c50096 0x774017819b0136 0x28c598819a8023) (w 0x674008809d00a2 0xb40e181c500e6 0x2ac40ed40118036 0x460088555007e)))) (q (q (q (w 0x1d6433585570c81 0xc3c52684af00a6 0x174c1a98439060e 0x17d45c4897f099e) (w 0x54c0b0402d81fa 0x12e3c186e3005f 0x6e4152823f013d 0x11437d80090242)) (q (w 0x116048809904de 0x1143fc808b0de5 0xd7c5e740458096 0x159406084590c5a) (w 0x35043c7811f00a7 0x1e443b686e503da 0x10c0018091008a 0x14c3f840458b5a))) (q (q (w 0xc52039c0c116ae 0x1884033857f1a5e 0xf8c26e81230d7e 0xf340b0801902aa) (w 0x1cc18c86290116 0x19e2d680c110ce 0x1cc033808b0de9 0x2442d6804b023e)) (q (w 0x14c5ab878e80cf 0x19c08f80538182 0x152c5af84c717ae 0x19e0f7809101fa) (w 0x17a400089ff00bd 0xdbc22f8c3316ce 0x1bbc2d680a10bda 0xf44018405f8182))))) (q (q (q (q (w 0x17c3ee81d1126e 0x1f840f784c717ae 0x1f9c3bb8319023e 0x7bc04880670f1a) (w 0xb45eb80fd008a 0x11607e81fa8063 0x17e32a8ad519e1 0x14b41c086f5040d)) (q (w 0x18a40b08c3102a6 0x8e42a582550caa 0x152c039805303de 0x83a029c1ef0122) (w 0x24642b589fd0fc6 0x31402987e10eae 0x152c11c81ef1046 0x94184804500be))) (q (q (w 0x1954415807911f6 0x2f5c07e803104aa 0x1440254031805a 0x1db407086e48097) (w 0x1c402587910f32 0xec23180430006 0x5c426b807e8087 0x12c3cc86890d46)) (q (w 0xc0388429011a 0x3e2025c03b08c6 0xc645f58343011a 0x1bbc3bb8249000a) (w 0x1494025878d0fce 0xe5a021c03b0086 0x1bd437881d70a92 0x34dc1cb81d68097)))) (q (q (q (w 0x12c4e087930f1e 0x8e432a8525011a 0x1f72025c0d30122 0x2b40eb808d072e) (w 0x34c048804b0fc2 0x17c41185250472 0x23ec0128309008a 0x95432a882b00f2)) (q (w 0xb4018803b0086 0x6c00880fd17ae 0x13344548ae28023 0x34027846d13fa) (w 0x8ac5aa864700d6 0xa4490833b0656 0x297445880fd098e 0x2b0c1938117171a))) (q (q (w 0x2d7c1e1400d859a 0xb3452e80fd0676 0x3140678327022e 0x364588011001a) (w 0x7aa012cb130021 0x2d5c22c80ed123a 0x94051809110ce 0x3400882cd0036)) (q (w 0x1a8a014c0d30182 0x7dc3ed88670376 0xa458980a30122 0x30400680110036) (w 0x2c4c0e2402981a6 0x34008801b0052 0x18140a386d08053 0xb342b2854d043a))))))) (q (q (q (q (q (q (w 0x4140f5402d802a 0x543ec8011005a 0x34012801b038a 0x5c41b481ba8063) (w 0x23434486a30046 0x60a011c0150852 0x8c01840438ba2 0x543ed82cb0336)) (q (w 0x6c0068025038a 0x1f32018c0110272 0x9401880050956 0x7b401681ea8063) (w 0x1eb40cd80230fb2 0xb600a87db059a 0xbac13b85b10085 0xcac088822b05e6))) (q (q (w 0xb40ce854b0662 0x1eb40cd80230fb2 0x76c16680150fb6 0x141f587cc8047) (w 0x71401881bd0046 0xa401281db03ba 0x3600d8011001a 0x1572008c04d0f15)) (q (w 0x6a200dc4cb1526 0x1d436b818d09b2 0x26dc1b880008047 0x55a012c1650566) (w 0x641f0824b1106 0x2c5d880250d12 0x2e046837b0c4a 0x6d4156844518d9)))) (q (q (q (w 0xa610882d2804b 0x4ac14e81990645 0xb6134844517ee 0x292018c1db07f5) (w 0x5fc0a0404380ee 0x116006808304c2 0x16a025c4ed0a35 0x341b782af02d2)) (q (w 0x23940608282809b 0xe6c45185e7001a 0x622027c00d02fe 0x3429c405384ca) (w 0x340718b6680b7 0x136046804c80bf 0x2794033c2f9020d 0x94c03b813680d7))) (q (q (w 0x30413e8283015e 0x3452088e500ca 0x19e225806680e3 0x14a039c6290259) (w 0x340394053801a 0x1160cf804480e7 0xdbc451805f0039 0x13c3bb800d02fe)) (q (w 0x184092401d809a 0x114000404d924a 0x98414b839b00a6 0x612022c00d02fe) (w 0x19da027c8b114ba 0x12b42fa897f0936 0x76022801c80bf 0xe6c0f981ad0095))))) (q (q (q (q (w 0x116006817f0382 0x12e00286510f99 0x140258c7d06e9 0x1e0c17f86228097) (w 0x1402587730efa 0x1441087cc8097 0x71a030c49f003a 0x12c030819b0efa)) (q (w 0x108a025c01d000e 0x3430084a70f4a 0x6e40e0805900eb 0x3400e817f0492) (w 0x12c24f801d0f12 0x201c1f4800080b3 0x10a03cc00d0f4a 0x1b413181c1008a))) (q (q (w 0xe6c3d2801304fe 0x53c009c00d02fe 0x12c3b680590f02 0x1e2021c01d00c2) (w 0xe6c12481c100da 0x9fa022c00d02fe 0x34141404b801a 0x186006828080b3)) (q (w 0x9f203cc00d05c5 0x34071407f801a 0x23600680dc8117 0xe5204dc00d01c9) (w 0x34130409f801a 0x28e00682e08143 0x2ba052c00d0781 0x341f440a9801a)))) (q (q (q (w 0x2be00684c0815b 0x1992058c00d0dc1 0x3405b40b9801a 0x2ee0068126816f) (w 0x22205ec00d0575 0x342b34089801a 0x32e0068578818b 0x1eca066c00d0739)) (q (w 0x3416d40cf801a 0x356006845c81a7 0x206a06bc00d0e45 0x3421740db801a) (w 0x386006859681bb 0x6aa071c00d0349 0x3404740e5801a 0x36600680d8811f))) (q (q (w 0x1e92076c00d0519 0x3430140f3801a 0x37e00680de81f3 0x5fa082c00d0215) (w 0x340e7410b801a 0x446006817c821b 0x20a08ac00d02ed 0x3403d4083801a)) (q (w 0x34600680d080f7 0x8b208bc00d0545 0x3409f4119801a 0xb0c1688224801b) (w 0x46e2c7880d10a6 0x48602187e107e5 0x743e080451925 0x10c3f281210f1a)))))) (q (q (q (q (q (w 0x214c2aa81be8243 0xd2092c2fb000e 0x76c16c40358952 0x49e003812508c6) (w 0x11ca06fc0df0001 0x48400e8005024a 0x87c0dc4127824e 0x32612480810192)) (q (w 0x3ec2548d5f1479 0x743c489f90f26 0x4ac0c988ee8257 0x118c0e188530b16) (w 0x3240e18791061a 0x118c00380e90852 0xa447740c98216 0x17d430b885307e2))) (q (q (w 0x48409380c88053 0x11cc12e80108193 0x49c064801d000a 0x49c01d40c98242) (w 0xc3ec40c98192 0xc0452e80348243 0x3a4011877b0d8e 0x1e0425586e3000e)) (q (w 0x743b980430eee 0x11420f40238192 0x1dcc3c080230eda 0x182011c01d0192) (w 0x8c0a8403581e6 0x8e02180c9003a 0x32401180050f05 0x4c6494023803a)))) (q (q (q (w 0x1f042d681250f1a 0x1160118043003a 0x1bca064cb3d0045 0x1e443e280130956) (w 0x16b400e81250192 0x8c2d680250046 0x2ca064c0450c1e 0x6fc00840b3803a)) (q (w 0x7405980030faa 0x1160648045000e 0x1e6400984ab0379 0x16b400e80050062) (w 0x7404880450046 0xc3f34031808a 0x2440218031000a 0x11ca018c01d008a))) (q (q (w 0x8ac1554045800a 0x229c18084d1045e 0x107a059c58110f6 0x1dcc01185ad0026) (w 0x1db2009c01d0062 0x1dec40480130166 0x1df401185ad004a 0x1ddc231819b000a)) (q (w 0x54400e80310086 0x4e0188043003a 0x20c15e810b03a9 0x8e009807b0182) (w 0x28406580d90001 0x6e2012c01300f6 0xc612480a90332 0x42c00e87cb0f12))))) (q (q (q (q (w 0x10e01180130106 0x20c00680250462 0x2ce01180130232 0xc43c6849f0085) (w 0x8c009810b0106 0x7c2064c0230076 0x20c085801d0062 0x32405980230026)) (q (w 0x10c05980c90242 0x9411887888063 0x20c00e8119001a 0x412012c0230026) (w 0x1dc0cc81b7081e 0x42c00e87890152 0x8c009807b0106 0x1ee19e878a8087))) (q (q (w 0x38c03d81ef0451 0x9401180310026 0x2ac0f840138086 0x94011801d0026) (w 0x2e404240138086 0x2734532400f801e 0x20843b6401d8c1e 0x1e3200ec01d0047)) (q (w 0x200ec01d00aa 0x9604f80db0176 0x116a018c28900b9 0x10f40188119018a) (w 0x1e6c0e34031813e 0xc6144803f0062 0x10e046809b0001 0x27c04d811100b1)))) (q (q (q (w 0xc6018801c80bb 0xfc018879f038d 0x382018c01d0512 0x174000808d021e) (w 0x1ee04f80a10232 0x7401887c10f9e 0x1e2403d878a8063 0xe200ec01d0062)) (q (w 0x1e32018c055000e 0x72011c0310046 0x1e8c0244031893e 0x8c0188289007e) (w 0x7600e80ff003a 0x4011c11100fd 0x46400680248063 0x26c01140398142))) (q (q (w 0x3e401840238002 0x208405e86e28063 0x2024c4a70072 0x46408a811103be) (w 0x1dcc08c807500ab 0x12600e80491042 0xd604f808b0069 0x29043f2806503e9)) (q (w 0x63c01a86ef058e 0x1e8c31e88ef04a6 0x1d600987dd0fc2 0x1dda011c0db0045) (w 0x1243e0803900ea 0x328401b4049803a 0xde1a681a30afe 0xda03ac49f0091))))))))) (q (q (q (q (q (q (q (w 0x36406f403780da 0x15342a480288107 0x1744254886f07ea 0x13242688a2104b6) (w 0x3ec4138211101e 0x1f74014c8ef061a 0x12400987e10f46 0xb1c072404980ea)) (q (w 0x1fc04186ef010b 0x1ddc08c800d00aa 0x1f743d187e10092 0x126009801d00ea) (w 0x1d602488210f9d 0x1f543e8879f0109 0x21604786ed0026 0x1dd4042833d0f7d))) (q (q (w 0x76024801d00ea 0x6bc00e404992ba 0x1d4493878c80eb 0x3943bb4085803a) (w 0x23604280750092 0x18c2e8885b01a5 0xaa406383d10e0a 0xb1c225810319fe)) (q (w 0x28a45e687e10f46 0x153400e856518ce 0x17d403a87dd011a 0x33c042409b8026) (w 0xb1c377808b0136 0x23404f87e10f46 0x21600980750fba 0x3c45ad8c6510a5)))) (q (q (q (w 0x26414d829f05de 0x2143e0813110be 0x1243bb80a1003a 0xb6200ec01300ea) (w 0x12600987eb0f4e 0xc341248bed104d 0x1243c7862b01f6 0x4c00e87ef0852)) (q (w 0x12c45e2801e8093 0xc04453880d044e 0x1f443bc8119003a 0x4c3f780490026) (w 0x1d4028878e80eb 0x4c00e80490ef2 0x1443bc4075924e 0x7403a878f0092))) (q (q (w 0x8dc43740498026 0xfc4264811b00eb 0x229c429880d145a 0x17d42b08a5b0602) (w 0x10a404040858092 0xf603c803c8103 0xc34429857f0101 0x214c2aa808480f3)) (q (w 0x23617d8289000e 0x214516800f0cd1 0x17d42b088a714ba 0x28c03f400f8092) (w 0x7c00081290222 0x43c016401f8106 0x3a00fc083003e 0xa2042c08d007e))))) (q (q (q (q (w 0xa240038ab10aaa 0xfd403a8a768053 0x132410885d104b6 0x23bc31e855509a2) (w 0xa240038ab1101e 0x1e404340758092 0x12403a8549003a 0x25c00e4075810a)) (q (w 0x7a03cc075010a 0x8c400e81190c1e 0x1d4042876d00f2 0x27cc2bf8144803f) (w 0x1d400e80a70102 0xaa00fc079003e 0x1f54007402b864e 0x1d600f878b00ea))) (q (q (w 0xcbc032822702f1 0xbbc14f80f10246 0x19605080990536 0x13a400f802b00e9) (w 0x234007401f803a 0x7c007c03b0ff6 0x3d455e864e803f 0xb4000402b8d3e)) (q (w 0x249c4ae876c805b 0x249c00f4075803e 0x7c39b8afe80f3 0x92400e862b007a) (w 0xf6009860f00ea 0x133c26387ed00dd 0xd4c5c4406f803e 0x1f41fa806e80eb)))) (q (q (q (w 0x31ac03a84fd046e 0xfb2037c01f0092 0x2bfc25787ed154a 0xfd203ac01f099e) (w 0x1bc5c480750b9e 0x1e42037c049003e 0x152402884cf04f2 0x7c00e803d00de)) (q (w 0x3e00780790092 0x1dca00fc08b00c1 0xb0c16880bd1946 0x9b45e686e30b12) (w 0x276445f82c70212 0x3c2d6803f0ef2 0x49400985f5000e 0x289465186ea807b))) (q (q (w 0xb0c1688bc50062 0x12c42688589057a 0x203442987b91732 0x1ec08c800f0b5a) (w 0x1260098301064e 0x2641c782230535 0x7430789dd0202 0x4c050800f0b5a)) (q (w 0xf4144803f0092 0xf43ba8357007b 0x1efc04f801e8093 0xb0c16887291946) (w 0x9b45e68589057a 0x1e7c193854d0212 0x17d402480a10faa 0xf43e8800f0aca)))))) (q (q (q (q (q (w 0x256c007401f8026 0x176c6288040807b 0x250c0d380bb015a 0x16b400e8abf071e) (w 0x1de2020c0a1001e 0x4c00785811562 0x1df414580468093 0x159427e803d0212)) (q (w 0x1604593854b0092 0xf6003800f0bea 0x7a409e88570055 0x1fa40098779003a) (w 0x1f12023c013007a 0x5600e80150052 0x1c5426c810d0c21 0x7a409e81650056))) (q (q (w 0x3c2d6860f071e 0x543bd4029803a 0x159413682bd0052 0x56007803d008e) (w 0x1fc06684ab0de1 0x3401c80550f86 0x7c3c780130232 0x72014c013002a)) (q (w 0x104379402b82f6 0xac02a807f0106 0x9b415e82890232 0x1604163800f0aca) (w 0x15942a6848f0212 0xfc007801f0052 0x8a00ac0150512 0x16043e98029869a)))) (q (q (q (w 0x9b408482bd0afe 0x1e7c00e80110a9a 0x1f442b2801f0faa 0x46009800f002a) (w 0x25743bc4015924e 0x18a00fc0130022 0xb1c06380d307a2 0x2f3400e800309d2)) (q (w 0x442b285f518ce 0x42015c00f0a9a 0xaa4015403998d6 0x9b400a810319fe) (w 0xae008800f0aca 0xac1f280290ef5 0xe4084857f0b02 0x15942a6826d057a))) (q (q (w 0x44231800f003e 0x6c02f401f800e 0x1e3c3e1808f0de2 0x3c27487a70fd6) (w 0x54008801d0006 0x1b92001c013003e 0x67c08a808b01ee 0x27c012804b00c2)) (q (w 0xde405f401b8142 0xb1c08485810036 0x123c13682bd0072 0x3c00185650a9a) (w 0x54008801d08c6 0x340114003803e 0x4c3f582d8801f 0x4600980070ef2))))) (q (q (q (q (w 0xc0ed83f30335 0x1524098806a802b 0x6c3be80ee8037 0x16ac0ad8018803b) (w 0x1e0c04f878110ce 0x1c1200fc0030116 0x13f4045801f123e 0x7600d801d0eee)) (q (w 0xcb40b180eb009d 0x7437189b9124a 0x4c4048801b0efa 0x4427e80070a92) (w 0x2452008c003002a 0x61a00dc0010162 0x6a00ec0a1063e 0x67c026401b8086))) (q (q (w 0x30404580430df6 0x112c050800900b2 0x6a00fc003013e 0x23fc057401b813e) (w 0x67c14f829b01e2 0x7400dc0b70036 0xc9c04f805d003e 0x4405085250a02)) (q (w 0x287c016401f8026 0x9600181190106 0x1fc33482bd082d 0x9401381110c76) (w 0x6f40418a0114ba 0x4640b183210956 0x335c27e81310fb6 0x143ff87bb0fe2)))) (q (q (q (w 0x1494193801f0122 0x4600980030022 0x28404f805d0035 0x1ffc16c401b803a) (w 0x7600180070f06 0x219c0b285f3088d 0x27c04582a50b56 0x960338004803f)) (q (w 0xa442e9872b1059 0x357c0618733171e 0x9408f81231472 0x1dda012c0070206) (w 0x1400580278126 0x7c013400b8efa 0x1df4002800b0f02 0x8840a386048017))) (q (q (w 0xbbc00b88bf13b2 0x26e4253832b0eee 0x1de43bd800b0dc6 0x540088327004a) (w 0x12005c013003a 0xc28087f90036 0xc9c00880650026 0x15c089400b8016)) (q (w 0x27c029804b0002 0x27c03840118142 0xc00587990012 0x5600187830122) (w 0x27d437d4017893e 0xc00587991382 0xe8c4808168803b 0x7a41c8824506be))))))) (q (q (q (q (q (w 0x1e6407981650062 0x9600180130016 0xadc05a88470ff1 0x36403f816d0112) (w 0x15940798025088a 0x2c3cc87f11006 0x3102012c0130006 0x11400e80250006)) (q (w 0x5c3f380150896 0xf7a00ac0030f06 0x2a40cf8077062e 0x17405280530002) (w 0x1e640488009013e 0xc00a80a10016 0x2422583748013 0x20c62040178006))) (q (q (w 0x46402a800d00fe 0x112c00b87e7008a 0x2c3cc80150012 0x1e4c04940098006) (w 0x2fba00ac00b001b 0x8c1a1806d022e 0x5e124862701a2 0x24010809d002a)) (q (w 0xc005803b0122 0x2c006878a802b 0x30e2006c0090042 0x5b4472840702b2) (w 0x153424a81db00b6 0x76009800303d6 0x66c00e84a70379 0xc00680150122)))) (q (q (q (w 0x4c3f58092803b 0x5b424b8c388047 0xd402d808b0bd2 0x24a012c54d013e) (w 0x8c01284a70dea 0x54048800d003a 0x5944aa400d8006 0x137426b801901aa)) (q (w 0x5c005878d0d46 0x2c004800d0076 0x7a00ac0030122 0x5b403f40178b5a) (w 0x15943168b21057a 0x30409d862c8033 0x5c3728823003b 0x1e2c3b6878f1a82))) (q (q (w 0x34048800b0f1a 0x2401080150b5a 0x1f7200bc0030026 0x4c004802f004a) (w 0x293c09d82dc803f 0x48c08f87330186 0x4c0e281030b5a 0x7c3bb86ef0006)) (q (w 0x2440068015002e 0x160c2d940238006 0x126c25682e715a2 0x13f43038b210066) (w 0xda012c54d0aca 0x40b2839314f2 0x1f4c000c0ed01aa 0x76c0de854d004a))))) (q (q (q (q (w 0x4c001802103d6 0x39c5c180948043 0x12b41da83e31282 0x30c24d88670c86) (w 0x47c03487330182 0x1bc436981030246 0x1c04f87eb0ef2 0x1f8c23740078026)) (q (w 0x35c1738433099a 0x1bca012c35f095a 0x304433801907a6 0x16b4083811f05de) (w 0x66081854d0c52 0x642a6801d023d 0x1cc01080070206 0x159401289368033))) (q (q (w 0x43bd40258936 0x7408e8069004a 0x1df437186c701fa 0x84003854d0032) (w 0x5c00f802300e6 0x2400a800d0122 0x45400840018006 0x26414d829f1002)) (q (w 0x1e050805d0016 0x140400d80dd001d 0x240488001000e 0x12000c0030026) (w 0x480010896 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h46 h58 h59 h60 h62 h64 h76 h79 h92 h100 h108 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4161,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1112 85),(R u101 Z1999 101),(R u121 Z3144 121)⟩,⟨Z291,(R Z1337 u92 92),(R u46 (R u37 Z2278 37) 46),Z3633⟩,⟨(R u12 Z521 12),(R u15 Z1563 15),Z2537,Z3983⟩,⟨Z925,Z1782,Z2811,Z4061⟩⟩,⟨⟨(R u65 Z31 65),(R u85 Z1169 85),(R u100 Z2049 100),(R Z3262 u123 123)⟩,⟨Z404,(R (R Z1392 u92 92) u123 123),(R u46 Z2342 46),Z3703⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1600 u79 79),Z2592,Z4001⟩,⟨Z971,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2849,Z4084⟩⟩,⟨⟨(R u65 Z69 65),Z1221,(R u121 Z2100 121),Z3325⟩,⟨Z459,Z1503,(R u15 Z2391 15),Z3899⟩,⟨(R Z722 u110 110),(R Z1653 u92 92),(R (R Z2644 u116 116) u123 123),(R Z4023 u20 20)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1895 101),(R Z2908 u116 116),Z4115⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1265 121),(R (R Z2169 u108 108) u110 110),Z3501⟩,⟨Z503,Z1532,Z2425,Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),Z1729,(R u101 (R u85 Z2746 85) 101),Z4042⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1957 u110 110),(R u121 Z2940 121),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u21 Z1131 21),Z2020,(R u62 (R u46 Z3168 46) 62)⟩,⟨Z300,Z1341,(R u101 Z2316 101),Z3642⟩,⟨(R u15 Z530 15),(R u15 Z1570 15),Z2553,Z3987⟩,⟨Z930,(R u100 Z1796 100),Z2815,Z4068⟩⟩,⟨⟨(R u1 Z37 1),Z1190,(R u100 Z2054 100),Z3300⟩,⟨(R u1 Z414 1),(R u21 Z1452 21),(R u62 (R u46 Z2346 46) 62),Z3757⟩,⟨(R Z643 u5 5),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2604,Z4006⟩,⟨Z983,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2856,Z4088⟩⟩,⟨⟨Z88,Z1226,Z2112,Z3352⟩,⟨(R u12 Z470 12),Z1511,(R u15 Z2398 15),Z3903⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1657 u92 92),(R u60 Z2649 60),(R Z4027 u20 20)⟩,⟨(R u21 Z1052 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4119⟩⟩,⟨⟨(R u12 Z152 12),(R u121 Z1277 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R Z507 u76 76),Z1543,Z2435,Z3948⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1749 100),(R u62 Z2767 62),Z4046⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R u121 Z2944 121),Z4141⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1142 21),Z2031,Z3231⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2325 u110 110),Z3651⟩,⟨Z558,Z1575,(R (R Z2563 u58 58) u178 178),Z3991⟩,⟨Z954,(R u100 Z1800 100),Z2830,Z4072⟩⟩,⟨⟨(R u1 Z44 1),Z1202,Z2061,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),Z2382,Z3816⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4010⟩,⟨Z1018,(R u37 Z1880 37),Z2863,Z4092⟩⟩,⟨⟨(R u1 Z102 1),Z1232,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3384⟩,⟨(R u12 Z474 12),(R u62 Z1515 62),(R u15 Z2402 15),Z3908⟩,⟨Z818,(R u37 (R u1 Z1672 1) 37),Z2700,(R Z4033 u20 20)⟩,⟨(R u85 Z1061 85),(R u46 (R u37 Z1910 37) 46),(R u57 Z2927 57),Z4125⟩⟩,⟨⟨(R u100 Z180 100),Z1293,Z2211,Z3546⟩,⟨Z512,Z1554,(R (R Z2483 u108 108) u110 110),Z3953⟩,⟨Z903,(R u100 Z1753 100),Z2776,Z4052⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),(R u121 Z2982 121),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1158 85),(R u100 Z2044 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z372,Z1384,(R u62 (R u46 Z2335 46) 62),Z3666⟩,⟨(R (R Z563 u76 76) u79 79),Z1586,(R Z2588 u116 116),Z3997⟩,⟨Z967,Z1817,Z2839,Z4078⟩⟩,⟨⟨(R u65 Z65 65),Z1215,(R u57 Z2080 57),Z3319⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),Z2387,Z3854⟩,⟨Z671,Z1641,Z2632,(R Z4018 u20 20)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),Z4096⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1245 57),(R (R Z2165 u108 108) u110 110),Z3491⟩,⟨Z491,(R u62 Z1520 62),Z2413,Z3917⟩,⟨(R (R Z825 u76 76) u79 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z2932 121),Z4129⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2220 u108 108) u123 123),Z3598⟩,⟨(R u15 (R u12 Z517 12) 15),(R u15 Z1559 15),(R (R Z2487 u108 108) u110 110),Z3957⟩,⟨Z921,Z1757,(R Z2801 u126 126),Z4057⟩,⟨(R u85 Z1107 85),(R u101 Z1986 101),(R u62 (R u57 Z3112 57) 62),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1128,(R u101 Z2000 101),(R u121 Z3150 121)⟩,⟨Z293,(R Z1338 u92 92),(R u46 (R u37 Z2281 37) 46),Z3635⟩,⟨(R u12 Z522 12),(R u15 Z1565 15),Z2541,Z3984⟩,⟨Z926,Z1785,Z2812,Z4064⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1170 85),(R u100 Z2050 100),(R Z3263 u123 123)⟩,⟨Z405,(R Z1393 u123 123),(R u62 (R u46 Z2343 46) 62),Z3742⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R Z1603 u79 79),(R Z2593 u116 116),Z4002⟩,⟨Z972,(R (R u100 Z1866 100) u108 108),Z2850,Z4085⟩⟩,⟨⟨(R u65 Z70 65),Z1222,(R u121 Z2102 121),Z3327⟩,⟨(R u12 Z460 12),(R u62 Z1504 62),(R u15 Z2392 15),(R Z3900 u20 20)⟩,⟨(R Z723 u110 110),(R Z1654 u92 92),(R (R Z2645 u116 116) u123 123),(R Z4024 u20 20)⟩,⟨(R u21 Z1044 21),(R u101 Z1896 101),Z2909,Z4116⟩⟩,⟨⟨Z139,(R u121 Z1268 121),Z2170,Z3505⟩,⟨Z504,Z1537,(R Z2430 u79 79),Z3945⟩,⟨(R u21 (R u1 Z849 1) 21),Z1732,Z2753,Z4043⟩,⟨Z1076,Z1958,(R u121 Z2941 121),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1133 21),Z2021,(R u62 (R u46 Z3178 46) 62)⟩,⟨(R u15 Z305 15),Z1352,(R u101 Z2317 101),Z3644⟩,⟨(R u15 Z531 15),Z1571,Z2557,Z3988⟩,⟨Z932,(R u100 Z1797 100),Z2823,Z4069⟩⟩,⟨⟨(R u1 Z38 1),Z1191,(R u100 Z2055 100),Z3310⟩,⟨(R u1 Z415 1),(R u21 Z1456 21),(R u62 (R u46 Z2348 46) 62),Z3794⟩,⟨Z650,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2610,Z4007⟩,⟨Z985,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2858,Z4089⟩⟩,⟨⟨(R u1 Z90 1),Z1227,Z2117,Z3353⟩,⟨(R u12 Z471 12),Z1512,Z2399,Z3904⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1658 u92 92),(R u60 Z2652 60),(R Z4028 u20 20)⟩,⟨(R u21 Z1057 21),Z1905,(R u57 Z2924 57),Z4120⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524⟩,⟨(R Z508 u76 76),(R Z1550 u126 126),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3950⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1750 100),(R u62 Z2768 62),Z4049⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R (R u121 Z2945 121) u123 123),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R Z2034 u36 36),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z353,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u46 Z2330 46),Z3661⟩,⟨(R (R Z559 u76 76) u79 79),Z1580,(R (R Z2565 u58 58) u178 178),Z3992⟩,⟨Z956,(R u100 Z1801 100),Z2832,Z4073⟩⟩,⟨⟨(R u1 Z45 1),(R Z1204 u20 20),Z2064,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2383,Z3820⟩,⟨(R (R Z668 u69 69) u79 79),Z1634,(R (R Z2618 u59 59) u179 179),Z4015⟩,⟨Z1021,(R u37 Z1882 37),(R (R Z2880 u64 64) u184 184),Z4093⟩⟩,⟨⟨(R u1 Z103 1),Z1235,Z2152,Z3417⟩,⟨(R u12 Z475 12),(R u62 Z1516 62),Z2403,Z3910⟩,⟨Z819,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z4034⟩,⟨(R u85 Z1062 85),(R u37 Z1911 37),(R u57 Z2928 57),Z4126⟩⟩,⟨⟨(R u100 Z183 100),Z1305,Z2214,Z3550⟩,⟨(R u15 (R u12 Z513 12) 15),(R u15 Z1556 15),(R (R Z2484 u108 108) u110 110),Z3954⟩,⟨(R Z904 u20 20),(R u100 Z1754 100),Z2791,Z4054⟩,⟨(R u85 Z1104 85),(R u37 Z1974 37),Z3105,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),Z2045,(R Z3258 u123 123)⟩,⟨(R (R Z374 u16 16) u136 136),(R (R Z1389 u92 92) u123 123),(R u62 (R u46 Z2339 46) 62),Z3668⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1588,(R Z2589 u116 116),Z3998⟩,⟨Z968,(R u100 Z1845 100),Z2840,Z4081⟩⟩,⟨⟨(R u65 Z66 65),Z1216,Z2086,Z3321⟩,⟨(R u65 Z449 65),Z1496,Z2388,Z3866⟩,⟨(R u46 Z690 46),Z1642,Z2639,(R Z4019 u20 20)⟩,⟨(R Z1038 u116 116),(R u101 Z1891 101),Z2888,Z4101⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R (R Z2166 u108 108) u110 110),Z3495⟩,⟨Z492,Z1521,Z2414,Z3941⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z4039⟩,⟨(R u85 Z1068 85),(R u101 Z1937 101),(R u121 Z2933 121),Z4132⟩⟩,⟨⟨Z284,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2221 u108 108) u123 123),Z3608⟩,⟨(R u15 (R u12 Z518 12) 15),Z1560,Z2488,Z3960⟩,⟨Z922,Z1758,(R Z2803 u126 126),Z4058⟩,⟨(R u85 Z1108 85),(R u101 Z1987 101),(R u57 Z3117 57),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1129,Z2011,(R u62 (R u46 Z3166 46) 62)⟩,⟨(R Z296 u69 69),Z1339,(R u46 (R u37 Z2284 37) 46),Z3639⟩,⟨(R u15 Z525 15),Z1566,Z2548,Z3985⟩,⟨Z927,(R Z1787 u36 36),Z2813,Z4065⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1171 85),Z2051,Z3298⟩,⟨Z406,Z1447,(R u46 Z2344 46),Z3746⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R Z1605 u79 79),Z2594,Z4003⟩,⟨Z980,(R (R u100 Z1867 100) u116 116),Z2853,Z4086⟩⟩,⟨⟨(R u65 Z71 65),Z1223,(R u121 Z2106 121),Z3328⟩,⟨(R u12 Z462 12),(R u62 Z1507 62),Z2394,Z3901⟩,⟨(R u15 Z743 15),(R Z1655 u92 92),(R Z2646 u123 123),(R Z4025 u20 20)⟩,⟨(R u21 Z1046 21),(R u101 Z1898 101),(R Z2910 u116 116),Z4117⟩⟩,⟨⟨Z141,(R u121 Z1271 121),Z2188,Z3517⟩,⟨Z505,Z1538,(R Z2432 u79 79),Z3946⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1734 u36 36),(R u62 Z2764 62),Z4044⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),(R u121 Z2942 121),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1140 21),Z2025,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z323 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2320 101),Z3645⟩,⟨Z532,(R u15 Z1572 15),Z2560,Z3989⟩,⟨Z934,(R u100 Z1798 100),Z2824,Z4070⟩⟩,⟨⟨(R u1 Z39 1),Z1196,(R u100 Z2056 100),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u1 Z421 1),(R u21 Z1458 21),(R u62 (R u46 Z2349 46) 62),Z3795⟩,⟨Z651,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2613,Z4008⟩,⟨Z988,(R u37 Z1876 37),Z2859,Z4090⟩⟩,⟨⟨(R u1 Z91 1),Z1230,(R u46 Z2122 46),Z3359⟩,⟨(R u12 Z472 12),(R u62 Z1513 62),(R u15 Z2400 15),Z3905⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1659,(R u60 Z2658 60),(R Z4029 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R u57 Z2925 57),Z4123⟩⟩,⟨⟨(R u100 Z177 100),Z1282,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525⟩,⟨(R Z509 u76 76),(R Z1551 u126 126),Z2470,Z3951⟩,⟨Z883,(R u100 Z1751 100),(R u62 Z2770 62),Z4050⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R u121 Z2980 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1156 85),(R u100 Z2042 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z359,(R (R Z1367 u59 59) u155 155),(R u62 (R u46 Z2332 46) 62),Z3663⟩,⟨(R (R Z560 u76 76) u79 79),Z1583,(R (R Z2566 u58 58) u178 178),Z3995⟩,⟨(R Z957 u20 20),Z1808,Z2837,Z4074⟩⟩,⟨⟨(R u65 Z63 65),(R Z1205 u20 20),(R u57 Z2067 57),Z3317⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),Z2385,Z3823⟩,⟨(R Z669 u69 69),Z1636,(R (R Z2619 u59 59) u179 179),Z4016⟩,⟨Z1027,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1239 57),Z2163,Z3447⟩,⟨Z479,(R u62 Z1518 62),Z2409,Z3912⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z4035⟩,⟨(R u85 Z1064 85),(R u46 (R u37 Z1913 37) 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4127⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2217 u108 108) u123 123),Z3557⟩,⟨(R u12 Z515 12),Z1557,(R Z2485 u110 110),Z3955⟩,⟨(R Z906 u20 20),Z1755,Z2792,Z4055⟩,⟨(R u85 Z1105 85),(R Z1983 u167 167),(R u62 (R u57 Z3106 57) 62),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1166 85),Z2046,(R Z3259 u123 123)⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1390 u92 92) u123 123),(R u46 Z2340 46),Z3670⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z1592,(R Z2590 u116 116),Z3999⟩,⟨Z969,(R u100 Z1848 100),Z2841,Z4082⟩⟩,⟨⟨(R u65 Z67 65),Z1217,(R u121 Z2093 121),Z3322⟩,⟨(R u65 Z450 65),Z1500,(R u15 Z2389 15),Z3868⟩,⟨Z699,Z1646,(R (R Z2641 u116 116) u123 123),(R Z4020 u20 20)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1892 101),(R Z2906 u116 116),Z4102⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),(R Z2167 u108 108),Z3496⟩,⟨Z495,Z1527,Z2416,Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z4040⟩,⟨(R u85 Z1069 85),(R u101 Z1938 101),(R u121 Z2934 121),Z4133⟩⟩,⟨⟨Z288,(R Z1335 u92 92),(R Z2222 u123 123),Z3613⟩,⟨(R u15 (R u12 Z519 12) 15),(R u15 Z1561 15),(R u57 Z2490 57),(R Z3981 u20 20)⟩,⟨Z923,Z1763,(R Z2804 u126 126),Z4059⟩,⟨(R u85 Z1109 85),(R u101 Z1996 101),(R u57 Z3118 57),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1130 21),Z2019,(R u62 Z3167 62)⟩,⟨(R Z298 u69 69),(R Z1340 u92 92),(R u37 Z2290 37),Z3641⟩,⟨Z528,(R u15 Z1569 15),Z2551,Z3986⟩,⟨Z929,(R Z1788 u36 36),Z2814,Z4066⟩⟩,⟨⟨Z35,Z1182,Z2052,Z3299⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),(R u62 (R u46 Z2345 46) 62),Z3756⟩,⟨Z618,Z1606,Z2600,Z4004⟩,⟨Z982,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2855,Z4087⟩⟩,⟨⟨Z87,Z1225,(R u121 Z2109 121),Z3351⟩,⟨(R u12 Z463 12),(R u62 Z1510 62),(R u15 Z2395 15),Z3902⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1656,Z2648,(R Z4026 u20 20)⟩,⟨(R u21 Z1050 21),(R u101 Z1901 101),(R Z2911 u116 116),Z4118⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1274 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨(R Z506 u76 76),Z1540,(R Z2434 u79 79),Z3947⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1735 u36 36),Z2766,Z4045⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R u121 Z2943 121),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1141 21),Z2027,Z3211⟩,⟨(R (R Z350 u69 69) u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3649⟩,⟨Z554,(R u15 Z1573 15),(R (R Z2562 u58 58) u178 178),Z3990⟩,⟨Z936,(R u100 Z1799 100),Z2829,Z4071⟩⟩,⟨⟨(R u1 Z43 1),Z1197,Z2057,(R (R Z3312 u124 124) u126 126)⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),(R u46 Z2351 46),Z3810⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4009⟩,⟨Z1016,(R u37 Z1878 37),Z2862,Z4091⟩⟩,⟨⟨(R u1 Z92 1),Z1231,(R u46 Z2135 46),Z3378⟩,⟨(R u12 Z473 12),Z1514,(R u15 Z2401 15),Z3907⟩,⟨Z817,(R u37 (R u1 Z1666 1) 37),(R (R Z2670 u20 20) u36 36),(R Z4030 u20 20)⟩,⟨(R u85 Z1060 85),(R u46 (R u37 Z1907 37) 46),(R u57 Z2926 57),Z4124⟩⟩,⟨⟨Z179,Z1288,(R (R Z2196 u59 59) u171 171),Z3545⟩,⟨(R Z511 u76 76),Z1553,(R (R Z2482 u108 108) u110 110),Z3952⟩,⟨Z901,(R u100 Z1752 100),(R u62 Z2771 62),Z4051⟩,⟨(R u21 Z1085 21),(R u37 Z1971 37),(R u121 Z2981 121),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1157 85),(R u100 Z2043 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z360,Z1379,(R u46 Z2333 46),Z3665⟩,⟨(R (R Z561 u76 76) u79 79),Z1584,(R (R Z2567 u58 58) u178 178),Z3996⟩,⟨(R Z959 u20 20),Z1811,Z2838,Z4075⟩⟩,⟨⟨(R u65 Z64 65),Z1213,(R u57 Z2076 57),Z3318⟩,⟨(R u65 Z446 65),(R u85 Z1487 85),(R u15 Z2386 15),Z3825⟩,⟨(R (R Z670 u69 69) u79 79),Z1640,(R (R Z2620 u59 59) u179 179),(R Z4017 u20 20)⟩,⟨(R Z1036 u92 92),(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),Z4095⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1242 57),(R (R Z2164 u108 108) u110 110),Z3488⟩,⟨Z484,(R u62 Z1519 62),Z2411,Z3913⟩,⟨(R (R Z824 u76 76) u79 79),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨(R u85 Z1065 85),(R u101 Z1932 101),(R u121 Z2931 121),Z4128⟩⟩,⟨⟨(R Z188 u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2219 u108 108) u123 123),Z3560⟩,⟨(R u12 Z516 12),Z1558,(R Z2486 u108 108),Z3956⟩,⟨Z920,Z1756,Z2795,Z4056⟩,⟨(R u85 Z1106 85),(R u101 Z1985 101),(R u62 (R u57 Z3111 57) 62),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1168 85),(R u100 Z2048 100),(R Z3260 u123 123)⟩,⟨Z401,(R (R Z1391 u92 92) u123 123),(R u62 (R u46 Z2341 46) 62),Z3689⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1597,(R Z2591 u116 116),Z4000⟩,⟨Z970,(R u100 Z1857 100),Z2842,Z4083⟩⟩,⟨⟨(R u65 Z68 65),Z1219,(R u121 Z2096 121),Z3323⟩,⟨Z455,Z1501,Z2390,Z3896⟩,⟨(R Z720 u110 110),Z1647,(R (R Z2642 u116 116) u123 123),(R Z4021 u20 20)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1894 101),(R Z2907 u116 116),Z4114⟩⟩,⟨⟨(R u65 Z129 65),Z1256,(R Z2168 u110 110),Z3500⟩,⟨Z502,Z1529,Z2420,(R Z3943 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,(R u101 (R u85 Z2745 85) 101),Z4041⟩,⟨(R u85 Z1073 85),(R u101 Z1941 101),(R u121 Z2939 121),Z4134⟩⟩,⟨⟨Z290,(R Z1336 u92 92),Z2276,Z3632⟩,⟨(R u12 Z520 12),Z1562,(R u121 Z2516 121),(R Z3982 u20 20)⟩,⟨Z924,Z1765,Z2806,Z4060⟩,⟨(R u85 Z1111 85),(R u101 Z1998 101),(R u121 Z3143 121),Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
