import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2651097 : Store4 := (node (node (node (node (node (lf 155653) (lf 1532077) (lf 5302181903) (lf 3293463)) (node (lf 11610988677) (lf 3959873587) (lf 68725718556749) (lf 10939924496)) (node (lf 10256777027746147745798) (lf 68723839311917) (lf 8121032805) (lf 16912810108)) (node (lf 1335331) (lf 1630403) (lf 1728691) (lf 138553766936676))) (node (node (lf 4630683653) (lf 11879686285) (lf 6107603027) (lf 3260715)) (node (lf 1204243) (lf 32988905898004) (lf 6308986912) (lf 100065759117336)) (node (lf 13745371906056) (lf 16980123837) (lf 1925347) (lf 12214517814)) (node (lf 95119098552453) (lf 125908377182341) (lf 8389615675) (lf 95119098552453))) (node (node (lf 2617434119) (lf 4228243471) (lf 121510599237781) (lf 3326271)) (node (lf 46732801122323) (lf 100617327796375) (lf 130307766132901) (lf 12215148598)) (node (lf 1532059) (lf 12953575611) (lf 1957999) (lf 138551351017536)) (node (lf 100617059377319) (lf 7047012421) (lf 1153060609606910140) (lf 100617059377319))) (node (node (lf 13745036271621) (lf 3288702993) (lf 16644776148) (lf 3162451)) (node (lf 99516071190661) (lf 4501284810151336230938) (lf 495453140528185382) (lf 16643981347)) (node (lf 999903581619536014) (lf 141300197744817) (lf 1007715) (lf 125358553464916)) (node (lf 128104984289417) (lf 1053962173398220994) (lf 3195139) (lf 128104984289417)))) (node (node (node (lf 1204357) (lf 1925295) (lf 14027448519) (lf 3178789)) (node (lf 11745239183) (lf 12550840499) (lf 16980353237) (lf 105562780467216)) (node (lf 10268893319) (lf 11658900734477227950124) (lf 136904835916005) (lf 13087703092)) (node (lf 811043) (lf 5704884293) (lf 16577781943) (lf 138553901154406))) (node (node (lf 11074084997) (lf 15906218149) (lf 6107586579) (lf 3211569)) (node (lf 5570224147) (lf 99517749035156) (lf 106993846205060452603936802) (lf 10201251864)) (node (lf 119307817394327) (lf 16980091053) (lf 7315693645) (lf 15772074038)) (node (lf 125905424130181) (lf 5839118407) (lf 1135045110511911098) (lf 125905424130181))) (node (node (lf 11208302727) (lf 12819243183) (lf 972894631594852500) (lf 3342661)) (node (lf 46732801122309) (lf 1107989974220161190) (lf 1062977070778040484) (lf 1335363)) (node (lf 14832607387) (lf 12819325111) (lf 909359) (lf 1597526)) (node (lf 127005875314855) (lf 57179302821896) (lf 8255168575) (lf 127005875314855))) (node (node (lf 9739988966106397196292) (lf 97318524493969) (lf 6241869907) (lf 3162467)) (node (lf 14295408773) (lf 12819325107) (lf 9076870068535266394278) (lf 12080971828)) (node (lf 4362346521) (lf 869299194305052832) (lf 811059) (lf 136353669906516)) (node (lf 1044928033423917192) (lf 7315628109) (lf 3293443) (lf 1044928033423917192)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 14966972615) (lf 3211559)) (node (lf 927837190414786694) (lf 12550824083) (lf 6376054863) (lf 125353990062096)) (node (lf 12282159239) (lf 12685107381) (lf 136355080093924) (lf 126455917625396)) (node (lf 1859747) (lf 5704818693) (lf 141303956185305) (lf 16913358972))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 1744981) (lf 3277107)) (node (lf 14161191059) (lf 34638307680295) (lf 55531981545509) (lf 15771828248)) (node (lf 119307817394313) (lf 4362592315) (lf 68726792429645) (lf 13087801408)) (node (lf 8412490009117514285188) (lf 6912794631) (lf 68726792364093) (lf 8412490009117514285188))) (node (node (lf 11208417415) (lf 16040452263) (lf 52232641470487) (lf 3293511)) (node (lf 10268876947) (lf 9076653868811560468630) (lf 1892455) (lf 1335382)) (node (lf 990895282853200012) (lf 35738356260897) (lf 131407143362735) (lf 1925187)) (node (lf 127005875298439) (lf 1695949) (lf 8188051518) (lf 127005875298439))) (node (node (lf 84122371432581) (lf 106114751766673) (lf 14698569883) (lf 3342691)) (node (lf 30238247673875) (lf 16845856923) (lf 9076870067985174806694) (lf 1597608)) (node (lf 1319057) (lf 1153027620231053472) (lf 2023651) (lf 876630)) (node (lf 368675) (lf 15906480325) (lf 3326217) (lf 368675)))) (node (node (node (lf 1409359877) (lf 7315234853) (lf 16040714383) (lf 3326247)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 6376054863) (lf 10200834072)) (node (lf 18143619768329) (lf 12953559221) (lf 876643) (lf 138550545711156)) (node (lf 55528357404677) (lf 55531042021381) (lf 140754200363224) (lf 55528357404677))) (node (node (lf 1105927) (lf 7449485359) (lf 46734747664404) (lf 3162431)) (node (lf 7748434236364146507923) (lf 34088551858198) (lf 468429893160960036) (lf 1376419)) (node (lf 972865490711134344) (lf 4228341815) (lf 139104127590573) (lf 126456722931776)) (node (lf 56628540203047) (lf 98531217821735768159698950) (lf 68726725247036) (lf 56628540203047))) (node (node (lf 1122313) (lf 8781505959783715618958) (lf 51682885648406) (lf 3244363)) (node (lf 117110136283283) (lf 8254890043) (lf 61029808136231) (lf 15436374118)) (node (lf 855771900466610318) (lf 35738289045536) (lf 7382859880) (lf 16644595832)) (node (lf 97318121824421) (lf 1794255) (lf 17249042624) (lf 97318121824421))) (node (node (lf 1155085) (lf 1466419) (lf 68725718605909) (lf 3187075)) (node (lf 47832447000599) (lf 68723839311931) (lf 7047274597) (lf 15436415078)) (node (lf 12953329809) (lf 581699) (lf 2056403) (lf 126459138850916)) (node (lf 876603) (lf 15906480269) (lf 3277077) (lf 876603))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 7449862223) (lf 3195163)) (node (lf 918828891648401540) (lf 3691405331) (lf 12839492372788973043788) (lf 11275468816)) (node (lf 10256777044238822162438) (lf 68723570810925) (lf 860261) (lf 100067638165556)) (node (lf 303139) (lf 1728707) (lf 1126035161941164210) (lf 15435915366))) (node (node (lf 4630814725) (lf 15906250925) (lf 5704933395) (lf 3309867)) (node (lf 1543675923) (lf 103915996881045) (lf 770080) (lf 105563317338136)) (node (lf 17593863946248) (lf 12685058221) (lf 2056427) (lf 125356540198966)) (node (lf 125905692598437) (lf 954875284410613892) (lf 1007707) (lf 125905692598437))) (node (node (lf 4764917767) (lf 7449600047) (lf 119311307415701) (lf 3350935)) (node (lf 29138736029701) (lf 105015642742935) (lf 128108474179749) (lf 12885426211)) (node (lf 1794203) (lf 106115691372719) (lf 909415) (lf 14227767363)) (node (lf 96218610196615) (lf 4765294601) (lf 1153060609606779068) (lf 96218610196615))) (node (node (lf 1140924421) (lf 4362477585) (lf 14564360344) (lf 3277139)) (node (lf 117108257235077) (lf 12819341499) (lf 128108608413863) (lf 16644333688)) (node (lf 999903581216882830) (lf 106115557105825) (lf 1007699) (lf 126458065109076)) (node (lf 792726454291169416) (lf 1679437) (lf 3227907) (lf 792726454291169416)))) (node (node (node (lf 1335429) (lf 1532067) (lf 14966989007) (lf 3227941)) (node (lf 13892722831) (lf 12148170899) (lf 1826911) (lf 13087408144)) (node (lf 12282175639) (lf 106115557187765) (lf 128108608659625) (lf 116560312827956)) (node (lf 1351843) (lf 6778626117) (lf 2039929) (lf 16643981419))) (node (node (lf 13221568645) (lf 12684992653) (lf 102157552558725185994768402) (lf 3244337)) (node (lf 3025491222364862709779) (lf 846776247694688404) (lf 15504023779) (lf 125354526933016)) (node (lf 119307280507017) (lf 9298023808194401697964) (lf 7315693613) (lf 136351656640566)) (node (lf 125906229502117) (lf 6912860231) (lf 2072701) (lf 125906229502117))) (node (node (lf 13355786375) (lf 16040468655) (lf 990909030104334484) (lf 3162439)) (node (lf 10182836929063844724740) (lf 1107989974220161174) (lf 1044961022799544484) (lf 14227767331)) (node (lf 846764701211852940) (lf 12819292335) (lf 7449927759) (lf 15301640259)) (node (lf 127004935774343) (lf 6979895304) (lf 7449862207) (lf 127004935774343))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 6376087635) (lf 3195235)) (node (lf 14295670933) (lf 12819325083) (lf 8781695141208057757862) (lf 12215189558)) (node (lf 4362346513) (lf 1153027620231151792) (lf 679987) (lf 138552693194836)) (node (lf 1044931881915957384) (lf 14027432133) (lf 3318163) (lf 1044931881915957384)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 16040714439) (lf 3227943)) (node (lf 26940249612297) (lf 6863008549520194945170) (lf 778327) (lf 126453501706256)) (node (lf 1253401) (lf 139100906021045) (lf 1925227) (lf 12080472116)) (node (lf 1351717) (lf 6778560517) (lf 140754200477928) (lf 138555109113976))) (node (node (lf 13221666949) (lf 1433647) (lf 51132995510293) (lf 3178813)) (node (lf 14161207443) (lf 34638307680279) (lf 59930162274341) (lf 136349643374616)) (node (lf 720660063086346376) (lf 35738356211759) (lf 68726792429613) (lf 116561118134336)) (node (lf 8412526040113556504708) (lf 56630687948871) (lf 68727664902236) (lf 8412526040113556504708))) (node (node (lf 13355901063) (lf 12819226767) (lf 47834326425623) (lf 3342663)) (node (lf 99516071190675) (lf 4228358203) (lf 61029808365639) (lf 15301640227)) (node (lf 990895282853150860) (lf 35738221944865) (lf 131407344877774) (lf 1597547)) (node (lf 6715398561535624495238) (lf 1679555) (lf 7382745150) (lf 6715398561535624495238))) (node (node (lf 92918464454789) (lf 106114751733905) (lf 1810525) (lf 3309933)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 1908841) (lf 14228455508)) (node (lf 1581217) (lf 1153027620096835744) (lf 2023635) (lf 1925206)) (node (lf 385059) (lf 13758931085) (lf 3211535) (lf 385059)))) (node (node (node (lf 2483101701) (lf 7315365933) (lf 14027440332) (lf 3162411)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 14967062734) (lf 10939990040)) (node (lf 18143619751945) (lf 139101174472885) (lf 1007723) (lf 105565330604086)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 2056315) (lf 55528894275589))) (node (node (lf 1543577607) (lf 4228243495) (lf 50583239688212) (lf 3211583)) (node (lf 1220629) (lf 30239925518358) (lf 486445941139210276) (lf 12080021539)) (node (lf 972865490711117960) (lf 4228309039) (lf 139104127393965) (lf 12885778496)) (node (lf 56628540137479) (lf 127007486173319) (lf 141304224653533) (lf 56628540137479))) (node (node (lf 13745036271623) (lf 1450033) (lf 47834259308566) (lf 3260747)) (node (lf 10268876933) (lf 4228341811) (lf 495453140528414790) (lf 1925155)) (node (lf 999887088542466190) (lf 35738154827808) (lf 60480388137008) (lf 16912449603)) (node (lf 97318121824393) (lf 1925327) (lf 17249009856) (lf 97318121824393))) (node (node (lf 9731940485) (lf 3691421747) (lf 6241820749) (lf 3219847)) (node (lf 47832446984211) (lf 68723570860085) (lf 8121032807) (lf 1376363)) (node (lf 10805780625) (lf 680003) (lf 2056371) (lf 15301697636)) (node (lf 10994736881380318609442) (lf 1695823) (lf 3211543) (lf 10994736881380318609442))))) (node (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 7449731087) (lf 3326235)) (node (lf 1216014783430647814) (lf 92484965266054652776169490) (lf 14832853205) (lf 98965710602256)) (node (lf 10268893331) (lf 11658630518499585720364) (lf 8121032805) (lf 105565196386356)) (node (lf 319523) (lf 1859779) (lf 16712130791) (lf 15772467302))) (node (node (lf 9463472261) (lf 12684992677) (lf 6107619411) (lf 3326251)) (node (lf 5570207763) (lf 103366241173668) (lf 753696) (lf 13087473688)) (node (lf 17593863929864) (lf 139100905971885) (lf 1941613) (lf 126456051843126)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 1007675) (lf 99517145063557))) (node (node (lf 4765048839) (lf 4058562945784431820814) (lf 990910679573217476) (lf 3178821)) (node (lf 46730922074117) (lf 135801968320663) (lf 130307497435301) (lf 12886237248)) (node (lf 12550627475) (lf 12953575607) (lf 7449927759) (lf 14228676692)) (node (lf 127005338443943) (lf 6979895364) (lf 1139548160517701820) (lf 127005338443943))) (node (node (lf 1677795333) (lf 11215908654132681342992) (lf 16644776088) (lf 3277149)) (node (lf 117110136316053) (lf 12685107355) (lf 127008828350631) (lf 16912449571)) (node (lf 1318945) (lf 141300197728417) (lf 1007667) (lf 14227955796)) (node (lf 1044931881915957412) (lf 6241755205) (lf 3252619) (lf 1044931881915957412)))) (node (node (node (lf 1597573) (lf 1925307) (lf 16040730831) (lf 3326245)) (node (lf 11745222791) (lf 12550856883) (lf 6376087639) (lf 116557896908816)) (node (lf 100615582834823) (lf 12953559227) (lf 136904835915945) (lf 12080300084)) (node (lf 1368227) (lf 5167947781) (lf 141303956300009) (lf 16644923512))) (node (node (lf 11074117765) (lf 15906349229) (lf 14295916691) (lf 3309873)) (node (lf 10134659219) (lf 103366241058964) (lf 1876069) (lf 126454038577176)) (node (lf 119307817394325) (lf 1564735) (lf 8389501005) (lf 138550679928886)) (node (lf 125906229436549) (lf 6912925767) (lf 68727732019293) (lf 125906229436549))) (node (node (lf 11208351879) (lf 12819226791) (lf 990910679573102740) (lf 3211591)) (node (lf 10182981044251920580612) (lf 1107986125593821334) (lf 1062975421309026468) (lf 14228414548)) (node (lf 990879889287708812) (lf 864796144299327662) (lf 7449927727) (lf 15302418532)) (node (lf 127005875364007) (lf 6979878920) (lf 8188182622) (lf 127005875364007))) (node (node (lf 92918464454791) (lf 106114751766697) (lf 6376087579) (lf 3228003)) (node (lf 117110136283269) (lf 16845889723) (lf 9076843046387410583718) (lf 12886278208)) (node (lf 1297071879269580816) (lf 1153027620231151776) (lf 67076786634802) (lf 15301640278)) (node (lf 1044931881915941000) (lf 15906513101) (lf 3326211) (lf 1044931881915941000)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 13893165199) (lf 3260711)) (node (lf 216182128902242312) (lf 1482805) (lf 778319) (lf 15771762704)) (node (lf 18143619768341) (lf 16980091067) (lf 893035) (lf 15772057652)) (node (lf 29140078338053) (lf 55531042086981) (lf 140754200477912) (lf 29140078338053))) (node (node (lf 13221798021) (lf 3288719399) (lf 50583239802948) (lf 3277117)) (node (lf 12013756563) (lf 34638307581975) (lf 486445941139456068) (lf 138548666662936)) (node (lf 7969714099905612644488) (lf 4362592311) (lf 110016824868412175078228012) (lf 12885606464)) (node (lf 1368103) (lf 47834057990151) (lf 68727664902204) (lf 1368103))) (node (node (lf 13356032135) (lf 16040583343) (lf 52232641372183) (lf 3162443)) (node (lf 12147925139) (lf 4094124083) (lf 61029808365607) (lf 15302156388)) (node (lf 10403111055) (lf 35738289143856) (lf 131407344681134) (lf 1925315)) (node (lf 8486285992611741450374) (lf 1925325) (lf 141304224751809) (lf 8486285992611741450374))) (node (node (lf 92919001325701) (lf 797232803100295312) (lf 6241869909) (lf 3285391)) (node (lf 30238247673863) (lf 1548349) (lf 7047274597) (lf 1376342)) (node (lf 10805780625) (lf 1597507) (lf 2023603) (lf 16643981398)) (node (lf 483375) (lf 15906611405) (lf 3178773) (lf 483375)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 1728595) (lf 3195179)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 6376103969) (lf 11275534360)) (node (lf 144128933447761928) (lf 12953559213) (lf 1941739) (lf 13087719478)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 1024123) (lf 10773348923200854310916))) (node (node (lf 2617319431) (lf 3154436111) (lf 119311307530437) (lf 3277119)) (node (lf 29138736029715) (lf 34088551759894) (lf 125909316706469) (lf 12080930868)) (node (lf 155037179789339) (lf 11732417495893935570990) (lf 1067481769849749676) (lf 15772155968)) (node (lf 10846928735012479320070) (lf 113263053914246) (lf 141304224653501) (lf 10846928735012479320070))) (node (node (lf 1140924423) (lf 4362477615) (lf 51682885550102) (lf 3293515)) (node (lf 12147957909) (lf 4228341787) (lf 495453140528414758) (lf 1335403)) (node (lf 999903581619568790) (lf 106115691421873) (lf 7382827056) (lf 16913031292)) (node (lf 128104984289447) (lf 1794243) (lf 3162371) (lf 128104984289447))) (node (node (lf 11611021453) (lf 3959857203) (lf 8389369941) (lf 83572547584016)) (node (lf 47832446984199) (lf 35738221977645) (lf 860263) (lf 1925288)) (node (lf 12953329817) (lf 811075) (lf 1859795) (lf 15772450916)) (node (lf 1433773) (lf 6375989319) (lf 3227927) (lf 1433773))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 495447641359433742) (lf 3293473)) (node (lf 9731956871) (lf 12282405043) (lf 14832804045) (lf 100065222246416)) (node (lf 100615582834835) (lf 11658900736126696767532) (lf 991337) (lf 12080144436)) (node (lf 417827) (lf 1613893) (lf 16712130743) (lf 136354877866086))) (node (node (lf 10000343173) (lf 11611185293) (lf 5839151123) (lf 3178801)) (node (lf 1812127763) (lf 103366241173652) (lf 6913040483) (lf 116558433779736)) (node (lf 119307280507029) (lf 16980091061) (lf 8389501029) (lf 12214689846)) (node (lf 125906229469349) (lf 1630279) (lf 16980598971) (lf 125906229469349))) (node (node (lf 10134560903) (lf 11879702695) (lf 990910679573217428) (lf 3227973)) (node (lf 46732801155093) (lf 855784546461073558) (lf 1062977070778040516) (lf 1597475)) (node (lf 12684845197) (lf 12953575599) (lf 909391) (lf 704579)) (node (lf 100616656707719) (lf 4698177544) (lf 1153060608667254972) (lf 100616656707719))) (node (node (lf 1677860873) (lf 106114751783081) (lf 6376104027) (lf 3318163)) (node (lf 12147925125) (lf 16845873339) (lf 9076870068535266394310) (lf 16912769148)) (node (lf 2214797329) (lf 141300197630113) (lf 811091) (lf 15772319828)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 3260675) (lf 8560081976655523119240)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 14027448463) (lf 3162407)) (node (lf 13892968591) (lf 12282388627) (lf 778331) (lf 9664380944)) (node (lf 12282159251) (lf 139101174472891) (lf 136904835899561) (lf 125356405981236)) (node (lf 1466531) (lf 6778691653) (lf 141303956299993) (lf 16912449643))) (node (node (lf 13221601413) (lf 15906218125) (lf 981901281160872082) (lf 3326257)) (node (lf 10403094675) (lf 1499191) (lf 59930162520133) (lf 10201423896)) (node (lf 119307280490633) (lf 35738356244535) (lf 8389500973) (lf 12885450816)) (node (lf 6641602578041397330052) (lf 5839052807) (lf 68727731888189) (lf 6641602578041397330052))) (node (node (lf 13355835527) (lf 11745419407) (lf 52232641470535) (lf 3227975)) (node (lf 10182981059645083369476) (lf 1107989974220062870) (lf 1062977070777794724) (lf 704547)) (node (lf 990895282853200020) (lf 1581121) (lf 7449731119) (lf 15436636262)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 8188182590) (lf 127005338427527))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 14967070875) (lf 3309923)) (node (lf 1237015) (lf 12550824091) (lf 9076870068535266164902) (lf 1376323)) (node (lf 1319065) (lf 9445602264933595480224) (lf 2056439) (lf 15435874390)) (node (lf 385069) (lf 14832738501) (lf 3350935) (lf 385069)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 16040845519) (lf 3309863)) (node (lf 6493974569610265067656) (lf 33538661834773) (lf 6376087639) (lf 136349106503696)) (node (lf 13745439023113) (lf 106115557138605) (lf 909419) (lf 136351522422836)) (node (lf 55528894341157) (lf 46734412128261) (lf 136905708339416) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 50583239802900) (lf 3309885)) (node (lf 14161240211) (lf 34088551858214) (lf 486445941139456036) (lf 1376291)) (node (lf 972865490711134356) (lf 4362592303) (lf 139104127590605) (lf 125357211287616)) (node (lf 30239724199943) (lf 56630687883271) (lf 68727664771132) (lf 30239724199943))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 51682885648454) (lf 3195211)) (node (lf 14295408787) (lf 4094124059) (lf 56631493189671) (lf 15435874339)) (node (lf 12819062935) (lf 35738289143840) (lf 7449976881) (lf 16643981379)) (node (lf 8486322024707295297670) (lf 1695939) (lf 17249042680) (lf 8486322024707295297670))) (node (node (lf 92919001391241) (lf 864788446912544912) (lf 8389369947) (lf 3252619)) (node (lf 47830433718279) (lf 35738222026805) (lf 66527500755045) (lf 15302197348)) (node (lf 12953329817) (lf 565315) (lf 2056419) (lf 16912449622)) (node (lf 483363) (lf 14832738445) (lf 3227925) (lf 483363)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 5839167571) (lf 3244331)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 770140) (lf 98966247473176)) (node (lf 17593863946260) (lf 139101174472877) (lf 1958123) (lf 116560447045686)) (node (lf 99517413531813) (lf 125907840311429) (lf 8389615707) (lf 99517413531813))) (node (node (lf 4764803079) (lf 7449468967) (lf 121510599237829) (lf 3309887)) (node (lf 46730922074131) (lf 105015642841255) (lf 130307766132933) (lf 12214255651)) (node (lf 1269907) (lf 106115691405495) (lf 1135037413930401964) (lf 136352327729216)) (node (lf 10847144907794593103878) (lf 126457193447558) (lf 1153060609606910172) (lf 10847144907794593103878))) (node (node (lf 1677795335) (lf 4362477613) (lf 136903762026649) (lf 3342667)) (node (lf 14295441557) (lf 8254906427) (lf 468430992672604198) (lf 1925283)) (node (lf 999903581619568782) (lf 141300197744829) (lf 7248609328) (lf 14227783764)) (node (lf 128104447402121) (lf 1925339) (lf 3187075) (lf 128104447402121))) (node (node (lf 13758505101) (lf 3557187603) (lf 8389369933) (lf 9663963152)) (node (lf 10256632912558071889926) (lf 68723839311925) (lf 8121032807) (lf 16644374648)) (node (lf 12953329809) (lf 1614019) (lf 1859763) (lf 136354743648356)) (node (lf 1417379) (lf 7449731143) (lf 3277079) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c923cac3ad08ad 0x12242e2479789f6 0xb1c2ba82ce8f33 0xb3e063811e858f) (w 0xab23cdc2870595 0x17423cec0e7034a 0x107c22c479f8b3a 0x16cc2b184348f43)) (q (w 0xe3c28184ba8f47 0x158c2e847a58a4e 0x1ea6063829c8f4f 0xc6415347ab84f6) (w 0x177c304819c8f5b 0x13a23d7c0050bba 0x173a3d8c5750afe 0x19c09147b38a86))) (q (q (w 0x1ede2b282b88f6b 0x111a3dcc56b08b1 0xae23ddc5bf0af2 0x107c21b47bd84f6) (w 0x34c07080168f7f 0x41408480168f83 0x185633a86148f87 0xd1e1a08347041d)) (q (w 0x136a3e2c1770271 0x107c22b47c7894e 0x1f2e27d855c8f93 0x17323e6c59d0b99) (w 0x1f4622b87cf8ac6 0x173a3e9c41f0871 0x1df410747d58b3a 0x1f5e0c5819f034e)))) (q (q (q (w 0x16743ecc3350ba1 0x180e33d86028fb7 0x5623eec5fb01fd 0x15d415347df82de) (w 0x1f8e136820e8fc3 0xada3f2c27b053d 0x56a11ec241047a 0xfe42e2424182de)) (q (w 0x1fa619683588fcf 0x17022f5c5eb0c01 0x150c3e546018af6 0x188c333865c8f97) (w 0xb323f5c1fb079e 0x161c2ca47ed838e 0x1fc614582a68fdf 0x36400b47f381b2))) (q (q (w 0x100420287d08feb 0x10160cf82ac8803 0x18923e8c31b0b85 0x1cca312c1fb0bde) (w 0x71c16347f78f8a 0x12e23fdc3450ff3 0xc9c2e147fd8ad2 0x20062d3820e8fff)) (q (w 0x17f2401c16f0269 0x37c38545fd8cee 0x150c2e9480581ba 0x20262448446900f) (w 0x83a405c287054d 0x1d6400b480d843a 0x140435547598dc6 0x204609f80b8901f))))) (q (q (q (q (w 0x13ba409c0d7051e 0xa9a40ac1c90b12 0x20660758817864e 0x1ad240dc1c1058d) (w 0xd14165481d88fa 0x62c0c681e8903f 0x208e19a83589043 0x4ca412c5a30ba1)) (q (w 0x188c0fd482782ee 0x20a60e581ea8c47 0x7b2415c5410ba5 0x1162416c26d033e) (w 0x99c0f5482f8f4e 0x1b443a487c29063 0x1d1436687c29067 0x205e14388168f87))) (q (q (w 0x20d60be832106e5 0x16e23fac0ed0fe9 0x16742db48378a4e 0x20ee19a82b69073) (w 0x20f6126824706d1 0x1bca41fc0db0275 0x11bc24d48418392 0x5840ac841108df)) (q (w 0x21162b5829c9087 0x1f62423c3870789 0x212e41d88498aca 0x16142cb484d8926) (w 0x214633b85e2909f 0x128a429c0050c3e 0xcb40b0885582ca 0x124c22e85d101de)))) (q (q (q (w 0x8a429f48578b3a 0x7b242cc4c70996 0x216e29f82230452 0x1ad242ec5a90b05) (w 0x164c35185d510ae 0xe041de84150822 0x138c2c283a700aa 0xc9410748578d52)) (q (w 0x72442686a090bf 0xc4c42f4861836a 0x1a7242fc2a70627 0x215e354885710c2) (w 0xf3c00288510cb1 0x218623f849e90a3 0xaea431c2ff0b69 0xe8442c4865836a))) (q (q (w 0x21a613d829a90cf 0xaa2435c2f50b69 0x124c22b486d850e 0x21c61c7843490df) (w 0x118c2cb487388fa 0x21de271858510eb 0x132243cc07303d9 0x15a415b45378a6e)) (q (w 0x21f613d82b690f7 0x21fe18a8329041d 0x5840ad82eb0699 0x17b62f785ec869b) (w 0x10ea2f7c28b0171 0x159c25a48818176 0xe3c1e24883886a 0xd24112820e910b)))))) (q (q (q (q (q (w 0xa1c3cd82a9054e 0x1fc606a87f0910f 0x1742444c79d002e 0xa34107488b8b36) (w 0x223e0738816911b 0x21f2448c59d0b65 0xe041de4893866a 0x104444bc055112b)) (q (w 0x226e2c285929133 0xbfc2db489d89c6 0x22861c78736913f 0x1292451c1690941) (w 0x210438f48a582d2 0x229e20883bc9083 0x124c454c0f908b9 0x22b642686ea9157))) (q (q (w 0x1c6a457c52f0b69 0xc741a348b19152 0x22ce0b9837306e2 0x22d612d81691045) (w 0x167445bc5270b65 0x167423e889e9173 0x17942f180049177 0x16cc2b184368bc7)) (q (w 0x59c25245e588fa 0x22fe0a0815c917b 0x47a460c38f0e1d 0xf9c2d948c381de) (w 0x231e12d8358918b 0x232638181c90dd1 0x6340e6888d0595 0x23361a785d89197)))) (q (q (q (w 0xa1c15248cf8b56 0x234e176858291a3 0x63410788cb051a 0xa2c00b48d5839a) (w 0x83a46bc2a70f3a 0x5040a848d9838a 0x236e06387e482a3 0x7ea46ec4950ba1)) (q (w 0x6ac468485390a6 0x31c2b2829c91bf 0x7ea44fc89f05fe 0x158425a461f8c3e) (w 0x196632c83ce91c3 0x2212471c30b041d 0xc4410748858a06 0x239646b83118646))) (q (q (w 0x10d4473c5630b6d 0x23ae02c812491d3 0xd62476c031054d 0x89415348ef84c6) (w 0x23ce063829e91e3 0xa4a47ac5d50b25 0x5a425140b5816a 0x23e603d815291ef)) (q (w 0x132247dc14105e5 0x15942e848fd8a72 0x177c2ee800491ff 0x177e2ec85928bbb) (w 0x116a480c34506d1 0x31c3df490381f2 0x124c3e4490588fa 0x2426077845c920f))))) (q (q (q (q (w 0x23ca485c47d0941 0x21da486c183030e 0x20ec39a48778862 0x63447281d2921f) (w 0x24460bc836891cb 0x2322489c28d05e5 0x9ec15d48c9909a 0x6d4426875e922b)) (q (w 0x21dc44e85d50e66 0x1c82420c8771082 0x1cd438689179126 0x24662ea8493036a) (w 0x246448dc1c90de9 0x175437649198926 0x227448c88f7123b 0x1dca48fc1c910ae))) (q (q (w 0x2486394873d109a 0x24642ea88f70e69 0x248c47b88b09247 0x175448f8919074e) (w 0xaea458c857113a 0xc4c46b491981f2 0x217a48fc18d038a 0x217e0c681d3050e)) (q (w 0x1bd4491c4930945 0x1bb4493c169124b 0x724490891e9253 0x210445887f51252) (w 0x6341c0889d0baa 0x210642b8055036a 0x7141de83db11c9 0x63402a87f50392)))) (q (q (q (w 0x107443748b18702 0x89410782e70b06 0x74c143886d054e 0x1540c68585074e) (w 0xaea112c6fd09ca 0xe9c490c45b0ad6 0x1172494c6eb01f2 0x24a437a492b8926)) (q (w 0x6d437a8225039a 0x63402a87f510ae 0x132a112c8b10702 0x3e449047f58742) (w 0x71418888889163 0xe043798889831a 0x21dc112876700aa 0x21de0618124844b))) (q (q (w 0x1cb2490c17306d1 0x210a494c7771156 0xadc15d832d01de 0x24be09f814e925b) (w 0x5cc44b84151259 0x9ec45588930e6a 0x24b61d381b510ae 0x5042d480b50b05)) (q (w 0xf6420a841102c6 0x1074077832d112e 0x124c437845d0f3e 0x24a449687290e42) (w 0x13940c68585074e 0x58e112884110ae 0x16da494c32d06ad 0x127a496c29d0aca))))))) (q (q (q (q (q (q (w 0xd1442149318926 0xe9c49586f49267 0x10540e4893301de 0x5cc02a8381077a) (w 0x58c0e486ed02c6 0x24ce1d0844c9257 0x148c46a82010b51 0x124c37a48d58af2)) (q (w 0x10b41478582926b 0x210642088cc926f 0x204249cc4930941 0x10b4409493b81ae) (w 0x210449586e89027 0x22c43814841844a 0x21040e481630e1a 0x89442b83a7036a))) (q (q (w 0x58e27185850b26 0x106a112c45f0b2d 0x210604b809d00fe 0x2324382485782f6) (w 0x6d438c870d0baa 0x1bb445686f49193 0x175448f885f039a 0x1f041de83db036a)) (q (w 0xe040b18055031a 0xe04444870090bf 0xf6c464885f00aa 0x164c02a8381077a) (w 0x10ba42fc4e30b0a 0x241c38f4889816e 0x1bcc48386f4915b 0x26603880989193)))) (q (q (q (w 0x232248fc42f0b05 0x4ca464c1c9074e 0x894464492b81de 0x23260b184e30b0a) (w 0xe9c0da884d1159 0x161411281b5122e 0x232442f816309c6 0x1cd44838732909b)) (q (w 0x213411285930baa 0x58c27183a70b0a 0x1dac4838776909b 0x138c0b183a7044a) (w 0x10da426c84d0b0a 0x11f42db485f8176 0x4fc15f891e915b 0xe040b782411086))) (q (q (w 0x16a444485829193 0x210c0ad82eb016a 0x5dc48742eb8702 0x9ec1ec841505d6) (w 0x6d43908773077a 0x16ac02a8381031a 0xe044538431052a 0x1614483891b00aa)) (q (w 0x21340b184e5074e 0x105446a88c89113 0x8941de83d90822 0x138c02a83810b0a) (w 0x21342d5816309ca 0x5dc44987329193 0xef41ec841505d6 0x6d411287670e3e))))) (q (q (q (q (w 0xa5402a8381031a 0x138c2c288c91132 0x21342d5816309ca 0x161411242eb9112) (w 0x2172444c16309c6 0xbbc2c142938526 0xba446942f185e2 0x10bc14982f102be)) (q (w 0xf6420a810b020a 0x22242cb8129077a 0x1541c08585031a 0x16ac0b184e509c6) (w 0x4a61758295109a 0xef2149c381114d 0xe0444c812907b6 0xc0c2da412980aa))) (q (q (w 0x1ec04c42e98a5e 0xb96172832a8133 0x1292175c24f0121 0x241c385432b82d6) (w 0x89409483a70e1a 0x4a62c284e302c6 0xd141af88d703a5 0x1541c0818d049a)) (q (w 0xc6441e88e489cb 0x5dc27281610216 0x6343e085ab0bb2 0xef420a841107b6) (w 0x238a1dec0550702 0xef40944411862e 0x16e2094c84d02c6 0xc7410741638a4a)))) (q (q (q (w 0x4a444e43bd861a 0x132c1f884c88253 0x139620f845a882b 0x136a3e0c569096d) (w 0x213622d883d8ace 0xdc41b6826b0821 0x170426082a490bb 0x16542b785751113)) (q (w 0x87415248998b32 0x227611185c10af6 0x1732453c0890139 0x12ac27648c98a86) (w 0x2342469c5850a12 0x10e246ac28711da 0x129c26e48a19142 0xa240d882a491af))) (q (q (w 0x15416648e38402 0x64c15648e580a6 0x243e209855491db 0x245e2a5854d0fd5) (w 0x13a248dc56709bd 0x150c26e491f8956 0xdcc1a183bc927b 0x158426d493f86e2)) (q (w 0x250e29285c09283 0x251620f88c10871 0x13c24a3c5270b69 0x252e2a08949874e) (w 0x4da4a6c32d0f3d 0x165a4a7c139004e 0xab24a8c5850a12 0x91c1b8495381ba)))))) (q (q (q (q (q (w 0x255618b8411068e 0xdb41b98271068d 0x9ac044825892af 0xc5c2088955068e) (w 0x250c25d431792ae 0xab415381930af6 0x25560e682c89287 0x11724acc91b08b5)) (q (w 0xcfc107495b875a 0x9c01482ac92bb 0x25862e0879092bf 0x116a4b1c5430ec5) (w 0x9244064965875a 0x259e02584ec901b 0xa9c15682891019 0x394224480d86e6))) (q (q (w 0x25ae2bf82a492d3 0xaa24b6c3870799 0x17b4002496f8afe 0x25c60e882cc8bdb) (w 0xb224b9c1ad0551 0x934166497584a2 0x1572126c2870f36 0x16244aa49778a86)) (q (w 0x25ee2c4879a92f3 0xb1a478c8f10551 0x23b24bec1b5065a 0x91c16348ed85ea) (w 0xeb425384de92ff 0x14942cd85c49303 0x221e12688869307 0x2616024804d012d)))) (q (q (q (w 0xb22272c3ad09c9 0xc3c107498780a2 0x25fc1b84989863e 0xd14163497f8686) (w 0x263611184c89317 0x20342bd851d0b81 0x203618d836d054e 0x89e01682270361)) (q (w 0x89a175c04d05d5 0x148c2d442278316 0x154e28f85528b53 0xe8a217c383085d) (w 0xdfc1d243a386fe 0x74e0c681d2874b 0x7520ebc18d03ad 0xe041df41d5831a))) (q (q (w 0x155628f8554877f 0x14fa29ec51d0a79 0x62c0d8453f8a3a 0x6be0c581ae8363) (w 0x1e6a0d9c18b0365 0xbbc05a498f8b0e 0xbbe2c38592816b 0x1eb2487c51f121d)) (q (w 0x145429a499181ba 0x6f60c281bc8a6b 0xa120dfc185037d 0xdec2154285830e) (w 0xe6e1bb839a8857 0x12a21dcc3790771 0x60c0ce44a98a32 0x1fee08887fa833b))))) (q (q (q (q (w 0x260204cc17b0131 0xc9444e498189f2 0x232e2c488ca913b 0x238a42dc51d10b5) (w 0x5e44ab420b8416 0x100624c840091c7 0xc5a48bc517122d 0x13f44bb431782f2)) (q (w 0x1ebe0c187ae92af 0x122f4c5e90009 0x179c00245e18bc2 0x179e30d81fa800b) (w 0x7ea30dc61d03f5 0x18c414241fb8c42 0x187632a83ce850b 0xf3a310c657079d))) (q (q (w 0x19741e746318cb6 0xf3e32f83ce8cab 0x10aa32bc6630855 0x19b4254442b8cc2) (w 0x197633884a88cb7 0x12a232fc66b0951 0x19a425446618cde 0x18e633c86388953)) (q (w 0x192a307c6790c1d 0x19e42f3464b8cf2 0x187633c861c8bcf 0x12a2215c6790855) (w 0x19ec2f044a98cf2 0x186e33d861a8bc3 0x197a310c67b0c41 0x19dc2fb465f8cf6)))) (q (q (q (w 0x182e33b860a8bef 0x191a309c6770c25 0x19dc32746478cee 0x196e33b865a8c9f) (w 0x7ea002c6750009 0x19d431841fb8cea 0x181e33386068c63 0x17a2328c6670ca1)) (q (w 0x199c32a45e98cce 0x190632186408cab 0x1812306c6430c19 0x190c30c46058c86) (w 0x17c632185f08c33 0x5a317c6430c5d 0xf5c00b46438eaa 0xe0e1c1801687af))) (q (q (w 0x5a1bfc37f002d 0x1d4c00b46638d8e 0xdd61ba80168ccf 0x5a1c0c381002d) (w 0xf4c00b4385870a 0xf761ee801687a7 0x5a334c6f1002d 0x1d1400b466b8e9a)) (q (w 0x19be39880168cdb 0x5a338c75d002d 0x1c7400b46758e92 0x19e63a780168cef) (w 0x5a33dc6a5002d 0x1a2c00b46a58e12 0x5600a83e0802f 0xf82006c00d07c1)))))))) (q (q (q (q (q (q (q (w 0x1b7c32140118022 0x2d60c780b487c3 0x199a321c1810cc5 0x1b241ba46638dba) (w 0xe160c8838486eb 0x198232ec1890cb9 0x62425446618312 0x197e0c4865e8953)) (q (w 0x19a232dc1890cb5 0x1b5433546678d72 0x19ae366866c8cd3 0x19c2336c6c50cdd) (w 0x1b4433a466f8dce 0x19d636086768ce3 0x19ea33bc6d90cf1 0x1af435246798d36))) (q (q (w 0x5e34080168cf7 0x214a340c8cb058d 0xdfa345c27f04fa 0x13b2352c10d020e) (w 0x1b7e0e486c78b12 0x1bc629e822d0b85 0x111c22683f10af2 0x92413b47098f76)) (q (w 0x1cc610e81b28e3b 0xaa23a2c27b0539 0x157a3a4c1a70516 0x1c423a6c2630a4e) (w 0xebc2f1474f875a 0x1d4e22c845d084e 0xaa23aac5430e21 0x214e143875d834a)))) (q (q (q (w 0x1e02465c5050ec1 0x1bc42df49778a02 0x264e22283f10de3 0x13a24cac5070abd) (w 0x9c44ae49978392 0x25761b9836d04d6 0x112a4ccc34306e1 0xc4152499b870e)) (q (w 0x83c1058289133b 0xdcc1b6889d0492 0x15842d9420b901a 0x1084428480d896e) (w 0x64c25c48518846 0x10d405d8567055a 0x8a429e499f8876 0x17042e182a507ea))) (q (q (w 0x20024d0c56f0aea 0x20062e385c30446 0x6c2105c31b0415 0xa9415380310452) (w 0x268e2e385c30af6 0x2696138826b041d 0xda24d3c0f10bc5 0x123c41249a9865a)) (q (w 0x14f42bd85c4904b 0x89c03e807f0556 0x14a42ac422782a6 0x169c14488fa9357) (w 0x26be2cd85c2935b 0x26c628a85170ab5 0x26ce08180050bfd 0x14d632a86730a69))))) (q (q (q (q (w 0x3c4339c2830571 0x26de257856c936b 0x14f24dcc4b10ad9 0x15ac15c49bb87ea) (w 0xc240fd8634937b 0x26fe00285f88613 0x1a224e0c21d0361 0x3ac223468982e2)) (q (w 0x3b422349c38912 0x271e2a184da938b 0x5433649c9894e 0x157a4e5c00d0022) (w 0x260c2e649cd8966 0x159415b49cf8ab2 0x274e292855893a3 0x2756043807d012d))) (q (q (w 0x275e28a85170ab1 0x60c0c484b70da5 0x269e07a89a693b3 0x12d24edc5430ab1) (w 0x1d2c3ad89dd8a4e 0x1e3a4efc37706fa 0x278628a851b0b6a 0x1d844f1c59d128d)) (q (w 0x18cc18249e58ed6 0x149c23e880c860b 0xfcc01783a493cf 0xa042b649e98896) (w 0x8dc11c85ce93d7 0x8dc11c85d293db 0x8d44e889ec93df 0x94418949d1846e)))) (q (q (q (w 0xf3a4f8c18d0a3e 0x8d415e49f38c5e 0x26fc06749f5846e 0x26fe02184de819f) (w 0x26fa4fbc31b1015 0x15a415c49bf8082 0x27ee25384b493f3 0x170a4fec31b11a1)) (q (w 0x17324ffc2ab0af6 0x1742500c51b0a2e 0x128a501c3310b4a 0xcc41ab4a05892a) (w 0x238647085b4940f 0xdfa504c0a3019d 0x443344a0b806a 0x19ba506c00d002a))) (q (q (w 0x3ac2254a0f81da 0x284e19685d09423 0x272a505c18b1415 0x146425a49cb8e7a) (w 0x16942e74a158a2a 0x281e17c8a06942f 0x5400680110ce1 0x169c2e24a198ee6)) (q (w 0x212642482b89437 0x287618c80eb1015 0x173250fc38b079d 0xfbc1d24a218a82) (w 0x364511c4470892 0x123c32a40098012 0x123c32c4a25892a 0x102420d4a27892a)))))) (q (q (q (q (q (w 0x217412a84109453 0xc5e0bc88e3062e 0xa9242ec47b0949 0x1cb2515c18f0316) (w 0xbd44744a2d88fa 0x149c441499f933e 0xc64156488388fa 0x28c618c8a2a945f)) (q (w 0xd6a519c59f0b65 0xcd44244a358602 0x139c12881d29093 0x267415341d389da) (w 0x28de2ce87b2933b 0x255204dc0890135 0xc4415349558696 0x21c04b4a3981d6))) (q (q (w 0x28f603383cc9477 0x12d251fc0eb0555 0xe92520c38b0a62 0xe543d14a4387e2) (w 0x6e415b45318a62 0xaea523c333148b 0x17a44d38a498376 0xf12525c6230c3e)) (q (w 0xe3c4cf4a4d874e 0x293e0e082c8933f 0x29461cc80c50875 0x294e273812909d1) (w 0x10ba149c0530525 0x17fc07f4a558166 0x59c25140ff800a 0x296607e81be94af)))) (q (q (q (w 0xa9a52dc0ef058d 0x150c3e64a5d81ba 0x2986293855a94bf 0x25c2531c3ad0df1) (w 0x1244b349718b12 0x2996015866692cf 0x1bda533c2ff106d 0x17542ca4a698a02)) (q (w 0x5d4084813894d7 0xeac26d4a6d80d6 0x11c09d4a6f8a8a 0xd941564a71826e) (w 0x29ce01580350276 0x6c253ac96f0995 0x29de15481b191e2 0xda253cc5390b89))) (q (q (w 0x246c3ca427184e2 0x3bc16381b51237 0x1e7c53dc95b065a 0x267a53ec3ad09fe) (w 0xeb4483499f8a0a 0x2a0620f879494ff 0x2a0e06d80710265 0x2a1628484ab098d)) (q (w 0x2a1e0448247012d 0x199a4bac25512e9 0x199a544c10f0222 0x7444694a8b81aa) (w 0x161c4c3898e951b 0x26944594987850e 0x1443334a8f861a 0x2a4616582c9015a))))) (q (q (q (q (w 0x161428484ab14a5 0x2a5607c84589527 0x2a5e2c285090b25 0x1d4c07980f70bd9) (w 0x101a54cc659079e 0x151c1d484018802 0x238e54788e2880f 0xda2547c38f0971)) (q (w 0x10e254dc179134a 0xc8c46f4a9d871e 0x237e07389728647 0x2a7e25384f5096d) (w 0x1282545c0e71515 0x1292550c477091a 0x11ac21b4aa388fe 0x61c15b4aa588ce))) (q (q (w 0x14044ef4aa7830a 0x12ac2c1474b8e96 0x20fe03a883e93bf 0xab4153828b1415) (w 0x2aae0b4811e9553 0x15b2554caa90895 0x15045494aad84f6 0xde428383c4955f)) (q (w 0xc842e14ab186ee 0x2ad60d382ac9567 0x2ade1bd837910dd 0x3bc55cc177026d) (w 0x2af6262844a9577 0x67255fc59b0ad9 0x5bc09d4ac18c16 0x54c01281349587)))) (q (q (q (w 0xcd41aa402581b6 0x2b160338124826b 0x1742563c17706d9 0x1dc0994ac98926) (w 0xcd41ab4acb82ea 0x111c1f78448959b 0x2b3e19a87b287df 0x2b4629b83a30995)) (q (w 0x1f6a567c59d159d 0x1bc0f54ad38926 0x2b5e1a3836895ab 0xaa256cc1090265) (w 0x10b42234adb834e 0x2b7e117853e95bb 0x16fa570c4ab0995 0xc044574ae38af2))) (q (q (w 0x2b9e19a82b895cb 0x2bae07c8ae984f6 0x165a576c22d0a7d 0xbfc14d4aef8a1a) (w 0x2ade55b874695e3 0x1a2579c193099d 0x72c0f440698be2 0x2bd607782ba8be3)) (q (w 0x7a257bc28f0599 0x161c2cb4af98392 0x1714292855e95f7 0x2bfe0b5835a95fb) (w 0x278a580c45f0b29 0x7241664b0385fe 0x2c1e07282a8960b 0xaa2584c5870449))))))) (q (q (q (q (q (q (w 0x271a585c1a701a6 0x13b24e3c37d06f2 0x21b2586c4e9121e 0x3bc4c54b0f834e) (w 0x2c4e22184ca9623 0x1eb614380bb0f59 0x19aa58ac7b90575 0x19aa58bc0d301c2)) (q (w 0x155258cc0d101b6 0xa241524b1b8496 0x99c3f14b1d834e 0x2c7e2c482c88fc7) (w 0xf3a590c89509d5 0x1faa591c3e908ce 0x6ba592c3390676 0x8fc0de4b27806a))) (q (q (w 0x1b7a594c4db09be 0xf941e24b2b8956 0x7ec31a8306965b 0x128a597c24305a6) (w 0x29ba598c3cb0232 0x21fc50d4a6f89fa 0x3242f64a1b841e 0x11f44744b338182)) (q (w 0x4400a8678966b 0x17ba59bc6b1001a 0xae259cc42d01b2 0x83a59dc0f90f72) (w 0x16fc1168b3d85c6 0x42c1634b3f8b86 0xc401381e29683 0x1a2e345829c9687)))) (q (q (q (w 0x16da401c1091005 0x118409b4b458606 0x9fc01180fe968f 0x10cc14e82a104f6) (w 0x2cae2858b2a81ff 0x16e2560cac10c3d 0x2d26181829b0432 0x3f415d804508b5)) (q (w 0xcd4249882e9697 0x61c0c2883a969b 0x60c0c38af0969f 0x2d4620f856c95e3) (w 0x61c22f86cf0d96 0x1e825a9c59d0312 0x1d435b4b558926 0x4ec02381050c86))) (q (q (w 0x1b945a98ab902ee 0x2b2c35b4b538baa 0x124c251816b0cfe 0x2ec5a986c30d9e) (w 0x2d5e28786b68cff 0x2d660c381850575 0x19fc077810b0d7e 0x2d6e08886428cff)) (q (w 0x137a5aec0e70c85 0xd0c52744df875a 0x2d860c0831096bf 0x137e0c4818509bd) (w 0x27624b4c45f12d1 0x2d963698b638a4e 0x1adc285893d0dad 0x24f62798189030a))))) (q (q (q (q (w 0x2d923aec0ed0eb9 0x2a3a49ec4f3127a 0x20625b3c1890306 0x206649e86e5050e) (w 0x2da60d383270549 0xa1c5b48b670da5 0x1b2c49e86e509e6 0x255240cc6b71032)) (q (w 0x3545ae493d8b12 0x255614382cd038e 0x2d6c0d2802703d1 0x2b440c82c316d3) (w 0xb240288b5c8587 0xa1c4aa80ad0586 0x2b41628b688587 0x206a162c2c31032))) (q (q (w 0x1b6c5b049558686 0x2d8614382a516bb 0x704163824903c9 0x2066162881916c2) (w 0x2d860e0834b058d 0xbcc0e380af0c85 0x2d841078349058e 0x206401882a3033e)) (q (w 0x604161856f058a 0x2d6a057c2870db6 0x7041a582c7021e 0xa9c15481a516ba) (w 0x247a057c0af050e 0x2bc35b42a3839a 0xb0e3e78458815f 0x190a162c5810551)))) (q (q (q (w 0xbce0068011002a 0x1b0a3e7c32d154d 0x3e45ac4819969e 0x2d661f383c4923f) (w 0x2d6e0578b4f0d7d 0x195a5aec473093d 0x26b43f146578c62 0x1b6c0c0817306d2)) (q (w 0x2a9c19686b70636 0x2bc35f8b4f0d86 0x2da60cf81e4935b 0xe8a5b5c527096d) (w 0x2d5c5b24b6d87e2 0x2d5e27989ad0dca 0x2d460c4818716a1 0x2dbe28684df0dad))) (q (q (w 0x1b940c1818916d5 0x124c4644b6b935a 0xe1c53a4b718b3a 0x107c21b84350176) (w 0x1b945ab86cf08fa 0x2dac36981a7135a 0x8942ba8b0694eb 0x1afc48f86ce96e7)) (q (w 0x2abc36b4b75815e 0x1a62557c5cd1192 0x29d43658b7316ea 0x2dac3698b57034e) (w 0x167424985cc94eb 0x29d653a86b696af 0x2dae2818aaf0da5 0x26b4372859d14ea)))))) (q (q (q (q (q (w 0x1efa53ac6cf0926 0x248436147bf88fa 0x14045b1492196b6 0x1b844d686e50da6) (w 0x5dc56b49ad94ea 0xc2e1858b1c94eb 0x2d6c36183191241 0x1f8c05786bf0f9e)) (q (w 0x6045ad86c30616 0x2be4d686b70db6 0x13a43e7c4131129 0x43403781329243) (w 0x1d41478642935b 0x7244d68133059a 0xefc56bc10b0b12 0x13fc26f43bf935a))) (q (q (w 0x2d6c56b86d696b7 0x2ae25b1c6b715af 0x61c0c2845f15ea 0x2dd62eb836c9573) (w 0x16ac55c8aa7065a 0x2d8a55cc6c302fa 0x1fba5b1c6c302fa 0x2d8c370845f16a6)) (q (w 0x1b0c17a8ab90d7e 0x60c06f8af10536 0x61c05786bb0d96 0x16c455789d89573) (w 0xa6c2498b6b093e 0x61c05786bb0306 0x121c24282f28b63 0x119422342f38db6)))) (q (q (q (w 0x2abe2858b6493b3 0x12ac595841309d1 0x2abc4ec82f316ca 0x137c35b86d70392) (w 0x6242b6841d0a0e 0x16c4370829f0176 0x2ae40c181870d96 0x1b5a179c0af0d76)) (q (w 0x1b84179858916b6 0x246435f42f38b62 0x61455c869905e6 0xb22179c59d030e) (w 0x16745a844df851a 0x16bc2b642f385e6 0x2bc48686ba8b5f 0x27662828b668b63))) (q (q (w 0x2abe1fc822f0a79 0xefc36b8b2b0da5 0x2d1a1dfcb5b13b2 0xefc35f82bb01de) (w 0x1b842188187030a 0xefe2d886990d6e 0x1aec0c18187053d 0xefc05d86d3815e)) (q (w 0xefe2d8869902de 0x24c22d8c0c7086d 0xc842e189d988e6 0x6240c38abe9573) (w 0xbcc372841f1572 0x2ae62798b6e8313 0x164a0c4c1891031 0x1afc35b85871572))))) (q (q (q (q (w 0x1a620c4c3bf0312 0x61c486829f0cfe 0x19fe05786bb0306 0x62240cc46315f5) (w 0x22a20c4c3bf0cfe 0x1b5c34c8493075a 0x161c2c2845f0d7e 0x62436585930b32)) (q (w 0xefe17986e50baa 0x248a33fc5790895 0xefc36186d782d2 0x2d3c58486be8dcb) (w 0x62436586e50d32 0x1adc55c83bf0d86 0x10b40a280b8877f 0x1bc3f186430522))) (q (q (w 0x604099836900ea 0xbd435b81770db6 0x61c36980bb0536 0x1aec0c486cb0306) (w 0x229a05cc699015e 0x224c361414584d2 0xaec19680ef0172 0x1aec0c38185154e)) (q (w 0x5bc34c40b9815e 0x1b8436980bb15ae 0x2e435f8699077e 0x6062d1856c8173) (w 0x228a05cc0b90d6d 0xcf441741858926 0x18cc31c84a3022a 0x7dc0f981f1060e)))) (q (q (q (w 0xa6c47b849305e6 0x61c24986d3123e 0x2e405786bb0306 0x2e62c482a2815f) (w 0xb0a0c1c28d11f5 0x3bc2bf845d1296 0x124c2c482c70592 0x6261c38a84830f)) (q (w 0x4ea057c0af0d9d 0x1641e641f180ea 0x50c2d4858283e7 0x198205ac2f1016a) (w 0xdf432d41f786fa 0xbce1be865c8547 0x197a1dfc37d0951 0xfe456f44a986fa))) (q (q (w 0x18e60728b1687f3 0x294a27bc4f711ad 0x16144ef46438b0a 0x197628a8b228cb7) (w 0x1d3232fc4f51391 0x120429846618a06 0x14d628a85348a63 0x28d234cc03314e5)) (q (w 0x126420346b784be 0x13ac2b884ee880f 0x13be1458b0a89d7 0x1e52004c42d0011) (w 0x67c4fe46bb8926 0x11d423d83ce8d7f 0x27fc2bc8abc8d87 0xc9c24485c30b8e))))))))) (q (q (q (q (q (q (q (q (w 0xd452146cb81d6 0x27fc2e385790896 0x122407583270ffe 0x1b4e55781528d9f) (w 0xbcc2b646db8b8e 0xeb407d82b30bda 0x115c22c879f075e 0xe3c1c880af156e)) (q (w 0xace20f8435083e 0x21c2370c19b053d 0x2ccc36146e5883e 0x1d3605788710872) (w 0x1ffe16982d5056d 0x8e411b887b09b9 0xd426183a4846f 0x130e1d684da8473))) (q (q (w 0x10744cd487b894e 0x482451c457078a 0x1df450648a781f2 0x235e2b384369153) (w 0x7a2486c0f308b1 0x129248fc06f038e 0x14a425a494b88e6 0x5824cdc5670716)) (q (w 0xa0c15d49c982de 0x231421a49df81f6 0x17d406548c58902 0x2c1a065c0af0bba) (w 0x28ba0d8c0e50362 0x256a4ffc0e5034a 0x209a506c7790926 0x149c54f482781ca)))) (q (q (q (w 0x8241338a74946b 0xc64156819f1456 0x59456c4a5381ca 0x1bc2258473094a) (w 0x83c1ea83e1074a 0x28ac55a89ff14a6 0xa9c144828b0b02 0x39418c82ad033e)) (q (w 0x294e293899493ff 0xf32539c52713b5 0x5400b4a758042 0x4634a8011001a) (w 0x127a00ac47d093d 0x1572234c46908d6 0x2c0254fc235047e 0x8ac59e4aa78bb2))) (q (q (w 0x9040a6814f04a6 0x104080415d82ba 0x22115c2b9056e 0x1faa004c0d90e92) (w 0x12e425b83e70a56 0x125c2e64253815e 0x1edc2e747498b46 0x125c24c87ea955f)) (q (w 0x9f43d44ab9815e 0x2af62be844a8f53 0x177248bc0af122d 0x2bc00245dd815e) (w 0x178605785e0800b 0x17b2428c0af10a1 0x2bc2f145ed815e 0x17a605785e88bc7))))) (q (q (q (q (w 0x1892311c0af0c45 0x2bc30f4625815e 0x179e05785e68c3f 0x7ea30dc0af0c35) (w 0x2bc3a941fb815e 0x26ce05789b28ea7 0xc223f5c0af0fd5 0x2bc0674309815e)) (q (w 0x28260578a08819f 0x292a4d3c0af134d 0x2bc54c4a4b815e 0x2afe0578b2e9533) (w 0x3fa56bc0af1649 0x2bc34540ff815e 0x2b7e0578b328d17 0x1aa2057c0af1581))) (q (q (w 0x1d62560c77508be 0x71c0f54af181a2 0x143c3bc4b0b80de 0x16143924b178a1a) (w 0x2c9657d85971647 0x2cbe3f5838b0969 0x2cce35680770d25 0x2cf62f48617037d)) (q (w 0x188a332c6310cc9 0x2b043af4b4f8bd2 0x1ec41664ac18b16 0x72428584e896a3) (w 0x1dc0f14b538956 0x15ec0e082cc96b7 0x286e2e28a1b0ade 0x169c16681c1041d)))) (q (q (q (w 0x4e25b1c56f0af6 0x2bea5b2c17b00ee 0x1bc09c4b678a1e 0x2a3e2538a8e96d7) (w 0x13725b7c5ed079d 0x21f25bbc2bb0ad2 0x7925bcc1b90676 0x16fa5bdc1eb0052)) (q (w 0x8b40a94b7d8af6 0x63446c422f845e 0xa7400f87ae91b3 0x151c2ac47af8536) (w 0x12641d4845696ff 0xebc56f82f29703 0x17843ee4b83875a 0x32e05180ca8fbb))) (q (q (w 0x2e16248848d0cb1 0xb1c16581c11119 0xe245b7488d8b0e 0x2c162c48b04970f) (w 0xae25c4c50d0df9 0x190a5c5c27b01f2 0x2e26290851f1712 0x17025c6c1c909e1)) (q (w 0x2d4a5c7c51d0a46 0x124c3cf4b918b12 0x22525cac32d1727 0xe1c5264b978096) (w 0xadc0da84c709d6 0x9ec4ca85270efa 0x2656290851d0a3e 0x1ca44cbc589132d)))))) (q (q (q (q (q (w 0x2656290851f132a 0x26542858a531151 0x1e34283832d04b6 0xf541ef83db1712) (w 0xd7428e852312c2 0x13224b0c6fd06c2 0x149c3be87d70a16 0x82412d855f0dfa)) (q (w 0x1c54290851d041a 0xd745c7879112c2 0x2e243c683610a0e 0x1f5e0ee86fc841b) (w 0x6fa4b0c47d133d 0x22542784995847e 0x167424982b2933f 0x4e4056813a8567))) (q (q (w 0x294e53f8772949b 0xcb451b4b898ece 0x2e3a106c20d0f0a 0x1e421aec35d06c2) (w 0x2982106c35d041a 0x31c090435d8a86 0x2e3e29787ea94c3 0x4ca5ccc5751321)) (q (w 0x96c4ab4b9b81be 0x2e761d683c492af 0x2c525cfc3a709d5 0x16fc3c84ba181f2) (w 0xb441d389089747 0x2e9e2c484f1174b 0x443b9849314ad 0xf7c59b86fd04e6)))) (q (q (q (w 0x240a59bc3d507b6 0x131a5d4c2bb0ad6 0x131a5d5c5210a3a 0x1e32593c4c9164e) (w 0x1e143218bad8a0e 0x2ebe28f852112ae 0x13ac0ecc1d90991 0x2eac1c383c5074e)) (q (w 0x1e14290851d0a3e 0x2ec3704bab92ae 0x188c0bb85e90266 0x1dcc4ef80fd0672) (w 0x3bc15b87510a26 0x90c5d8c27b0576 0x76c394827b056e 0x255c3c281b50392))) (q (q (w 0x157c295855d166e 0x2ebc5d588a904b6 0x2ece1ed83d507be 0x12c00381b303d1) (w 0x80c5d984eb1642 0x1e1429083db0a3e 0xa545d78bab12ae 0x36c0994bab8dfa)) (q (w 0x3bc55f82b8975f 0x1f9414d80bb0266 0x116255fc27b069e 0x109c24b8bb381f6) (w 0x18442f086210ee6 0x12cc1e6805d037e 0x151c5d88abf0336 0x14a43a885130a92))))) (q (q (q (q (w 0x171a02ec5270a56 0x5941b383631296 0x78459b851d00ba 0x157c29387910aba) (w 0x96c27982730022 0x2eac37e850b1152 0x1e141ed83d507be 0x43444a401192ae)) (q (w 0x1ca42c482c709e2 0x2eac37e81dd0022 0x83429083db0a3e 0x4659b89570f0a) (w 0x17606980e107c1 0xd8e029804f1391 0x146028804d1391 0xd8a1b3c3db1129))) (q (q (w 0x2cdc10687c90916 0x8361b38773074e 0x2cdc00888270e29 0x1d9c1b380530096) (w 0x1f5c273404b841a 0x4438a8b9909e2 0x1e1459b85210a3e 0xd32008c04b12ae)) (q (w 0x8240b88053009e 0x212407c86b08097 0x13e008873d02ea 0x83624980f91091) (w 0x2e8a1b1c4930ee5 0x127c2af84730a4e 0x1434285877d0bb6 0x96c28e852309e6)))) (q (q (q (w 0xd9e1b186fd0022 0xf56290851f132d 0xf6c275804b1641 0xcd41ac816b0d2a) (w 0x147c1b383d50e52 0x4439e825b0a42 0x23fc15b404b8dfa 0xcd402581b50d2b)) (q (w 0x1bf41ea872906c6 0x12e008873d06ce 0xd9e07c89bd1205 0x12c2458a13058d) (w 0x1ac406f8aca8faf 0x1d9c3eb872901f2 0x115c22e8563083e 0x44104820304ee))) (q (q (w 0xa4c1d3848b0dfa 0x1563b980550096 0x94c30882170c35 0x15242b085a3037e) (w 0x174c3ec80410a8e 0x1a5442481351406 0x96c3a88513066a 0x13cc025848b09a2)) (q (w 0x4439e850b0efa 0x15444a42538dfa 0x16245c6405587b6 0x13aa149c5210a3e) (w 0xa4c394851f04a6 0x6d442542538dfa 0x1cf4149872904a6 0x12c24586fd0022))))))) (q (q (q (q (q (q (w 0x96c3e5404b80aa 0xb2202ac04b0f0a 0x86c25b4253850e 0x5a41ac47cb842e) (w 0x4445a873c8faf 0x12c5298784904f 0x44c231484b8ece 0x255e48482c6916b)) (q (w 0x255a4cbc7a70f29 0x5a410687290fd2 0x1dcc3588493075a 0x1cf412d884b08be) (w 0x1e3402587850022 0x13d41ae47e980aa 0x2bec413872886bb 0x209e02a878d0fd2))) (q (q (w 0x4ec526803107c1 0x7a4249804f14da 0x9dc39480770ee6 0x44104820315f6) (w 0x1543c688270d62 0x11f444f40118fd2 0x1561d6891a809f 0x80e1db80fd12b1)) (q (w 0x2b2a008c0110df9 0x1d9a1f0c0d1020a 0x96c2ae47e99502 0x1e14008854309e6) (w 0x15d415240118096 0x212e1968a5a904f 0x76e02481db03a9 0x148428e81dd03b1)))) (q (q (q (w 0x26043be41d98022 0x6d4025878503b2 0x4637e87730022 0x1e12025c59d0b69) (w 0x1484321845f1712 0x21320ecc5990a3e 0xeb40eec54301f2 0x226c3c284fd0ee6)) (q (w 0x21320ecc1d90d62 0x31c54e489f8a86 0x255e1c787d29237 0x7660ec82ef0e51) (w 0x13f44accb3108b9 0x2dc43c84981875a 0x147c32187850baa 0x7663b981d90a42))) (q (q (w 0x1ca4526c3350ba5 0x150c0ec873d1612 0x148428f86430f0a 0x1e12529c7730926) (w 0x148428f86430fd2 0x147e52987730926 0x1cf428f86d70d61 0x20da0ecc77303b2)) (q (w 0xeb4484451f88fa 0x1fa62a1887a8a43 0x197a41bc3351591 0xe3c25a4909875a) (w 0x296e253852714a7 0x1e1427987e90ee5 0x764287877d0a1a 0x1df647b873c83b3))))) (q (q (q (q (w 0x1bf23f4c38f1105 0x37c09b41d983b2 0x14ac29487ea9107 0x2afe23b849e94db) (w 0x2dba53ec49314f9 0x9f414d4ac9817a 0x12542a585cc9643 0x28260108a08966f)) (q (w 0xeb4212849708ad 0x2e3613f89b29713 0x10b4147810f1275 0xf341f284a49277) (w 0x2e8e4d3811e9733 0x1e625d5c331142d 0x148c0b4873d0642 0x119c2d94bb18a3a))) (q (q (w 0x3dc2f64bb58b3e 0xbec2da4bb781e6 0x11fc3f54bb98b42 0x1e141d382929777) (w 0x13ec1ea8784977b 0x1bf40ec878d09e6 0xb1c029889487ab 0x1e361ed81c90526)) (q (w 0xc045dfc25f06a9 0xa4c1d389589783 0xa4e35883d50dfa 0x3bc0da898b0ef9) (w 0x150c2b082c309ba 0xf5414987851192 0x8542ac43d58d62 0xf543b9477d8aba)))) (q (q (q (w 0x1d9c5d884a287ab 0x1ac407c87910f42 0x25660ec8bac8d63 0x128c0b2832106d1) (w 0xcd439e832d0022 0x2eb63c883d50e52 0x1ca414988070f09 0xa4e5d687730d62)) (q (w 0xdbc56b82f5115d 0x127c0b2847708fe 0x175c2e685470946 0x443a885130b3a) (w 0xcb40ec82930b56 0xf5439483350e7a 0xf12149c2930f3e 0xd8c14943d58716))) (q (q (w 0xd8e23988a48527 0x3e401f803d1751 0xb7616e813c8d63 0x672457c61b0c21) (w 0x251c2da80230a5e 0x14b42ac49478542 0x22be45781be9753 0x188a5d6c1930f49)) (q (w 0x1eca5d8c3370662 0x2b2c0ea49419282 0x162402882eb00ba 0x8243cd82c702c2) (w 0x146149810b07b6 0x24202ec41f1189 0x824565813300de 0xd3406e829307b6)))))) (q (q (q (q (q (w 0x1eca048c2090526 0x162416841d58b4a 0xbae015844c8413 0xa4a462c0e91265) (w 0x6d415e49338216 0x14419689969787 0x24cc1438b050f0a 0xf6c24d84930dfa)) (q (w 0x146249885507be 0x212407788550121 0x126c1a780510e52 0x1bf424983df07b6) (w 0x24606e8b4680a3 0x1d9c3d080ef02fa 0x1bf4028873d13fe 0x1460ec84930526))) (q (q (w 0x23241edc56109b9 0x1543c243df8a86 0xa4c5a0878d036a 0x21bc3ca8bbc8ecf) (w 0x124c3b3832d0f4e 0xbf40ca829a8ecf 0x6fc308861b0bc2 0x174c437823f09b2)) (q (w 0xcd407d80fd0f4e 0x144c13d88491126 0x6562498a030ea2 0x1bf40ca87670e51) (w 0x1712028c0510e2a 0x148c49884730642 0xdc42eb81958a3a 0x1cf414981770022)))) (q (q (q (w 0x1e42008c1d900a2 0x1cf40088b95032a 0x11dc3f5401180a2 0x65603a8bae80a3) (w 0x4e20ecc0fd0bc5 0x6ec101429388c2 0x8ec12184dc8377 0x864108855e8407)) (q (w 0x8ac00285fe89bb 0x147601583a28a27 0x220a291c21b0abd 0x5ac4a545ff82fa) (w 0x1c560b588ee8dfb 0x464ac80110ee5 0x188a394c0430195 0xa142b6473d842e))) (q (q (w 0x1f320fcc51b03f2 0x14640fc428587fe 0x124436184a483f3 0x140fc87518946) (w 0x5a420f80f7176e 0xf3c1ca8434800b 0x124424685ed0d86 0x48c3d0845b007e)) (q (w 0x1bbc37d8169000a 0x107c4ab80c5017e 0x1b0c4384005852a 0x240c1fe8ab70bda) (w 0x31407c87a1083e 0x1437d8957017e 0x107c0028903075e 0x7e65db86c2800b))))) (q (q (q (q (w 0x10dc24e8491023e 0xe640fc4395883e 0x1bbc20f84370872 0x1be41d987ad0df6) (w 0x3bc1a2879b0b12 0x1bb420f87a108ae 0xe520fcc6eb000a 0x1bec20f84390732)) (q (w 0x279a0fcc6ef03f2 0x1c0418c82ad0326 0x1bac0fc80bb13ee 0x2d52002c0050dda) (w 0x1600281f981f2 0xdba1ccc5a10b69 0xcd42e7476784b6 0x1e16109855e8ee7))) (q (q (w 0x4923c6cae50fd5 0x10e422b83c302d2 0x4823cdc41f0f23 0x4923d6c45b0786) (w 0xe5424e8849803a 0xe5620f8439086e 0x1e6e37d86ef0f36 0x134107814102b1)) (q (w 0xb1c1918a8b048e 0x1bac40583451202 0xc6435c80ef01f2 0x1eb421c404d8022) (w 0x5cc02647ad883e 0x1bdc3cd86ed0f5a 0x2edc3a84005800a 0x31437d86ef022a)))) (q (q (q (w 0xebc2f64005800a 0x24d43d0404d879e 0x7ec31a4005800a 0xea41e74635860e) (w 0xa823a8c379176e 0xcf23cdc2fd032e 0xffc12183cf0c82 0x159413e85cd11fe)) (q (w 0x494011816911e6 0x115c07c83c30ea2 0xf941ca84750f42 0x1bec06384370872) (w 0x107c00286e90dde 0xe5606e8816800b 0x2dba320c2f90731 0x201a3a8c3910752))) (q (q (w 0xb2a1efc3df12fa 0x1eb62b7859b1426 0xcfc1a1818d041d 0x220e00882cb059a) (w 0x23be28d85190ad9 0x17441ff85a3079d 0x2e0c0c049038ba6 0x107c1c783890ea2)) (q (w 0x15242e941818182 0x252e29c84cc9267 0x1a8202bc08700ad 0x1742043c69f13ee) (w 0x7da4acc5a505a6 0x25f61d483ad0caa 0x19624f3c3210e35 0x2c82240c48108f2)))))))) (q (q (q (q (q (q (q (w 0xf9c2dc49f785f6 0x115c01087289517 0x2adc20f87a1086a 0x2c8601d83ca8e53) (w 0x2dbe1c483af0ea1 0x2e0e1e783e70abd 0xb225cac3e70a69 0x2aa5d7c18f031a)) (q (w 0x4343374bbd81f6 0x19ce07d8672978b 0x83a5e3c0190799 0x441a3420f8022) (w 0x219e0088866868f 0x221a340c0110d01 0x4445948878022 0x21fe008887e9167))) (q (q (w 0x2162188c0110621 0x4420848598022 0xef600883bc8823 0x262249fc011127d) (w 0x4418949898022 0x36008800c8627 0x2572105c0110415 0x44400495d8022)) (q (w 0x269600889a49003 0xc5a51cc0111471 0x4454d43178022 0x238e00888e29537) (w 0x1f8a59fc011167d 0x440ae47e38022 0x2236008888c82bb 0x236250dc0111435)))) (q (q (q (w 0x445b148d98022 0xac6158856c8023 0x2d8e55b80a30fb9 0x27aa5e4c1050cdd) (w 0x44416345a18b42 0x2f2e199862293d7 0x203640688ed0b71 0xc122d6c5ad136d)) (q (w 0x28ac10543058bce 0x23b6002869c8417 0x2032344c1730d11 0x9ec5a5480d8a4e) (w 0xaa25a5cadf136f 0x1eba5e6c18f0316 0x1f8c1b44b499692 0xdc25e8c347179f))) (q (q (w 0x68c0f64bd38fc6 0xdb419f87e297ab 0x1f8c4cc4bd786e6 0x26665eb830f1312) (w 0x2f6638180c70d41 0x2ca25a5c41f1695 0xbfc2dc4bdb937e 0x17b401f845a97bb)) (q (w 0x5a405f8bb70246 0x159414d4bdf883e 0x2f8e0b78b4697c3 0x142c5704be58216) (w 0xbdc17e862295c3 0x2f865f085b697cf 0x116a5f4c0bb102d 0x1aaa5f5c0fd075e))))) (q (q (q (q (w 0x14f25f6c70f018e 0x54c2e2807d00fe 0x4c005867497df 0x83c040867497e3) (w 0x54c0a78141027e 0x3145ef408197e2 0x2fc617c835697bf 0x25a5f9c1a715c1)) (q (w 0x54c0aa887f04d2 0x25a5fac07b029a 0x2cac3a74bf78112 0x4343fc4bf9874e) (w 0x19cc16e8bbc8ff3 0xa7c21c80230bc6 0x107c4db827b1696 0x21fc04042dd8c0a))) (q (q (w 0x50410740818d82 0x21fc0a9814f00fa 0x2d2e56f84388c0b 0x23425fdcb2b0e71) (w 0x67c4414bfd834e 0x83a5ffc2ad0fc2 0x2f3a1a4c34b0692 0x1bc1494bcf8282)) (q (w 0x15ec0d38bee8527 0x2fbe19382a7055a 0x10e2600c0ef0f41 0x107c5ef8bb71092) (w 0x2f7e0648b629093 0x242601c165168d 0x67c468409182de 0x301e11785c4980b)))) (q (q (q (w 0x2f7a604c16b0945 0x572605c4570086 0x3cc5b7415d827e 0x3540738678981b) (w 0x162c2188090981f 0x1cb2608c7a101de 0x31c5ef4bc5978a 0x107c22b8c138086)) (q (w 0xa3c5824c158f42 0x306619f820e982f 0x5a425088490d85 0x306e1438b049093) (w 0x3076199825d06b1 0x124c2308abb0f41 0x2aee476858b0862 0x19cc60fc23b037d))) (q (q (w 0x37455d49df93be 0x2aee37686e911da 0x124c610c1150945 0x124c23e87289847) (w 0xd1c42a83688e53 0xab4144819f0fc6 0x1ca435a831b054e 0x308c34d869f0d46)) (q (w 0x124c3d08abb0176 0x64c29284b68e53 0x27f435f8a1b094e 0x1a6c35a86ad0d56) (w 0x1a8418c8bfd1836 0x2e041c88a990d46 0xde424987a101de 0x10e41f287bf10de)))))) (q (q (q (q (q (w 0x1ca421b847508e6 0x1a7a42acabb083e 0x124c3d08855181a 0x11d421c886f06f2) (w 0x215620f8729086e 0x67c041857b0fcd 0xab40a982a717de 0x3ec5b747e78f3a)) (q (w 0x10e421b847510aa 0x1e8443783790e52 0x2c7a394c41f0926 0x2f3c0a748558392) (w 0x286e0a08bd093fb 0x72436f857f0591 0x53a5e8c3450b12 0x9cc0414bef9436))) (q (q (w 0x2fbc0a5836907ee 0x7da041ca1b068e 0xb6c2d6856d09a6 0x16742e689590732) (w 0xe660378ad885b7 0x76a0aec10502b9 0xda409981c10392 0x76e1a2810b1682)) (q (w 0xdcc1fbc26d068d 0xd0c60c44d3958e 0x124c60887288b5b 0x2b1e0be87049437) (w 0x10c456ccc01168d 0x1ca42498ac70b16 0xa4c33d4bef9436 0x1e8407780db01a2)))) (q (q (q (w 0x1ca4563858b0862 0x286c2498bef1576 0x1ca62c4824c8527 0x298a50dc391170d) (w 0x1ae437588870b12 0xe5c5e3843894c7 0x6fc30886210bc2 0x168c1ff84d9047e)) (q (w 0x1f6407d85d30d2a 0x107c22b8043066a 0x37453143978f42 0x1e8422b80ef072e) (w 0x107c37788ed0926 0x3142f648ed8526 0xddc50d40bf817e 0x1ab459586aa94c7))) (q (q (w 0x2b1e2a485ce9577 0xf220aec01302b9 0xf261d7845b0076 0x162c2188c030945) (w 0x37424987a101de 0x1a8460d86ac970f 0x1e8407783ad1092 0x107c5c0845706f2)) (q (w 0x2e1c149849311da 0x124c22b8379072e 0x2d4a424c293083e 0x23b62c48b2b121e) (w 0x12e419685610ba1 0x724387801f058e 0x1c1c3a78bf90196 0x3bc42487030dd2))))) (q (q (q (q (w 0x107c21c84570086 0x32e08984930f42 0x10e40658c230d3d 0x124c3d0841f1092) (w 0x32c5fc88c08197 0x107c381849308ae 0xe5a065c8490dd2 0x212438380cb0926)) (q (w 0x72c04040cb8526 0x155c1aa4081838a 0x22fc10742938b9e 0xef45e743978692) (w 0xd564f683548973 0x251a2abc0bb17c5 0x15242ad484985fe 0xd2443f8c068ab7))) (q (q (w 0x15dc2bf82d10696 0x3242f18480917f 0x230621c84350182 0x18ec16d88490679) (w 0x120431086550c16 0x167402e843308f2 0x1f341ff88c10486 0x107c55b84570086)) (q (w 0x3040648b4e80bb 0x20e421b8b4512b2 0x1f34021824300ba 0x1e7c55b87a108ae) (w 0x124c065841f0b3a 0x63c58286d880bb 0x32402187dc85b7 0x10e422b80c70182)))) (q (q (q (w 0x32c20f8ab70f42 0x2fec45043ff8926 0x186c31d833c88f3 0x9fc0ce829e8903) (w 0x3fc3ee860d05fa 0x10cc1bb80cb0d86 0xe3c1c887a10086 0x124c20f84571702)) (q (w 0x19a4595867681ff 0x2844a7813900de 0x3bc08987dd02ee 0xeb423080ff08f2) (w 0x162c2188391071e 0x44c1ff843306ee 0x107c22b8043074e 0x2aea23cc4930f42))) (q (q (w 0xe9c1d684751532 0xe3c20f84571702 0x11e41f283770722 0x19d223cc49307fe) (w 0x2840be802516d6 0x11d422b8b6f13ce 0x3fc077871b08c2 0x162c20f84310f42)) (q (w 0xffc1bb84730926 0x44c02e84790e5a 0x115c23a8b6e804b 0x9435087a101e6) (w 0x107c1ff837708f2 0x302c3d040258926 0x107c21b85b10926 0x10da012c0cb004a))))))) (q (q (q (q (q (q (w 0x85c0ce405d97be 0x183414f829d0143 0xe3c5b786c304fe 0x11d420f8b810722) (w 0x115c37783ff0866 0x94065841f0926 0x10c00280cb00ba 0x943d0841f08ae)) (q (w 0x26542e940058926 0xb7432c402590fa 0x2e04361847b08ea 0x140658ab7083e) (w 0x124c0c087c880bb 0x9ec02e8435086e 0x32c55b841f136e 0xcb442a4005800a))) (q (q (w 0x146c26185cf0f06 0x1dea02ec5190a2e 0x2fcc3bd40cb94a6 0x145c2618783071e) (w 0xe1c00286fb0a32 0x1dec05d8ada81ff 0x9e407f8a150872 0x1bec28c851b0ada)) (q (w 0x3fe0028713083e 0x9ec393827900b9 0x146420f851b0ada 0x1600286fb01fe) (w 0x24fc02ec2670779 0x1af207fc17d17ae 0x293a0c0c18b10da 0xa9c47883110692)))) (q (q (q (w 0x1d6216ec2870b0e 0x13b21ffc111021e 0x1f2628684799242 0x13b23eec50d1619) (w 0xfe401b484991ca 0x60416e4037899e 0xb761a582c88303 0x21565658c090d09)) (q (w 0x2152450c01914e9 0x95448748558176 0x1e82490c2c71183 0x1aec38849479846) (w 0x90c10d8304929f 0x26de2318a6a932b 0x2f9250acb5f0821 0x11f449c4a4f8862))) (q (q (w 0x1e4c52786b302d2 0x301240bc005102e 0x24e61a583490622 0x1d640e383ff058e) (w 0x1b8c40b80d501ce 0x24e41644817800a 0x161c14383110382 0x1f7427286d8949f)) (q (w 0x293c1028191031a 0x19da3eec0ef0b0e 0x19a416481c9151e 0x64c2c381110692) (w 0x28ac529c19f050e 0x39c3ee88d117fa 0x1f7640b818101aa 0x263c166818d1271))))) (q (q (q (q (w 0x205c2c382870fba 0xc643ce83fe8fbb 0xa1c5ff4817800a 0x2aee0cf85ac9273) (w 0x71c16682c7104e 0x205c49c80d50eb2 0x1b8c39f83190f3a 0x294a40bc287000a)) (q (w 0x35452788d117fa 0x28c4362493981ce 0x234455d866c9463 0x9341668311038e) (w 0x39c5188939131e 0x205c2c3818101aa 0x28520c0c7dd050e 0x3bc5aa47dd850e))) (q (q (w 0x24e60b789ac902f 0x1b7a4d6cb9703d5 0xb1c28687b11182 0x23062c382cd0afe) (w 0x1c5c4608a7f0e21 0x285640b80050302 0x6d43a7875509c1 0x28540c081c90e22)) (q (w 0x138623e84368303 0x23f250ac50d1135 0x19c34b4a318346 0x4140848758949f) (w 0x1e74202808294a7 0x24435940838632 0x2ec4ab409181f2 0x2aee0b38696880b)))) (q (q (q (w 0x10c45aa80ef0121 0x24600281810e56 0x254a4eac06d13a9 0x14e41074953864e) (w 0x25ac47e820e95b7 0x7b41238313163a 0x41433a4b1d83d2 0xace23e82b2968b)) (q (w 0x37415682f50a3d 0x1bc337451f975a 0x14343c44b5380ea 0x15d42ec85930d76) (w 0x37415682a90632 0x1f8c5a981ea96d7 0x2644144828b11b2 0x1e24286889b0bb2))) (q (q (w 0x2dac0c9819f151e 0x29725b5c6e7083e 0x2e06188820f0512 0x147e048851f16d5) (w 0xbd4264847d02c5 0x143c0d38ab512de 0x14fa0b1c0dd0e46 0xacc0b14b6b87e2)) (q (w 0x58e28f80910302 0xab25c3cb6d0991 0x91c5d6c0dd0622 0x13bc5a981ed03d2) (w 0x1b9c3c0850f034e 0x58e048851f02c6 0x7140f4806f0f91 0x2c5c2f887788a3f)))))) (q (q (q (q (q (w 0x1f241258ad48be3 0x29740e2857f09d2 0x1a4a5e7c3271702 0x7ac1348bd79812) (w 0x1bc24988030b22 0xa2c33b89430386 0x1ce41938b8114ba 0xe3c0d2819f0316)) (q (w 0xc6c2ea89429007 0x2441c78a8f1006 0x58c4a9819302c6 0x67c0c58bce9007) (w 0x92c0f54a8f8a1a 0x254c54788029703 0x1f82401c09102c6 0x200c0b18a8f864e))) (q (q (w 0x5941cc4405880a 0x297414586691246 0x200e06e81a5064e 0x10160b18953080a) (w 0xab44b785bd0991 0x69c4108b1c8b7b 0x1bc1c28ad0963b 0x69c2778b1d00ea)) (q (w 0x24421884050a1e 0x9a40f2416382c6 0x2dc43924405838a 0x11f43724ad18e5a) (w 0x1942a48b3c979f 0x14345924bdf8b9e 0x1e545f2c72517c7 0x107c21884630926)))) (q (q (q (w 0x2bbe2c28aee97df 0x2e725fcc1f90d59 0x118c5778bf9071e 0x2440c0843117de) (w 0x2bbc5064bef82c6 0x1c8c35580f908c6 0x2440c0843117de 0x8b45b54a0d82c6)) (q (w 0x13240198b6c96d7 0x15d415480338996 0x69c43a8b6d8ae2 0x2442188a0d0a1e) (w 0x92c0f2409182c6 0xab4321831313e2 0x67c107416392de 0x27c615382ad0512))) (q (q (w 0x9bc4ea4a0d8622 0x2e3e2968b8e93ab 0x2fbe0488bcf0e1d 0x1c625fcc9670f91) (w 0x10d25f7c09117de 0x300e23e8bff883e 0x3f42f18b85093d 0x11f438884e501f6)) (q (w 0x2a142a089d289cb 0xe241c884e51526 0x1c0c55b8c03070e 0x1c5c5f787190302) (w 0x2512272c0050122 0x124c5aa80ef10aa 0x28542ea87050122 0x13942498a810e22))))) (q (q (q (q (w 0x24434f80050e2e 0x1754526870490ab 0x1d3c5498a150a82 0x1438b8703120e) (w 0x13940c088550926 0x24438181f90122 0xc8438241818302 0x21560fc870289cb)) (q (w 0x164a4a2c3a310b1 0x274e28781a716da 0x293655a896b0065 0x17041b68539068d) (w 0xd5619b835497df 0xbfc293838f11c1 0x9742ad4c038302 0x1fac1da84568ab7))) (q (q (w 0x9f42ad868b1572 0x17c09043b5853a 0x2f260848bc88ab7 0x2302602c54109d5) (w 0x26340f348c18392 0x2dbc474498d8346 0x1f22474c0050eae 0x161c2558b6f8392)) (q (w 0x22361a4888c980f 0x2cd25a2c1091689 0xebc5a44c0b870e 0x9ec49680c108b6) (w 0x11f455b8c030e46 0x107c0c082ff01de 0xcac3484b498216 0x300c49680bb1596)))) (q (q (q (w 0x2d2423e818105fe 0x13c60186aa9693 0xe025a4c1811692 0xeb444248e591ca) (w 0x5bc0ca48858f12 0x7a412381d69807 0x55c0a741d783da 0x143c2cb415793fa)) (q (w 0x5dc41f8a52848f 0x27f6002843108c2 0x14466873f0d66 0x1e4c23e841f0b62) (w 0x2d1a606c0050302 0x107c218817710be 0x1e4c39f8c1188fa 0x1435988cd181a))) (q (q (w 0x16c623e85b0919b 0x604466841f0f26 0xacc38d48cd800a 0x30662498014981b) (w 0x306e46086bb0f11 0x11d436187511695 0xea455b841f08f6 0x115c5f580fb093e)) (q (w 0x1cb4249841f0f42 0x107c60c88171836 0x137a3a8c8cd0302 0x23a21b0c7e306c2) (w 0x30422d87a1091a 0xbfc20f80ef125a 0x24b226fc47d0302 0xbfc21884df0aae)))))))))) (q (q (q (q (q (w 0x11f400286b30302 0x13c00287930e7e 0x143c981810e7e 0x1acc4fe8c10809f) (w 0x16c40028793009e 0x143c98181083e 0x137e2c38b6e809f 0x143c17745578222)) (q (w 0x233628685988b63 0x1d4402785b11691 0x23a4439873691d3 0x1d4402785b1083e) (w 0x23a6287859290e7 0x30324fec8bb0301 0x1e02439c9fd10e6 0x29fc3c44885910a))) (q (q (w 0x27f60278751142a 0x174459487390e6 0x2e125a4c17709a6 0x2dec0d94b4b8c26) (w 0x1f262c287c896df 0x3fa58bcb71162d 0x2b4207fc7230daa 0x118c07f85b1142a)) (q (w 0x10c41598b170b32 0x2f3c02788730ea2 0xe9c602404f93fa 0x2d1c0378af081ff) (w 0x5bc41f8a530272 0x14359843108c2 0x21ce2bb8a308ea3 0x5f45a3819515e1)))) (q (q (q (w 0x184419a802493fb 0xbf40ce40258bc2 0x1824529c29d053e 0x9a41074ad18bba) (w 0x444894af184de 0x206c13687e30972 0x461a2817306d2 0x1a5c25cc2731201)) (q (w 0x1e4240dc16502ce 0x423c8c41f018e 0x1cac3c8873f0642 0x124c3d080ef01f2) (w 0x1b8c02781810ea2 0xcbc5e54011800a 0xc3c1a38bd28ea3 0xc7e0bb84d3063e))) (q (q (w 0x134e21c839115a1 0x1e423ecc59b0fb1 0x3e455547918926 0x244e10b86349203) (w 0x1e5439c4ad185a6 0x1ab258bc71b1182 0x2dc623186bb15de 0x1b045a280db17e9)) (q (w 0x2b2c5eb4bcb80ee 0x2f4e00888c10926 0x1644585821d123d 0x34433b806f0272) (w 0x22340b78c0317a6 0x1e5400882db1182 0x10c45b88493083e 0x1a1a16dc011083e))))) (q (q (q (q (w 0x3bc2498acb1812 0x234c1dd8b1a96e3 0x7a410e81b31526 0x4bc33a81cb03d6) (w 0x2f942868b7101a2 0x1a8460186bb0e4a 0x60414a841f05b6 0x2c5c5aa80ef0022)) (q (w 0x175420f8b5501de 0xb6e249804f0022 0x2c5e08281090cd9 0x2a4a012c3910049) (w 0x1b0c4984391921e 0x60455b8adf080e 0x2dc616d8b5501fa 0x10dc23a84071435))) (q (q (w 0x2dc455b841f0872 0xb6c5aa80fd01f6 0x11d624988f705b7 0x1ce250dc38715c1) (w 0x10c435d846315de 0x175416d8113083e 0x13e0088475009e 0xb6e2498c150301)) (q (w 0x1c540778acb0d25 0x1aec16d833516aa 0x13c50a80bb083e 0x233435642db8022) (w 0x31c16d86bb08c6 0x440c0841f0862 0x2a743bc42db809e 0x4450a87250b62)))) (q (q (q (w 0x107c35d82db009e 0x3f407d802488eb 0x124c35d8b550fa6 0x2adc0c082db083e) (w 0x118c2ca402588ea 0x11d623187ee85b7 0x29fc39c86d9063d 0x1ab22d8c04f142a)) (q (w 0x285420f85b10d76 0xfdc1b645b1809e 0x1c921fbc1731166 0x285453f88cd83f2) (w 0x11d6218811308ea 0x20022d8c04f0b62 0x2fac3a64ae18492 0x142437b838f080e))) (w 0x2adc20f86f91136 0x5b8ca7f0b62 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(4,972894629648474259),(6,119860593524869),(8,9150346227178059522133),(10,8389378133),(11,657604719426961424),(18,6235476935654773530689),(25,8560320698774942154901),(27,623991905946860888497117528197),(37,8389492796),(38,2150158273491163044394182490865668),(39,9482387620504831451221),(40,2535563671855190644037171483623468),(42,468430992404308006),(43,7305658333200229924999),(46,869298643810984098),(52,15089544747482167164932),(64,5132021624519657917793249841545270),(65,7121258456904046477460),(67,76471679218466258032164888),(72,6678482520200327110708),(76,936832844864536709),(77,7674638264415596716172),(80,1315106070867517444),(87,32040223829836485148057604),(90,76171403451734879827820699),(92,8781695141208258961583),(95,15089819494548301324294),(101,8412201745202163761237),(103,25389877416323669033009156),(127,1044962118283944007),(148,136904701436071),(154,35738154885168),(162,7674633757517434462344),(168,990895284665188492),(171,544751954893100695936291758228),(174,8191345248616261517459),(177,5132066193989657485290552578818196),(192,6235476935654773530676),(193,1126004373065261239),(194,50583373881369),(195,1040435979809505367),(196,1121526065091354693),(202,761196308224721029),(206,1315106069726666756),(215,810742502202318980),(216,68916630846258663591714948),(217,1026919682631049348),(221,468430991934283783),(222,1324087980348203014),(223,1324114368627269638),(233,609136625549358428175966994566),(234,6912720955),(235,70126183859670450447646854),(236,119989097627488584571437060),(237,58337607596429223751000212),(238,3837386685926659776537),(248,7969754636150751002757),(249,9194766404),(251,222108194734179),(252,47834460512281),(253,1806001728584532012),(257,468430992672546863),(260,8523251546600273920150),(261,633901773084789921749530902688),(262,47833118335001),(263,102266259734690),(274,1121531562716471449),(275,5132014196879643620484230245679249),(277,84023517582450822507331602),(279,1067474069577007252),(283,3837386668333064380454),(284,128106796458149),(286,30239925592079),(288,999883789940473998),(291,1121531562515169449),(294,1107986125795221654),(297,1107989974220185766),(312,7121298999746791473297),(322,68725785616455),(329,549499082285498428),(337,218259904036963),(344,4501446951832817950759),(345,68725315903543),(353,60479448473622),(354,116010624778388),(355,104465886920854),(359,382835107532316694),(365,1153058410315022488),(366,1107986125593895078),(370,9298023808193998979227),(372,68727664451629),(373,8117540287059636330629),(375,140754200363191),(376,1108009767241474203),(377,224307217989731),(386,32038895677780574549164076),(388,37480611392548597437677612),(389,1031430430090764457),(392,103915996954786),(393,1139514621721690274),(395,1153027619626958993),(399,9445872482559229968537),(401,125906363785389),(405,6174547985),(419,106115691282594),(420,105015642783906),(422,67102467358087024095707278),(426,67074571862063),(430,68726389776432),(432,636375536251859229494211821730),(433,14831591449),(435,391851654649405465),(442,80273342496835),(447,887298196832829572),(448,896305396087570564),(449,950348591616016516),(450,124804368744580),(456,1121523316177821870),(458,139100503318681),(459,67102135280663800927486102),(460,761196308224704647),(461,11953940565911115702276),(465,116561924366468),(466,125358017388676),(474,80824878145958191429525797063895696818373222415368196),(476,12027736550504854511622),(478,106115557081250),(479,213861857525859),(484,468422195505823751),(487,15053020595190753755202),(489,923326993851793540),(490,57181383270470),(491,932334193106534532),(493,554003234286264358),(494,986377388634980484),(495,824241202161049694),(496,92919001407633),(503,972894631594926228),(507,1153027620096778402),(508,16913375373),(511,1116993323036344440),(512,495447641896378438),(514,8560329677933764706449),(515,712783),(520,869298644079460514),(522,1044961022799618212),(533,14351972260597132320786),(535,119860996235410),(564,745555),(567,14966964379),(570,9445854454961077395481),(572,9076843046387410321542),(576,32038895686787773938122796),(596,216060880781411),(604,7121289989798489227409),(609,495453140528414807),(617,16617074155169874920425078086328008710),(622,6979690533),(623,9187519004478375534726),(624,68725181661204),(626,1139514621653680180),(629,1071984270166769830),(631,1031423831812808851),(635,544996034964398118),(649,1744450652739608897723787269685252),(654,116561924366473),(655,5050929127934815293978396281045145),(656,83020040880215),(657,57178698678317),(664,68726255427661),(666,307042076661112988414421516332),(667,9335097462319832735908),(670,130307430383788),(671,138554371571884),(681,16040902862),(682,16040706222),(683,9187519004478375534743),(685,13745371906055),(720,563003834994483255),(724,138555311210682),(726,869299743725289634),(727,4612127422323664330802),(728,626472921746150365419855847488),(734,77682819007702241287372948),(750,1751936540138848260),(751,1135044011805704384),(752,1769950938648330244),(753,1787965337157812228),(754,68726725189652),(755,1751958533056086060),(756,1823994134176776196),(757,3318039),(758,1842008532686258180),(759,7748447747163028619411),(760,616563054571575572791290544228),(763,3252501),(766,3252503),(767,972894630453649558),(768,1153060608666992819),(769,3219739),(770,76472675441733133845823633),(771,3318049),(773,3252517),(774,3350821),(775,3186983),(777,3252519),(778,3285287),(780,3350823),(781,1769972931565568044),(782,14352044320389790793794),(783,1783483730447679532),(784,14499618272979467206722),(785,1819512527466643500),(786,1842030525603495980),(791,3350833),(792,14794766178158820032578),(794,37480611406061045989883948),(796,815235655193903188),(800,68726725025851),(801,1121527164670107874),(803,3252549),(805,3187015),(807,3252551),(808,3318087),(810,14942340130748496445506),(811,2150158273189152981948456065581074),(812,14610298737421724516418),(813,9224493560170953719986),(814,15053034108739421585474),(815,6913040454),(816,68726255263761),(817,80273342496875),(818,12876304794493026664514),(819,92368775725188),(820,1026900988382969956),(821,954843394345042004),(822,864771401797632064),(823,1134987379439861884),(824,80273342496854),(825,47832917008403),(826,819735405523927094),(827,1035908187637710950),(828,684627416702812184),(829,810728206269186100),(831,1130524467044843668),(832,1040435979809554582),(836,10805051408),(837,2150098844208105591415719610859524),(842,51681207705638),(844,77681453790995008613195909),(850,7268841412844082880644),(856,391843405828792327),(859,68723839180832),(861,6912925778),(863,9334921796642577686697),(865,15053020596840490975298),(867,8560329705973257527462),(869,1153060608197435573),(871,1153060608130326709),(873,8744783632612264771732),(875,5839003673),(877,77380587534779238151618708),(879,8560329705973257527465),(880,454892702778163205),(882,55531511930965),(888,9445872513899271258316),(894,14831591441),(900,77380587534779240031101076),(906,4362584081),(910,864796143695265936),(916,1040432131384664214),(920,1026919682966593668),(926,14905446626656816316453),(930,32989040254996),(932,7382720599),(933,138553766912067),(934,2150185507567711995911055348244486),(935,1035926876180766772),(936,14905446628856175190060),(937,14647138180723541983236),(938,126455917699124),(940,1116972980930379896),(942,959366238378991749),(947,9445602264933595349041),(953,67077591801911),(958,7382827053),(962,59380607721517),(966,20771662150581448055390039675198980142),(968,391859901187923993),(970,56631157776466),(971,1035927977974374454),(972,1139548160517644476),(973,454899300049461268),(974,103366241099909),(975,8389378110),(976,51682885672982),(977,563009333223923780),(978,68726255427620),(979,6308913214),(980,382838957635182617),(981,382838957366747161),(982,1130504123730542686),(983,247607957346947703477347958790),(984,1071984270166614182),(985,8188125246),(986,17593863946257),(987,67624126308374),(988,51682885394454),(989,77380587570808037050065044),(990,34088551882774),(991,68725315903508),(992,486445941139071012),(993,954847243776589908),(994,972883632652992648),(995,495453140528439366),(996,9187519004477435986054),(997,468429893160902701),(998,8389509214),(999,16040648838),(1000,9445872513898734166197),(1001,47834460618772),(1002,8389509182),(1003,35738289045529),(1004,137995018051639),(1005,68725785501751),(1006,74356059200793093166407842),(1007,855768601864618126),(1008,135802303979668),(1009,869296994543542434),(1010,30240126828564),(1011,76472675504793974593552532),(1012,68726456885333),(1013,262470492037476332793191841836),(1014,9076622340864785694855),(1015,140754200232119),(1016,12617949331),(1017,117110606307475),(1018,8560320698775009263749),(1019,65289816367810443771281472),(1020,855784545856987271),(1021,106115154387079),(1022,468429891147554852),(1023,33539064520742),(1024,77380587498732848208527522),(1025,626466575328603006701776175191),(1026,84122639433780),(1027,6912983102),(1028,1139529467276443796),(1029,103366375415956),(1030,6678387956154165403740),(1031,1026904286045216792),(1032,945853788350218387),(1033,117110270509203),(1034,8781695141206178586793),(1035,10134151253),(1036,1121523864792653976),(1037,614076597093145045571031277593),(1038,1134990675222896664),(1039,1107991623487602838),(1040,127554691555464),(1041,35737819283488),(1042,745534),(1043,135802303979684),(1044,8560329678483520290951),(1045,16039788606),(1046,8560158544446727987336),(1047,51682885484566),(1048,8560158541147924643976),(1049,84122774044758),(1050,1153060605781213337),(1051,67076048298039),(1052,8389361724),(1053,35737819299878),(1054,495453140528291910),(1055,972870438983245957),(1056,7600851279873414643848),(1057,896320790190014606),(1058,45633759518740),(1059,13221298246),(1060,609136625549358419929361334407),(1061,100616454529047),(1062,4058752127208035762198),(1063,136904768807128),(1064,262468981064678267941168398340),(1065,824258248953725061),(1066,6715425538597663965209),(1067,7600851276025123946632),(1068,9298203974172413624516),(1069,9298226493818341236872),(1070,5704884256),(1071,81919790981202),(1072,8389378125),(1073,563017030878896181),(1074,91812912316438),(1075,76170886956420413016080517),(1076,32989040255012),(1077,103912238432364),(1078,100617461989524),(1079,5839142982),(1080,55531511914578),(1081,9335183032362221281449),(1082,1121531562716463256),(1083,238708374114467845),(1084,8560081976655388745861),(1085,495453140528439383),(1086,34088551882790),(1087,139100905914530),(1088,81919790981188),(1089,9076667379610442629270),(1090,9298194966416557006933),(1091,9076622342513583374484),(1092,633901773896626827518304231602),(1093,16845094974),(1094,9187302802008508219542),(1095,139100503318661),(1096,8389492828),(1097,35737819324454),(1098,13826056326),(1099,13826056359),(1100,77380587629359780008001717),(1101,140754200363239),(1102,1153060604975915181),(1103,468430991934406678),(1104,6979493893),(1105,66498779058369930642251846),(1106,6174547993),(1107,391843405828882440),(1108,1026940575633997924),(1109,47833453879321),(1110,68727664713788),(1111,32040297616812779986280454),(1112,391851654179504153),(1113,140750441808034),(1114,14564360217),(1115,68727664844892),(1116,8389435484),(1117,68725181521973),(1118,6174220305),(1119,42041825401551738299404656301013385364),(1120,1121523313090568342),(1121,83015275585556),(1122,1031445275444158597),(1123,97311141642272),(1124,8188125278),(1125,1026937271394050132),(1126,8486321985119507357721),(1127,17248002113),(1128,103366375415972),(1129,1121523316177813670),(1130,103366375415941),(1131,54432000286740),(1132,1040433780048076967),(1133,382836208453320729),(1134,8187928638),(1135,125906229543045),(1136,4612172464368527114300),(1137,140750441693329),(1138,74356280534697629862477956),(1139,68725651431484),(1140,1153058410315161769),(1141,75318694191124),(1142,1040457420286312617),(1143,7181320242),(1144,99517749108884),(1145,382835108740366361),(1146,1139547611433074881),(1147,6308765721),(1148,8117414157133011886213),(1149,1126004373065261234),(1150,9335097462319832473764),(1151,6308741171),(1152,391848905400328212),(1153,123314344733815953424924734),(1154,562997787881807897),(1155,5839167558),(1156,6913040471),(1157,68725785665568),(1158,423386199231766547),(1159,16040648878),(1160,869299194305052817),(1161,37480611406061045989883941),(1162,30240126844950),(1163,33551491928950896100589612),(1164,391843407506751513),(1165,454910297111961625),(1166,1157564209166614592),(1167,8560113501852780404871),(1168,1076469724630794390),(1169,712736),(1170,1376288),(1171,11274821657),(1172,105007723020320),(1173,720660062952030231),(1174,563000534983155732),(1175,990895282853150867),(1176,753751),(1177,6308741167),(1178,1376351),(1179,9224480046622218576019),(1180,824251650810216583),(1181,14295687315),(1182,127005875388591),(1183,9445602261084499361952),(1184,495453140528185406),(1185,633901771608996330661837840452),(1186,76170886956420412948971652),(1187,423386199433093141),(1188,9076870067985174544455),(1189,9335083949869669654692),(1190,12818817118),(1191,1035926876180856884),(1192,136904701681880),(1193,139100368961689),(1194,869295345141883030),(1195,55531176370196),(1196,6308732987),(1197,56631157776406),(1198,77378373745326065200660625),(1199,103366240837765),(1200,815220260151795797),(1201,126458065182804),(1202,56630687973398),(1203,9076843046387410083975),(1204,9187437930889862357145),(1205,124807187701924),(1206,13221298184),(1207,124806717800596),(1208,1040432131183132807),(1209,1031423832416747653),(1210,1108016912255041711),(1211,1135032458745421929),(1212,1040435979809603759),(1213,1040435979809628310),(1214,262473515126851682402793218114),(1215,9445602261084432236694),(1216,56631157776409),(1217,1139531664621265005),(1218,6494006103054195196039),(1219,1121500773102297223),(1220,1139516821281816738),(1221,106115154362518),(1222,70126147164342885991891080),(1223,1121500773102297238),(1224,106115020243097),(1225,5192923331761314540496532849467602),(1226,274855635860936928313903366196),(1227,56631157776446),(1228,77380587377132908953485472),(1229,57181383319629),(1230,103366241173637),(1231,74357719596934552553308294),(1232,9445872512250003554485),(1233,77380587534779238151790760),(1234,869296994543485073),(1235,14647012062339038109700),(1236,869298093987987519),(1237,60480119677005),(1238,8560217101137689780390),(1239,1153060607593250939),(1240,7181500464),(1241,25994340335139282386731012),(1242,34088551653395),(1243,9335174032858407248024),(1244,4501460462632102674469),(1245,130307430523052),(1246,45633893752854),(1247,468430992672219143),(1248,1026918033095172228),(1249,1139529467276443829),(1250,8117540287063797440645),(1251,6980165699),(1252,999903581149773966),(1253,981897982156210240),(1254,468429891214639141),(1255,9335043396576530464862),(1256,3691388975),(1257,9445854487954815623337),(1258,779215655006249095),(1259,876648),(1260,1810519),(1261,7248609383),(1262,563007134804754500),(1263,10847144930335655092230),(1264,16912310332),(1265,8389435452),(1266,1135032464650698812),(1267,1139514621787897910),(1268,8412706206641659478157),(1269,104465886920839),(1270,8187682863),(1271,6308634671),(1272,6936791018916199809172),(1273,11252991316006586122306),(1274,30239858483222),(1275,68723436593188),(1276,54429986775062),(1277,486445941273698372),(1278,614082339675192596607844532344),(1279,959372835650085017),(1280,876638),(1281,6308765755),(1282,647200),(1283,68723839295520),(1284,25389988159855548839403526),(1285,108312969494662),(1286,815247201408401556),(1287,76170185763930494244798588),(1288,990909030104334517),(1289,12818792542),(1290,140754200354985),(1291,7382483003),(1292,119860593524822),(1293,1040457419346706501),(1294,117110941868213),(1295,123314344765348847867699266),(1296,16040018014),(1297,8412688192243149996164),(1298,1824016129577287746),(1299,1783483732930953282),(1300,14027423943),(1301,12617949347),(1302,1135007167897313334),(1303,106115020128404),(1304,9335097462319832473769),(1305,68726725247067),(1306,68726389776420),(1307,8389451838),(1308,959366238379032738),(1309,6493974569610130817159),(1310,57179168251921),(1311,959370086871089316),(1312,563007134804754509),(1313,130307430326404),(1314,463904850171019311),(1315,463906499438460975),(1316,463901001544548359),(1317,144296838723706290810476723457673614475268),(1318,70126147101300738351243428),(1319,1116971880478351369),(1320,454914145603756037),(1321,88255274473445787856699396),(1322,119860996235415),(1323,6308438033),(1324,88859811269309688327757847),(1325,563007134938996821),(1326,103366241173657),(1327,8389451870),(1328,382835107062530056),(1329,32039855016569794759639046),(1330,887301495367737478),(1331,563005484933062709),(1332,125355600846953),(1333,1139547611432943809),(1334,269902968825080357342314709038),(1335,6913015887),(1336,972865490711117959),(1337,68726456901733),(1338,57176013996037),(1339,8412530547011919970436),(1340,9335178527112722612397),(1341,55312193634059060834254911),(1342,824227459406553175),(1343,6912925781),(1344,56631157776469),(1345,720660063086321797),(1346,1121526065091354820),(1347,6457112614906776092808),(1348,100616589467780),(1349,563000536124137532),(1350,9187519006128649724039),(1351,139104798285972),(1352,74355948493304303493226628),(1353,136905171460325),(1354,423386199232012313),(1355,140754200355045),(1356,2150168177918503742550628370685956),(1357,7121298999747663904913),(1358,55531042127892),(1359,6979706919),(1360,68725584355360),(1361,8389238816),(1362,52232909922324),(1363,9298280544711055245465),(1364,66498779337639292866560134),(1365,35735805804564),(1366,549493036112338997),(1367,60477300727830),(1368,991299),(1369,1153060609606779073),(1370,1031427680908943508),(1371,67),(1372,262472003526792244406432153644),(1373,1116971880478416921),(1374,1022438075987951764),(1375,8389378139),(1376,1121515609998917656),(1377,118757524668552),(1378,17593863929873),(1379,8187789359),(1380,17614096554156082120614521895129235460),(1381,761192459732680849),(1382,35738154885152),(1383,68726389481527),(1384,37480611406062145702838309),(1385,68725315739703),(1386,8560081976655523029127),(1387,262470492037476332793527459884),(1388,614082338457635427396438646869),(1389,9335119980315284979874),(1390,990910679572709523),(1391,15089819494550180372486),(1392,77380587498734498214191266),(1393,1153060608667254995),(1394,68727664549933),(1395,35737819299862),(1396,35737819324438),(1397,391848905400557593),(1398,138554371571901),(1399,136904701575337),(1400,837766848812695697),(1401,1062977070777794597),(1402,83016819294246),(1403,1107986124788383891),(1404,8560329682331811217544),(1405,136904768684215),(1406,9335178522162772115504),(1407,35738154827793),(1408,1153058410315030681),(1409,68726255263797),(1410,1040432131183288470),(1411,959366238378950809),(1412,1121523864859762841),(1413,8560113505701406646407),(1414,9076843046387410387110),(1415,1031424932129874068),(1416,106115154362391),(1417,70126147164367078200475797),(1418,423386197419933718),(1419,864775251229179968),(1420,954847243642388564),(1421,16040706225),(1422,9335097462316812542088),(1423,1040435979809603750),(1424,57179302453255),(1425,1121532109115932726),(1426,1121523865060425782),(1427,71335183677961894102401192),(1428,88859885128367218314625030),(1429,1040457421293019305),(1430,57180846399558),(1431,147019596890410258641206522568857549652012),(1432,468426042990862359),(1433,8486263457566811160592),(1434,68725181546556),(1435,8188125263),(1436,959366236768223379),(1437,423386197889835033),(1438,30830043577577798159613956),(1439,77380587633858430155210914),(1440,104465886920857),(1441,792726454291046533),(1442,819739254955474998),(1443,9150539911652139253908),(1444,1153027618821652633),(1445,10884056437281778139202),(1446,47833118334998),(1447,262463237744553761983627837444),(1448,74357719601440899416244374),(1449,9297920205609078169724),(1450,5839167510),(1451,8389509207),(1452,59930363666502),(1453,6494015113553259995281),(1454,1810526),(1455,9076667379610442653865),(1456,100617059377302),(1457,1992356458997481521156),(1458,972870438513459345),(1459,1121522215793647785),(1460,8560104498502420471974),(1461,138554371514557),(1462,9113736533434378395812),(1463,574473093641755076055350427813),(1464,42540427931273211741192876389147533365),(1465,9187523500931043066009),(1466,9298276011972826202272),(1467,4058752127205888016406),(1468,56628540252207),(1469,1044931881915957381),(1470,1153060608667254963),(1471,7248609359),(1472,8818588598565325815944),(1473,1010191112428418226174449696816),(1474,14610298740171107565634),(1475,70126147164364328347664516),(1476,6912958551),(1477,391847256133115929),(1478,212945636025596127444004290564),(1479,309517956961044677848063229998),(1480,1071983720276615337),(1481,8389320766),(1482,307042076661112988413951754284),(1483,13826056329),(1484,57179772289032),(1485,959354691829022856),(1486,57181517570116),(1487,1071984270166507591),(1488,423386197419933721),(1489,119988322814685248619708420),(1490,609126650398519927660924878935),(1491,4827785482278566801817606686490711),(1492,68726859563085),(1493,7382507579),(1494,815247201072857241),(1495,135252682399907),(1496,1819512527936544812),(1497,423386199232012307),(1498,68726725271643),(1499,15089828501747556081668),(1500,68726724976693),(1501,2535563671855633374902139767603244),(1502,26297162090371741957390355),(1503,35738289143853),(1504,68723839320109),(1505,91813382119446),(1506,76167972019532010070442038),(1507,57179168219141),(1508,1134991228871409788),(1509,5131994378353518697202214621028406),(1510,12148039828),(1511,68726255444053),(1512,8560329690579759194281),(1514,8560320671284534255752),(1516,6715425574331791884309),(1517,88859885128367218314625047),(1518,563009333223759925),(1519,2474706531363081604858296016117766),(1520,563000534983155748),(1521,9187518998979877322806),(1523,14905446628856040955950),(1524,139100503318549),(1526,8412526029114077519893),(1527,633901773896608793328585293984),(1528,562985691710447648),(1529,1040457421158785193),(1530,42041297915283468525867320578510225541),(1531,6494042131851214160008),(1532,616568497062355382565319524489),(1533,69218308948382454345678912),(1534,1031427681043259561),(1535,50583374045252),(1536,83019436843093),(1537,92919001432197),(1539,9187519006127642976390),(1540,6308765713),(1541,108310284640316),(1543,815235105438089240),(1545,3136266277794537988117),(1547,1040432130579153043),(1548,8389320789),(1550,35737819275296),(1551,1324114369768120326),(1552,51678724415509),(1553,47830433718293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651097,get4 s2651097 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651097 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154420b84190699 0x95c42188d2869b 0x2f4e2aa825104aa 0xf7e22c80ef07bd) (w 0x164c44d85870e49 0x21bc1d7874c9137 0x1d361c7841f080e 0x2adc37c85090dee)) (q (w 0x29fc5b885b11136 0x2dc618d86e89137 0x2fba5ebc9a10dd1 0x250a44cc899025a) (w 0x250e37486f7071e 0xab415384c10c01 0x107c4a18509129e 0x1ba2300cb710b26))) (q (q (w 0x18065b886010fc2 0x2222105c20b0dd1 0x227410785a70512 0x82c284894f1456) (w 0x107c1b683730492 0x29ac0968b710b26 0x1ba451588988417 0x2dc4105856f17ae)) (q (w 0x226c2d886010d3a 0x2042105c5b10dda 0x15f61c2857f0afa 0x74a1a6c34d17a5) (w 0x282c26341d38f9e 0xe5c09f853911fa 0x154420c84170482 0x90608584ab0a12)))) (q (q (q (w 0x155444a825111a5 0x2a32120c241072f 0x42c12081d11242 0x16c448e820a8483) (w 0x44c21889b68417 0x2b416644c78416 0xdc418789a48c03 0xc3e1a2817912ba)) (q (w 0x16c41b8c1f90dd5 0x82e26385870416 0x11cc2dd81890869 0x16c410586ec8313) (w 0x1abc23a86fa8417 0x4cc0f086fa886b 0x78605d817d106a 0x142423ac6bb0f05))) (q (q (w 0x16c654e877a898f 0x107c2c981e1098e 0x1cec2ea84350baa 0x7865aa80ef0416) (w 0x1f44239885f0fc1 0x107c55687130636 0x15bc2ea85190a36 0x1cec0f085870e4e)) (q (w 0x13cc47a41e18416 0x26413b420b83c2 0x7b428f840d0832 0x2c5c08481a9072e) (w 0xabc0b7834d0256 0x137a095ca930956 0x4ac38d88c1021a 0x140c39b84ab1462))))) (q (q (q (q (w 0x78427986ed15de 0x7b627e87388257 0x82c35181e10256 0x13cc21888748257) (w 0x4ae095811303c2 0x1be2105c4f30b25 0x161435686d9063e 0x4ac0f084fd0baa)) (q (w 0x161c2c288cc84ef 0x784095827709fa 0x784095858503da 0x1400886fe8257) (w 0x1bc4fe41e18256 0x5dc37f8c010272 0x1acc218849308c2 0x140c3bf41ed8256))) (q (q (w 0x20843f181ea84ef 0x1f8c46c81e4872f 0x12ac18581a71462 0x7b428381e08617) (w 0x7b6283800483c3 0x78609581e10f16 0x72435f85ad163d 0x14f42e24435850e)) (q (w 0x137e35f85ac898f 0x28646d80a10f55 0x2eba28fcaad0e25 0x7240c3453d868a) (w 0x13ec3bc45bb868a 0x1cac40d84a28d7f 0xc8437f87a101f2 0x7b40f0812b0926)))) (q (q (q (w 0x1f460d38a4c83c3 0x1cfa3f0c4fd0f0d 0x4ae09581e103da 0x83a0f0c58916a1) (w 0x6d407f41838306 0x20861a486809037 0x2f9a41ac10b0271 0x169c56d485f8bd2)) (q (w 0x14e41a4818290eb 0xd3454941838b8a 0x22261f686f0869b 0x21fc2e188750b8d) (w 0x222644485be90eb 0xd32120c16f0481 0xd3c0b78241102e 0x90654986b90256))) (q (q (w 0x1be240bc25d17cd 0x90635d86f70482 0x107c36b869d12ae 0x90434e48998256) (w 0x1bbc44c80c70e9a 0x906374841f0df6 0x1bfa3a6c0db11f1 0x11c4217489b8482)) (q (w 0x95c4cf40b7816e 0x2c62046c08f011a 0xa1c3ae408f81be 0x10be0858b4484af) (w 0x2142238c5031335 0xa0c5de475d86f6 0x22765e68a0c90a3 0x221a466ca2b13e1)))))) (q (q (q (q (q (w 0xdf44be4887979a 0x236e28a8b8e86fb 0xc2a47cc51514d9 0x93c046430b8a16) (w 0x8de0dc8236811b 0x1f9a127c57b0f59 0xc4ef47ad864e 0x1f9e19c8a168007)) (q (w 0x202481c3791205 0x5cc0ab40818392 0x24760b88bca82af 0x22fa1bbc3771705) (w 0x2c5fa48bf8ae2 0x250e19387f09243 0x131455480071485 0x15ec2e285810896))) (q (q (w 0x3ac1568489054e 0x1b2c36744c5864e 0x13e627c887a8d97 0x2752367c42710a1) (w 0x14641be485182e2 0x76e0bb81da86fb 0x20a0aec0d102b9 0x2804481408382e6)) (q (w 0x58e286816290f7 0x60a481c10b1239 0x26c41bb418390fe 0x2036280880c86ef) (w 0x248245fc191117d 0x16c4012491d82e2 0x248628180248b63 0x253e460810d180d)))) (q (q (q (w 0x2c924beca1b0871 0x94231899b89fa 0x267e089812b0862 0x10c44cf88190e4d) (w 0x143c2d8499f8226 0x21522d8c41f09e6 0x16c44cf82af15d6 0x42c460499f8256)) (q (w 0x1c8c24987950ef2 0x10e41e089069363 0x253c23a43c1883e 0x1abc3938a9d0ef6) (w 0x4ac20f83c1004a 0x13f435643c1933e 0x19a223ac46315de 0x1dc0c985f18be2))) (q (q (w 0x1a4460187e507c2 0x1c3c3d0871501de 0x25f24a7c493066a 0x3ec269497d883e) (w 0x107c13d87a101fa 0x2a4a269c493156e 0x253c26987111056 0x11d427e83350926)) (q (w 0x4ac1e0899f0862 0x147a269c89912ae 0x134c012851b0a32 0x22641e0812b083e) (w 0x165c09784628783 0x69c4e98b6d0b7a 0x26c423144d3963a 0x4bc2f8451f9336))))) (q (q (q (q (w 0x200c0b180e101a6 0x58e36a877915de 0x147c480847514fe 0x107c4ab877b004a) (w 0x4ac2d8843109a6 0xb421e0c8990782 0x1c5a23ac56f0af6 0xf04359812b0f22)) (q (w 0x12ac51888208b63 0x42c281877f0fc2 0x4427985b10dc6 0x16c61e0878b1136) (w 0xa7c0c9897d0fc1 0x1dfc13d878b0022 0x226c38b89570782 0x16c61e085b10e56))) (q (q (w 0x1e2c28181810dfd 0x14dc28e45bd852a 0x69c28ecbf3163a 0x12ac28e45f18956) (w 0x69c27984fd0f0e 0x16f43bf86ff0022 0xf042d8878b0862 0x14762f4873c8783)) (q (w 0x13f43bf85f10f0d 0x1a722d8c4f30a06 0xf041208be906e2 0x904085888686e3) (w 0xdc42c383c10176 0x1a0c19382268b7b 0x1b940b7871508e6 0x2ec37586f7066a)))) (q (q (q (w 0x5d434142278256 0x3bc37c8715069a 0x1bac5aa8795066a 0xd3c20f8493044e) (w 0xdc412085bd0256 0x2152113c6ff0782 0x140c0c04241818e 0x24821b8c2270e26)) (q (w 0x2fb41b880c70d5e 0xdc609582270782 0xd322dec28d15e1 0x1c54356867d02e2) (w 0xcd45aa80ef0d76 0x118c57d8bd90482 0x107c21883710a1e 0xf04095834f044e))) (q (q (w 0xe6440886768483 0x2d540b780ef032a 0xdc62ba85730176 0x1e0c1b8820b0049) (w 0x9041e08a1514fe 0x1f22105c12b044e 0x6240b780810732 0x90405d841f0956)) (q (w 0x62610583c1044e 0x2234601857d1461 0x1c9436c810b1272 0x9041e080bb0312) (w 0x10c4281851f044e 0x62627e8227083e 0x82e01284931401 0x89c10584f30311))))))) (q (q (q (q (q (q (w 0xd3434841898256 0x5bc09980771666 0x44c5aa871501de 0x140c19a82af069e) (w 0x2ec113812b09fa 0x145c2e7420b8782 0x82c012434d8a36 0x89c0c48335069a)) (q (w 0x165a0c4c12b0482 0x118c1e080bb151e 0x242105c1890862 0x62414a820b09e6) (w 0x140c048420b844e 0x10c4269829502c6 0x1aec11381890416 0x14640654091883e))) (q (q (w 0x13cc28780250a2a 0x24609582270122 0x2b62065c3131199 0x10c405d849302de) (w 0xf0438b80c70d66 0x4421885b10122 0x46048878b044e 0x21bc34a881b0ba5)) (q (w 0x15fc16540918926 0x7b4008412b8ae2 0xb4419685d28023 0x13b4275857f0a82) (w 0x21bc22c83a701de 0x2c120b1c4930b12 0x37444e418981de 0x4941e1886e8417)))) (q (q (q (w 0x89e20f81690fa6 0x170a120c5050d7d 0x954476434d8aee 0xf0613f829e86e3) (w 0x199c06b842d1021 0x2a242c482d103a2 0x134e493869c8787 0x146606b842d1011)) (q (w 0x19c187c30f0d05 0xc3a28fc6b9024a 0x1bb42ea851f02ce 0x1a7426986b90dd6) (w 0x147e018844c861f 0xb32187c30f0dfd 0x176a2bec18f031a 0x16041e145b18b16))) (q (q (w 0xe1c226844501d2 0x4642838465079a 0xd1400886f30912 0xf0e2c581690dda) (w 0x1524169801b0a39 0x109c3d3829f053a 0x11743dc82c3007e 0xf0c090851d88b2)) (q (w 0x1bbc37d86e9126a 0xc3e3758925061e 0x1a721e1c1cd041d 0x205c1ac430f861e) (w 0x20822f8cbb106ae 0x54a348c5890afa 0x27235fc07b01d2 0x22e04581610816))))) (q (q (q (q (w 0x1b961b68ae106e5 0x443b4850d1031 0x1dee28682ee8e7b 0x1cfa0c4c57b0311) (w 0x170c0c4877b1556 0x2dec11481b28313 0x88c1a4478383ca 0x12ac2e282c90f06)) (q (w 0x155c2bb857f0322 0x7242c4850d1182 0x88c2ed81888447 0x626187873d0912) (w 0x9e4461892905a1 0x9241074223853a 0x64458f82e30493 0x7942ab821f0afe))) (q (q (w 0x1cf60e4850d1182 0x5a40e485890445 0xa840c9873d0e7e 0x626187818905ea) (w 0x6260c486d70e09 0x1c6a111c5410585 0x1dea0c4c1890dae 0x282c0f1473d8baa)) (q (w 0x2d0c23284490056 0xffc2c0828d0fc6 0xd144c582c9021e 0x1b8c0e485890ff6) (w 0x1dee008873d0ed2 0x1cac3c1c5d51429 0x62618781890ef6 0x58a3bdc6d70e65)))) (q (q (q (w 0x2ec23c8c705108a 0x2d741a647d384be 0x158c2e6854109d2 0xd362c4849302c6) (w 0x1b5c1a682f50f21 0x1cc48e434d8392 0x6242d8834c8f23 0x1ec45d2434d861e)) (q (w 0x1734196854109d6 0x124c0b185630f4e 0xe0436f47e18b12 0x68457c47fb870a) (w 0x44408787fb0692 0xdc61b88b909007 0x15ec2c0899316f9 0x2edc50f83c49023))) (q (q (w 0x205e22a84670922 0x1f4e1ab87d306b5 0x1d2440cc9ab079d 0x1b841c987fc8e93) (w 0x15243a447fd8336 0x9fc0cb85ed0d16 0x1962345c29d0542 0x11643a9842508e2)) (q (w 0x20ae2498753880e 0x142c39b873b0e5e 0x176c4088b048e5f 0x1ccc244850b0b16) (w 0x1ff439780ef0022 0x1194279850b0e6e 0xc3c1a686d70e0a 0xc3c2dd81890b16)))))) (q (q (q (q (q (w 0x47c40b84a2869b 0x1c9c55b8169114a 0x13cc28587230ffa 0x1c9c55b882a8e5f) (w 0xcf41c5887a9023 0x152408c8959079a 0x1d242518b310d16 0x18ec5db8493080e)) (q (w 0x3dc3fe80f30bc2 0x1ff439788110e93 0x2adc279850b0e46 0x7bc5f3472f8e4e) (w 0x17a40f7c5f10fa6 0xf141f283ce8be3 0x119c22a8491176e 0x141c45284a300ca))) (q (q (w 0x4943938ab702d2 0xd3438d8169023e 0x124c28e44558312 0x14763938ab70242) (w 0x15cc0e5896700ad 0x1c8c22286750956 0x1d241c38519074e 0x141c1e684650796)) (q (w 0x1cbc3938ab70b16 0x4438f848901de 0x1a1c4f384890d7e 0x1c7c0b281670232) (w 0x128c28e834f0022 0xd3438184550926 0x4f20c4c30f0312 0x4f622c846d0c06)))) (q (q (q (w 0xe2c25984970769 0x15ac02183c908ae 0x101c14e82a10d16 0xa863cd85070ffa) (w 0x20aa1a6c06d00ad 0x142c3dc86ab0dc2 0x1abc55b87e10926 0xd4c57e43b58392)) (q (w 0x9f414e43c985ea 0xed61da86a088ab 0x11cc1a8888b0791 0x1aac49884a30542) (w 0x1f8424984f30a16 0xed40e486af156e 0x1a7c350830f0d46 0x15fc58f42a18312))) (q (q (w 0xe9c2a0832d09e2 0x116422e82c30f4e 0x72424983b58b12 0x15044a484568793) (w 0xf22236c5d30f4e 0x1a840e482a11622 0x19e2150c30f0312 0x444087867d00e6)) (q (w 0x248c164816b1006 0x23042ab86a30afe 0xa84359850d0e7a 0x1a8434d85890392) (w 0x229a0c4c30f0312 0xebc15e867317be 0x3e43db8ab706ce 0x15045cf83668543))))) (q (q (q (q (w 0x3e45e180f9155e 0x1b3c09e8610861f 0xb4c59e81bf084e 0x1d1411d805f00ca) (w 0x9ec5c582bb114e 0xa8209ec0f9156e 0x109c59e42a189a2 0x124c58a845906cf)) (q (w 0x17c03282a10676 0x62407c8ab7114e 0x206c16142a189a2 0x14764558b150793) (w 0xd9a301c0d7125d 0x2cec58a84590676 0x14721b3c0f9156e 0x174228ec49301f2))) (q (q (w 0x166c41b468b935e 0x1b3c2ed85c28d9f 0x1a9c17a86a30912 0x1a7c0c487450022) (w 0x2a7c12246cf8542 0xcec11e89d10a92 0x141c18386330bce 0x242397c49312b2)) (q (w 0x1172048c4930f4e 0x1cf607e82bb008a 0x1f943a282170e5d 0x1acc367834f0e93) (w 0x1a7c13d86af0b56 0x2cf2367c1890542 0x19cc07e823f0dc2 0x2adc2688ae91126)))) (q (q (q (w 0x2a4c355833504f6 0xcd424985d30a82 0xa8434f86cf0d46 0x296444941898312) (w 0x1e0c34e479b95d2 0x62615086cf0312 0x1562150c55109e1 0x122438446cf8a0e)) (q (w 0x28845d3470988ca 0x284c2bb857b0b36 0x23dc38d47b78b36 0x20460e487e08fa7) (w 0x60a384c0bb0e11 0x12fc49e8163031a 0x1eec2bc8581083a 0x58e2448809089a))) (q (q (w 0x58a25fc1cd10e9 0x1f4c05d870908ca 0xca434841638926 0x1edc1da85c301de) (w 0x1dec0b181888e13 0x4542f841638022 0x3de05e80c301ee 0xf341e5838b0099)) (q (w 0x1dee08787fa809b 0x58a3ddc053058d 0x107422c41638bb6 0x11942518809022a) (w 0xe6a08ac4930176 0x16ec37947d38c8a 0x62400881150e3e 0x114455411582c6)))))))) (q (q (q (q (q (q (q (w 0xaec55b8b3d02c7 0x2e2c19d827b01f2 0xd9a2ddc0bd0186 0x58e07c8b1502c6) (w 0x13442dd43678926 0x6427983cc8b77 0x13441b3851d0042 0x17c208ac189022a)) (q (w 0x1c6c1b3c169075e 0x2044500845d156e 0x17c63c1850d0926 0x2adc39380f70e35) (w 0x30c2f880ef1182 0x4540c48783017a 0xde41b386ec8be3 0x117450080bd0186))) (q (q (w 0x3dc37643678926 0xd9c2498a010dde 0x200207bc5f10312 0x7344c4836b0912) (w 0x17542c2853d076a 0x124c22c87a7065a 0x45407b8c230dd6 0x4437985f10312)) (q (w 0x16ec0c440f78be2 0xc8437240f781ee 0x5940b487050baa 0x1c2c35e84891246) (w 0x3de07b81150022 0x224c07e825d1679 0x112a08acae9026a 0xd9e1f583ed15c6)))) (q (q (q (w 0xdae24b842508b1 0xde630f86130f35 0x2adc2ee85f50199 0xfac00f829a87d7) (w 0x28c00c83ea8a7b 0x10741c38459079a 0x228c223844d075e 0x141c232893108e6)) (q (w 0x124c35986a70176 0x17c62138bb28b77 0x3dc00885bb0311 0x16ee0b886048313) (w 0x11622fac50d1021 0x18161f58b63084e 0x3dc0c485f50d39 0x6d407f886e8beb))) (q (q (w 0x124c41d87a70ba6 0x14343c186a3066a 0x17d434e86a104f6 0x3fe0c480f70d3e) (w 0x11d20c4c107182d 0x1b6c2e188750696 0x50c20b849a88eb 0x210c3ef816109e2)) (q (w 0xca443f8349011a 0x11d62c488bf08ea 0x1d1414d801f0229 0x45657480fb04f6) (w 0x14f613d853d0e89 0x17d606f84890db5 0x170c3db818d097d 0x1c2225fc4930912))))) (q (q (q (q (w 0x42c41046db91b2 0xca418a86db0d72 0x15bc2bb82a08dcb 0xd9c4448a2910ae) (w 0x16ec0a282690112 0x1a1c36088d900ee 0xc5419486e50dd6 0x302406f84890bea)) (q (w 0x176c55b84d1022a 0x11d2150c493069e 0x1ae443a810b039a 0x12fc18a83290db6) (w 0xc5624480df0926 0x106c514855109d5 0x1dc2dd814506ce 0x1a1c360850b0102))) (q (q (w 0x37c24483150dd6 0x2adc26881151812 0xcd404841158926 0x176c08a82a0862b) (w 0x11bc0b04115869e 0x22e044808b02b2 0x2c8a150c56b0f29 0x122455943298b0e)) (q (w 0x11be21f84ce86cf 0x48a23ac45f0b31 0xad43d344bf81f2 0x15602a895b0f2a) (w 0x17d215ac3210dd9 0x3fa2b7c4a302ca 0x232437c856f1346 0x276449a85c30b36)))) (q (q (q (w 0x242437c456f856a 0x1a7436586e9022a 0x5a40b2858b0dee 0x1b6e2b782f51246) (w 0x5940b485f50d39 0x15bc36d89350946 0x139619384e48adf 0xcf22fac5f107d5)) (q (w 0xb7e40388c905be 0x262a36dc1cd030d 0x158c1ef46e58216 0x158c3ca43df9192) (w 0x74458f47099192 0x157c1a387668f37 0x11cc2e385250a72 0x59435c85071262))) (q (q (w 0xad649282b50ade 0x1bb22b7ca2b0d79 0x1c2437c42b5856a 0x1b2c3748493022a) (w 0x5a408ac58b0d3a 0xad417a892502ca 0xd44244868a8ecf 0x248c0b28169022a)) (q (w 0x45615a87670926 0x54c3cc857913d1 0x122406f817d0da6 0x185431e42b58642) (w 0x8ec07c82df037a 0x13dc40382c3076e 0x3fa0dec5430cbe 0x6f437c82df898a)))))) (q (q (q (q (q (w 0x1bb449a82b50d3a 0x97c3a841bd8dee 0x176a27bc35b06ae 0x4542c581bd069e) (w 0x120e3328482837b 0x1e62035c06b0265 0x1f1a30ac4890da6 0x96232fc5450766)) (q (w 0x26943338089039e 0x50435c874d0b76 0x2520e7c321029e 0x17a4042826100c6) (w 0xa8c0fb85f30c3e 0x9ec19c856d0952 0x1b6c0c140858be2 0x1a0c04286eb049e))) (q (q (w 0xcb40778603039e 0x10942d1882508b2 0x1bec35c8ab7095a 0x24d438486f9080e) (w 0x24c4239815300f2 0x1ba4190816501be 0x1e9a03cc6ed098a 0x21637683211352)) (q (w 0x164042892b08b1 0xf942af83cd04b6 0xebc03c848307d2 0x273c45185410a92) (w 0x101c239832101be 0x1bec37689351262 0x5940de80110b56 0x2a5203ccab7124a)))) (q (q (q (w 0x28744e186eb083a 0x24d44c086f901fe 0x162c03c84650d3a 0x45203cc5070dda) (w 0x1e603c834f0b62 0x1f943a281970e5d 0x8fc1bc408584f6 0x224c19a82fd0ba6)) (q (w 0x2565008a030a7a 0x1cdc39d85ab0109 0x45645083ea810b 0x45404287ad0e09) (w 0x4406f88a3075e 0x11cc2f881650226 0x1e415a84a3093e 0x17c40088094810b))) (q (q (w 0x176c3ec8888812b 0x1a1403b85bb028a 0xebc04a87ad0d7a 0x44c2c588a3075a) (w 0xad424f847302ca 0x128c042816b00f2 0x204c336408581be 0x37c49c810b032a)) (q (w 0x240c56540958e36 0x6240ca8016828b 0x51434386930216 0x127c23981650732) (w 0x1e445183ad02d6 0x25406f849f08e6 0x59415a8079010a 0x4543a440858946))))) (q (q (q (q (w 0x44c00885ab1402 0x25613d873d0be2 0x55c30181950cf5 0x15bc38283990912) (w 0x25440284e5156a 0x21425181650022 0x176c2e3409580f2 0xbd41a9855f0a4a)) (q (w 0x45424f874508e6 0x162c008827b0e7a 0x2541a785f10226 0x142c18a41578946) (w 0x11cc45187ad0e9e 0x2540ab8805093e 0x1e400884a302ca 0x5143494095810a))) (q (q (w 0x55e5fd871a828b 0x1c94285808109d5 0xc844e7854103b6 0x228c1d383ad02ae) (w 0x21424f847301be 0x1e404a84a302ca 0x9a412a808a82af 0x1dc2dd890309d6)) (q (w 0x1c94343850b0102 0x512040c0df0d82 0xe9c1d680811656 0x127c23980df1146) (w 0x128c0b2815702d6 0x2060428079012a 0x62c0c68b5b002d 0x5e009800b001e)))) (q (q (q (w 0xe6a042c0fb03b1 0x22e1e583c5003a 0x2e12040c4930101 0xf9404ac08b0c8e) (w 0x29d44534145878a 0x2adc1d68b3d00ca 0x131434f4157808a 0x3fc02a86ac8307)) (q (w 0x60c0408493052a 0x3ac04141838102 0x117411d81568313 0x3e459d8b150be2) (w 0xb1a0abc4930306 0x1ab433c81c70a42 0x10d426f825701b2 0x124c34d869f010e))) (q (q (w 0x55c35080790d46 0xf7c35640878102 0x124c043829501fe 0x21e0ab80810d42) (w 0x60e2b3844f09b5 0xa7414d801f0c09 0x20bc1db819586a2 0x6520dec7b908ba)) (q (w 0x15ac2b387a7137e 0x1a7c3568795037a 0x248c0ab801101fe 0x13142498081010e) (w 0x21441a38368810f 0x1afc30182730cea 0x1c6c4f386870912 0x5940ab80790d82))))))) (q (q (q (q (q (q (w 0x21c491816702d2 0x6564c0808682af 0x1ce434983210971 0x1e407f8493032a) (w 0x59c0b481650102 0x13140ab80871246 0x13ec35640798a0e 0x2abc2e482b08103)) (q (w 0x55e4de8964810f 0x24320cac0ed0cf1 0x9cc48841bd884e 0x139c44b84e8839f) (w 0x7242c4825283b3 0x93e05183ea83ef 0x1bfa0f3c24b03cd 0x1c2439c425380f2))) (q (q (w 0x24d438442578926 0xcd44cb42618df2 0xad619887ea8563 0x98218ac32d163d) (w 0x29c453242df85be 0x11340b783318276 0x117c24480df0a32 0x1742129c25305be)) (q (w 0xac216fc5a50672 0x140c3f442b18926 0xd4e076897286a3 0xde638988630e75) (w 0x20d21cdc587103d 0x77c57d43b782de 0x1bc335828f059a 0x161c08583b700ea)))) (q (q (q (w 0xf2c1d4804c87d7 0x1ccc03c8734809b 0x19413d8b8c886b 0x47c092829d0076) (w 0x113e4b6844a8077 0x12a638580110e19 0x7ac0f184c10365 0x130603c86f28973)) (q (w 0x19aa26dc0670d19 0x49226fc0790022 0x4437a44db89b6 0x13c40c683c289d7) (w 0x13ac37943c38956 0x148600886cc89d7 0x14f624a85470ba5 0x47a2b7c4fd1739))) (q (q (w 0x12da2d8c1230032 0x17d430241998332 0x172623b83ce8b8f 0x2d3a2f9c9f506b1) (w 0x16c40918281007a 0x26d42f982b9057a 0x1c84008871e8be7 0x181600287348beb)) (q (w 0x124c3844435886a 0x1a2e28484ca8ccb 0x734340825503c1 0x230437946c183fa) (w 0xfac37946cd8216 0x1d8c3328ac087d7 0xfae1f581130d9a 0x1bca366c3bd06d9))))) (q (q (q (q (w 0x1994157876317c6 0x216a369c3eb08c6 0x1044466402b8056 0x1c3403c84a88db7) (w 0x1cbe28786668e13 0x8140c6839111a5 0x161c217857c840b 0x3c00580130cea)) (q (w 0xe4415886d08723 0x2c00786e30cda 0x1f221c8c69b0026 0x199c0c8818d001e) (w 0x4c37183910db2 0x199a1c8c00f0016 0x15f6007800b0026 0x6440c6800f08f1))) (q (q (w 0x1d26285866688f3 0x4c26f8b930dcd 0xaaa3a6c00f0016 0xbd417f86bd100a) (w 0x8223b3c18b031e 0xcb419a8675085e 0x1b640c6818f0e9a 0x3c00580130cda)) (q (w 0x62c26442098da2 0x149c373474d8322 0x2c009800f09be 0x185c0428bda8f33) (w 0x115c20186550cb2 0xe4c2b1859f12ca 0x29043cc89fb0b6a 0x1b7436484a709f2)))) (q (q (q (w 0x13fc0028767075a 0x4c00784df0dce 0xe7429f44f98016 0x1b543a684cb0f33) (w 0x6440c581ff09f2 0x137c27f80050cd6 0x13e60058013001e 0x100c30e86450115)) (q (w 0x167c59684c308ae 0x16d42dc85610ac6 0x141d686dd0d92 0x3c26f86e709fe) (w 0x1332261c00b0026 0x1b542618525108e 0x1d9c1d681910316 0x137c37384ff000a))) (q (q (w 0x4c33683910412 0x130e34d800f0016 0x13e426184ad0a21 0x3c00580130cda) (w 0x1a6c10484d10b16 0xfbc1d242098722 0x2c00986708723 0x2f3435e44c3801e)) (q (w 0x133406e86bc899b 0x32428944cd8d36 0x1faa064c27b0182 0x82426144f987fa) (w 0x30421184368413 0x130e33284c28183 0x1052288ca5b0cd1 0x132429f81910316)))))) (q (q (q (q (q (w 0x4c2498670882b 0x128c289c00f0016 0x15861a7820902d2 0x4c36c87c90ccd) (w 0x6440c6800f0016 0x16e633286768b3f 0x2c0c78013163e 0xd14368818d001e)) (q (w 0x3c00580130cea 0x1d4a336c5610d8a 0x14823a6c6dd0d92 0x1f24371452184a6) (w 0x2c00984df04a6 0x6360c8818d001e 0x1b640c689dd0dcd 0x159c33583ad0726))) (q (q (w 0x11643d0845d0e9a 0x3c00580130a06 0x8144ad8676831b 0x1b54007800b0026) (w 0x7fc20a4205831a 0x1b643a481910316 0x4c00585ab12b6 0x62e0c686d5001e)) (q (w 0x1d640c584df0dcd 0x3c0058013040a 0x1b8c3c185208317 0x3c005801309be) (w 0x646261859e831b 0x19ec04987fd0099 0x96c2be89ff002e 0x1b2433485270abe)))) (q (q (q (w 0x141c002866b0dba 0x5e00780130016 0xdf43a2827b0b5d 0x2644451867b08a6) (w 0x4540478017095a 0x127c239847f08ee 0x141c002866b0946 0x63437381910eb2)) (q (w 0x3ec34d84c30db2 0x4c0c580f901fa 0x1b14007800b031e 0x99200bc66d0ac2) (w 0x19c2049c61b0c52 0x3c0058013002e 0x11dc519400b8a26 0x66c3e086e0801f))) (q (q (w 0x4563978858802f 0x1fea0c5c52d0b65 0x9442aa418d8a1a 0x29ca0c7c4ed09ce) (w 0x2241de419189fa 0x7fe2398a108337 0x19dc4548bf30ccd 0xdfc1ee84fd0a06)) (q (w 0x81600583d307ae 0xe142c2850d031d 0xdf600583d70702 0x227a20ac50f10b1) (w 0x3e41be8677075a 0x60433589690cf2 0xe0c10282950cc6 0xf4c1eb8a1906fe))))) (q (q (q (q (w 0x272a229c00b07ba 0x7fc2528169143a 0x60433589690cf2 0xe0c10282950cc6) (w 0xf4c1eb8a1906fe 0x114c33a800b07ba 0x149c54288a883ff 0x7fc33342058a4a)) (q (w 0xdfc1c2811483ff 0xf4c1eb8a190022 0x13f4288800b07ba 0xf5c50c80110cde) (w 0x45600583dd07a6 0x2a7425d829911c1 0x7fc33d8503071e 0x45433b8205083e))) (q (q (w 0xf4c50c80110cde 0x2c1ee837f07ae 0x22a42848858840b 0xe1408a8677040a) (w 0xf5c50c801106fe 0x45600583dd07a6 0x81611289190cf1 0x19a4484837d0ced)) (q (w 0xdfc1c285ab082a 0xf741e983d71432 0x143411242998016 0x19da1bec58501fe) (w 0x454335837d0d76 0xf4c1eb8a1903fe 0xa64337800b07ba 0xf5c4848a188533)))) (q (q (q (w 0x114e00583dd07a6 0x19a225dc4730b65 0xdfc1c2841508a6 0x812229c00b07a6) (w 0x1f242868675036a 0x114c33b8585031a 0xf4c1eb8a19070a 0x454335800b07ba)) (q (w 0x16e20c6c2990ad6 0x454335818d06fa 0xf4c1eb8a1903fe 0x456333800b07ba) (w 0xdfc23289d90889 0x141c002866b0706 0xf741e983d71432 0x63608a87590016))) (q (q (w 0x7fe23b848d093d 0x22c1d687490ced 0x14b45c288590c8e 0x22dc2d9849f1152) (w 0xdfc1ba8663070a 0x137c3378507000a 0xf741e983d71432 0x81608a87590016)) (q (w 0x814239808f0895 0x14335838306fe 0xf4c1eb8a190a0e 0x4543ac800b07ba) (w 0x137c337859d031a 0xf5c50c81150eb2 0x63600583dd07a6 0x25ca102c56308b5))))))))) (q (q (q (q (q (q (q (q (w 0x10b41784299850e 0x158c43842f19672 0x38433843758b66 0x434338438381a6) (w 0x1d43384385820e 0x8e422443d380de 0x2d2c2f8423987de 0xe444b443dd8006)) (q (w 0x1b4414439188be 0xd601a851e87df 0x103e04f840f012d 0x9ac1de444982fe) (w 0x130e248845c88a7 0x176459805d07ed 0xd1c04483bd039d 0xa401681a1012e))) (q (q (w 0xa34107402d84e6 0x112400641cf9106 0x1972006c487090a 0x48a1fbcb290c32) (w 0x2cf2224c05f01ea 0x5bc0ae4485953e 0x534172815282bb 0xc601881f085cb)) (q (w 0x4da26fc4ab0d15 0x364223451188be 0x2e5c4184447885a 0x63c2ec85550252) (w 0xdca289c4170b0a 0x149c1ae825b10d6 0x1994388435d8b3a 0x1c64254837d06e7)))) (q (q (q (w 0x21a1bec70d0dd2 0x9cc43c408789ae 0x132c1f8802a8953 0xdf2015c1a90992) (w 0x541be43f194be 0xe9425e87c88a3f 0xef403f88d9080a 0x112c0a6831d061a)) (q (w 0x10b406b813f0c06 0x1a1413983ef022a 0x11cc2518a5702ca 0x894386869f1262) (w 0x1c442c2851f0e16 0xc1203fc6bd07e2 0x1c2a08ac3390676 0x13f4388414d8a3e))) (q (q (w 0x1c3a186c71712a2 0x1c32186c30d0a06 0x1d542ac43a596ae 0xdf4387852715de) (w 0xc3618686e90e2e 0xc344a887550749 0x12a2186c71706fa 0x1644374807f005a)) (q (w 0x295c342817311c6 0x117c386869f0926 0xb638b830d0d7a 0xb4385847d0b65) (w 0xcec38388db0b3a 0xb619c871706fa 0xdf423b848f093d 0x12543e6407f8e2e))))) (q (q (q (q (w 0xe9638b837d0a8e 0xb61d2807f0059 0x1fe1be8b930e19 0x1ba2016c717005a) (w 0x1fc38b43a597a2 0x1ec408887ce80ff 0x161c09482c9058e 0xfc61e8818e8253)) (q (w 0x1fc19681290749 0x1994388802d0e06 0x295c34288e30b22 0x1af40a6845f0d3e) (w 0x1c5c3868493061a 0x24fc229895c805b 0x2d605b80b480ff 0x178a05bc1410295))) (q (q (w 0x57a094c06500be 0x4520afc3690336 0x150c4a04115866a 0xc364df8a488337) (w 0xee2138c2710d01 0xe961e283cd007e 0xb4c2d989950f99 0x112e2ce879f1072)) (q (w 0x114e23580a50cad 0xbaa235c1691599 0xc0419e40e381c6 0x1f3412189590fd6) (w 0x195431f859d0ba2 0x12a6109835885d7 0xcd425ec5f308d6 0x59c3da451f82d2)))) (q (q (q (w 0x26941de81508a43 0x9542aa415184d6 0x15860bb8b4684d7 0x158e255850b1461) (w 0xfce01783f30745 0x87e171821f0491 0x21dc061801b0fc9 0x115c2b38bda8493)) (q (w 0x1e43a1457d88ba 0x954168459f8eb6 0x16240e680b90b5f 0xa1c17182a68173) (w 0xb8c059897a85c7 0x2b44bd40b18162 0x160c17382ed1016 0xa1c25585890162))) (q (q (w 0xaac06c8032815b 0x83c0d584c9045a 0x4c14384ab039a 0xa1c30040b1815a) (w 0xaaa058c5890162 0x2ce0d584c9045a 0x2cc107810f0171 0x12ac00980ad0162)) (q (w 0xcc4b94013850e 0x74442440ad835a 0x2c614384ab0b12 0x4c05887fb0ccd) (w 0x2c14384ab015a 0x132c3fa837e815b 0x7441c081ad0163 0x4c25584e909ce)))))) (q (q (q (q (q (w 0x2ce2c480ad08f2 0x2c605881ad0319 0x1b1c02980b9121d 0xa1c25580b103a2) (w 0x162405684790026 0x142c37940138166 0x1437a40ad8026 0x142c28486fe8163)) (q (w 0x4c28584f30162 0x43c1c040ad815a 0xd2416880530167 0x2e614381ad0356) (w 0x138c2c4828705b9 0x6b600583110026 0x138c14380b9147d 0x2b42c480130016))) (q (q (w 0x7342d740ad835a 0xa1c2c4820f0786 0xbc447880ad0016 0x12ac2c480d9050e) (w 0xf642aa40b9821e 0x81c2aa41ad8b52 0xb463ea8700845b 0x1bfc16880790de9)) (q (w 0x13c42a0850b065a 0x2b4255858903a2 0xa1c3cd80130a12 0x4360868970815b) (w 0x2b40c680ed0531 0x13cc05840ad8172 0x2b437980130a16 0x632056c0130a16)))) (q (q (q (w 0x1bfa058c0d501ce 0x4c2858509015a 0x1a9c00886a88027 0x2e60d5894a815b) (w 0x6ae3b480110ee9 0xbfc2ce829310c5 0x65606c81948527 0x1e741cc87f10cd5)) (q (w 0x1aa14cc16f01ba 0x307c15d406b8212 0xe341e242d18572 0x153448b86230bd2) (w 0x168426a82b685bb 0x125c16e84510502 0x145c3cf867302ae 0x55e0dd83ad156e))) (q (q (w 0x17c43ca842505b9 0x6ec0ab83390b96 0x55e55b8517075a 0x6ee5968b591121) (w 0xb763cf82430f99 0xc2a0cac0e50329 0x5dc1cc42e38016 0xbb6072839085cf)) (q (w 0x542178c3a90985 0x2f41e0415182fe 0x32655b80c88617 0x1e22175ca0105d5) (w 0x1f8c5b4438189fe 0x7240fb833f0b5a 0x149457941f78016 0xe1c2198bdd17c2))))) (q (q (q (q (w 0x8bc172433f85fe 0x14541bc422f87f2 0x2fcc0d38b8686f3 0x86443443918956) (w 0x2fa10cc3030096 0xe66092812301ea 0xf0639981ed0e69 0x3840f843c38e7e)) (q (w 0xb5416982b887f3 0x35e06b8adc8867 0x114600880790ec5 0x62a142c3fd0509) (w 0x2af4265418b87ca 0x130e0d483a108f3 0x63a260c4c10e01 0x136416144e3912a))) (q (q (w 0x7ac41688d889b3 0xe5c2098b9689cf 0x15fc14687b10dbe 0x140c3c043978392) (w 0x1e241cb8b5f11da 0x13c62c384f309fa 0x210a28ac1ed0f25 0x23412a889500a6)) (q (w 0x1e02046c90f0826 0x13f42818789152e 0xfcc0d182e48b43 0x12ac1178a850992) (w 0x14342878884845f 0x56a172c7010a2a 0x63c05a8bc90832 0x12ac0158513011a)))) (q (q (q (w 0x1e243c085851526 0x13c27884fd0a06 0x10c4373878f1692 0x2d60b287010a2a) (w 0x1d0401285d90b41 0x1c0435a878f016a 0x2d649182950a2a 0x14340adc6650f11)) (q (w 0x2d63808515016a 0x14543c7804f0b31 0x25443c0404f8e02 0x13c27e85030f12) (w 0x44c28a843108c6 0xe42027c0b505ca 0x1e243c084ab0056 0x10c427984fd0a06))) (q (q (w 0x13c1be878f0302 0x2f12027c5150e02 0xabc4438853020e 0x25dc0a4844e816b) (w 0x10b427787f10bde 0x52602c870116a6 0x254417685810361 0x4ec0048b528303)) (q (w 0x260b7870101ca 0x1e4c07281490265 0x5260b7800908be 0x1ddc0a480ef1699) (w 0x1d044ff87008293 0x2d438041498292 0x2d60a4872d01ca 0xeb42498a7b132d))))))) (q (q (q (q (q (q (w 0x1e24172c3810363 0x1cb43bb80b50b12 0x2422f87930292 0x2d60b2835a8013) (w 0x5263b5804f0eed 0x108c53140098012 0xbb621d84370842 0x92655b824910bd)) (q (w 0x19441dc8b2d0949 0x6fc30886170c42 0xc2416c87ff11ba 0x9241098825041a) (w 0x274455b851f01ea 0x11ac19a89b51046 0x16ca124c4d102d2 0x23743f588db08fe))) (q (q (w 0x2adc124859d05f2 0x84c19a882513a2 0x92623581691046 0x926124820d0edd) (w 0x12442468aa3079d 0x11dc22542d98946 0x124c16e435b8926 0x112e2ce87728843)) (q (w 0xb6212ec25d0fad 0x5a45f88bc10c4a 0x162c016870504ba 0x976389870706fa) (w 0x229423f86b70fd5 0x2a8412e832f0666 0x1c4c38180f905e2 0x1c140b4837d0e0e)))) (q (q (q (w 0x976386858b005a 0x16ac12e85d90fdd 0x9762c5802d06fa 0x16412e83b70d3d) (w 0xdf438682b30e06 0x1644028ac2865f 0xcbe12e869f065e 0x1442199c585154d)) (q (w 0x2b4c381810b02de 0x162c016870506fa 0x1a7c402870b0e1a 0x1c341be8bcf04ba) (w 0x13f41e5425d8e1e 0x25443a78711065e 0x53212ec70d04ba 0x974386845f0926))) (q (q (w 0xb447b8704829b 0x2302016c4930b16 0xb434f425d8aae 0x61a016c70d029a) (w 0x7243868493129a 0x1c2438c414d8dd2 0x5360168717029a 0xdca197c3f30461)) (q (w 0x17120a6c70d029a 0x1e14025437390e6 0x101c43088db15ae 0x1e7c1ad83390676) (w 0x124c38387130a0e 0x1c5c0a6870315a6 0x1c343848719005a 0xf72016c02d0e2e))))) (q (q (q (q (w 0x2142f6842712ca 0xd6e07a855a829b 0x15642ae82150125 0x85618d802c8127) (w 0xb821bec0d9141d 0xa062d282810672 0xb864b58b130559 0xede03c81ed0ec1)) (q (w 0xf7648f87311615 0x2fda1f9c73d0b8d 0x1faa0a8c3bd02a2 0xdc458f444f8316) (w 0xa1c58343718392 0x144e082818c89e3 0x34e53b80d30319 0x2b5a28ac4eb0291))) (q (q (w 0x147e10c879f10c2 0x15340dc82370489 0x9120dcc33b047a 0xcec522423793a2) (w 0x10cc11d8912848b 0x144a11dc2bb0572 0x694173c56105ce 0x7dc1204513855a)) (q (w 0x6320fbc4f314d2 0x11c1634241821e 0x2ee43f540498092 0x155e50e802c8a9b) (w 0x1dba2adc0090d69 0xedc3b6456188a2 0x16862ec8a968b33 0x12ac26f87990991)))) (q (q (q (w 0x1a822d4c1af0a12 0x117c39085af8dae 0x23d438d45b992a2 0x17d428485850b72) (w 0xe4628483908b73 0x15042dc8b570e59 0x1c8428484ab0c86 0x17160618ac88b73)) (q (w 0x7460e887bb1519 0x2a122e3c3eb0d4d 0x2f43d743f587ea 0xd3c2d045d1853a) (w 0x16140d689368b43 0x16a410081fd0956 0x14fc59345ef8026 0x17ce255825c8a7f))) (q (q (w 0x18062dc85a109d6 0x168407f85f30de9 0x14243008b090026 0x17cc37646018b72) (w 0xf5a2f9c6010b72 0xf4454688670bde 0x14242558555121e 0x17be54b85d50016)) (q (w 0x95446981d11129 0x7362f781cd0aa2 0x746284839706e1 0x6b42c18a550735) (w 0xf441ec853f0402 0x4c2c289750aaa 0x12ac32181d1039a 0x6b62848a970baa)))))) (q (q (q (q (q (w 0x6bc1e8800709c5 0x2a1426f88590452 0x6be28484ab0b0a 0x13b416082bf1391) (w 0x155448784170832 0x16141cf853f03fa 0x142425586430026 0x8060e88a970baa)) (q (w 0x1a941e886c10aa9 0x118c0d78201128a 0x7344a8800b0026 0x1754255864303a2) (w 0x17cc0d68509152e 0x15fc12e41ad8b72 0x6be0e485850592 0x3fc3b685030ab9))) (q (q (w 0x87426341cd8bb2 0x73406582a50882 0x96c00584630bb2 0x2c2c28361043e) (w 0x150457d82ef0392 0x15fc2bb826b07a2 0x6bc12a890f0dbe 0x1dea065c50d035a)) (q (w 0x32c5bd81eb008e 0x15fc58281c90016 0x6bc12a890f0dbe 0x15fc582810b0a1a) (w 0x143412a890f0dbe 0x1f5c3544047835e 0x1cdc28183ca8197 0x176407f80ca839b)))) (q (q (q (w 0x16401388f1039a 0x43c401834911ca 0x724005825b06c2 0x42c1d3832d05de) (w 0x32e2c2850d035e 0x2c0658b7b0165 0x1ec4029850d0392 0x724023881503c2)) (q (w 0x1c7a023c50d035a 0x632059c22506a2 0x1012065c6bf0c06 0xc741de81c516de) (w 0x176413983ef0196 0xdd2065c50d0016 0x30c00b41af8a4e 0x2edc16c40178a06))) (q (q (w 0x1c7c0128720839b 0x177a012c727044a 0x1a1a0e8c50d0b0a 0x6240b980cb14ae) (w 0x164c249849f08e6 0x1a840e8800b08c6 0x1614286872d0166 0x1c8402381ad0e46)) (q (w 0x16bc38d40b3808e 0x7ba0f0c0470f06 0x10ec23d8201944a 0x5a42518169071e) (w 0x940f08720843b 0x2cc3c1871b0a06 0x6b4391850d0b0a 0x1bac012caef008e))))) (q (q (q (q (w 0x2ce3308682808f 0x25e20f0c3010c49 0x2f408e42298686 0x140c0b4804d01e6) (w 0x299c23b8527002e 0x4a41788658809b 0x47a079c0bd022e 0x149c00b8169039a)) (q (w 0x4761a886f2822f 0x10420e6c3510ded 0x8a614388d50452 0x95600882530b8d) (w 0x29c408380710319 0x117c0bd85110276 0xd144f5410781be 0x54c110827484bb))) (q (q (w 0x2c1de83690d7e 0x94c275422181d2 0xcc422642538dea 0x11cc0be80df01ae) (w 0x9ae22f8935093e 0x9ac37681070165 0x11dc07981168167 0x5a4533804d1546)) (q (w 0x2a242398220809b 0x2a6c1388207093e 0x59c3418935068a 0x249434e800b02ca) (w 0x13437689e305ea 0x1bec02380b30d3a 0x94c38086f50dde 0x47401281ad0dee)))) (q (q (q (w 0x6b437b82530e02 0xccc2e3404d804a 0x1c0443681930f4a 0x34c12a822901c2) (w 0xa1c0058113021a 0xd1454840b38dee 0x134c376822914ee 0x2c2c286f50166)) (q (w 0x6b4026802d050e 0x1d7a012c047004a 0x241402740478da6 0x1efc027404d8022) (w 0x23ac0f540b38022 0x71413381e481a7 0xb40758a2e81e7 0x12ac0158390820f))) (q (q (w 0x98c57f410d8a1a 0x47656986a2822f 0x288454941ad804a 0x124c2ce85270d56) (w 0x2b5a0f5c59d0b6a 0x1e7c3578ab7080e 0x9424f847708fe 0x7ae0f583030926)) (q (w 0x1aa20c4c69b0311 0x13142ad41ad835a 0x6263538189035a 0x3fc35a81eb0d51) (w 0x6263548189005a 0x6220d6c8cf1429 0x14342c28189844a 0x886193829883d7)))))))) (q (q (q (q (q (q (w 0xeec58d8a930365 0x15c1f7885103d2 0x3bc601866b0396 0x1dc1f0802d15d2) (w 0x248c0b5868d0442 0x1a9c3b58aef1582 0x143401281ad03d6 0x2341f88944835b)) (q (w 0x16142558a930056 0xba42a641eb8a1a 0x2d5c2a485470443 0x2adc24f847708fe) (w 0x89629384930b3a 0x5f43b281eb0ec2 0x1dac353875f005a 0x8a60d687330f06))) (q (q (w 0x7141338ad50cd5 0xc6444e87f10f3a 0x1a9c286822901ba 0x16140c481ad0e66) (w 0xacc35441898a1a 0x10c43c18149004a 0xacc01241ad8312 0xd443b642298312)) (q (w 0x1e0c0a4817703d6 0x1e0c0a482290862 0x6b60d681890862 0x6bc3b684ab0055) (w 0x302c1fa41eb8b56 0x1db42558945045e 0x10c428681af03d6 0xbfc49680bb0b56)))) (q (q (q (w 0x5ec23e8735005a 0x1cd423e832b0d1e 0x1a3c2028bac835f 0x1db43d2832b0326) (w 0x11f42d58431021a 0x8a439a81af0a1a 0x4360d682090312 0x6be58e84ef07a5)) (q (w 0x29740e28b810f61 0x140c0f983270416 0x440d7876d071e 0x32602080c8835f) (w 0xcd45748893053e 0x1ec41941eb84f6 0x52e0bd81330296 0x1dc0f4819303d5))) (q (q (w 0x2bc404b41eb8022 0x300c0a5814102aa 0x21fc33880db00f6 0xf840f581c50396) (w 0x1c54347807702f6 0x143410481af005a 0x6b439a8025066a 0x10c408681490022)) (q (w 0x118c57740978312 0x25e04b81890862 0x9ec15c80c9056d 0x169c148865a8193) (w 0x83c0f384e8821b 0x25c34e414191b2 0x5563e58b2e8297 0x1c020c4c0970dd9))))) (q (q (q (q (w 0x62404b858514d6 0x6b422f86f2835b 0x10c428a41ad812e 0x1bd20d6c097035a) (w 0xacc37941af812e 0x6b404b8025035e 0x7320f3c45f035f 0x8820e6c951012e)) (q (w 0x145c2a385490b3a 0x11320f5cab716ae 0xb440281810d32 0x11fc0d78b0103d6) (w 0x124c24f847308ee 0x149c0e680970b0a 0x1bd40c481ad03ce 0x254404b86f7012e))) (q (q (w 0x60604b869d03ce 0x25c37b85ab0b42 0x38c37e86828313 0x29c4082866700e2) (w 0x5bc22f813b026e 0x60404b83510de6 0x1bca038c14b0312 0x25c038835101be)) (q (w 0xae2038c1890296 0x25c38040e38ea2 0x119c241407180e2 0x25c129413b8946) (w 0x2bbc333407180e2 0x3b401a82c4812f 0xd62238097138a 0x3ac511858114ed)))) (q (q (q (w 0x142401a800715de 0xd601685850b2e 0xd423989310de9 0xd44380403595de) (w 0x2bbc37986f709d6 0xd64278509006a 0x25e39980110e69 0xb20a5c8b500e1)) (q (w 0x131401641818622 0x13b404684e88313 0x3640e5818c811b 0x2c36d8b0d01da) (w 0x2c079841112d6 0x6b60a5803481e7 0x99c2bf896709cd 0x1b6c153818d040e))) (q (q (w 0x2c18c80eb0fe2 0x161428680f3034a 0xb437a81ad01e7 0x118c079802c835b) (w 0x3ce01a80710226 0x94038851d0359 0x9407c8520835f 0x1a0a0d6c071035a)) (q (w 0x164400581ad062e 0xb40798035035e 0x1c425f802481e7 0x11fc0a68b84835b) (w 0x2adc25284a305b2 0x19402f86fb0e02 0x13140128071035a 0x1c40898463005a)))))) (q (q (q (q (q (w 0x5a4376414d806a 0x5360798071029a 0x118c26280f303a1 0xb401a80710226) (w 0x6b637a814d829a 0x118a069c1cb01a5 0xc9c2ec41af81d6 0x15444d684ec839b)) (q (w 0x6bc44e81c50496 0x7360e682a683a3 0x2c419a88c701a5 0x7442bf81cd0176) (w 0x3cc01a8113004a 0x14342c2802d0b26 0x34e0388169035a 0xb40388113035d))) (q (q (w 0x190c2bf81cd006a 0xb42c980f301a6 0x1cd40d6850d0b0a 0x236a01ac14d01e6) (w 0x1e0c37a40d38a8e 0x94574873501e7 0x44c01a829501ee 0x3dc079414d80e2)) (q (w 0x1c40898035052a 0xbdc54f88ae81e7 0x20ec281835705fa 0x3cc39a8169066a) (w 0x9ec268814d01ea 0x3dc012876d0ee2 0x1c40898035052a 0x63c12889ac81e7)))) (q (q (q (w 0x4320a6c5551636 0x83c0e583d7085a 0x534209855111a6 0x161437a85630352) (w 0x2a4c28484ab0da2 0xa5407b814b01e6 0x63e0388113006a 0x4341bf81cb0de9)) (q (w 0x104c2a888d3041e 0xa5407b8a930da2 0x1fd40388113006a 0x10f4255850911fa) (w 0x52c079818f09be 0xa5407b86f4821b 0x52e0388113006a 0x8b446c8bf90281))) (q (q (w 0x63c47e810d0296 0x3cc25585091526 0xa5407b85850da2 0x3de0388113006a) (w 0x196430f854f0ba5 0x3dc4a8410d944e 0x2e8c30f40f381e6 0x494033868881ef)) (q (w 0x5061b4834f02ca 0x1ddc54985410895 0x180a0a5c02501e6 0x10541de8671087e) (w 0x2341e885510396 0x2bbc015814d08c6 0x3cc03881130b0a 0x2a4c28484ab0da2))))) (q (q (q (q (w 0x1bd40a5873502e6 0x5a417f8acc8297 0x285425d80ca829b 0x167429382950dea) (w 0xd40a6873502e6 0x1ddc1a8875f004a 0x1a3c0a5876d01e6 0x432065c07102ce)) (q (w 0x129419d847708fe 0x2adc18182fb0c46 0x2f42f485e30b6a 0x16742938017156e) (w 0x53619d8ac6821b 0x16d418182fb01ed 0x53400b8ab7021a 0x32c22485270b3a))) (q (q (w 0x3cc3bb8025006a 0x52c3b680710ee2 0x5c28b8b56802f 0x16a40fe8b0c8197) (w 0xd414a80f3000e 0x1614255850903a6 0x1472003c025055e 0x5c03880250a1a)) (q (w 0x2a4c432800681ef 0x241407b86f70de6 0x9407c803504f6 0x9630e87d2800f) (w 0x1e0388007002d 0x5c01a80cb0449 0x140c4ee4007800e 0x1c07b8700802f)))) (q (q (q (w 0xac4a2400781e6 0x5c40858a828057 0x1c618c802c806b 0x1c37c86650de9) (w 0x3ce4f6855c8197 0x3de293852d0115 0xc64144834111f5 0x52e0038260821b)) (q (w 0x2dda0a6c99d0059 0x23240ee8183010e 0x1572043c0f90a86 0x13020b8c54913de) (w 0x3ac0164183800a 0x37606e802c81d7 0xb20c7c2ff1259 0xa2c01641ad931e))) (q (q (w 0x73646a802c835f 0x1d92079c54901e5 0x1fda0e8c78f00f2 0xb9c3e1808f00de) (w 0xd3c07f8177107e 0x16ac0c1858b08c2 0x1f12047c00500f2 0x144c3e1863900de)) (q (w 0x11c424141d387f2 0x2b407c845906d6 0x24c4251816503a6 0xc6c1718761080e) (w 0x60c2308493011e 0x16ac2cf81d10b16 0x47c00500f2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1324114371378864147),(2,66527433515093),(3,2040039),(4,138550613057660),(5,163),(6,547233879785268486219259510917),(7,8389492827),(8,16979255381),(9,127008962437301),(10,8389378133),(11,68726255534148),(18,2150183033198864486649485104529412),(21,76170886956420412948971689),(22,1474612),(24,7969754638899999875205),(25,8560320698774942154901),(26,100615582785669),(27,623991905946860888497117528197),(29,25994340362177373765050388),(35,136903426236500),(36,104465886683271),(37,8389492796),(38,47834460495897),(39,138546787311701),(40,2535563671855190644037171483623468),(42,468430992404308023),(43,7305658333200229924999),(46,140750441750690),(52,15089544747482167164932),(53,720660062952104071),(56,12953559092),(60,139102516093015),(63,9445602261083559821457),(64,1035911485299957784),(65,869294245227544724),(66,14647106643980540108804),(67,4501473984977064878105),(69,11953958589106255134790),(70,9076843046387410321568),(71,76473081355648604629033015),(72,1044962112981942327),(73,33249371217555478240673808),(74,2150192939741899187634674007064642),(75,139102449565760),(76,936832844864536709),(77,7674638264415596716172),(80,88255274563518880117104644),(86,139102449238040),(87,32040223829836485148057604),(88,12147925126),(89,5839167508),(90,88515048603696),(91,846779545021481100),(92,9335083949869669720237),(95,15089819494548301324294),(96,50583239565331),(100,25995041347460474903658517),(101,2039976),(103,25389877416323669033009156),(105,37783027531083367066320942),(107,120960776315027),(110,10268876852),(113,122105418783585388774916118),(117,14295408692),(121,8188133423),(123,11954053169647574483014),(127,1139537711398584407),(131,117110941712436),(134,137451907014837),(138,3910993503941745344556),(139,4362567697),(142,7084234340173143793688),(148,1787965337627672585),(149,124807321936022),(154,35738154885168),(157,307041169708466838812842541088),(158,3763527634444456501268),(160,7121298999746991693844),(162,2150192939741899214657921575600194),(164,16913170556),(165,16711483479),(166,103366039478324),(168,544751954929962657785800917128),(170,147019596890410258641206522568857751076910),(171,37783027508572517164310572),(173,138553901154391),(174,122060555886739),(175,549703715124060718528118079633),(177,3763559177234168356868),(184,6980091951),(192,103915527094324),(194,50583373881369),(195,1040435979809505367),(196,16980287540),(197,68727664648261),(198,9798992004),(199,563000535318700052),(200,8389451877),(202,959366236432547864),(204,3984965149814423920645),(205,57181517430846),(206,1315106069726666756),(213,139104865648760),(214,1121500773102043188),(215,12013690932),(216,100612294107223),(217,1026919682631049348),(220,468430989786759215),(221,68726456688710),(222,51682885181459),(223,1324114368627269638),(230,103366375022644),(231,74356059173766546995822742),(232,558512881428783188),(234,6912720955),(235,70126183859670450447646854),(236,9076870068535266394318),(237,7121289989798489170068),(238,3837386685926659776537),(240,123617277219031559224901678),(246,8120885333),(247,1819512527936462880),(248,7969754636150751002757),(251,8412584592957099679849),(252,47834460512281),(253,1806001728584532012),(255,8389353559),(256,32040039443471537870905376),(257,468430992672546863),(258,67625804152854),(260,12886237208),(262,47833118335001),(263,102266259734690),(266,139101174472756),(268,68723168157741),(270,262473816841689653508990771220),(271,105016045478050),(272,20771662155538044358540889757403488302),(273,131397948465174),(275,391859901187694612),(277,84023517582450822507331602),(283,4058562949632722518030),(284,8597155632980245651604),(285,307041168638452087100130238486),(286,30239925592079),(288,100615448477828),(290,56628540227631),(291,1121531562515169449),(292,3911178174067127017497),(294,1107986125795221654),(295,3099161103420054618116),(299,126456722808896),(302,106115154362503),(315,136354743648361),(320,32989308706842),(322,8389255239),(329,68723839320117),(336,56631157776435),(337,218259904036963),(344,56630687834167),(345,68725315903543),(346,2150158270771006118245676999884844),(353,60479448473622),(355,104465886920854),(359,382835107532316694),(360,10847144912743133528070),(364,15053106172380370714656),(365,1153058410315022488),(366,8389378095),(367,6308716599),(368,70126147123832480853303460),(370,76170812962222454050971735),(372,68727664451629),(373,309513422898871268334912380982),(374,3911124121526621863942),(377,224307217989731),(386,32038895677780574549164076),(388,37480611392548597437677612),(389,29139474259987),(390,3837386691972967055367),(391,8560329629548071542809),(393,1139514621721690274),(394,1040432131183263807),(399,9445872482559229968537),(401,125906363785389),(404,136905774383158),(405,6174547985),(407,71334445664062866655125668),(415,574473393843658247406673633301),(419,106115691282594),(420,105015642783906),(422,7305671852795540676743),(424,8389435477),(425,1031441424804364421),(426,67074571862063),(429,30238247649287),(430,9445602248436692607077),(433,14831591449),(435,1153060609606721729),(437,6107619350),(441,626468995062080377695061254313),(443,15053011587991498956848),(444,864790092891242603),(446,9298118379386046562428),(448,1135033558257049705),(449,815235655193903190),(450,824242854582845526),(458,139100503318681),(460,123615801299356177861386248),(465,116561924366468),(466,12027745566500739203140),(474,8523220012051395698710),(475,1139536058171293783),(476,12027736550504854511622),(478,106115557081250),(479,213861857525859),(480,116561118437440),(481,136353670496320),(484,70126220356796744439488534),(487,15053020595190753755202),(489,761192459464155222),(490,57181383270470),(493,554003234286264358),(494,574473093752453553245775782020),(495,824215913326428247),(496,92919001407633),(501,1121512867729973332),(505,232759024621528839717696741380),(507,148380394030805228115620728096892842852358),(511,1116993323036344440),(512,495447641896378438),(515,712783),(519,7637744768020833730696),(528,8389320751),(533,14351972260597132320786),(535,84122774044726),(537,33539064520726),(538,1139516266962026560),(551,20771662150581448055358514477337526316),(552,1139537157682937943),(553,2150170652589545835751205056823317),(554,32989308690452),(564,745555),(565,35738154885145),(566,74357461319966529617059902),(567,71335183677959147806695588),(568,6778675277),(570,1153058409375506585),(572,70126147137343280272146580),(576,32038895686787773938122796),(578,31435834743030412382093316),(596,292768064733552672),(604,586837986777181534616590286980),(606,262463238002880242657853120534),(608,756672915240050772),(609,70126147137343278460076165),(614,10939170840),(620,3800452665382661316630),(621,7822068051780827291668),(622,6979690533),(624,68725181661204),(626,139100905013300),(631,1031423831812808851),(632,959367338091905177),(635,14905446628855973863456),(636,2150170653798176453410861072367660),(652,139102718173331),(654,1044962112981884953),(655,309517049823958109107152937013),(656,1677901841),(657,57178698678317),(664,68726255427661),(666,307042076661112988414421516332),(667,9335097462319832735908),(670,647230),(681,16040902862),(683,117110941868084),(685,138550612819992),(688,139103656943718),(695,6912925764),(702,88859885128365020432351286),(716,139103522725988),(726,869299743725289634),(728,17593863946245),(733,9335043388883439091857),(734,6752314572629116993681),(738,2150158270771006118239077379776518),(740,123315045764143296235012162),(744,247607957346947703477348016134),(750,1751936540138848260),(752,1769950938648330244),(753,1787965337157812228),(754,68726725189652),(755,1751958533056086060),(756,1823994134176776196),(757,3318039),(758,1842008532686258180),(760,51682885427219),(762,139102449483830),(763,3252501),(766,3252503),(767,972894630453649558),(769,990909028627644563),(770,864757655888633920),(771,3318049),(773,3252517),(774,3350821),(775,3186983),(777,3252519),(778,76473782489599975722582164),(780,3350823),(782,14352044320389790793794),(783,1783483730447679532),(784,14499618272979467206722),(785,1819512527466643500),(786,1842030525603495980),(791,3350833),(792,14794766178158820032578),(794,37480611406061045989883948),(800,68726725025851),(803,3252549),(805,3187015),(807,3252551),(808,3318087),(810,14942340130748496445506),(812,14610298737421724516418),(815,468430992874070095),(818,843863),(824,80273342496854),(825,47832917008403),(828,684627416702812184),(831,1130524467044843668),(832,1040435979809554582),(840,127005875339414),(842,51681207705638),(856,391843405828792327),(863,8117526762517664243845),(865,15053020596840490975298),(869,140754468642997),(870,9445602264932655841440),(871,8121073772),(875,5839003673),(880,454892702778163205),(882,106115154362521),(888,9445872513899271258316),(906,4362584081),(910,864796143695265936),(916,1040432131384664214),(926,423386197420032007),(930,32989040254996),(933,138553766912067),(940,1116972980930379896),(942,32039670540121858879045636),(958,7382827053),(966,20771662150581448055390039675198980142),(968,76472675419209087589687429),(970,56631157776466),(971,1035927977974374454),(974,103366241099909),(975,8389378110),(976,51682885672982),(977,563009333223923780),(980,382838957635182617),(981,382838957366747161),(982,9335043392732199649428),(984,1071984270166614182),(985,8188125246),(986,17593863946257),(990,34088551882774),(991,68725315903508),(994,972883632652992648),(995,495453140528439366),(997,468429893160902701),(998,8389509214),(1000,8560320691076750287017),(1002,8389509182),(1005,68725785501751),(1006,74356059200793093166407842),(1008,1044962119425245271),(1010,30240126828564),(1011,7382458423),(1013,262470492037476332793191841836),(1014,9076622340864785694855),(1015,140754200232119),(1017,117110606307475),(1018,8560320698775009263749),(1020,855784545856987271),(1023,33539064520742),(1028,1139529467276443796),(1029,103366375415956),(1030,6678387956155306254428),(1031,1026904286045216792),(1036,1010192321428087880139038900290),(1038,1134990675222896664),(1041,35737819283488),(1042,745534),(1043,135802303979684),(1049,84122774044758),(1052,8389361724),(1053,35737819299878),(1054,495453140528291910),(1055,972870438983245957),(1056,7600851279873414643848),(1061,100616454529047),(1062,4058752127208035762198),(1064,95119098388615),(1065,824258248953725061),(1068,9298203974172413624516),(1070,5704884256),(1072,8389378125),(1073,563017030878896181),(1074,91812912316438),(1076,32989040255012),(1078,100617461989524),(1079,5839142982),(1086,34088551882790),(1087,139100905914530),(1088,81919790981188),(1091,1107986125795016852),(1094,9187302802008508219542),(1095,139100503318661),(1096,8389492828),(1097,35737819324454),(1098,13826056326),(1106,6174547993),(1109,47833453879321),(1110,68727664713788),(1111,32040297616812779986280454),(1112,391851654179504153),(1113,140750441808034),(1114,14564360217),(1116,8389435484),(1117,68725181521973),(1118,6174220305),(1121,83015275585556),(1122,1031445275444158597),(1124,8188125278),(1125,1026937271394050132),(1128,103366375415972),(1131,54432000286740),(1133,37782953658532082238308398),(1135,125906229543045),(1139,68725651431484),(1140,1153058410315161769),(1143,7181320242),(1144,99517749108884),(1145,382835108740366361),(1147,6308765721),(1148,32946955232168386186657838),(1151,6308741171),(1155,5839167558),(1157,68725785665568),(1160,869299194305052817),(1161,37480611406061045989883941),(1162,30240126844950),(1163,33551491928950896100589612),(1165,454910297111961625),(1175,990895282853150867),(1176,753751),(1177,6308741167),(1178,1376351),(1181,14295687315),(1182,127005875388591),(1185,16980025491),(1187,423386199433093141),(1193,139100368961689),(1194,869295345141883030),(1196,6308732987),(1197,56631157776406),(1199,103366240837765),(1200,815220260151795797),(1201,126458065182804),(1202,56630687973398),(1205,124807187701924),(1207,124806717800596),(1212,1040435979809603759),(1215,9445602261084432236694),(1217,1139531664621265005),(1218,6494006103054195196039),(1219,1121500773102297223),(1220,1139516821281816738),(1222,70126147164342885991891080),(1228,77380587377132908953485472),(1232,9445872512250003554485),(1235,14647012062339038109700),(1237,60480119677005),(1241,25994340335139282386731012),(1242,34088551653395),(1244,4501460462632102674469),(1245,130307430523052),(1247,468430992672219143),(1248,1026918033095172228),(1249,1139529467276443829),(1251,6980165699),(1254,468429891214639141),(1256,3691388975),(1259,876648),(1261,7248609383),(1264,16912310332),(1265,8389435452),(1266,1135032464650698812),(1273,11252991316006586122306),(1275,68723436593188),(1276,54429986775062),(1280,876638),(1281,6308765755),(1282,647200),(1283,68723839295520),(1284,25389988159855548839403526),(1291,7382483003),(1298,1824016129577287746),(1299,1783483732930953282),(1302,1135007167897313334),(1306,68726389776420),(1307,8389451838),(1308,959366238379032738),(1309,6493974569610130817159),(1310,57179168251921),(1312,563007134804754509),(1315,463906499438460975),(1317,144296838723706290810476723457673614475268),(1319,1116971880478351369),(1320,454914145603756037),(1321,88255274473445787856699396),(1323,6308438033),(1327,8389451870),(1328,382835107062530056),(1332,125355600846953),(1333,1139547611432943809),(1335,6913015887),(1337,68726456901733),(1340,9335178527112722612397),(1342,824227459406553175),(1344,56631157776469),(1347,6457112614906776092808),(1349,563000536124137532),(1356,2150168177918503742550628370685956),(1357,7121298999747663904913),(1359,6979706919),(1361,8389238816),(1362,52232909922324),(1365,35735805804564),(1368,991299),(1370,1031427680908943508),(1371,67),(1372,262472003526792244406432153644),(1373,1116971880478416921),(1375,8389378139),(1376,1121515609998917656),(1377,118757524668552),(1378,17593863929873),(1381,761192459732680849),(1382,35738154885152),(1383,68726389481527),(1384,37480611406062145702838309),(1385,68725315739703),(1387,262470492037476332793527459884),(1391,15089819494550180372486),(1394,68727664549933),(1395,35737819299862),(1396,35737819324438),(1397,391848905400557593),(1398,138554371571901),(1400,837766848812695697),(1402,83016819294246),(1403,1107986124788383891),(1405,136904768684215),(1407,35738154827793),(1408,1153058410315030681),(1409,68726255263797),(1413,8560113505701406646407),(1414,9076843046387410387110),(1415,1031424932129874068),(1418,423386197419933718),(1422,9335097462316812542088),(1423,1040435979809603750),(1424,57179302453255),(1432,468426042990862359),(1434,68725181546556),(1435,8188125263),(1438,30830043577577798159613956),(1439,77380587633858430155210914),(1440,104465886920857),(1443,9150539911652139253908),(1451,8389509207),(1456,100617059377302),(1458,972870438513459345),(1459,1121522215793647785),(1461,138554371514557),(1462,9113736533434378395812),(1465,9187523500931043066009),(1466,9298276011972826202272),(1468,56628540252207),(1471,7248609359),(1476,6912958551),(1481,8389320766),(1482,307042076661112988413951754284),(1484,57179772289032),(1485,959354691829022856),(1488,423386197419933721),(1489,119988322814685248619708420),(1492,68726859563085),(1493,7382507579),(1498,68726725271643),(1501,2535563671855633374902139767603244),(1503,35738289143853),(1504,68723839320109),(1507,57179168219141),(1514,8560320671284534255752),(1518,563009333223759925),(1523,14905446628856040955950),(1531,6494042131851214160008),(1534,1031427681043259561),(1535,50583374045252),(1537,92919001432197),(1540,6308765713),(1543,815235105438089240),(1545,3136266277794537988117),(1548,8389320789),(1550,35737819275296),(1551,1324114369768120326),(1552,51678724415509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2651097 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60e1d684ff03b9 0x16743b288610441 0x101c4ac842511b6 0x142c3e841d38e86) (w 0x1d840e9802d0de6 0x159c21288db02aa 0x258c20387650e86 0x141c4ac82f50a92)) (q (w 0x62e0c583cc83a7 0xb20cfc19f0059 0xaa401641dd854a 0x7ae153802c83cf) (w 0xb2072c0e50059 0xab401641f38556 0x82e3ce802c840f 0xb2073c0e70059))) (q (q (w 0x36401640d581aa 0x386070802c81b3 0xb2076c0ed0059 0xa1c01641a5834a) (w 0x8a6144802c844b 0x6ca0d3c1a70059 0xc9c01641b3852a 0x8be192802c845b)) (q (w 0xb2125c8d10059 0x223c0164251910e 0x956436802c84a7 0xb2130c95f0059) (w 0xc4c016426b91e2 0x936126802c84e3 0xb213ac96b0059 0x270c016428792de)))) (q (q (q (w 0xa2e4d0802c8513 0xb2148c80b0059 0x261c01642999472 0xa9e191802c854b) (w 0xb2154cab50059 0x2c3c01642ab91be 0xade277802c855b 0xb215fcb730059)) (q (w 0x209c01642c18d96 0xb8e4b0802c858b 0xb2173c3950059 0x1f7401642ef901a) (w 0xc06607802c85e3 0xb2188c7290059 0x1eb4016431397fa 0x20e041802c862f))) (q (q (w 0xb218ccb6d0059 0x2c74016431b92a6 0xc8e3e8802c863b 0x12e2192c9430059) (w 0xa5407f4327852a 0xcc63f9802c81ff 0xb2199c29506f1 0x2c40164195832a)) (q (w 0xd061a9802c8163 0xb205cc0b90059 0x2401640138026 0xd0e429802c8013) (w 0xb21a9c4f10059 0xe0c01643618ab6 0x7de0fb802c86e3 0xb2170c2e10059))))) (q (q (q (q (w 0xa541ee437586fa 0xb6086802c852b 0x6c21c856b11e5 0xe14099410d803a) (w 0x1da4003876286f3 0xdfe4bf86cc86fb 0xe0e088810f0ce1 0x1fac032838d0799)) (q (w 0x13f44da87e71496 0x174c247849504f6 0x291c2ae825f0a86 0x97e19a854309fa) (w 0x443b7438d84f6 0xa1c265438f86fa 0x78617c81e08723 0x117217cc1971469))) (q (q (w 0x21a1cacb150792 0x172c1ca408789f6 0x552187c0f9061e 0x10cc24b85cb13f2) (w 0x5540e9845882ab 0x142c3b089e50a4e 0x1d942a48547061e 0x1bcc07c85ab0e86)) (q (w 0x1674043876316ae 0xc7a043c75f0a0e 0x4402741558baa 0x74e2ba81e6809f) (w 0x2b3c3b7430f8b2a 0x8e218fc775000e 0x2c0423a830f0ae6 0xc7c39a423981ca)))) (q (q (q (w 0x1db41a88ac0861f 0x1aa18fc8e90b2a 0xcac252868f02ca 0x8b406e820b0ce2) (w 0x5bc18b406b864a 0x1ae035847301ba 0x3bc1a68c030ce1 0x66c1f08ae9074e)) (q (w 0x224c38a81b50d1e 0x1c3b784fd066a 0x1ddc39a877500d6 0x20fc1c2406b861e) (w 0x4e20cdcb6502f6 0x574085816f07a6 0x66c3478c090916 0x66c347420b88e6))) (q (q (w 0x1c8439a820b0656 0x16f40f1419b80d6 0x34433881c7059a 0x1dc368838506f2) (w 0x6ca105c03502f6 0x2bc4585850f10a2 0x19c40e382cd051a 0xd41c2837901a2)) (q (w 0x1dc0bd86d10416 0x1dd403587210b0e 0x14ec10f8326806b 0x164437885bf0b86) (w 0x5ee3fc81c7052a 0x143c4c6871d1615 0xb342bd857f02f6 0x34433881c70ff2)))))) (q (q (q (q (q (w 0xe142c386d1025e 0x5ec0b7837882f7 0x44c560847d0eee 0x1c840cd803508e6) (w 0x24ba0d9c77500d6 0xa3c16681c110fe 0x5ec0d983d30262 0x1b44239847d0eee)) (q (w 0x1dd40cd8ac10b0e 0x1c841c280350226 0x1cd40b584a500d6 0x300a01ac0350d1e) (w 0x1ac39080350216 0xdc41c287ec806b 0x942098c22501c2 0xd40988343070a))) (q (q (w 0x1dd403587210b0e 0xf4a035c1db006b 0xd7c09982cb051e 0x26243bb831f06ca) (w 0xd408986d112aa 0x1ae085806b0eea 0x29ac2ea812d1331 0x1db41368bd4825b)) (q (w 0x16441a88955039e 0xc7c560812f024e 0x1b44035812d0eee 0x49e01a87750226) (w 0x49c5b38a730ed9 0x1ac27e812d0eee 0x1dd4003876f0da2 0x2b5c51b406b806a)))) (q (q (q (w 0x14b4093c48f092a 0x13f44ed8a5f0a5e 0x1ac39087470ee2 0x1ae3ba80070ede) (w 0x1b4403581550eed 0x552035c0350eea 0x4b63ba80350da2 0x156452f852f024d)) (q (w 0x143c23a802b07c6 0x1dc41ae876d09fa 0x1c842b880350e8e 0x150c09687770b0e) (w 0x1dd403580070ede 0x4dc06883d28057 0xac2c780350f8a 0x75a093c06b0eea))) (q (q (w 0x20cc08483d30062 0x161c0038127020a 0x1dd4015858d0b1e 0x1bd401a817700d6) (w 0xbfc19f8b348057 0x21f2018c47d031e 0xaa201ac23f0486 0x1ae17a86f501ba)) (q (w 0x1a3c0da8af51595 0xf4c12d826303c6 0x9e412a8721056e 0x49e0d380dd03ce) (w 0x4b6578886503c5 0x3bc0968aff0d1d 0xadc1e9806b0da2 0x8a413c82550e42))))) (q (q (q (q (w 0x49c0d380dd03ce 0x4b405a8132825b 0xf4c03580dd024e 0x1bd2035c6f5056e) (w 0x1cd406e80710552 0x1d7448d406b80d6 0x49e0b3868e816b 0x2e8445584d902c5)) (q (w 0x30c096c49301f2 0x4c643082ea825f 0x15141d9883d08ad 0x13c26041558922) (w 0x162425581d882c7 0x27dc2ab417b94d2 0x2e8401186eb067a 0x4a431d8c1f079a))) (q (q (w 0x19643108a990c26 0x1bec283893108ee 0x1e7c0de84210dde 0xd3c0b1849310c2) (w 0x58c14283ad075e 0x280c23b878c831f 0xa140c786ed030a 0x218421086ef0df6)) (q (w 0x6160b1859d0926 0x63e1758c210539 0x2cc437c84f302f5 0x155c0c783fb166e) (w 0x15ac21286d70dda 0x22ac437845d0dd6 0x124c2a08861030a 0x58c3778b570b3a)))) (q (q (q (w 0x25e453e86f882f7 0x39413583490532 0x1a7411286b902c6 0x2dd20c2c6eb02f6) (w 0x1e7c196817700e2 0x58c2c586ed0926 0x63e0bd869d00f2 0x6140c78ad302c5)) (q (w 0x1bac085837e830b 0x1bec20385d70a3e 0x5bc2c586ef0d72 0x24d43cf832d0d3a) (w 0x24c423b86ed02c6 0x6140bd807902c6 0x218c23b80d282f7 0x5ec17f88391406))) (q (q (w 0x24d45ab859d0842 0x58e0c281630dde 0x1bd20bdc0350b9d 0x52c37f416382c6) (w 0x1bfa0a5c6f502c6 0xcdc49940cb8196 0x616108886882c7 0xe92064c0c70191)) (q (w 0x2a7c1ed418f8c9a 0xd5a0cdc54301e6 0x7b437a41b38952 0x32e065814b0de6) (w 0x10cc15e81b70609 0x1043de414b81ea 0x2b4c02741b790fa 0x73e44081f2837b))))))) (q (q (q (q (q (q (w 0x63a016c5a70059 0x31c10e418f8c42 0x76613380ca83af 0x32c27983231195) (w 0x82e0d2820683b7 0x22ba108c5791011 0x6dc59e421d836e 0x1d642058098847f)) (q (w 0x5840a1813f0936 0x26ec2e1409982b2 0xcec0bd41438b82 0x586159804e82b3) (w 0x5ee0408013101d 0x2ea45d583371571 0x2b942a18a3714be 0x3ac14842438b3a))) (q (q (w 0x4c35589e305ea 0x1435382430d5a 0x1a8c3578ab702f6 0x90e15680ca82f7) (w 0x96e2a584990801 0x2b20bdc17b0d69 0x2892056c17b00f2 0x2ed45dd417b8376)) (q (w 0x1aac29388b90c82 0xa4c35680131782 0x1f5420185430a92 0xcb43578ab70f3e) (w 0x32a131c3450d46 0x72406542678626 0x9e619a82928393 0xa3607880f50bb9)))) (q (q (q (w 0x2454530803d05a1 0x284304860f051a 0x286516871e807b 0xa3e38f81ed0e41) (w 0x1a3a03bc0770195 0xb6a14ac68d0022 0xb12154c58b0056 0xaa4116828b034e)) (q (w 0xe0a145c1890196 0xcd439081ad039a 0x9040d642a9865a 0x7340cf8349054a) (w 0x73636887210496 0x98412384430745 0x9d429b82070996 0x143c0d3831d058a))) (q (q (w 0x98647c85588483 0x285c29e8565148e 0x150c3a385cf104a 0x1c3b784f50552) (w 0x32c0e682410eda 0x8b414585d50e6a 0x906461888c839b 0x1dbc3a387710719)) (q (w 0xac35481cd000e 0x1ed4347428b8b16 0x1d7c24480e90f22 0x2d840778383059e) (w 0x5a443f828b0e42 0x162c01586a90da2 0x1cd2145c1cd0196 0x172145c28b0642))))) (q (q (q (q (w 0x1762ea80cb0da2 0x75c2318b670ed9 0x1aa41c687210862 0x1c3b7858b0056) (w 0xdca0ebc7710e8e 0x1b4412042a58a72 0x9062c5802b0d52 0xe0c05d84890985)) (q (w 0x5a4368888d0482 0x1dc43a3838d0e42 0x1cd40e681d70ebe 0x1aa4003876f00ba) (w 0x32c287858b0056 0x68c23782a48483 0x143c5b382410a72 0x1aa41c687210516))) (q (q (w 0x1c3b7858b0056 0x75c3af87710e8e 0x32c0e6805d0e6a 0x15644c188c88347) (w 0x14a410041d78a86 0x150c27e81d70ab2 0x5a40d1876d06c6 0x1c3b787470ee2)) (q (w 0x73402e87350516 0x1762c5802b0d52 0x32a0d1c1a50195 0x67c06541a58416) (w 0x1be03780ca833f 0x32a0e6c50f0195 0x69c06541cb8396 0x133406e8082834f)))) (q (q (q (w 0x32a041c0cb0226 0x71406541d783c6 0x38607081a4838b 0x32a0d2c57b03d5) (w 0x19941be41e3848e 0x90617880ca8417 0x91e2c58c190055 0x162c123804f0055)) (q (w 0x91c2c5820a848f 0x32a123c58b0056 0x414084818d03e2 0x117c2ff80df020b) (w 0x32a084c177048e 0xb4c50b41e983d2 0x91e29689da83e3 0x6dc127c01f049d))) (q (q (w 0xa96003876e8517 0x894024826b0691 0x9462c382508553 0x1dc3498a7d0d1d) (w 0xb9c004813302d6 0x89414c831102ca 0x42c1a781130412 0x22404c42ad81ba)) (q (w 0xab434b82a90696 0x44c10482250532 0x594099816b069e 0x26608580dd04a2) (w 0x37404c8251168d 0x1aa204cc10b02ca 0x5a433e40ad815a 0xd3c0b480ac8553)))))) (q (q (q (q (q (w 0x270412540ad8132 0xa9c03e8851130a 0xd2407383010302 0x6b412882cd049a) (w 0x5a410486b30b0e 0x2b40b2834f044a 0x39e04c816b0552 0x6040148a870591)) (q (w 0x7ac0f3807b0692 0xc0433c858704d6 0x5a411282090d66 0xaa40738111021e) (w 0x2640b2834f02d6 0x71c0654099815a 0x39e0cf824a815b 0x43e39080790be9))) (q (q (w 0xbb409489bf0241 0x29bc21183890cb2 0x235c21b843b154a 0x13c0e841118a0e) (w 0x6062b0838e82cb 0xcca0d6c4f50cbd 0x5fc03f41c78a36 0x5fe1bd845280ff)) (q (w 0x34a006c07b0019 0x124c4a340d38a92 0x8262ce835483a3 0x96a0a8c17902a1) (w 0x13ec1ef424b8766 0x57e0bc815e849b 0x4320abc4ff02ad 0x9b406540c5818a)))) (q (q (q (w 0x5e613780ca821b 0x32a0d0c1a10195 0x142c065425184e6 0x9a613480ca84b7) (w 0x32a03ac0750195 0x1b4065407380e6 0x77e0ef80ca80db 0x32a0e0c1c10195)) (q (w 0x6a406541c38386 0x32e0f280ca8353 0x7962c481c909d9 0x1582043c0870ed5) (w 0x1b0a135c435011e 0x9b625284a3092a 0x11fc24a80f30fd5 0x42439c426f8b3a))) (q (q (w 0x632084c0070d5a 0x1d403781df15ee 0x2254029868083bf 0xf2a029c1e50b5a) (w 0x9c23c41e5949e 0x9a404d40278052 0x2b41ff82c68053 0x12ac12d84c88137)) (q (w 0xa9e037818c84e7 0xaa635a80790d4d 0x11b2156c0ff08a1 0xb1c166832d0afe) (w 0x16240e483b501de 0xade00f819c8567 0x48215ec2fd177d 0x1fd201fc03f0086))))) (q (q (q (q (w 0xb1612d84ab0352 0x2bea15fc1a7057d 0x73415f42cb839a 0xb3e0d38352857f) (w 0x1f92168c1c90dc9 0x1152010c0230042 0xff422c42db85f6 0x1b451d42e788b6)) (q (w 0x87c06542eb80fa 0x80c27c42ed8592 0x245c2e787c70f9a 0x632101c59d094e) (w 0x4e2037c06f00ea 0x1b40eb407583be 0x8bc07341df815a 0x8be302873281cf))) (q (q (w 0xf32178c2130a45 0x71c3c743018036 0x5a404c86a0860b 0x560888014861f) (w 0xf3400d80190fc9 0x1cc0c640198042 0x1dc423e80148037 0xe1c2bf81ce802b)) (q (w 0x44629284cf0992 0x73e23e88e709c1 0x442188c2511221 0xc0c057411185ea) (w 0xc4e3a287e505b6 0x103c11883ed0835 0x121203ec07d013e 0xf204fcab70032)))) (q (q (q (w 0x179421d85270042 0xf613d847d018e 0x1aa2082c105026d 0x1e8a01ecab7007a) (w 0x13242658525070e 0x8c612d84ab034e 0x178a047c507011d 0xca001c6130006)) (q (w 0x20c350403384ea 0x28c15d43178e36 0x86c2d9431d8506 0x20c355421b8b6e) (w 0x1b400d431f8e6e 0x1b60b38ac48037 0x26d443e81b7013d 0x4ee09d84a48647))) (q (q (w 0xc2a193c9a71229 0xbc409480b5033a 0x289c30680c500be 0x217413681250076) (w 0x128c24a8ab1018e 0x1f9448987448077 0x178c0518a52816b 0x9b60378132818b)) (q (w 0x842f0413f827e 0x8ac06485fb0876 0x30413d8ab7036e 0x32615e88ae8183) (w 0xa043d980a7013d 0x10419a85a505ee 0x10613d8ae71126 0x194417984b10749)))))))) (q (q (q (q (q (q (q (w 0x185c30c856d053e 0x27c0df80a90146 0x9ec2d287e70a86 0x150c19140a3953e) (w 0x18d2053c7e70672 0x2b4414f422b83e2 0x7342c94281853a 0xbce06f86ac857b)) (q (w 0x1ccc185c47d0e81 0xcfe1348bf68667 0x17121a1c81d0d4d 0x5421a5c3ab0762) (w 0x5cc35f807b00e6 0x2a7c11b40738016 0x187a0a8c33b047a 0xf2a11bc2fb0606))) (q (q (w 0x2c1074045808a 0x8f60058346841f 0x21fa181c00b1165 0x2c1de43478016) (w 0x9c60058270869b 0x2a6a14cc00b0531 0x2c59f43558016 0xd26005834886bb)) (q (w 0x1fa1afc00b0b75 0x2c0af407f8016 0x87e005821e82bf 0x902029c00b00a5) (w 0x2c17642418016 0xbb611e836c8017 0x4e409b80d100dd 0xd1c05b820e81a3)))) (q (q (q (w 0x68403e40b7867e 0xcfc05b834702f2 0xbec46d407b80f6 0x5cc08682ec80fb) (w 0xc842ea80b78606 0x4e61f5871e826f 0x714044822304b1 0x1a5c128836f069a)) (q (w 0x1e7c1968a5702e6 0x19943c3849301f2 0xacc39541798eea 0x3fc3c985d702f2) (w 0x1dd433284930f0e 0x51c0af41798d66 0x7f42a88052828f 0x16240e48b0d09d2))) (q (q (w 0x1cfa029c4ab04b6 0x19943ba415f82f2 0x1dd43c980ff0f0e 0x6861f4886282f3) (w 0x88e32a816903dd 0x88a0d0c59d0341 0x1e2c3ab81a108ee 0x6860af81790d66)) (q (w 0x6842a384990f99 0xcf20d0c77502f2 0x2a64061874505b6 0x18c431e82dd0f3e) (w 0x16740d085b68447 0x167424087b28343 0x5e417f81a085bb 0x1494139415f82be))))) (q (q (q (q (w 0x5cc1a6836882f3 0xbb60e487e08343 0x19943c3825b0729 0x664457433d8eea) (w 0x152447c8567167a 0xdac22c85f105be 0x1dfc13b82c3162a 0x1d5c1d483af067a)) (q (w 0x1dd433284930f16 0x6663ba849308ba 0x57c0cc82d10e55 0x1cfc3ba86650f0e) (w 0x2dc0ec834c8333 0x16ac05bc5d70606 0xb0e086820e84ef 0x122406f860304d9))) (q (q (w 0x3bc0af81770642 0x66439f87930356 0x18520ccc73f04ee 0x54c162802f0cfe) (w 0x54e1598786805f 0x102c02b815d0319 0x71404e88410812 0x5d403b807b04d2)) (q (w 0x122406f835f0112 0x1c543c380ef0d2e 0xcd40af866515d2 0x6643ba87930356) (w 0x15e3ba819915a6 0x42c0b7893b04d9 0x241c3b4807b81be 0x15c3958775075a)))) (q (q (q (w 0x1cac249815302be 0xd7a02bc77500ae 0x2b4163409d8912 0x1c0ad877682a7) (w 0x1a3c332869282b7 0x57e01586a882bb 0x1ce202ec05d0eed 0x4de0038789026e)) (q (w 0x15c09b866500b9 0x1be0378ac2826f 0x1ab4179845f0a32 0x199400387890dae) (w 0x4de09b805700ba 0x117c082c16f0209 0x1c33281808333 0x1740c0c04f0ed6))) (q (q (w 0x1e5209bc13700ae 0x1f43a241ab883a 0x91c24784950442 0x297c2ce8b7909fa) (w 0x276c32380f680fb 0x91c2478a270696 0x3de03e8a5f09fa 0x1dbc09b87710e8e)) (q (w 0xe0a110c057000e 0x149409584cf0352 0x121c21f89db10b2 0x9c01b412b8b56) (w 0x9e07481a90742 0x9c1c181530ce1 0x7341a2893b0256 0x16ac0c8876d0596)))))) (q (q (q (q (q (w 0x1c3b784fd026e 0x10c4110872100ae 0x51c01440278e6a 0x9642a9840d082e) (w 0x68404482bb036a 0x1a4c0b982510622 0x3e45c98521065a 0x2b412e402984f6)) (q (w 0x3201bc93b031a 0x3612880730036 0xdc0068a5702b9 0x124c01487251276) (w 0x9c02b80070e72 0x360138665026e 0x1c843b685870579 0x16ac56781910bb2))) (q (q (w 0x1c3b7834f026e 0x128c249800d00ae 0x662006c00d02d2 0x9e00386ad05e6) (w 0x2f72014c3ad0129 0x2a8c01440378a5a 0x127401b80948053 0xa655b83ad0052)) (q (w 0xde006849302bd 0x1ce00386650d59 0x22c32281550c39 0x117c039815e8113) (w 0x422039c00d00ae 0x7403440e98cca 0xf1404583cb0c92 0x1aac462818d0072)))) (q (q (q (w 0x1ba034c0d70862 0x35c08b806901be 0xe1c0d5844480d3 0x11fc03484a7002e) (w 0x127c1d684fd08e6 0x15c07482ff004e 0xdc006813702be 0x11fc028400d80e6)) (q (w 0xb2c03e8720802f 0x1d7c06383510eda 0x1c3a387710ede 0x44c231813700ae) (w 0x1343b14027801a 0x3402b8665000e 0xd443b14027804e 0x9c074815e806f))) (q (q (w 0x734018404d80ae 0x1c3b180370ef2 0x4dc026800d00ae 0xa627e80288063) (w 0x127c55f847f0111 0xeb427e8ab70052 0x2b7c59089648053 0x123424883cf0166)) (q (w 0x11f45ff87950712 0xeb40e38029083e 0x13455b834f09fa 0xc4013815f026e) (w 0x21417c80e28053 0x1c7c32c865504f6 0x7fc02383930716 0x15c1a881ad096a))))) (q (q (q (q (w 0x71c2538527001a 0xa409b834f09ea 0x57c55b804d0062 0x4e4353400d804e) (w 0x342c58464804f 0x1ddc10883668053 0xa7401480bb0e6a 0x72c046402984f6)) (q (w 0x2024338857302e6 0x96c16284ab0a32 0x175c232876f0b32 0xa7405d858b0bb6) (w 0x2ba018c00d04f6 0xc8c10c80378676 0x21a400f8507014e 0x16ac4f0827b053a))) (q (q (w 0x5e40254047801a 0x14635686ab009b 0xa44348193008e 0x7c09680298062) (w 0xc613d829d10d2 0x4a42f180450575 0xc8c19d861f134e 0x11655b827b014e)) (q (w 0xa7405e801f13ae 0x21a40cb850704f6 0xaa2018c031001a 0x64c218802900a2) (w 0xa6018800d10d2 0x278c023c2a90d51 0x10c400680310052 0x6405380368053)))) (q (q (q (w 0x85c28389d70646 0xc6006827b053e 0x2f406182f10089 0xc428389d7006f) (w 0x4bc09e4031801a 0x7d40df87fe808b 0x18cc2f083070c22 0x2adc11d828d01e2)) (q (w 0x22bc1934051842e 0x167417d8159046e 0xa7c370821700a2 0xdc55b827b06b6) (w 0x34018850513ae 0x8dc15483a48063 0x192c36785490a8e 0x18243058525070e))) (q (q (w 0x64c0ce84c90996 0x96c00682f10d5e 0x14635686ab0956 0x1aa2023c431008d) (w 0xa8c066856d084e 0x16740ac82370bee 0x9ec02887e5008e 0x141c00c86af0862)) (q (w 0xd40a84047801a 0x2dfc32a403584f6 0x149c311847f08ee 0x28a028c2fb1172) (w 0x10cc3ff853d036e 0x144154863505a6 0x1abc1788047006a 0x10c401480310a0e))))))) (q (q (q (q (q (q (w 0x4b2014c00d156e 0x21a414e875f003e 0xa02018c27b0f56 0xc8c01b803d006a) (w 0x1143b8875f0a0e 0xa4018800d04f6 0x1a9c00286a88063 0x3401480310a0e)) (q (w 0x208c4e8821c8053 0x2bac19a88930ee2 0x2b3417e82f702d2 0x6dc064403182d2) (w 0xcd40208893006a 0xa401885070d5e 0x1df45254029801a 0x6e455b80a70a86))) (q (q (w 0x2f4434801f09fe 0x275c006827b053a 0x18d2018c00d09fe 0x2adc07b80a705e2) (w 0x3413d84ff0372 0x13fc4eb80310862 0x544894037801a 0x1d7c05380c711e6)) (q (w 0x6e40c18031006e 0x13fc4eb8ab704f6 0x9ec4eb825f001a 0xa400684ff156e) (w 0xc633286a8802b 0x40a00ac029002a 0x124c09083cb007e 0xa7413f88ff0252)))) (q (q (q (w 0xa62fe800d1562 0xf340b3826506ed 0xa405e81291732 0x189c412853d0caa) (w 0x188c31285e70902 0xa60068ab10c3e 0x12cc29082650abd 0x193431483a51366)) (q (w 0xacc3c440378bc2 0x3415684930e5a 0x2ac401b85d0807b 0xa7405e829b003e) (w 0x11a42154041801a 0x67430483bf0ada 0x99423489f2808b 0x12cc258855f0ada))) (q (q (w 0xf2c02185210716 0x2ac4020805f079a 0xa7400f80bd008a 0x169413e87a90536) (w 0x1732020c00d0052 0x88a021c547092a 0x24c401e8abf08fe 0x169402180410926)) (q (w 0x1060068ab10052 0x7c2f688190ba1 0x11614e80bd0536 0x17c1e684b31729) (w 0x15942ce829b008a 0x3cc367848f092a 0x2ac4020854902e2 0x14c3b64041801a))))) (q (q (q (q (w 0x11e39a876f0e42 0xf4023852b096d 0xa6c2b2856905d2 0xf32020c04109ba) (w 0x194a011c0650046 0x157c1dc82650c5e 0x2b1409d852907aa 0x15240068ab10076)) (q (w 0x2a44dc403b8a8e 0xe92028c121079a 0x18b43278265139a 0x2ac23886550cb2) (w 0xec0b380510232 0x151c2a48ab1006e 0xde006829f0046 0xee02f803f0795))) (q (q (w 0xb5c4128037008d 0x18d42d282d305aa 0xec02082f1007a 0x113c1d240378a92) (w 0x120432788251726 0xdc2ce82fb046e 0xbc455885490a8e 0xe9201bc00d0082)) (q (w 0x6741f386090c96 0x12cc0c7403b8a6a 0xa7c011803b1356 0x3cc24784950aca) (w 0x2ac401e863502e2 0x340f886cf05e2 0x1f5407984808047 0x7c4011803b8b3a)))) (q (q (q (w 0x8e02082f1006e 0x4a42af862b04c9 0x4ec5cc83e900ce 0x157a01bcab1094a) (w 0x18b42b68265095e 0xf341c5865502fe 0xdc08d8167008e 0x16941698959104a)) (q (w 0xbc4558803d0c6a 0xa5c05e80c7001a 0x151c2a480410046 0x20940c587ea806f) (w 0xbec11b84810252 0x15242a380370b3a 0x3402082f11562 0xe92011c023017a))) (q (q (w 0x1254512864b07ce 0xc1c0b886330c6e 0xbc4558803d0c6a 0x1b3c0f8803b001a) (w 0x3402082f10046 0xde2c582768047 0x141c4eb80150045 0xf941d24023801a)) (q (w 0x7bc10084950ca2 0x2ac445286d70946 0x141c4eb8169001a 0xf2a011c00d0046) (w 0x11201dc3b100be 0x9f44648b37091e 0x1df40cd80290b4a 0x3427f803b0a86)))))) (q (q (q (q (q (w 0x7c416e86348053 0x150c0cd877d0052 0x271c4eb800d09fe 0x802014c00d09fe) (w 0x229425186cf07d2 0xa40b4800d0a86 0x3427f89d7138e 0x1aa2011c0150046)) (q (w 0x7243518345030e 0x5600a80230d42 0xad2014c0ff0d51 0x11dc10482e90086) (w 0x20e42ce829308fe 0x5401486b505fe 0x8c3578ab70d5a 0x1e2200ac0230062))) (q (q (w 0x76416140238ac2 0xc621482028053 0x4d201ec10f0e59 0xc0201fc2fd030a) (w 0x10600684ff0042 0x29042b680310bd1 0x10418984a7061a 0x2adc3f282db0c46)) (q (w 0x13fc2ce8b7904f6 0x845e34031801a 0x1f32020c00d09fe 0x15b426a84d702f6) (w 0x9ec2ce831d014a 0x332022c00d09fe 0x188c2fc80450082 0x1065bc8ab703f6)))) (q (q (q (w 0xce44fb828b0571 0xc6018804104f6 0x256c4b2814511cd 0x3427f8005075a) (w 0x11604a82a08083 0x11e23f8a8b0789 0x14643482b70e89 0x15b2029c23f10f9)) (q (w 0x9842d185cd02fe 0xcd410e889280af 0x1960b2877080bf 0x2094069826f1121) (w 0x1722033c7d50f3e 0x1824028406988fe 0x1463f3822b0bce 0x2d02037c04f0551))) (q (q (w 0xa4c390832d0392 0x1ce3b7801504f2 0x5403ec07b0e41 0x5bc03b8b9a810b) (w 0xbb42178c090d0e 0x54162825b0926 0x2c0c01e4077810a 0x1dc24982b30e46)) (q (w 0xa7203bc00d010a 0x54089829b049e 0x1a3c06f809c810b 0xd640b58777002a) (w 0xbdc02f8233046a 0x20ec0db8771010a 0x10c426887bd007e 0xa4c03b833504f6))))) (q (q (q (q (w 0x27a02fc077066a 0x3ec07e869509e6 0x17c57484930122 0x17e03b84d1066a) (w 0x7c00a811307e5 0x7e13d829d0536 0x24c41e3828500d1 0x2adc251816d00c6)) (q (w 0x181c31280150226 0x86450084210c46 0xc010849305be 0x1d04210801f046e) (w 0x1cf403c8431156e 0x342498a0104f6 0xcb417a8b748007 0x162c3cf801f02ee))) (q (q (w 0x7e00a800d0926 0x1e4010c58b016d 0x17c0018063801a 0xacc38d400389a2) (w 0x18c02f80030926 0xc02f87348007 0x16ac010800c80bf 0x20cc09f402180be)) (q (w 0xc84017814f002a 0x8400187770912 0x17c00a817d01be 0x8616887208007) (w 0xbe56981610e65 0xbc02fc0730e69 0x14a031c00309a2 0x19cc283801902c6)))) (q (q (q (w 0xcd40068ab70926 0x11ec01a87ea8033 0x304283853d0146 0x6dc41280190ebe) (w 0xcd401f8ae91076 0x2adc1e0806300ca 0x134413d80150226 0x20ca00cc00d0006)) (q (w 0xd6068810501b6 0xde00680370031 0x5f401ac0350029 0x118401b8149011e) (w 0xc00a80190b16 0x22ec38f4019801a 0x64159871b006f 0x134402f84930006))) (q (q (w 0xcac0ba829480a7 0xd74586847300ea 0x7f42ed857b0afe 0x42c34882c7059a) (w 0xf404b81c90b12 0x162c23080530292 0x340018019002a 0xacc050893080a7)) (q (w 0x17e00184930032 0x6400182d10e3d 0x17a001c01500a6 0x1e82001c0030022) (w 0x241c24980b31826 0x14c001802080bf 0x1c92001c019002a 0x66001801500f6))))))))) (q (q (q (q (q (q (q (w 0x11c59080450109 0x8655b83ad0082 0x1ce438d821902ad 0x1faa020c00d16ae) (w 0x8412585331712 0x644318a030f2e 0x21840208ad305fe 0x2adc24983050842)) (q (w 0x3403c84310006 0xac43a040218b3a 0xc0108023007a 0x1882010c00d00f2) (w 0x6ec2be86111712 0x1e5c3e683ad0a96 0x124c00f87250e4e 0x7e0018ab7001a))) (q (q (w 0x8400680790862 0x11624980548043 0x841c08023007a 0x8600680790006) (w 0x6601082af0031 0x8400c8a7d0019 0x8c0d880208033 0xc03c80190702)) (q (w 0x44c0184019801a 0x8643b88431002a 0x1f400180190ede 0x1852010c019002a) (w 0x12b4253856d0b36 0x5bc00080a9018a 0x1dbc0898ab70202 0x6dc574827b0006)))) (q (q (q (w 0x1ddc00a80df066a 0x17ac30580190042 0xbd417b8be70c3e 0xfc57481b7010a) (w 0x1dc42188735066a 0x643b7827b048a 0x29bc02b40018006 0x14405a84a71356)) (q (w 0x1f9c13d8245156e 0x1df400684ff0a86 0xd3c00684ff0a86 0x1dbc3b884310002) (w 0x600c80210006 0x84000807b0079 0xda000c00d002a 0xc000804115a6))) (q (q (w 0xf427f80448033 0x7a010c00d0046 0x642d5800d03da 0x1d8a00cc0030042) (w 0x13fc0d8401f80be 0x4001801e8043 0x6200fc019055e 0x7e006801f14fa)) (q (w 0x6400f80210045 0xd2001c00d0006 0xc2c5816f08c2 0x600680150002) (w 0x4004807900d5 0x3600082be8007 0x150412d81c50f61 0x199419a85d30f0e))))) (q (q (q (q (w 0x1cac00082710926 0x9540f38207001a 0xac00080e5034e 0x34074873e801b) (w 0x20c00480030056 0xc22001c0010226 0xcd4235824903aa 0xb9401e40098002)) (q (w 0xf40098023041a 0x1ddc00186b5041a 0x69c083400d8002 0x624000800d0e82) (w 0x40c4400d8002 0xa242c081f2802b 0x6600080eb045a 0x7041ab884b023d))) (q (q (w 0x40d38018803f 0x343c9800308ca 0x2c0568374801b 0x161c11282670486) (w 0x2e00081cd034e 0xf2c0da805903d1 0x1e2427e83ad1162 0x40e681a7000e)) (q (w 0x1ad402e800b0e5a 0x40c4800d0006 0x403586a88007 0x2b4c02682568017) (w 0xc072820705ea 0xc08e8001034e 0x40d381070016 0x9cc5b584ca801b)))) (q (q (q (w 0x69c00185ab04b6 0x3640f340198002 0x41c39a4021835e 0x2824036402b8492) (w 0x24c0008a3d0a42 0x150c01d83350672 0x3cc4eb8ab7146e 0x1dc4015859d0a0e)) (q (w 0x141c00181a70862 0x41a015c001001a 0x78427b40318002 0x23bc17382d90caa) (w 0x1ac40678283084e 0x307455181230b62 0xdac55b81691556 0x147201ac00101f2))) (q (q (w 0xc4006825704b6 0xc0d38431006a 0x36000800d0056 0x1dd2015c0310e7d) (w 0x2b4c0014035801a 0x40104035806a 0x69c01a802a8043 0x652006c001001a)) (q (w 0x90c13182c7015a 0xae00080030d42 0x15bc023801d0049 0x5540ff83ad0796) (w 0x1c9c00c85070e4a 0xd4c103828705ea 0xc21884ad01ca 0x16d200cc001034e)))))) (q (q (q (q (q (w 0x159c473840307ee 0x259401c884d040a 0xbd40ca895b075a 0x90c07786ad0102) (w 0x1a84015801304ce 0x2c55b80030032 0x9ba00cc00d0002 0x12942518ae508ee)) (q (w 0xc3c50385070b3a 0x2adc08980310e36 0xc00681a70e4e 0x12200cc0010032) (w 0x2b406581e9043e 0x40758242803b 0xb3c35940198032 0x400c800d0e56))) (q (q (w 0x26c10f81de804b 0xeb400e84f303ca 0x841a087750eb2 0x1e1c11281a704ce) (w 0x64006872b0026 0x74a006c001004a 0x340d381e301d6 0x2bb426440198002)) (q (w 0x16ac1c88287073a 0xb8407580010006 0x340d381cd0032 0x44444840038002) (w 0xc3998333115a 0x1cd2006c0010b3a 0x6600086a90106 0x8635980830e7d)))) (q (q (q (w 0x69c001831b0291 0x2b4c14740258002 0x960058003004a 0x943508ad300dd) (w 0x6f439540258016 0x2c01280030ed2 0x25c0d3800c804b 0x1ccc027822f09e6)) (q (w 0x3600080030106 0xc00681610d4d 0x401283170016 0x3600080250042) (w 0x83438f81d1044d 0x96001875e8043 0x289c3098543037d 0xc2416f87e70ffe))) (q (q (w 0x4109847d08f6 0xd5c4e880f5094a 0xcd43b88823097a 0xa3c012802b82d2) (w 0x340018ab70042 0x1a340b384da8043 0x2ec001823d06aa 0x69c0ee8229040e)) (q (w 0xcbc05c40258002 0x9d40128539021a 0xc0d380b7042a 0x401640258002) (w 0xc0128732805b 0x1ce2012c00d0042 0x14bc08a8a370462 0xc2c3a088391122))))) (q (q (q (q (w 0x9405b80010e76 0xc04b40358042 0x6c0938124806f 0x69c0e181d700b2) (w 0x8f40a0401b8002 0x8a453c820f03b2 0x81c0ee80bb0af6 0x69c23984e5006e)) (q (w 0x6c05840398002 0xe1c05c820f03b2 0x2ec0d782290876 0x85410381dd04ea) (w 0x69c0088039006e 0x3401280350002 0x46001828f0042 0x1dd200dc033040d))) (q (q (w 0x1cac001876903f2 0x6a006c011001a 0x69c0e680010006 0x8b42ec40118002) (w 0xaf4008800100e2 0xc0e681a70632 0x79a006c00d0002 0x40f540118002)) (q (w 0x8600082068037 0x3b2012c00101d5 0x411240338002 0xde0008228806b) (w 0x8b201cc0010429 0x4129403b8002 0x1060008290807f 0xa62022c00100e1)))) (q (q (q (w 0x40a640478002 0x13600082aa8093 0xb8a028c0010581 0x417740538002) (w 0x15e000831a80ab 0x45202cc0010649 0x4198405f8002 0x4e000801280c7)) (q (w 0x7da032c00106c1 0x42ab40698002 0x1b600080d480d7 0x392038c00101b9) (w 0x405840738002 0x1de000814a80eb 0x20a03dc001034d 0x40ed407d8002))) (q (q (w 0x20e00081a48103 0x262042c0010345 0x40cf40898002 0x23600082388117) (w 0x90a047c00104cd 0x407040918002 0x25600080e68127 0xc7a04bc0010481)) (q (w 0xa943ba40018002 0x134036818c8133 0x740068091006a 0x1d8c332875e803b) (w 0x4e00680130006 0x524005801f068d 0x23c17a8003009e 0x3404480910176))))))) (q (q (q (q (q (q (w 0xbd40e7400b8026 0x3404880bb011e 0x72005c0130016 0x1141e14013839a) (w 0x2c006808f0006 0x3403d808f0026 0x2e15381328007 0x3603180490319)) (q (w 0x4601980850021 0x70405683470019 0xd404a8349058e 0x2f043208066801b) (w 0x2b3c12440138a4e 0x5a40d98c1d0012 0x4c02880648013 0xcd43b685010ee2))) (q (q (w 0xcd428080090006 0x1d7c3ba876d0ee2 0xc55b85db0e42 0xcdc00b40098e6a) (w 0x22e45728a070086 0x343bb859d0026 0x22428080110706 0x1d7c3a387750eda)) (q (w 0x2401a87710e6a 0x22c0a140098006 0xec03880570106 0x1dc2f1400d8006) (w 0x14c410d805f144e 0x46528859d1072 0x86c008805f1369 0x632008c59d1072)))) (q (q (q (w 0x2a009c059007e 0xec02c80931066 0x14c0a4400b80e2 0x10c40b7800b002f) (w 0x2435480030eda 0x243a3802b0eea 0xe0c0a9400b8e6a 0x25401f80130692)) (q (w 0x2c39080170027 0x2421887750eda 0x8f41b440098006 0x764005c04502e6) (w 0x22c00d8037041e 0x6e0128031008a 0x63400ec0850041 0x8600a80b6803f))) (q (q (w 0x760c680330039 0x7a010c0210011 0x18c00e401f80ea 0x86c02f879e803b) (w 0x167423e88ad0022 0x2fc5d14011956e 0x289c1cc805b00c2 0x295c42e8a050d86)) (q (w 0x9655b8167117a 0x2c01282eb0d1d 0x164016801f0052 0x4402281730292) (w 0x1dc43b680210ebe 0xc004834f0032 0x1d7c00b876c8017 0x24005872100d6))))) (q (q (q (q (w 0x2c39080130006 0x6443b640098eea 0x242c5805d0132 0x2b4c03240098006) (w 0xc3bf8737076e 0x463ed873e8017 0x72009c2b30045 0x5e0e080ad068e)) (q (w 0x663c38349163d 0xb2200ac01500c9 0x7600b80950692 0x128200fca810e49) (w 0x1c249801f0112 0x42200fc02708fa 0x124c013801f1502 0x1cfc03c8740803f))) (q (q (w 0x8e01e872a8043 0x3e4040895b04d5 0x52401c804f069e 0x9e1068008804b) (w 0x860048021002a 0x524013800d00dd 0x176c01087330ed2 0x1e02006c009009e)) (q (w 0x86001877f0b32 0x1e4c009c24d0025 0x124c27a83de8053 0x1e400b80950032) (w 0x8401a84930052 0x5e004800d0046 0x8c00b80130ed1 0x24249804f001a)))) (q (q (q (w 0x2b5c17889e2801b 0x1cec5bf847708fe 0x2b4c280879f00aa 0x149c0398ab70926) (w 0x124c08e800b0022 0x159c3e5805e8017 0x14043cf84590096 0x1cdc39d873f0a4e)) (q (w 0x124c0058ad301f2 0x2e001800d0012 0x2dfc4f1800f0261 0x24f43bc400f8a02) (w 0x1c8c01a824d008e 0x4600184930efe 0x16ac249874b001d 0x1e1a007c0030a4e))) (q (q (w 0x70452f879f062a 0x3c3958035008e 0x24249800b0022 0x224485400b801a) (w 0x1cfc3b4872b0023 0x1d840088722802f 0xc01784930e6e 0x4400780168023)) (q (w 0x124c006800b005e 0x1994004400b8012 0x540138256801b 0x4600580070012) (w 0xca439280350039 0x440ad8665000e 0x232008c0090016 0x1c33286ad08be)))))) (q (q (q (w 0x1fbc3328724802b 0x23dc12b4017800e 0x176400a80070926 0x2c00480110b56) (w 0x240c0800a8023 0x58410540158022 0x44005858b0012 0x5c45a801e8033)) (q (w 0x4400580090032 0x2e00a85ab0bb2 0x4c08740118036 0x1a9c0a48493004a) (w 0x13c105807d009e 0x4e008800b0012 0xd3c00083431171 0x600185ab00fa))) (q (q (w 0x560b080870ed1 0x1d8439180690009 0x2aea001c0030efe 0x1da4395890b00fe) (w 0x175c00a8003001e 0x4c00085ab0926 0x6004800b0022 0x124c0b08a5f0ec5)) (q (w 0x25c05d80408007 0xdf419487250f7e 0x1c001858b001a 0x2c00880130002) (w 0x12 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h20 h28 h36 h44 h48 h56 h58 h59 h63 h64 h78 h79 h92 h100 h107 h112 h120 h122 h127 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u57 := Z2912
  have u121 := Z2913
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2651097 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1062 85),(R u37 Z1971 37),Z3428⟩,⟨(R u78 Z290 78),(R u57 Z1248 57),Z2346,Z3899⟩,⟨(R Z534 u15 15),Z1515,(R u56 Z2658 56),(R Z4032 u20 20)⟩,⟨Z830,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4146⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1105 85),(R u57 Z2070 57),Z3522⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3924⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u101 (R u85 Z2745 85) 101),(R Z4055 u107 107)⟩,⟨Z921,Z1758,(R u57 Z3112 57),Z921⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1143 21),Z2156,Z3612⟩,⟨Z469,Z1381,Z2580,Z3986⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1582 79),Z2806,Z4077⟩,⟨Z967,(R u36 Z1821 36),(R Z3206 u122 122),Z967⟩⟩,⟨⟨Z152,(R u56 Z1198 56),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3697⟩,⟨Z499,(R Z1470 u157 157),(R (R Z2619 u59 59) u179 179),Z4011⟩,⟨(R u79 Z775 79),Z1641,(R u57 Z2923 57),Z4116⟩,⟨Z1034,(R u101 (R Z1904 u69 69) 101),Z3319,Z1034⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u101 Z1985 101),Z3488⟩,⟨(R u79 Z334 79),(R u121 Z1268 121),(R u78 Z2374 78),Z3903⟩,⟨(R u79 Z543 79),(R Z1525 u14 14),Z2675,Z4037⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R u121 Z3040 121),Z4152⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1109 85),(R u57 Z2083 57),Z3546⟩,⟨(R u1 Z421 1),(R (R Z1338 u92 92) u122 122),Z2511,(R Z3930 u107 107)⟩,⟨Z598,(R u78 Z1546 78),(R u56 Z2765 56),Z4060⟩,⟨Z925,(R u36 Z1770 36),(R Z3155 u127 127),Z925⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R Z2167 u122 122),Z3641⟩,⟨Z479,(R Z1389 u92 92),(R Z2589 u122 122),Z3991⟩,⟨(R u78 Z707 78),(R u79 Z1591 79),(R u63 (R u56 Z2815 56) 63),(R Z4084 u107 107)⟩,⟨Z971,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u63 Z3227 63),Z971⟩⟩,⟨⟨(R Z162 u20 20),Z1214,(R u37 Z2281 37),Z3765⟩,⟨(R u78 Z503 78),(R u85 Z1484 85),Z2642,(R Z4017 u20 20)⟩,⟨(R u48 Z796 48),(R Z1653 u92 92),(R u57 Z2927 57),Z4121⟩,⟨(R Z1039 u92 92),(R u37 Z1913 37),Z3325,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),(R u101 Z1995 101),Z3500⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),(R u48 Z2387 48),Z3910⟩,⟨(R u79 Z555 79),(R u78 Z1532 78),(R (R Z2694 u100 100) u120 120),Z4043⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1727 36),Z3095,Z4159⟩⟩,⟨⟨(R u65 Z69 65),Z1128,Z2117,Z3559⟩,⟨(R u65 Z441 65),Z1352,Z2551,Z3935⟩,⟨Z609,(R u63 Z1557 63),Z2770,Z4066⟩,⟨Z932,(R u36 Z1775 36),Z3178,Z932⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),Z2183,Z3649⟩,⟨(R u78 Z486 78),Z1393,Z2594,(R Z3998 u107 107)⟩,⟨(R u78 Z721 78),Z1609,Z2851,Z4092⟩,⟨Z982,(R u101 Z1889 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z982⟩⟩,⟨⟨Z178,Z1222,(R u101 Z2320 101),Z3774⟩,⟨Z515,(R u85 Z1493 85),Z2646,(R Z4021 u20 20)⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1657 u92 92),(R u121 Z2936 121),(R Z4127 u107 107)⟩,⟨(R u21 Z1045 21),(R u101 Z1937 101),Z3359,(R u21 Z1045 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1083 21),(R u101 Z2000 101),Z3506⟩,⟨Z401,Z1305,(R u63 Z2399 63),Z3920⟩,⟨Z570,(R u78 Z1538 78),(R u37 (R u21 Z2719 21) 37),Z4048⟩,⟨Z902,Z1732,(R (R Z3104 u92 92) u122 122),Z902⟩⟩,⟨⟨Z88,(R u21 Z1133 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3606⟩,⟨Z455,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2565 u58 58) u178 178),(R Z3982 u20 20)⟩,⟨(R Z616 u92 92),(R u63 Z1566 63),Z2797,Z4072⟩,⟨Z954,Z1791,(R (R (R Z3184 u58 58) u64 64) u190 190),Z954⟩⟩,⟨⟨Z141,Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3665⟩,⟨Z495,(R u21 Z1456 21),Z2613,Z4004⟩,⟨(R u79 Z771 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4098⟩,⟨Z1016,(R u101 Z1895 101),(R (R (R Z3314 u112 112) u120 120) u127 127),Z1016⟩⟩,⟨⟨Z247,Z1235,Z2335,Z3866⟩,⟨Z522,Z1504,(R u36 Z2650 36),(R Z4027 u20 20)⟩,⟨(R u79 Z811 79),(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z4141⟩,⟨(R u21 Z1057 21),(R u101 Z1941 101),Z3417,(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u37 Z1972 37),Z3443⟩,⟨(R Z296 u69 69),(R u57 Z1251 57),(R Z2354 u14 14),(R Z3900 u20 20)⟩,⟨(R Z538 u15 15),Z1518,(R u56 (R u36 Z2659 36) 56),Z4034⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R u121 Z2945 121) u122 122),Z4148⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1106 85),(R u57 Z2074 57),Z3524⟩,⟨(R u1 Z408 1),Z1331,(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3925⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R u101 (R u85 Z2746 85) 101),Z4057⟩,⟨Z922,(R Z1760 u100 100),(R u63 (R u57 Z3117 57) 63),Z922⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),Z2158,Z3613⟩,⟨Z473,Z1384,Z2583,Z3987⟩,⟨(R u79 (R u78 Z648 78) 79),Z1584,(R u63 (R u56 Z2811 56) 63),Z4081⟩,⟨Z968,(R u36 Z1822 36),(R Z3207 u122 122),Z968⟩⟩,⟨⟨(R u36 Z154 36),(R u56 Z1202 56),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3703⟩,⟨Z500,(R u85 Z1475 85),Z2630,Z4012⟩,⟨(R u79 Z776 79),Z1646,(R u57 Z2924 57),Z4117⟩,⟨(R Z1036 u92 92),Z1905,Z3321,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u101 Z1986 101),Z3491⟩,⟨(R u79 Z335 79),(R u121 Z1271 121),Z2382,Z3905⟩,⟨(R u79 Z544 79),Z1527,Z2677,Z4039⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1724 36),Z3052,Z4156⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1110 85),Z2086,Z3547⟩,⟨(R Z429 u137 137),(R Z1339 u122 122),(R u121 Z2516 121),Z3932⟩,⟨Z600,Z1548,(R u56 Z2766 56),Z4062⟩,⟨Z927,(R u36 Z1771 36),Z3158,Z927⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R Z2168 u122 122),Z3642⟩,⟨(R Z480 u14 14),(R Z1390 u92 92),(R Z2591 u122 122),Z3995⟩,⟨(R u78 Z718 78),(R u79 Z1596 79),(R u63 Z2823 63),Z4087⟩,⟨Z972,(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),(R u63 Z3231 63),Z972⟩⟩,⟨⟨Z172,Z1216,(R u37 Z2287 37),Z3767⟩,⟨(R u78 Z504 78),(R u85 Z1487 85),Z2643,(R Z4018 u20 20)⟩,⟨(R u48 Z797 48),(R Z1654 u92 92),(R u57 Z2928 57),Z4122⟩,⟨(R Z1040 u92 92),(R u101 Z1932 101),Z3326,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1078 21),(R u101 Z1996 101),Z3501⟩,⟨Z370,Z1282,(R u63 (R u48 Z2388 48) 63),Z3911⟩,⟨Z565,Z1533,Z2700,Z4044⟩,⟨Z883,(R u36 Z1728 36),(R (R Z3100 u92 92) u122 122),Z4165⟩⟩,⟨⟨(R u65 Z70 65),Z1129,Z2135,Z3598⟩,⟨(R u65 Z447 65),Z1353,Z2560,Z3937⟩,⟨(R Z612 u92 92),Z1558,Z2771,Z4068⟩,⟨Z934,Z1782,(R (R (R Z3179 u58 58) u64 64) u190 190),Z934⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),Z2185,Z3651⟩,⟨Z488,(R u21 Z1449 21),Z2606,Z4001⟩,⟨(R u78 Z723 78),Z1620,(R (R Z2853 u120 120) u127 127),Z4093⟩,⟨Z983,(R u101 Z1890 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z983⟩⟩,⟨⟨Z179,Z1225,Z2329,Z3816⟩,⟨Z516,Z1496,Z2647,(R Z4023 u20 20)⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1658 u92 92),(R u121 Z2937 121),(R Z4128 u107 107)⟩,⟨(R u21 Z1049 21),(R u101 Z1938 101),Z3384,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1085 21),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3517⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2429 u107 107) u112 112) u127 127),Z3921⟩,⟨Z576,Z1539,(R u37 (R u21 Z2720 21) 37),Z4050⟩,⟨Z903,Z1737,Z3105,Z903⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1140 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3608⟩,⟨Z459,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2567 u58 58) u178 178),Z3983⟩,⟨(R Z617 u92 92),(R u63 Z1571 63),Z2799,Z4073⟩,⟨Z956,Z1810,Z3198,Z956⟩⟩,⟨⟨Z146,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3666⟩,⟨(R u78 Z496 78),(R u21 Z1458 21),(R (R Z2615 u59 59) u179 179),Z4006⟩,⟨(R u79 Z772 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4099⟩,⟨Z1021,(R u101 Z1896 101),(R (R (R Z3315 u112 112) u120 120) u127 127),Z1021⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1239 57),(R u48 Z2340 48),Z3868⟩,⟨Z528,Z1507,(R u56 Z2652 56),(R Z4028 u20 20)⟩,⟨(R u78 Z814 78),(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),Z4142⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,Z3424,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),(R u37 Z1974 37),Z3449⟩,⟨(R (R Z326 u5 5) u15 15),Z1256,(R u78 Z2362 78),Z3901⟩,⟨(R u79 Z539 79),(R Z1521 u14 14),(R u36 Z2661 36),Z4035⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z3027 121),Z4149⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1107 85),(R u57 Z2076 57),Z3525⟩,⟨(R u1 Z415 1),(R (R Z1336 u92 92) u122 122),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3927⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1544,Z2753,Z4058⟩,⟨Z923,(R Z1761 u100 100),(R u63 (R u57 Z3118 57) 63),Z923⟩⟩,⟨⟨(R u1 Z104 1),(R Z1154 u151 151),(R Z2164 u122 122),Z3632⟩,⟨Z474,Z1387,Z2586,Z3988⟩,⟨(R u79 Z656 79),(R u79 Z1585 79),(R u56 Z2812 56),Z4082⟩,⟨Z969,(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R Z3209 u122 122),Z969⟩⟩,⟨⟨(R u36 Z156 36),(R Z1203 u20 20),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3746⟩,⟨Z501,(R u85 Z1481 85),Z2636,Z4013⟩,⟨Z777,Z1648,(R u57 Z2925 57),Z4118⟩,⟨(R Z1037 u92 92),(R u37 Z1910 37),Z3322,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),(R u101 Z1987 101),Z3496⟩,⟨(R u79 Z343 79),(R u121 Z1274 121),(R u48 Z2383 48),Z3907⟩,⟨Z546,(R u78 Z1529 78),Z2682,(R Z4040 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1725 36),Z3083,Z4157⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R u121 Z2100 121),Z3550⟩,⟨(R u65 Z434 65),(R (R Z1340 u92 92) u122 122),Z2541,Z3933⟩,⟨Z604,Z1553,(R u56 Z2767 56),Z4063⟩,⟨Z929,(R u36 Z1773 36),Z3166,Z929⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R Z2169 u122 122),Z3644⟩,⟨(R Z481 u14 14),(R Z1391 u92 92),(R Z2592 u122 122),Z3996⟩,⟨(R u78 Z719 78),(R Z1601 u127 127),(R u63 Z2824 63),Z4088⟩,⟨Z980,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z980⟩⟩,⟨⟨Z173,Z1219,(R u37 Z2291 37),Z3769⟩,⟨Z505,(R u85 Z1488 85),Z2644,(R Z4019 u20 20)⟩,⟨(R (R Z798 u14 14) u15 15),(R Z1655 u92 92),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4125 u107 107)⟩,⟨(R Z1041 u92 92),(R u101 Z1934 101),Z3327,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),(R u101 Z1997 101),Z3503⟩,⟨(R (R Z376 u40 40) u136 136),Z1288,(R u63 (R u48 Z2390 48) 63),Z3913⟩,⟨Z566,(R u78 Z1536 78),(R u37 (R u21 Z2710 21) 37),Z4045⟩,⟨Z900,Z1729,(R (R Z3101 u92 92) u122 122),Z900⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1130 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3602⟩,⟨(R u65 Z449 65),Z1358,(R (R Z2562 u58 58) u178 178),Z3938⟩,⟨Z613,(R u63 Z1560 63),Z2778,(R Z4069 u107 107)⟩,⟨Z936,Z1783,(R (R (R Z3180 u58 58) u64 64) u190 190),Z936⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),Z2188,Z3661⟩,⟨(R u78 Z491 78),(R u21 Z1452 21),Z2607,Z4002⟩,⟨(R u79 Z761 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2856 u120 120) u127 127),Z4094⟩,⟨Z985,(R u101 Z1892 101),Z3303,Z985⟩⟩,⟨⟨Z181,(R Z1231 u120 120),(R u48 Z2330 48),Z3823⟩,⟨Z520,Z1500,(R u56 Z2648 56),(R (R Z4024 u20 20) u107 107)⟩,⟨(R u79 Z808 79),Z1659,(R u121 Z2938 121),(R Z4130 u107 107)⟩,⟨(R u21 Z1050 21),(R u101 Z1939 101),Z3412,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),Z2064,Z3519⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u48 Z2439 48),(R Z3922 u20 20)⟩,⟨(R (R Z586 u28 28) u140 140),(R u78 Z1540 78),(R u101 (R u85 Z2736 85) 101),Z4052⟩,⟨(R Z906 u20 20),Z1755,(R u63 (R u57 Z3106 57) 63),(R Z906 u20 20)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1141 21),Z2145,Z3610⟩,⟨Z462,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2577,Z3984⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1574 u15 15),(R Z2802 u120 120),Z4074⟩,⟨(R Z957 u20 20),(R (R Z1813 u100 100) u107 107),Z3199,(R Z957 u20 20)⟩⟩,⟨⟨(R u36 Z148 36),(R u56 Z1191 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3668⟩,⟨(R u78 Z497 78),(R u21 Z1461 21),(R (R Z2616 u59 59) u179 179),Z4007⟩,⟨(R u79 Z773 79),Z1634,(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4100⟩,⟨Z1022,(R u101 Z1898 101),Z3317,Z1022⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1242 57),(R u48 Z2341 48),Z3895⟩,⟨Z532,Z1511,(R u56 (R u36 Z2653 36) 56),(R Z4029 u20 20)⟩,⟨(R u78 Z815 78),(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),Z4143⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),Z3425,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R (R Z1983 u40 40) u167 167),Z3473⟩,⟨(R u79 Z331 79),(R u121 Z1265 121),(R u78 Z2373 78),Z3902⟩,⟨Z541,(R Z1524 u14 14),(R u56 (R u36 Z2664 36) 56),Z4036⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R u121 Z3029 121),Z4151⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1108 85),(R u57 Z2080 57),Z3545⟩,⟨(R u1 Z417 1),(R (R Z1337 u92 92) u122 122),(R u57 Z2490 57),Z3929⟩,⟨Z595,(R u78 Z1545 78),(R u56 Z2764 56),Z4059⟩,⟨Z924,Z1765,(R u121 Z3138 121),Z924⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),(R Z2166 u122 122),Z3635⟩,⟨Z475,(R Z1388 u92 92),(R Z2588 u122 122),Z3990⟩,⟨(R u78 Z705 78),(R u79 Z1587 79),(R u63 (R u56 Z2814 56) 63),(R Z4083 u107 107)⟩,⟨Z970,(R (R (R (R u36 Z1840 36) u40 40) u44 44) u164 164),(R Z3210 u122 122),Z970⟩⟩,⟨⟨(R u36 Z159 36),Z1213,(R u37 Z2278 37),Z3756⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2641,Z4014⟩,⟨(R u48 Z795 48),Z1652,(R u57 Z2926 57),Z4119⟩,⟨Z1038,(R u37 Z1911 37),Z3323,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),Z3498⟩,⟨(R u79 Z346 79),(R u121 Z1277 121),(R u63 (R u48 Z2385 48) 63),(R Z3908 u107 107)⟩,⟨(R u79 Z550 79),Z1530,Z2688,Z4042⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1726 36),Z3084,Z4158⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R Z2112 u107 107),Z3551⟩,⟨(R u65 Z437 65),Z1341,Z2547,Z3934⟩,⟨Z606,Z1554,(R u56 Z2768 56),Z4065⟩,⟨Z930,(R u36 Z1774 36),Z3168,Z930⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),Z2181,Z3645⟩,⟨(R Z484 u14 14),(R Z1392 u92 92),(R Z2593 u122 122),(R Z3997 u107 107)⟩,⟨(R u78 Z720 78),Z1606,(R u63 Z2826 63),Z4090⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z981⟩⟩,⟨⟨Z175,Z1220,(R u101 Z2317 101),Z3773⟩,⟨Z512,(R u85 Z1490 85),Z2645,(R Z4020 u20 20)⟩,⟨(R u79 (R u78 Z804 78) 79),Z1656,(R u121 Z2935 121),(R Z4126 u107 107)⟩,⟨(R u21 Z1044 21),(R u101 Z1936 101),Z3328,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),(R u101 Z1998 101),Z3505⟩,⟨Z400,Z1294,(R u63 Z2394 63),Z3915⟩,⟨Z567,Z1537,(R u37 (R u21 Z2716 21) 37),Z4047⟩,⟨Z901,Z1730,(R (R Z3102 u92 92) u122 122),Z901⟩⟩,⟨⟨Z87,(R u21 Z1131 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3603⟩,⟨(R u65 Z450 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3981 u20 20)⟩,⟨(R Z614 u92 92),(R u63 Z1562 63),Z2796,Z4071⟩,⟨Z953,Z1785,(R (R (R Z3181 u58 58) u64 64) u190 190),Z953⟩⟩,⟨⟨Z139,(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3663⟩,⟨(R u78 Z492 78),(R u21 Z1455 21),Z2610,Z4003⟩,⟨(R u79 Z762 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2863 56),Z4097⟩,⟨Z988,(R u101 Z1894 101),(R (R (R Z3311 u112 112) u120 120) u127 127),Z988⟩⟩,⟨⟨Z184,(R Z1232 u120 120),(R u48 Z2332 48),Z3854⟩,⟨Z521,Z1501,Z2649,(R Z4026 u20 20)⟩,⟨(R u79 Z809 79),(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),(R Z4131 u107 107)⟩,⟨(R u21 Z1053 21),(R u101 Z1940 101),Z3415,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R u57 Z2067 57),Z3521⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3923⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1541,(R u101 (R u85 Z2742 85) 101),Z4054⟩,⟨Z920,Z1757,(R u57 Z3111 57),Z920⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1142 21),Z2154,Z3611⟩,⟨Z463,Z1378,Z2579,Z3985⟩,⟨(R u79 (R u78 Z645 78) 79),Z1580,(R Z2803 u120 120),Z4076⟩,⟨(R Z959 u20 20),(R (R Z1815 u100 100) u107 107),(R Z3205 u122 122),(R Z959 u20 20)⟩⟩,⟨⟨(R u36 Z150 36),(R u56 Z1197 56),Z2265,Z3670⟩,⟨(R u78 Z498 78),(R u21 Z1462 21),(R (R Z2618 u59 59) u179 179),Z4008⟩,⟨(R u79 Z774 79),Z1636,(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),(R Z4114 u107 107)⟩,⟨Z1025,(R u101 Z1901 101),Z3318,Z1025⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1245 57),(R u48 Z2343 48),Z3898⟩,⟨(R Z533 u15 15),Z1513,(R u36 Z2655 36),(R Z4031 u20 20)⟩,⟨(R u78 Z817 78),(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4145⟩,⟨(R u85 Z1061 85),(R u37 Z1970 37),Z3427,(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
