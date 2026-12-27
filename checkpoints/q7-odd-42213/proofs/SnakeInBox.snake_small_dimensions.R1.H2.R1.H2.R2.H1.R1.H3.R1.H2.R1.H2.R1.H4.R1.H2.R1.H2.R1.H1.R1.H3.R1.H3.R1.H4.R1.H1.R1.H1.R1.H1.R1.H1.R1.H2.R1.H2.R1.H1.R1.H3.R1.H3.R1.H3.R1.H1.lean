import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2739507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 1035923583015338118) (lf 1794253) (lf 110621361574202983892762670)) (node (lf 92918464454791) (lf 3154436111) (lf 123709085556881) (lf 69827243532351)) (node (lf 10268876933) (lf 3355754518) (lf 69825498701915) (lf 3211601)) (node (lf 999903581619568782) (lf 1613893) (lf 1062977070777794724) (lf 15435874339))) (node (node (node (lf 2483101701) (lf 15772450916) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 14832771277) (lf 1007667)) (node (lf 7379454313395251101828) (lf 3288719401) (lf 14832787605) (lf 9445881518900173848766)) (node (lf 14429659287) (lf 12819325107) (lf 15101321423) (lf 83572547584016)) (node (lf 123705863905425) (lf 1630279) (lf 9076870068535266394278) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 139654620758136) (lf 1105927) (lf 1105927)) (lf 1433773) (lf 7449862223) (lf 17114800375)) (node (lf 2951695242168969035784) (lf 97318323159184) (lf 1108007568553951430) (lf 3211529)) (node (lf 88520954929289) (lf 8389107765) (lf 53332622835744) (lf 10200834072)) (node (lf 29140078338053) (lf 118211393151111) (lf 1117020816129425576) (lf 12080611380))) (node (node (lf 7305658333200028598407) (lf 7315365933) (lf 6510223439) (lf 8523849851)) (node (lf 12013723795) (lf 101716973740197) (lf 14967070875) (lf 3326251)) (node (lf 6241394715) (lf 4228259873) (lf 1859683) (lf 11274616867)) (node (lf 8412490009117514285188) (lf 114912455614601) (lf 8389501005) (lf 16643981379)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 26391030841380) (lf 1925327) (lf 1076488969238724782)) (node (lf 110512261111943) (lf 4058562945784431820814) (lf 1008921229322190992) (lf 69826371108926)) (node (lf 1237015) (lf 136901614280857) (lf 69825364451415) (lf 3293535)) (node (lf 2214797329) (lf 11953832472922519257092) (lf 60480052543526) (lf 16644333688))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 101716705222793) (lf 15906480325) (lf 67076786634802)) (node (lf 112161729912964) (lf 3288702993) (lf 14765670548) (lf 17249059040)) (node (lf 963853893275631750) (lf 4094124085) (lf 17114587355) (lf 98965710602256)) (node (lf 319523) (lf 47833655336967) (lf 9076870067985174806694) (lf 11275305000))) (node (node (lf 2617434119) (lf 1433763) (lf 14966989007) (lf 17114783959)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 1108007568553853078) (lf 3277079)) (node (lf 101715094446217) (lf 516155) (lf 141302345490641) (lf 10201096216)) (node (lf 88253503491431971867082756) (lf 8486430125394151096454) (lf 1925227) (lf 14362001475))) (node (node (lf 40134925950983) (lf 11879686285) (lf 6510223437) (lf 8523833403)) (node (lf 1220629) (lf 103916265447573) (lf 68725987057755) (lf 3293509)) (node (lf 6241624085) (lf 4161241120) (lf 1876069) (lf 548899)) (node (lf 3154452519) (lf 1044949476249747652) (lf 68726792429613) (lf 17046683715)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 1679437) (lf 7449747505)) (node (lf 92919001325701) (lf 16040468655) (lf 12470404365078690807826) (lf 141304358953199)) (node (lf 47830433718279) (lf 136351858458776) (lf 12913288357382577635406) (lf 3260783)) (node (lf 794657) (lf 112713432342661) (lf 135805726957799) (lf 17046986878))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 15906480269) (lf 2023603)) (node (lf 11745239183) (lf 3288670225) (lf 1761367) (lf 3195139)) (node (lf 18143619751945) (lf 8389107771) (lf 17114587343) (lf 117657408552976)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 136904835915977) (lf 109963242962996))) (node (node (lf 10134560903) (lf 1925307) (lf 16040714439) (lf 136905775456441)) (node (lf 1204243) (lf 12148170899) (lf 6241869907) (lf 3211559)) (node (lf 828746454143238280) (lf 8523341871) (lf 141302345474209) (lf 123155503644696)) (node (lf 99517413531813) (lf 40136939708425) (lf 1941739) (lf 15301640259))) (node (node (lf 22541666230281) (lf 15906218149) (lf 5436416017) (lf 1144052309766652090)) (node (lf 1677893637) (lf 828761849185206420) (lf 6510321741) (lf 3293511)) (node (lf 14966595739) (lf 565315) (lf 59380406698020) (lf 13422362659)) (node (lf 6912598055) (lf 1044949476249747592) (lf 1957999) (lf 125357748158536)))) (node (node (node (node (lf 1597587) (lf 15033401440) (lf 1597587) (lf 1597587)) (lf 97318121824393) (lf 6241755205) (lf 7382630448)) (node (lf 110511187435657) (lf 16040583343) (lf 14698602707) (lf 9445881521099734106334)) (node (lf 10256777027746147745798) (lf 8254906427) (lf 123710025162959) (lf 3187075)) (node (lf 6509830161) (lf 15369609413) (lf 127008828350631) (lf 109962437656616))) (node (node (node (lf 11074183301) (lf 1925244) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 7449747535) (lf 1859795)) (node (lf 927837190414786694) (lf 797232803100295312) (lf 51682885648406) (lf 3293443)) (node (lf 13745371906056) (lf 499757) (lf 53332690051105) (lf 15771762704)) (node (lf 29140078370853) (lf 127008023060679) (lf 136904835899561) (lf 126455917625396))) (node (node (lf 13355835527) (lf 4094042157) (lf 16040714383) (lf 140754200477880)) (node (lf 10403094675) (lf 32988906012708) (lf 14967087323) (lf 3195179)) (node (lf 12550627475) (lf 17114325167) (lf 1153045214564941984) (lf 15771828248)) (node (lf 125906229502117) (lf 43985364631560) (lf 1941613) (lf 876611))) (node (node (lf 79790579942186610048679940) (lf 3288719399) (lf 114912858284177) (lf 68727664902204)) (node (lf 99516071190675) (lf 3422871575) (lf 15101305037) (lf 3244363)) (node (lf 14966546583) (lf 1614019) (lf 1062977070778040516) (lf 15033172003)) (node (lf 127005338427527) (lf 745549) (lf 8523735119) (lf 136352864600136))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (lf 1384489) (lf 1925325) (lf 140203773452495)) (node (lf 110510650499207) (lf 7449468967) (lf 123709085524113) (lf 69827176546398)) (node (lf 12147957909) (lf 4161060886) (lf 53332690001999) (lf 3277139)) (node (lf 999903581619536014) (lf 55530505183301) (lf 1892455) (lf 15436374118))) (node (node (node (lf 4630585349) (lf 136354743648356) (lf 4630585349) (lf 4630585349)) (lf 128104984289445) (lf 15906513101) (lf 811091)) (node (lf 9887797121270329483268) (lf 401455) (lf 14161584277) (lf 9408965512754617893054)) (node (lf 118207768879239) (lf 12819325083) (lf 17114603743) (lf 9663963152)) (node (lf 123156108083344) (lf 47834058006599) (lf 8781695141208057757862) (lf 11275165736))) (node (node (node (lf 1543577607) (lf 17046683772) (lf 1543577607) (lf 1543577607)) (lf 1417379) (lf 7449731087) (lf 16712130791)) (node (lf 114910844690577) (lf 1466419) (lf 999917328870719638) (lf 3260681)) (node (lf 101715631349911) (lf 8389107757) (lf 53332488618016) (lf 10939990040)) (node (lf 55528894341157) (lf 127007486173319) (lf 1049465172316979368) (lf 139650057355316))) (node (node (lf 1122313) (lf 3984766962290204639244) (lf 53331750412305) (lf 8389615707)) (node (lf 12013756563) (lf 101716973740181) (lf 14698569883) (lf 3178821)) (node (lf 6241394709) (lf 4094042145) (lf 6913040483) (lf 11275624488)) (node (lf 8412526037914533249156) (lf 128106595147913) (lf 8389500973) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 14362312790) (lf 1204357) (lf 1204357)) (lf 22542538801160) (lf 1794243) (lf 1144045712696787118)) (node (lf 84122371432581) (lf 11879702695) (lf 1728595) (lf 141304358985967)) (node (lf 1677910035) (lf 136901614182553) (lf 69825364418639) (lf 3318163)) (node (lf 270361) (lf 11953940561512599404548) (lf 56631426072614) (lf 1015843))) (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 128105521225897) (lf 13758931085) (lf 2056439)) (node (lf 1171471) (lf 401453) (lf 14094467220) (lf 17249009888)) (node (lf 1253401) (lf 499771) (lf 140202699579599) (lf 9664225296)) (node (lf 417827) (lf 56630687948871) (lf 136904835916005) (lf 139649252048936))) (node (node (lf 4764917767) (lf 1532079) (lf 16040730831) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 483379) (lf 9076798001593970114710) (lf 3178789)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 141302345490593) (lf 13087473688)) (node (lf 88255274378863047984037892) (lf 8486466154191170060422) (lf 893035) (lf 14362894422))) (node (node (lf 22541666164741) (lf 15906250925) (lf 53331750395921) (lf 114248139091603012690067514)) (node (lf 1677893651) (lf 101716973625493) (lf 6510321755) (lf 3342661)) (node (lf 6241624077) (lf 4161142816) (lf 55531981545509) (lf 1597475)) (node (lf 56628003282983) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 17047249022)))) (node (node (node (node (lf 1335431) (lf 15033262176) (lf 1335431) (lf 1335431)) (lf 101716168335525) (lf 5436448837) (lf 7315529777)) (node (lf 110511187370117) (lf 12819226791) (lf 1761491) (lf 141304358887647)) (node (lf 5838675991) (lf 136351858360472) (lf 123710025195735) (lf 3285391)) (node (lf 2214797329) (lf 15369576645) (lf 131407277777095) (lf 98967321215016))) (node (node (node (lf 10000375941) (lf 16643981419) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123428) (lf 1695823) (lf 2056419)) (node (lf 13892722831) (lf 401425) (lf 52232641470487) (lf 3227907)) (node (lf 144128933447761928) (lf 4094074925) (lf 9371954918371161194702) (lf 123154966773776)) (node (lf 1466531) (lf 118211393167559) (lf 136904835915945) (lf 117659824472116))) (node (node (lf 11208302727) (lf 1053944579064430754) (lf 13893165199) (lf 141303956185273)) (node (lf 1543675923) (lf 837768498751226002) (lf 8255152219) (lf 3227943)) (node (lf 828750302635278472) (lf 8523341883) (lf 141302345375905) (lf 125354526933016)) (node (lf 99517145063557) (lf 44535120453641) (lf 1958123) (lf 15302418532))) (node (node (lf 40133852274697) (lf 15906349229) (lf 6510223377) (lf 68727731888189)) (node (lf 3556974613) (lf 846776247694688404) (lf 8389402717) (lf 3342663)) (node (lf 12819112087) (lf 581699) (lf 55531914428452) (lf 13423108168)) (node (lf 6912532487) (lf 1044949476249731208) (lf 8523735143) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 7315497029) (lf 7248412720)) (node (lf 110512261177481) (lf 16040452239) (lf 14430134419) (lf 9445881521099734106302)) (node (lf 10268893331) (lf 4501284810151336230938) (lf 140202833862871) (lf 3219847)) (node (lf 10805780625) (lf 13758931077) (lf 131407143297191) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 17046683755) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 6375989319) (lf 1859763)) (node (lf 1187857) (lf 97318457409704) (lf 47834259308566) (lf 3326211)) (node (lf 17593863946248) (lf 8389107757) (lf 53332622934096) (lf 136349106503696)) (node (lf 55528357437477) (lf 118210990497927) (lf 128108474212521) (lf 12080472116))) (node (node (lf 11208417415) (lf 7315267629) (lf 8781650092566125265038) (lf 136905708339384)) (node (lf 12013707411) (lf 32988906012692) (lf 16846135515) (lf 3244331)) (node (lf 14698111123) (lf 139650796044462) (lf 9445746397716005126304) (lf 136349643374616)) (node (lf 125905692565637) (lf 43985364615176) (lf 8389501029) (lf 1925187))) (node (node (lf 79791760533807327459983364) (lf 4228259887) (lf 123709085573265) (lf 68727664771132)) (node (lf 10268876947) (lf 4228177943) (lf 123160135155916) (lf 3293515)) (node (lf 855771900466610318) (lf 1630403) (lf 1062977070778040484) (lf 15033720928)) (node (lf 783718705347707014) (lf 12175328519692063703106) (lf 8523735087) (lf 13422788680))))) (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 1695939) (lf 140203773452463)) (node (lf 92919001325703) (lf 4228243471) (lf 1008921229322191048) (lf 69827176546366)) (node (lf 12147925125) (lf 101716973658265) (lf 69825498701911) (lf 3211615)) (node (lf 999903581216882830) (lf 42336097181701) (lf 61029808136231) (lf 1335403))) (node (node (node (lf 2483200005) (lf 15301836900) (lf 2483200005) (lf 2483200005)) (lf 101716168319113) (lf 14027432077) (lf 811059)) (node (lf 95117487743109) (lf 3288703017) (lf 14832672917) (lf 141304358969569)) (node (lf 14429642899) (lf 12550824091) (lf 140202699612375) (lf 10939924496)) (node (lf 1335331) (lf 56630151028807) (lf 9076843046387410583718) (lf 15771959336))) (node (node (lf 2617319431) (lf 1532077) (lf 4058707078566841466894) (lf 16712130775)) (node (lf 6493974569610265067656) (lf 434227) (lf 1108007568553951382) (lf 3178765)) (node (lf 101715094462601) (lf 12685099180) (lf 123710025212113) (lf 92369177608216)) (node (lf 55528357404677) (lf 127008023044231) (lf 1117020816129196200) (lf 13422362691))) (node (node (lf 22541666164743) (lf 11879686309) (lf 53331750395977) (lf 8389615675)) (node (lf 14161240211) (lf 99517816152213) (lf 9224371956933029675162) (lf 3195205)) (node (lf 6241624097) (lf 34088887386144) (lf 15504023779) (lf 12080021539)) (node (lf 8412526040113556504708) (lf 114912455598217) (lf 7315497005) (lf 1015875)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 1925339) (lf 7449976913)) (node (lf 92918464454789) (lf 12819243183) (lf 6107619411) (lf 141304358985951)) (node (lf 47830433718291) (lf 101716906541208) (lf 12913153249393756520526) (lf 3342687)) (node (lf 6509830169) (lf 13758963909) (lf 60480052314150) (lf 1335420))) (node (node (node (lf 10000343173) (lf 136354877866086) (lf 10000343173) (lf 10000343173)) (lf 128104984289417) (lf 15906611405) (lf 2023651)) (node (lf 9731956871) (lf 3288670225) (lf 120960373522580) (lf 3162371)) (node (lf 18143619768341) (lf 8389107771) (lf 14967038159) (lf 13087408144)) (node (lf 811043) (lf 56630687883271) (lf 128108608659657) (lf 12080144436))) (node (node (lf 4765048839) (lf 1925295) (lf 14027448463) (lf 2039929)) (node (lf 7674638256168252850312) (lf 417811) (lf 1794139) (lf 3227941)) (node (lf 720660063086346376) (lf 516143) (lf 141302345474257) (lf 109961363914776)) (node (lf 88255274414891845003001860) (lf 8486466157489704943750) (lf 909419) (lf 15033172035))) (node (node (lf 40133852209157) (lf 12684992677) (lf 6510223433) (lf 17114816731)) (node (lf 29138736029715) (lf 846777897163571364) (lf 8389369947) (lf 3211591)) (node (lf 414364153214615564) (lf 4026925088) (lf 59930162274341) (lf 1335363)) (node (lf 2751782919) (lf 8560226109437932765320) (lf 130307497500845) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 92919941079177) (lf 6241787981) (lf 7382859856)) (node (lf 110512261111941) (lf 11745419407) (lf 1794259) (lf 141304358887615)) (node (lf 5838659603) (lf 4228358203) (lf 140202833862875) (lf 3342703)) (node (lf 53328528744465) (lf 13490495621) (lf 128108608413863) (lf 11274838056))) (node (node (node (lf 11074117765) (lf 16644923512) (lf 11074117765) (lf 11074117765)) (lf 8560081976655523119240) (lf 5436465223) (lf 2056403)) (node (lf 113811198713999) (lf 97318524493969) (lf 52232641372183) (lf 3252619)) (node (lf 144128933447761928) (lf 499765) (lf 1843297) (lf 125353990062096)) (node (lf 1859747) (lf 127007486189767) (lf 128108608430249) (lf 123157382692916))) (node (node (lf 13355786375) (lf 1417261) (lf 16040845519) (lf 140754200477928)) (node (lf 3025491222364862709779) (lf 1482805) (lf 6376087635) (lf 3309863)) (node (lf 828750302635262088) (lf 8523341871) (lf 1153045214564942032) (lf 126454038577176)) (node (lf 125906229469349) (lf 43985364631620) (lf 1925347) (lf 15435874371))) (node (node (lf 40134926016521) (lf 15906218125) (lf 101553310987325458780586000) (lf 68726792364093)) (node (lf 29138736029701) (lf 846777897163456660) (lf 8389369933) (lf 3162443)) (node (lf 14966595735) (lf 680003) (lf 59380406452260) (lf 14362001443)) (node (lf 88859811084653856798556166) (lf 647245) (lf 7449927759) (lf 13422649416)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 101716168335497) (lf 7315628109) (lf 1007715)) (node (lf 110512261243017) (lf 1450033) (lf 14698569875) (lf 9445881521099733975230)) (node (lf 118207768879251) (lf 12685107355) (lf 15101321431) (lf 3277179)) (node (lf 15100813465) (lf 15369543813) (lf 135805189808295) (lf 123156577386536))) (node (node (node (lf 13221798021) (lf 17047576702) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 7449731143) (lf 1728691)) (node (lf 44533509398541) (lf 97318457409680) (lf 51682885550102) (lf 3350935)) (node (lf 17593863929864) (lf 1024061) (lf 436900847076114464) (lf 9664692240)) (node (lf 29139809902597) (lf 127007083520135) (lf 136904835670185) (lf 15772057652))) (node (node (lf 13355901063) (lf 4094009381) (lf 1712209) (lf 140754200363192)) (node (lf 14161191059) (lf 29140413874196) (lf 14832853147) (lf 3260715)) (node (lf 119859250946194) (lf 4228358193) (lf 1153045214564843680) (lf 10201563160)) (node (lf 125906229436549) (lf 128106595147973) (lf 7315693645) (lf 1597547))) (node (node (lf 79791760605864921497911300) (lf 7449485359) (lf 123709085556937) (lf 68726725247036)) (node (lf 12147925139) (lf 4161159206) (lf 1826911) (lf 3342667)) (node (lf 999887088542466190) (lf 1728707) (lf 1044961022799544484) (lf 15301640227)) (node (lf 1035923583082487970) (lf 1695949) (lf 69826438291535) (lf 139651399532616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1794255) (lf 131407143362735)) (node (lf 110511187370119) (lf 7449600047) (lf 941365585509941392) (lf 69827176415294)) (node (lf 810731505810817156) (lf 136901614280873) (lf 69825498701903) (lf 3277151)) (node (lf 1318945) (lf 55530236715013) (lf 60480052543558) (lf 1925283))) (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 128104447385737) (lf 14832738501) (lf 679987)) (node (lf 112709673787525) (lf 3288703017) (lf 14765670596) (lf 17249059064)) (node (lf 14429642887) (lf 1548349) (lf 14967070935) (lf 92368640737296)) (node (lf 303139) (lf 56630687899719) (lf 9076870068535266164902) (lf 136350717116456))) (node (node (lf 4764803079) (lf 1925293) (lf 14027448519) (lf 17114783975)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 1108003719927611542) (lf 3211543)) (node (lf 101715631349909) (lf 1564735) (lf 141302345490653) (lf 98966247473176)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 1117020815994978472) (lf 13423370312))) (node (node (lf 40133852209159) (lf 12685025453) (lf 5436448841) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 103916265447589) (lf 1810525) (lf 3227973)) (node (lf 6241296397) (lf 4161241136) (lf 8634112179769926238370) (lf 12080930868)) (node (lf 1368103) (lf 128106595131529) (lf 68726792429645) (lf 1597564)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 1053962173398220994) (lf 7449976881)) (node (lf 110510650499205) (lf 11879702671) (lf 5839151123) (lf 141304358985919)) (node (lf 1677910023) (lf 136351858458792) (lf 12913288357932669026382) (lf 3309933)) (node (lf 270353) (lf 125907840344261) (lf 128108608643271) (lf 17046683683))) (node (node (node (lf 11074084997) (lf 15436054630) (lf 11074084997) (lf 11074084997)) (lf 128105521160329) (lf 14832738445) (lf 2023635)) (node (lf 113809185431687) (lf 401449) (lf 14765555860) (lf 3187075)) (node (lf 13745439023113) (lf 68723570860085) (lf 17114587351) (lf 109960827043856)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 128108608659625) (lf 13087703092))) (node (node (lf 9597689991) (lf 1532067) (lf 14966972615) (lf 141303956299961)) (node (lf 7674638256168252833928) (lf 12550840499) (lf 6376104027) (lf 3309861)) (node (lf 828750302635278484) (lf 1040447) (lf 123709890896033) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 1007723) (lf 15033983072))) (node (node (lf 40134925950981) (lf 11611185293) (lf 53331750363153) (lf 17114816699)) (node (lf 3556941843) (lf 846777897163571348) (lf 68725987057741) (lf 3227975)) (node (lf 10805797015) (lf 1597507) (lf 59380406698052) (lf 1597603)) (node (lf 6912548903) (lf 1044945627757707400) (lf 130307833036972) (lf 123158724870216)))) (node (node (node (node (lf 1335443) (lf 136354475212896) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 7315529805) (lf 7382859824)) (node (lf 92919001391241) (lf 16040452263) (lf 1728659) (lf 141304358756543)) (node (lf 5838659591) (lf 4094124083) (lf 15101321435) (lf 3252619)) (node (lf 6509830169) (lf 125907571875973) (lf 131407143526599) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 1015915) (lf 13221601413) (lf 13221601413)) (lf 8560118005452542083208) (lf 6376005711) (lf 2056371)) (node (lf 13892706439) (lf 97318390276241) (lf 51682885648454) (lf 3260675)) (node (lf 17593863946260) (lf 8389107765) (lf 53332690051153) (lf 126453501706256)) (node (lf 1351717) (lf 113812943986823) (lf 136904835899593) (lf 125356405981236))) (node (node (lf 11208351879) (lf 3288703013) (lf 14966972559) (lf 1153058410315186360)) (node (lf 10134659219) (lf 33538661720085) (lf 8255168603) (lf 3162411)) (node (lf 1269787) (lf 17114325179) (lf 1013431976714698912) (lf 10201423896)) (node (lf 125905424130181) (lf 40136872591368) (lf 2056427) (lf 15436636262))) (node (node (lf 40134926082057) (lf 8707709976289488437388) (lf 123709085573321) (lf 68727664902236)) (node (lf 3556941829) (lf 4228276263) (lf 15101305051) (lf 3195211)) (node (lf 14966595727) (lf 811075) (lf 128108474179749) (lf 14362632278)) (node (lf 127004935774343) (lf 630851) (lf 7449927727) (lf 15772221512)))) (node (node (node (node (lf 1409359877) (lf 15301697636) (lf 1409359877) (lf 1409359877)) (lf 101716705222821) (lf 14027432133) (lf 1007699)) (node (lf 6198790635083801870468) (lf 3288719401) (lf 14832787653) (lf 9445881521099197104318)) (node (lf 10268893319) (lf 16845873339) (lf 140202833862863) (lf 3342715)) (node (lf 15100813457) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 125355600674856))) (node (node (node (lf 7231862348606289805445) (lf 16644014200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 5302181903) (lf 1126035161941164210)) (node (lf 2951695242168969052168) (lf 97318457376912) (lf 122609976631495) (lf 3178761)) (node (lf 101715094462613) (lf 68723570810925) (lf 53332622934048) (lf 139647641436176)) (node (lf 55528894308389) (lf 127008023109831) (lf 1117020816129425608) (lf 136351522422836))) (node (node (lf 13356032135) (lf 7315234853) (lf 5436465225) (lf 2056315)) (node (lf 10403111059) (lf 32988905898004) (lf 16846151899) (lf 3309867)) (node (lf 2214813717) (lf 4228358177) (lf 1153045214430625952) (lf 139648178307096)) (node (lf 6641602578041397330052) (lf 110514274869385) (lf 7315693613) (lf 1925315))) (node (node (lf 84122371432583) (lf 4228243495) (lf 114912724066449) (lf 2089087)) (node (lf 99516071190661) (lf 4161159190) (lf 53332690034775) (lf 3178833)) (node (lf 999903581619568790) (lf 1859779) (lf 1062975421309026468) (lf 15302156388)) (node (lf 8486285992611741450374) (lf 1679555) (lf 69826438291503) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12da335c5cf0cd5 0x140c25b4845874e 0x198434348478756 0x212e30f86869093) (w 0x213604380930035 0x213e324852b0981 0x21462c586250601 0x1a429c3a70979)) (q (w 0x2e242ac06500d6 0x17cc34248578536 0x2a405780c890b3 0x18d434c485b881e) (w 0x1cc09d485d8c5e 0x218631082fe90bf 0x12a2431c6270971 0xb1417f48658c6a))) (q (q (w 0x21a632484c490cf 0x192c1e4486b8242 0x6a436c4c3098a 0x1322437c11b023e) (w 0xecc261c4c30c5e 0xe5425548718a32 0x6740a94873820a 0x21de2b1858690eb)) (q (w 0x1bda43cc1030951 0xc243d3487b8e36 0x6740a6487d860a 0x124c297886890ff) (w 0x220e3d987c31103 0x15e2442c5bd0cb9 0xee426348878b76 0x222e28e84c49113)))) (q (q (q (w 0x12dc446c61f0d05 0x22461c684a6911f 0x21f43c9830b0f7d 0x14bc1dd84c890fb) (w 0x208412944c98c92 0x7460d781d103aa 0x1a1a449c3bb0985 0xc1c4424895869e)) (q (w 0x226631882ee912f 0xbf2363c6c70231 0x12ba140c2850502 0xb1416e4285871a) (w 0x1904322880c9137 0x227e0818792913b 0x1f0a450c1030f81 0x1c2c37d48a38206))) (q (q (w 0x229611f83fb0dbe 0xbba453c6450cb1 0x6a454c0fd05a2 0x110c44748ab81fa) (w 0x16f432d443f887e 0x223e1dd801a8887 0x1b8611f86bd0dc1 0x8da456c4930951)) (q (w 0x212c25b48af80be 0x21ae297886a9163 0x22ce1f7841f07e1 0x6a45ac26504a5) (w 0x131a3f1c7890fc6 0xdec44748b78776 0x6bc0d88236911f 0x22ee29181829173))))) (q (q (q (q (w 0x1a1a45ec51d0985 0x1b7c11f48bf8cce 0x230632086588dbf 0x230e0ce85230ab9) (w 0x23163ce830b102d 0x1562463c5f30d11 0x109c20748c989ba 0x212c25c48cb89b2)) (q (w 0x48c08e801a919b 0x1ddc3e5886e919f 0xb0c180486f8242 0x109c20784db0c7e) (w 0x1fdc0f384a90956 0xcd416d48d18212 0x1ec446ac2c511a7 0x3a406b801b020a))) (q (q (w 0x124c0d8886d11a2 0x23461a0867a90db 0x14bc3fe48d789e6 0x236e46b866111b3) (w 0x1ec4455c1051155 0x109c3fd84ab11b6 0x1fdc24984d9081e 0x236c3fd48dd8362)) (q (w 0xec00d80fd0f62 0x21b446e84a9094e 0x190c1bd83c70926 0x21b62cc805f0362) (w 0xb6a46dc5db0cf9 0x3cc46a48dd858a 0xfcc01782f291bf 0xe342578421068a)))) (q (q (q (w 0x125424b840f0036 0x136c31f48e18c7a 0x6c20782d111c7 0x12ac2548395071a) (w 0x90412588ab11c2 0x12ba470c30703f6 0x21341c683f30842 0x213624a8497081e)) (q (w 0x136426d86a30d51 0x12ac254838d081e 0x6a426c37b109a 0x2134472c10101f6) (w 0x2640a6484d86f6 0x23a6157836a91cf 0x18c1f948eb869e 0x5140c148ed88ba))) (q (q (w 0x61c0cc8731019a 0x23c6273867a91df 0x13ea479c39d0955 0x12ac254839b09b6) (w 0x23de24984c491eb 0x232e25588cb0951 0x1a3433848e591ca 0x1a36126824b09be)) (q (w 0x131247cc6610cf5 0x1a8a47dc49311ca 0x23f6297886b0c6a 0x124c09f88f5119d) (w 0x23d61a7836a919f 0x1d4a47fc34f05f9 0x24062ec85db0af6 0xcd43ae84f30cfa)))))) (q (q (q (q (q (w 0x1d1418382130e8e 0xb62481c6430cb6 0x13842994905837e 0x14ce0c1817b089e) (w 0x17c0d883b51099 0x1b5a426c59b0b2a 0x6641b649078e32 0xe4c2be49098566)) (q (w 0x6dc0df87531217 0x8fc48386c4921b 0x242439040a38146 0x1b161c683f308fe) (w 0x2434483c34105b1 0x1b12486c747058a 0xd044868745043a 0x1d7a362c75d0e8e))) (q (q (w 0x188433d490d8d46 0x196c0d888e0921f 0x1b16362865a91c3 0x244632f88d70eb9) (w 0x1a8c489c34705f9 0x1d741a088f90ebe 0x1d6446584a909ce 0x125431f82c30e8e)) (q (w 0x136447f890c922b 0xb4c1ca8321094e 0xb0c48a80db0036 0x103c24a89110c7e) (w 0xed447087470d8a 0x79c0d8864306f6 0x16642cd859500be 0x141425b43218eb2)))) (q (q (q (w 0x243623685408d8b 0x166448182030619 0x240e2ca86430cb6 0x82430d81b71201) (w 0x24063ae846d055e 0x2402488c33d06d9 0xc1c3a2874d03ce 0x188444a49018cb6)) (q (w 0x141448bc8ff122b 0x190c48089029233 0xc8619085990b2a 0x1502480c33506d9) (w 0xb1417e49038332 0x1b6c38b86b29237 0x9c42f7491d800e 0x8ea48fc5790afa))) (q (q (w 0x24862f7826b04e2 0x822491c6710c7d 0x139c2564925837e 0x24a62798542924f) (w 0x612495c3370cf1 0x79c180418582ba 0x24be1ce891e925b 0xb62498c5db0c35)) (q (w 0x18742b84933858a 0x24de157861a926b 0x60c0be832306b5 0x1aee35e86ba9273) (w 0x18fa35ec2d101cd 0xd3c48d493b8cda 0x24fe2368542927b 0x19524a0c33706d1))))) (q (q (q (q (w 0x25024a1c6430b2a 0x85c0fd4945832e 0x19bc12949478516 0x252e19b836c9293) (w 0x1dc4a6c2af0419 0x1dc23683d8929f 0x254e08984bc92a3 0x254a4aac2c50601)) (q (w 0x178c33c49538a0a 0x256614e836c92af 0x19e24adc0f30279 0x190c32a495d8c1e) (w 0x2586157894a92bf 0x150a4b1c1090275 0x1acc003496588ba 0x10b42bc49678d6a))) (q (q (w 0x25ae193867a92d3 0x23aa4b6c5db0fe1 0x77a4b7c799032e 0x1dc1eb4971807a) (w 0x25d620d867692e7 0x8fa4bbc29d06d5 0x11bc2a1491d923a 0x25ee23683d492f3)) (q (w 0x15ba36dc6db047d 0x1be41fd497d8c3a 0x25fe15789248df3 0xb4a136c26d05dd) (w 0x1cc393498181c6 0x1acc42a498380ee 0x188434346b38d6a 0x1ab400346b591fe)))) (q (q (q (w 0x63429f46ad8d5e 0x215608984ba8d5f 0x4ea4a4c5d71291 0x6c44a34985821e) (w 0x261e036813c928f 0x262607484e70951 0x24324a7c94f0fd9 0x18442a0498b832e)) (q (w 0x263608983008c23 0x190c1bd83b511c1 0x23862cc859500be 0x190c4c7c3070cb5) (w 0x189c18049918b2a 0x44c1d089938976 0x265e28284bc932b 0x1e6c4ccc1131325))) (q (q (w 0x23fc3d5499b8742 0x136c31f86a30586 0x12a42558427081e 0xdec1df84931196) (w 0x1e942cc859b03ce 0x190c0fd82931336 0x17c455832103ce 0x266e4c8837b0362)) (q (w 0xd124cec39d0af9 0x6024cfc24b0482 0x189c25d49a182ba 0x4240cb813a9347) (w 0x232c43684c500ee 0xc8432183bf0926 0xdec0d8805f1156 0x232e12688e11336))))))) (q (q (q (q (q (q (w 0x125c179803d0035 0x22ac25484af0c7a 0x267c1bd81b100be 0x101c1fe853509f6) (w 0x23841bd88cb078e 0x4ea465c05f049a 0x232c0fd499b80ee 0x232e02f81b11322)) (q (w 0x25ea4d2c1e71279 0xacc1b649a78702 0x26ae48782da9353 0x3cc4d6c33705b5) (w 0x13cc4d8c90f135f 0x26ba4dac3371367 0x26e619089b7858a 0x13144ddc1090601))) (q (q (w 0x124c3fd898b09fa 0xb140f386430772 0x2664405498b8642 0x79c1d089b91316) (w 0x3cc09b498b8642 0x235e33088d69373 0x12ba481c46f1205 0xabc1b649bd873a)) (q (w 0x270603b813c937f 0x1eaa4e1c4fb0951 0x1a8a4e2c79b0a0a 0x26643d949c786ae) (w 0xc841d081e71316 0x272e1df89c99196 0x13cc4e6c18d127d 0x21b44c587c1139f)))) (q (q (q (w 0xc864e588cb0642 0x2722436c33d0cf9 0xb6a190c3210772 0xc243e048cb8c42) (w 0xc842ca86430cb6 0x272604580c69317 0x196a4e5c0751299 0x26fc3d449d18616)) (q (w 0x190c19a819113a2 0x262e4c583210b2a 0x5f24e9c30b0cb9 0x25c3d549d581b2) (w 0x19da4ebc1550e7e 0xefc47d49d98bb6 0xb4c49148fb86f6 0x178c19f86789247))) (q (q (w 0x2776156836c93b7 0x277e19b819b0e7e 0x203429981090975 0x1a3431f49e18742) (w 0x5ec0c18981097e 0xf1a0bdc24b0242 0x122c4268923080e 0x5ec29989e10236)) (q (w 0x166402f837b0362 0x92c41e82d50a6a 0x277a25fc293052a 0x7ec3d584bf030e) (w 0x17c32181b10616 0x196c4d2898b0642 0x1c1225fc5950c86 0x1444299c3fb10f6))))) (q (q (q (q (w 0x21ee33789c68d1b 0x264a491c09d02a9 0x187c25b49a58212 0x60c0a389c2938f) (w 0x21344d283c707fa 0xa4c35186350cda 0xc2c0fd824d052a 0xe8432181b103ce)) (q (w 0x14d42cd805f06f6 0x190c32d84bf0642 0x23bc1b649a58b2a 0xa4c42683c7088e) (w 0x1e6c0fd82af052a 0x201c32d830b128e 0xdec32181b1134a 0xc8429a859500be))) (q (q (w 0x2132477c98b066e 0x6c418581fb049a 0x12fc34b85350c86 0xdec477844f078e) (w 0x190c32d832100be 0x233c35146978b2a 0x93414988fb11ca 0x196c249830b03f6)) (q (w 0x17c1bd86430362 0xc8429a859b0b2a 0x12fe25f8697077e 0x23ea34bc3090cb5) (w 0x6c434b87bd0242 0xc842ca805f0c86 0xdc25548cf897e 0x33406481470152)))) (q (q (q (w 0x1a8c39480630c6a 0x113c22389cb129a 0x21341e387b107fa 0x166c02f837b03ce) (w 0x24643e187bd0a6a 0x7ec12082950526 0xc2c43e89470f66 0x19340d881e70612)) (q (w 0x12fc190805f0c86 0x46c0ae4321919e 0xc8432d44bf8302 0x190c32a85950c86) (w 0x14742ab43218b2a 0x233e03b820c909b 0x17b40ef48e58ffa 0xfcc2bc857d005e))) (q (q (w 0x210a477c47d071e 0x5ea47dc2c5135e 0x15ea0bdc36d030e 0x5ec1e349478852) (w 0xb541bd83fd11de 0x1eac1578843066e 0x15ea0bdc65b0616 0x23be2f7891f12e2)) (q (w 0xa4c4bf882702f6 0x7ec3d58241052a 0x6c40f3865b0616 0x1d7c16a883d00be) (w 0x16642ca864311f6 0x5ee4a183211036 0x239214ac4470aad 0x1d7c41e81e711c2)))))) (q (q (q (q (q (w 0xc1c3d582af0d2e 0x1f0c2ca86430cb6 0x24c1f9417b82f6 0x15f42bc81df0846) (w 0x23f41e348e5871e 0x203c47783fd11ca 0x6c40f387b512fe 0x80c40a805f06f6)) (q (w 0x7ec12082930d2e 0x165402f86430362 0xc84101859b0b32 0x16664a1817b0d4a) (w 0xed42cdc8cf0fdd 0x16643a882af03ce 0xc844a1817b0d4a 0x23be0c5836c91cb))) (q (q (w 0x1d441578819066e 0x250c0bd86a50b32 0x23841e348fd8642 0x239440a805f06f6) (w 0x5ec35288fd0f6a 0x12aa470c3211286 0xee42cd48e58926 0x16643a882af11c2)) (q (w 0x250c0bd86a503ce 0xcf447745998642 0x2316462865a8b37 0x1a942cc89910f39) (w 0x2386190894302f6 0x206447089b70f69 0xc844a1817b0d4a 0x2384462875091c3)))) (q (q (q (w 0xc842ca86430c9a 0x16644a1817b0d4a 0x16560c3836882f7 0x166616e86250ae1) (w 0x231625d86230b0d 0x1a0a470c0b10199 0x15942d248fd8be6 0x94a4a1c6430b56)) (q (w 0x146426049718c0a 0x126428984c092ff 0x264624984c69317 0x1a724d2c49502b9) (w 0xe042bf49c38a46 0x277e2b185889397 0x196a372c71b0dc9 0x78417649e18b6e))) (q (q (w 0x182a4f1c245059e 0x17fc45249e588a2 0x188c2c545fd8bfa 0x22ae1bd88aa8bff) (w 0x16324f3c5b10cb5 0x27ae2f989e983de 0xbc24f6c05302a5 0x27be07f8155005e)) (q (w 0xbc24f8c61d0b0d 0x11f42af49f38206 0x27de27e855c93eb 0x15724fcc6610d05) (w 0x176c33c49fb8a3a 0x54c016814e93fb 0x55401884aa93ff 0x139c2574a018202))))) (q (q (q (q (w 0x190c2d5865a9407 0x281e08182ee940b 0x1d4504c47107b5 0x28362ff84ba9417) (w 0x283e016802f05e9 0x284605480cb0141 0x1692146c28d1169 0x40c25548b580aa)) (q (w 0x28562f989f89427 0x284a50bc63b05e1 0x1aec0034a198926 0x286e28984c28d77) (w 0xf6a50ec6610ced 0xe9c2c64a1f80ea 0x11c42f986189443 0x28961de83f09447))) (q (q (w 0x21a2136c26d05e1 0x17cc30b4a278a36 0x28ae2a881549453 0x162a516c4710c35) (w 0x28c61d38a2f8ac6 0x782519c0b308b5 0x28d617884ab0726 0x280251bc4fd0ab1)) (q (w 0x19843424a018c5e 0x28ee19e882e9473 0x1a7251ec33d0ff5 0x25264a4825306ae) (w 0x1a7e34f862b0d41 0x7f2350c45910ad 0x6cc16941fd8362 0x19c62eb867085a7)))) (q (q (q (w 0x18221e6c37b0799 0xdec1e446098ba6 0x159e1bf85668793 0xe7a1e3c37b078d) (w 0x6c40fd439f86f2 0x8060d8820083f7 0xf2a0ffc1b103fd 0x174c30543cb86f6)) (q (w 0x17be2e885ee8c17 0x77a0f0c1af03c1 0x6bc0f141df835e 0x7960d781e483c7) (w 0x260242bc6450ca9 0x191432d4981864a 0xa360d7828c947f 0x17aa4f2c5d313c9))) (q (q (w 0x6a40fa45eb8b96 0x12461ba849083eb 0xeba1c5c3710715 0xdcc1d843af86e6) (w 0x7260d381c88763 0x18021c4c3710711 0x69c0e546018b9a 0x73e0d381ce8397)) (q (w 0x13220e6c1a70399 0x190c4f344c9824e 0x24862e8892093cf 0x10fa4f1c24f13c5) (w 0x17342fe443f8a16 0x216e00a885a8bfb 0x1a35cc6b9000d 0x1adc00346b18d62)))))))) (q (q (q (q (q (q (q (w 0x1ade36b823e800f 0x8fa36bc6d9047d 0x1bd41fd423f8dba 0x1b7637b83fa8db3) (w 0xfea37ac6fb07f5 0x1c0c24843fb8dfa 0x1bde38e866a8923 0x1ada335c71f0cd5)) (q (w 0x1c6436c46b78e32 0x1ac638d86b08db3 0x1b7236bc71b0dad 0x1c5c36646dd8e36) (w 0x1b4e38b86d28d9b 0x1bba373c7170dcd 0x1c4c38846ef8e2e 0x1b0e38986c28df7))) (q (q (w 0x8fa003c713000d 0x1c2c374423f8e26 0x1bc638586f08dd3 0x1ae237ec70b0e11) (w 0x1c2c37a46b98e16 0x1c0e3ef801a8deb 0x6a202c4050035 0xde400d437d86fa)) (q (w 0x1c263b5801a86f3 0x6a385c7dd0035 0xdec00d436f86de 0xdfe1bf801a86f7) (w 0x6a1ffc3ff0035 0x1e5c00d440b8816 0x1c4e3e9801a8e23 0x6a38bc7c70035)))) (q (q (q (w 0x1fac00d47198fce 0x1c763e5801a8e37 0x6a38fc7d70035 0x1f3c00d474b8e96) (w 0x1e5e3d7801a8ed7 0x103a00dc72d0035 0x1dbc20740198032 0x3e007840e8e5b)) (q (w 0x1cb200ac015081d 0x1e1c381440f8f0e 0x159e0da85668e07 0x1c22396c1b31301) (w 0x1e1438541a5834a 0xdbe3b6836e8e13 0x1c421bfc1b506fd 0x1dfc389470b8ec6))) (q (q (w 0x1c4e3b987168e23 0x1c6a38bc78d0e31 0x1ddc38e47198f22 0x1c763c1871e8e37) (w 0x1daa38fc7430e95 0x1d9c3cb474b8ef6 0x6e392801a8ed7 0x1662392c00910b5)) (q (w 0x17642bf4599837e 0x12ac27386390cfa 0xb1c48e476f895e 0xb6c0de87978592) (w 0xbc0f047af85be 0x1f8a3e3c2f104da 0x20d400780150032 0x145428f80148f97))))) (q (q (q (q (w 0x9b41a282ee8f9f 0xbc23e9c6370cde 0x1f760ea87d785a2 0x1c2a3efc3810955) (w 0x28b23f3c0fb0202 0x1ee23f5c2b30bb6 0x259a41ac7b1074e 0x12e425e848f0752)) (q (w 0x26062f987b890b7 0xde2516c1d305e1 0x29062578879092e 0x290e1588071041d) (w 0x2412522c19712c1 0xdb2523c9fd0c42 0xe41764a49864e 0x19da4f1c9e3059e))) (q (q (w 0xf6a525c5710c3a 0x65c4df4a4d88da 0xb3c4f182ee949f 0x2946085896693c7) (w 0x158c2f981ef0b11 0x22fe28088be94a7 0x2956230846907f5 0x277a52bc0f10279)) (q (w 0xbec1064a5983de 0x173430b4a5b8276 0x69c1044a5d8b96 0x1c3c2f54a5f8352) (w 0xb3417f45eb8dea 0x14fa530c10b0e1f 0x15ac3144a638a02 0x299629287ca8ad7)))) (q (q (q (w 0xbfa533c5f10c31 0x6dc1794a698c4e 0x298e2758a6294d7 0x4da536c52f0981) (w 0x1b6a537c10b01d6 0xd241a68a5b0d66 0x297c1b6833906d6 0x7bc2c546b394de)) (q (w 0x29740cb86b294df 0x3f4082836e94e3 0x1fa417a84c914e7 0x6dc1b5834f0626) (w 0x1f444a887c50ae6 0x29c41b9837106ee 0x25460cb82030256 0xfaa538c7c914e1))) (q (q (w 0x25445384a75876e 0x29c61d9884e92a3 0x1ae253bc1050951 0x17cc2c34a7981d6) (w 0x292253ec56314f7 0xbf24a8c951032e 0x7b41804a7f8c42 0x3c00a87189503)) (q (w 0x15c44134a83907a 0x172c2e68614950b 0x6b42b8877c950f 0x43c5284a89834e) (w 0x2546157895094a3 0x15ba545c1271125 0x1f443f28a8d8bb6 0x20da547c37106ee)))))) (q (q (q (q (q (w 0x2a462e585cf0cf2 0x19da549c66113f9 0x184c2a14a958b9e 0x22de09388b6952f) (w 0x19ea54cc52d0985 0x19ea54dc3310cca 0xe541f94a9d867a 0x2a8632486a2953f)) (q (w 0x2a8e2f1833b0cf9 0x1622552c64b0981 0x1f8a0f5c5f703d6 0x1a12553c125024e) (w 0x29fc554c27b04fa 0x130253fc27b04f2 0xc0a555c64b0772 0xbf2556c27b04f2))) (q (q (w 0x172c54a4aaf84f6 0x2ac612c867c952b 0x104c559c97d0ced 0x192c47b4ab58bce) (w 0x12e025858a956f 0x9f613e827913bd 0x12a4efc5630ae1 0x104c1c4404b8092)) (q (w 0x2aee29788429573 0x15d255ec5630add 0x1a1a55fc419083a 0x15ba343c34b0cd2) (w 0xee42cf4ac1883a 0x2b162b1804a9587 0x12b2563c52f0d45 0x10e43414ac98926)))) (q (q (q (w 0x19e2565c5070a82 0x19e2566c5e904b2 0x11bc1ed497d92fa 0x17a449a8acc959f) (w 0x2b4607482f2959b 0x1c42569c0651309 0x2b560078019002a 0x1a72558c25b1561)) (q (w 0x41438b4ad78d56 0x2b6e0db820e95b3 0x42456ec4fd0985 0x2b761d08adc95bf) (w 0x13ea570c6690d09 0xdea571c4ab084e 0xa9436f4ae58032 0xd444524ae7853e))) (q (q (w 0x3c00a871a95d3 0x19f2575c8070032 0xd341b54aed8bce 0xcb41a4836895df) (w 0x3f41368a3495e3 0x132a51ac87305a2 0x245417f4af38926 0x2bd62b18572922b)) (q (w 0x278a555c4931555 0xe7a18fc671063e 0x278e25484ab084e 0x13ea57bc00b01fa) (w 0xd3c4244af9880e 0x2bf61c083d695f7 0x258c2624aff8956 0x14fa580c6450926))))) (q (q (q (q (w 0x13cc29f4b0389ce 0x2c1e007839e960b 0x2c2625484ab084e 0x2bba54ec4f31539) (w 0x17c43444aef853e 0x144626785109617 0x2a0e41e80191505 0x1fa2586c6611539)) (q (w 0x1fd43594b0f8a5e 0x1ace03b82af0f8a 0x2c024b7c96f11b1 0x80c4b786b38d66) (w 0x1ace359895092df 0x11b4580c4fd0a81 0x25444b786b31623 0x25be22886a28d67))) (q (q (w 0x174c2eb86991079 0x2c5631b82f09627 0x2c5e08483a10995 0x2c6626586390b49) (w 0x1aca521c1b71485 0xeec57246b3832e 0xcf45274ae58766 0x2c6e19e8368949f)) (q (w 0xee455586930b4d 0x2c7e2498872963b 0x11fc1c8c39107e5 0x49452787169643) (w 0x19da591c8f7163e 0xcec1b64b258cc6 0x2ca629684c0964f 0x131c270838d15c9)))) (q (q (q (w 0x49407384ab11ee 0x2c7c24982d101fa 0x2cb604183f09657 0x1c5a48ac34f1229) (w 0x13ea597c719161a 0x22b447b84e10806 0x3f409280e71656 0x14d4597801705a2)) (q (w 0x191424988b7163e 0x167c14b81fa9657 0x23c5904b2f8b4a 0x159e2ea85669643) (w 0x2cac45b852f1645 0x12aa591c6450926 0x2c8c4a84b2b81fa 0x7bc10446b38d66))) (q (q (w 0xf74595837a92a3 0x2c8e58f84930776 0xfaa14cc2990c11 0x4241814b3180a2) (w 0x2cd624d837c9667 0x31259bc1270e31 0xabc4984b3984ca 0x24c259ec46d1677)) (q (w 0x1aa432c4b3f88da 0x1acc527880a9683 0x293e225860a8d67 0x4ea5a1c073159d) (w 0x197c4b54b4580ce 0x2c8c260496b85e6 0x179c2b74b238926 0x1b340e44b478706))))))) (q (q (q (q (q (q (w 0x10ec1ea4b49804a 0x2d3603182349697 0x2d3e1a681f105f9 0x29445a8c1f30601) (w 0x2d4e36f86db0d72 0x2d5621c84350b0d 0x2d5e1b883770add 0xdcc1b883d50f89)) (q (w 0x33401580ca96b3 0x32e154836c8057 0x722154c5250981 0x187c33d4b5b84be) (w 0x167c0bd85a096bb 0xf220bdc6410cfe 0x164e2c98b5f88a2 0x2c125b0c39303c1))) (q (q (w 0x4040aa4b63831a 0x11dc2ae4b658126 0x1a944604b678a42 0x2dae07d814e96d3) (w 0x9a4019842f0151 0x185a019c0c7019a 0x3fc0aa442f8bb6 0x47c3854b6d8126)) (q (w 0x15442574b6f8236 0x2dce27e84b696e3 0x27bc018863d1425 0x2dde2ed897c96eb) (w 0x222a5bcc5930d31 0x14c45a4b7b8242 0x2df60188a12916b 0x236a5bfc33716ed)))) (q (q (q (w 0x22c0aa4b81866e 0x2e16239861a9707 0x150a5c3c08706f9 0x113c1e44b8988e6) (w 0x126c5c5c4c7098a 0x47c0a94b8d8c8a 0x2e4603f819b171f 0x2e4e2fa83a50b0d)) (q (w 0x2e5601e857703c1 0x2e5e0a7805102a9 0x7825b0c39516c1 0x2e6617881e184da) (w 0x28722ffc5ff1089 0xc842d04b9b8bb6 0x15942bc43218b3e 0xa2c0624b9d8b56))) (q (q (w 0x1c2a058c1fb0162 0xc825cfc10501fa 0x2e8632185ab0aca 0x17e41d1843f0889) (w 0x11162b18a8c887f 0x2e525d1c493094d 0xe4c2534ba584da 0x2ea60398a08974f)) (q (w 0x2eae27484ff0a7d 0xdb25d6c4ef127d 0x21c2558c33b1562 0x13e400a84771662) (w 0x2cc61dd84f7094a 0x2ebe0d481ab05f9 0x2ec609d80730e55 0x2ece1ba837310a9))))) (q (q (q (q (w 0x291a5dac5650c7d 0xec2544bb7866e 0x6342a14bb9894e 0x16f42d983c89777) (w 0x2efe0c689b8977b 0x1f225e0c197026d 0x3641b74bc39766 0x25764ae8684978b)) (q (w 0xddc1ba82c50c51 0x15625e4c661178f 0xa6c0c14bcb833a 0x4045e24bcd8d3e) (w 0x41a5e7c4a9178b 0x12a425380d90076 0x25ea5e8c4dd09c6 0x2f425e9c37106e6))) (q (q (w 0x138c2548a73178a 0x120c5ac4bd189ba 0x67c2ab4bd588ba 0x2d5e2ed8b5697af) (w 0x28a5ecc6610c51 0x5b4558836d017a 0x13cc0c8833d0a86 0xfdc00187d90ed2)) (q (w 0x28e04c872a8007 0xd241a681570005 0x2f6045814c8007 0xda2001c0030fc9) (w 0xfde19b816d8322 0xc3f281911635 0x1da62498bce8007 0x1f323ecc49310d5)))) (q (q (q (w 0x146414a4bcf8006 0x2b0e3258ac2852b 0x2f6e1ba83730975 0x2f1425780310299) (w 0x2f7e03183d697bb 0x2f725f0c37106e6 0x1f240ce8bdb0212 0x1f125eecbcf0ed2)) (q (w 0xc3c031809d07ae 0x364520814d029e 0x2f6c0848bdd06de 0x19341b8876d06e6) (w 0x2f3c0ce87690f92 0x2f7628f869e8ed3 0x2f8e00c800f06dd 0x5525f2c33d11f1))) (q (q (w 0xbc0eb81dd061e 0x12ac2f786390afe 0x6740ae839d048a 0x5325f3cbd106de) (w 0xe4c3e2819d17be 0x2f9c07280df0956 0x13e43f28b570fa2 0x1da4326837106e6)) (q (w 0x60a3b4cbc5179e 0xf5a5e7c55d089a 0x131a5efc37106e6 0x9c40ef4be78c96) (w 0x2fae1c9876e97d3 0x16a25f6c09d02a1 0x192c4444bef8c06 0xddc1b98a6e9113)))))) (q (q (q (q (q (w 0xddc1b8857297e3 0x2fd61c984aa97e7 0x1a7a5f9cbf30fa1 0xee41f74bf78a46) (w 0x2fee42a87c897f3 0x2fca53dca7b0fa9 0xbcc18981b703aa 0x192c53d4bf385de)) (q (w 0x2ecc3e4851d098a 0x2fca53dc37706e6 0x2fce3268369064e 0xd3c3f48b0f10d1) (w 0x62c5d987c917e6 0x15944854b0f8e92 0x2ff61c9858097e7 0x39406c8769161d))) (q (q (w 0x1eb2071c0e301be 0x1d240718b0f91be 0x74c18940e38ed2 0x2c3c53982ef05e6) (w 0x2f440ae8325063a 0x38c1b787490c9a 0xcd41b440e38ed2 0x1da61858442864b)) (q (w 0x2c3e262844f098d 0x239a5ffc6450989 0xc2417748e78336 0x66c04b814a9803) (w 0x30162d8895e9807 0x22b2213c4270955 0x12a2603c49315c6 0x2b8c2544427884e)))) (q (q (q (w 0x29cc6038bc295c7 0x2f0e3f289b70f5a 0x5be0a8816f02a9 0x1caa604c30b0122) (w 0x24c04587c5159e 0x5be1b8816f00c6 0x22c3e289790e55 0x25a42574acf8126)) (q (w 0x24143e8892f073a 0x5324b4c7db0ca6 0x25a434e817902e2 0x2f1c33087e9159e) (w 0x30243ca816f0322 0x30043d682c50682 0xdf40ae831d0646 0x18d431e863901ca))) (q (q (w 0x1d245e28ae30c5e 0x1f943b684f31786 0x664395416f8f9a 0x1e520b8c08b159e) (w 0x5ba0bcc7d517e2 0x5be07187e117a2 0x2dea18ec2ad06d5 0x281454749698926)) (q (w 0x1f9433088590faa 0x16ac4af4acf869e 0x1174273855696f7 0x2f1619e83669787) (w 0x2fc61578bd1869e 0x2f243d683070f2a 0x38c3f087e5159e 0x2f2627c84ae959f))))) (q (q (q (q (w 0x300635286410ca9 0x5e2604c569151d 0x1f4460085b90b56 0x5bc56787e91812) (w 0x1572071c0e30fc2 0x124c260416f833e 0x130402e84c4959f 0x30361e084c29817)) (q (w 0x303e32284931815 0x2162608c30b147d 0x11543054c13869e 0x30562d2859f03f2) (w 0x130c22484990029 0x19141f888b3098e 0x132a459c05300b6 0x16c2634c17824e))) (q (q (w 0x306e52783f09833 0x30761ba8373096d 0x155260fc6611825 0x67c5d84c218a42) (w 0xa6434e4bb1830e 0x44c17f42998d32 0x30961c985789847 0x4ea613c1ef1279)) (q (w 0x141457d4c298226 0x6dc074876e9857 0xb6a616c2d905b6 0xb0c31f4c2f81d2) (w 0x30ce0c7836a9863 0x1fa261ac3bd07dd 0x302a53dca2714f6 0x235261bc62b0c6a)))) (q (q (q (w 0x2f542434c3981d2 0x2f561e7819d0aae 0x63c61dc2b31221 0x155c241872b187b) (w 0x1f140ce84dd09c2 0x100420387e517aa 0xda25eac4dd09c2 0x310619e8c3f8316)) (q (w 0x19243f48c43869e 0x1d245d987c91816 0x1f9427184e117aa 0x2f5628e8a8a89c7) (w 0x117417c8bb10aad 0x18a45ac858b09f2 0xf0433087d5002a 0x130c3f4864b0f8a))) (q (q (w 0x124c5138c0b1516 0xddc1ba87db06e6 0x2ecc3e481270a3a 0x2a2e19e88dc85f3) (w 0x2ec607481030f5a 0x532622c2f90e92 0x6740438c45023e 0x138c3f282f90e92)) (q (w 0x311607180030f9a 0x48c623cbdb0f91 0x2ec40a64c498212 0x2f866248be11763) (w 0x1f1417c8749033a 0x38c3f284e3188a 0x2322001c0030f9a 0xe4c25740e389c2))))))))) (q (q (q (q (q (q (q (q (w 0x39a270c10305f3 0x47407c82d10936 0x21540ce874889c7 0x12a2464c37506e6) (w 0x124c4444c45892e 0x197c32489c29893 0x23e433d83470fd2 0x15440c3833d06d2)) (q (w 0x139c3f288c90f92 0x2f8e00a8be29897 0x2f8a626c18f06d9 0x16ec0bc4be38fb6) (w 0x11dc53a41798b5a 0x13dc27c839317c6 0x17ba627c08709c2 0xfc2bf8c5184ea))) (q (q (w 0x18e424b837d03ba 0x13e41c981031426 0x314e627876d09c2 0x3e462ac49717e9) (w 0x313c629809306de 0x314e2b2857c989f 0x2fec2498b31094d 0xdd43ed837314e6)) (q (w 0x18e40bc891e94e7 0x29cc2578bf509f2 0x1f6c62787490726 0xefc3ea4a73951e) (w 0x18343f48587109e 0xddc1b9867d11f2 0x139c27b8be3067a 0x2d6424984a9084e)))) (q (q (q (w 0x29cc3f28bb30f92 0x2cc6031814c8fab 0x1f241b788c917c1 0x12bc2498497073a) (w 0x42462348c990f2 0x312c0318bb10242 0x2d5c3e888c907ae 0x1d243f2837106e6)) (q (w 0x1f5653987c50faa 0x62c09b810914f5 0x1d2442a87c90926 0x3a41ba83730206) (w 0xd3c1b347d58faa 0x1124225869e9193 0x4245988bde94e7 0xe4c3e487c517b6))) (q (q (w 0x674547876f0fb2 0x3a407981b70e92 0x198416d82d90fd2 0xb145e387e50682) (w 0x2a923eac7d50f5a 0x29ee1df84930a32 0xdde1bb837517b1 0x24424abc33b12ad)) (q (w 0xd3c17f4aa5855e 0x44c5acc2c51663 0x5be291816e9763 0x2f6615984710c31) (w 0x302a5f1c2730bdd 0x16cc32d4bfb8932 0x312e18488a6988f 0x5fa627c2af0c31))))) (q (q (q (q (w 0x126c4444c57868e 0x2cbc45985a498b3 0x22ce2d883b90c8a 0x237262dc09d0f8d) (w 0x317e19b8c5d81d2 0x63409e88ed0a85 0x2fd425380e909ce 0x5e43e483930926)) (q (w 0x1f345e987c51766 0xfa2476ca8f0faa 0x6444804a8f8726 0x31861da83f09767) (w 0xdba631c34702d9 0xfda632c123023a 0x1f643e443f7868e 0x319408088f298cf))) (q (q (w 0x23ce2498649098a 0xfde3ea83f70f99 0x66c2a184730e55 0x4241fb817f030e) (w 0x13f447987c917b6 0x1d243ea87cd0006 0x2f1c33087e911da 0x11cc05183f287ef)) (q (w 0xe4c1fb853b08ba 0x1f445e987c502f2 0x1d243ea87cd1812 0x28e3f284e711da) (w 0xe743e28be106dd 0x138c249810317ea 0x23b43a48a190006 0x1d24090814c82f3)))) (q (q (q (w 0x21c1b743f791da 0x5e41fb8031073e 0x138c50c842702f3 0x14fc3e481870926) (w 0xc1ba8373096e 0x1d2408187d50f9a 0x138c0bc437591da 0x124c2138a190006)) (q (w 0x5e647687490206 0xfde476819b0e91 0x21cc632889306dd 0xfdc395846f0f8a) (w 0x138c0bc81870a86 0x1f543e680030926 0xdd427e88ed0e92 0xfdc61d872a82f3))) (q (q (w 0x125c35e4473830e 0x534027817106de 0x2f6c084847302fa 0x1f3400181790f92) (w 0x23b43a481030faa 0x1eb4001c37509fa 0x28e3f284e70146 0xa0b8c3c90981)) (q (w 0x1f943ea87cd09e6 0xc62f87ac8007 0x2d5c3e841798fca 0x5e405184af0726) (w 0x2f6c63340a38fca 0x1cac1fb814d0212 0x2f7c1ea806308de 0xdc41b980a30f8a)))))) (q (q (q (q (q (w 0xddc3f488ed0e92 0x1eb43ea87cd058a 0xe0bc87e50006 0x2e8a051c1031159) (w 0x126426241798726 0xdde080815086eb 0x18e42be8be90af1 0x11ce07d8c5487ef)) (q (w 0xfca271c34706cd 0xec0a8472b813a 0x3e417847498062 0x2740a947d183aa) (w 0x224e62d81508fab 0xfaa476c26f03bd 0x218c18048f3811e 0x13141e28b3496af))) (q (q (w 0x247259ac64b0986 0x2d3c180834901a6 0x191c2cf4bc785fa 0x168c32583c697b7) (w 0x133c1fd4bdf8b42 0xd4c5744be1883a 0x2fa601e81de95d3 0x1c7a23cc4791465)) (q (w 0x1d6400780150032 0x125c07e86bc9467 0x275606b89d49813 0x52191c32302b9) (w 0xbfa61dc47708fa 0x316e089886390c6 0x319606d82e305a5 0x19e401286bb17c1)))) (q (q (q (w 0x319e16c867b05b6 0xaa23cbc79705b5 0x5f2154c6490932 0xcfc33d4c698646) (w 0x31b62f6857e98d7 0x72a448c4f91121 0x1ae436681171502 0x19aa637c6df0db6)) (q (w 0x97c33e466b89ae 0xa6c22c860898e3 0xcfc63882d88537 0xc0402684ba88b3) (w 0x23fc3c74c71822e 0xd3c28288cc98e7 0x31d62ed8570919b 0x162a52fc2af14bd))) (q (q (w 0x24643c74c77874e 0x12e248cc1a90c82 0xe8425e4c798a0a 0x6b40d48c7698f7) (w 0x1df42ed8a8898ef 0x31f627388f89513 0x2c12516c1051459 0x3fc0d24c7f8322)) (q (w 0x176c52541a581f2 0x223644684b89903 0xbc2641c48307e5 0x42443a4c858c7a) (w 0x6740d2814e990f 0x6960848c87010a 0x23fa643ca5f0ec1 0x2632644c1a90356))))) (q (q (q (q (w 0x1d04645c1ab0352 0x323e2498bf4991b 0x2cba54bca9706d9 0x321a648c653182a) (w 0x13f434f4c93860e 0x31d43be4c958be2 0x2a26544878a8efb 0x324c54485b9147d)) (q (w 0x1e02544ca5f0ec2 0x2da4639478198ee 0x1d02639c1ab0352 0x1a9432b4c75931a) (w 0xc2463a46578c82 0x1dd40d581a918e6 0x16dc3be4c739512 0x1df63c581ad034e))) (q (q (w 0x1e0263ac3090cb1 0x1dc452f87610b66 0x1df654487750efa 0x1e0632d863113e5) (w 0x1df418489190cb5 0x2a243ba8c730ef2 0x1df65448775191a 0x1c8c48cc46f1251)) (q (w 0x300c39181991806 0x1e2c1808109060a 0x21e2391c1ab0352 0x18a424584b31606) (w 0x6ac0d48301035a 0x2c120d6cc8b0e82 0x14d4355869d09fa 0x2ebc1a38c890f1e)))) (q (q (q (w 0x6b432f877d0f16 0xc1460141ad8322 0x1dc40ea88928967 0xc04084872305e2) (w 0x6b431881a90356 0x1d0452f8761060a 0x322c3a081031916 0xc140d28300835b)) (q (w 0x6b43bc81ab0352 0x1dd20d2cc8d190e 0xc0408481a51102 0x32243c781ab0352) (w 0x6a624b8a34834b 0x16840d6c451078d 0x1d061c984ac8e47 0xb623b0c4230af1))) (q (q (w 0x1d940d38771866a 0x23820d2c1ab034a 0x11242af41a7856a 0x1d9620a861a8357) (w 0x2b223bac11d18b1 0x3a444d4779934e 0x10c62188c508efb 0xc823c5c49317fd)) (q (w 0x191444543218c86 0x222e3218bb48f1f 0x1f42470c5cb17c1 0xc243c047d1860a) (w 0x6a600b81a88f03 0x29024d3c0111719 0x172c2f54a358206 0x29063258b1c8bd7))))))) (q (q (q (q (q (q (w 0x2be252fc2571599 0xaac5934a8987fa 0x10fe285843e959b 0xb0256bc64715ad) (w 0x169a15fc2bf0482 0x1f42160c5a30c5a 0x125c57b45a385a2 0x1f4620a8ab48b4f)) (q (w 0x1cea21fc45f087d 0x1f8a55ac7a70136 0x226a57bc7a70112 0x3c453c4af9837e) (w 0x12c48e4a79834a 0xb6413d831501a6 0x246c180820905ba 0x24760d281ef058a))) (q (q (w 0x2474104825905b1 0xb7248ec1ef058a 0xc162891d003e 0x6fc2b181ef0416) (w 0xe2248eca590b9a 0xb72581c6f90dce 0x7bc5184b1d838e 0x284c5d289f2971b)) (q (w 0x40c32c862f0c62 0x43425d4ba58612 0x2f861d38baf891e 0x15de01e8577073d) (w 0x53c4f7805106f9 0x161a5ffc63d02aa 0x31462b18c03874e 0x2b5262cc1130271)))) (q (q (q (w 0x43425c4ad59042 0x48c08e871898e7 0x1b74382850e98ef 0x321e1d384ba8dbb) (w 0x32261c185dd0add 0x22ac2544c8b8c46 0x4541668300991b 0x73e36581ce9927)) (q (w 0x27ca5c1c0ff1705 0x19f20f0c10303c2 0x1a2c31f4c9789e6 0x25b433e46918d22) (w 0x176c49a89fc92db 0x47c08d874a926b 0x16a42e989709933 0x6ac2ac49718c8e))) (q (q (w 0x9e414186188357 0x186412d85ea9937 0x135424845eb8c2a 0x32e0c980ca8923) (w 0xbfc17e80490231 0x3f43ee85a68233 0x14402a84c28fbb 0x106c2ef88a4993b)) (q (w 0x327e0d285730ae2 0x328632583b91315 0x1a0a479c39511e5 0x1a12651c6670a12) (w 0x1bcc1d84ca590c2 0x142428588a48de7 0x11ec0074ca7834a 0x18e42564ca98902))))) (q (q (q (q (w 0x17f60d285fc9957 0x1ab23d7c1a50f5d 0x69400346ad834a 0x1ac60d286b0800f) (w 0x259a35dc1a50d75 0x69435c4967834a 0x1b7e0d286de8d73 0x1b6a370c1a50dc1)) (q (w 0x69435b46db834a 0x1b5e0d286d68d6f 0x216a11fc1a5047d 0x694452485b834a) (w 0x2b9e0d28ae6914b 0x2d4a528c1a514a1 0x6945e34b53834a 0x2ba60d28ae8978f))) (q (q (w 0x319a3cbc1a50f2d 0x6946374c67834a 0x31be1ca83ee834b 0x1b5635c86d503e9) (w 0x1fb44008bf31005 0x32b635c86de97e7 0x1cf2657c0970461 0x1afa658c7fb08de)) (q (w 0x1afe03e86ad8d5a 0x32ce0e586b90d9d 0x186265ac50b0d11 0x543a54cb788da) (w 0x32e640a8019001e 0x2b9a65dc6bb07f5 0x32f61b4836d0692 0x229216ec1bf05b9)))) (q (q (q (w 0x19f433286630bce 0x3944d24cbf8cf6 0x48c64e814c81cb 0x2cd41e484c2934b) (w 0xb6c0128cb29983 0x10dc30a4cb385b2 0x12da661c5f90d06 0x70c16c4cc58746)) (q (w 0x7dc1e285a4998f 0x13fc37c4cc98c96 0x4042574ccb8a06 0x4142564ccd872a) (w 0x33463308858999f 0x83a611c2c51845 0x79c2d44cd3837e 0x335e2d68c2499ab))) (q (q (w 0xf1a66cc5d50ba2 0x1adc3714cdb80aa 0x168402f859e99bb 0x33862ea85d319bf) (w 0x305a671c07718b1 0x7bc17e4c17878a 0x35c0aa4ce5858a 0x17f43424ce782a6)) (q (w 0x13f432486988bfb 0x32dc2f9853b107a 0x3092674c5d30bae 0x10ba612c5d50ba2) (w 0x7bc1064ceb8be6 0x1fdc2db857a99db 0x174410488cf036e 0x272a677c1ef0baa)))))) (q (q (q (q (q (w 0x19144f049cb836e 0x303c249817099e3 0x178c4524cf38c8a 0x33de0f7895499eb) (w 0x33e641e86410d35 0x249267dc0fb0e05 0x2e9432e492583de 0x33f6038820c974b)) (q (w 0x30920f0c87303c1 0x214c3fb8c258b76 0x3406323869a99ff 0x31a681c3a10581) (w 0x1acc3de4d058152 0x1bce35d86f29a0f 0x2152684c1b70af5 0x2652685c3010c4e))) (q (q (w 0x201c2d0859f03ce 0x26562e985d51586 0x15e2561ccd91041 0x91c5f4c57b17d2) (w 0x15ea686c5d50ba2 0xe742bf42118422 0x344608a84b89a1f 0x344e07c80ff0e05)) (q (w 0x4402e80590309 0x345e08d814e9a2b 0x7ea68cc0f902b9 0x16c4f64d1b80b6) (w 0x91c2da82ba93db 0x120c15e4d1d849a 0x33840fd4d1f87e2 0x16449c4ce18b42)))) (q (q (q (w 0x3641bd4d2180ba 0x44c48a4d238076 0xcdc41c4d258a0a 0x93412382ba9a4f) (w 0x20840e8857a9a53 0x17542e88251049a 0x34ae0c8836a83a3 0xd1c5e24d2d868e)) (q (w 0x44c5348854978b 0xa7419a836694d3 0x20f432386a29a5f 0x174c2eb8347069e) (w 0xd9c19e88389a63 0x34d66988d33853a 0x148c0cd84851a09 0x2254089883d0eb2))) (q (q (w 0xaf425b84bd0c3e 0x1024201824d048e 0x2469a83a109fa 0xf14403805900aa) (w 0x20f41a788b08807 0x1b5a458c5a10c8e 0x7d464f86d104ba 0x17e42fd861d0cce)) (q (w 0x1a1c34488950092 0xd3c35a89151192 0x160c14e87db0b92 0x208469a84fd0406) (w 0x20f2343cd290b5e 0x327e69a86870a5e 0x20f2682c52f1a69 0x13f46828917922e))))) (q (q (q (q (w 0x17542d081e71a6a 0xf1c64f864b0ba6 0x20f2201c4090806 0x91c16089710d0e) (w 0x175412887870ba6 0x86c5ed89168d0f 0x17542e9868703ce 0x1a1e69a84fd1a52)) (q (w 0x54448bc10119f5 0x26543ac8b570212 0x167410c880709fa 0xee41de81e7042e) (w 0x1a1c2018d1d1a6a 0xee440388b11a52 0x1a1c1d084031a3a 0x17542e98d3509fa))) (q (q (w 0x100e1998cc6842f 0x9845aa8b4f1149 0x188430e8667082e 0x2164514861915c2) (w 0xa743ed85c90be6 0x23241a782171056 0x62c3ac459d853a 0xc9c1828a068d0f)) (q (w 0xbbc10f82f29163 0x1d64089813701d2 0x87e193835f1162 0x187c180858510a9) (w 0x176c4fe86170c42 0x20ac14e81131072 0x46c38142ef842e 0x28b4110814b023e)))) (q (q (q (w 0x1d6418289f30206 0x87c1b6818705de 0x19244038631053a 0xbbe0e8859d107a) (w 0xdac1b388b10d0d 0xbbe318829d05de 0x1bdc2878539197d 0x12e431483ab09ae)) (q (w 0x7cc4b3848f0976 0x1b6c2b187db0602 0x172436b8705047e 0x45c17d8bc68def) (w 0xd240e181c70dee 0xd9c1b682d905b6 0x2d3c14e87db0b92 0xcd410b882b058a))) (q (q (w 0x15ec0db87708def 0x1ef416286f71042 0x20f4324880705de 0xbbe2ea85d10b3a) (w 0xcd42bd81b71265 0x20f25edc5d50ba2 0x174c2eb834f158e 0x146c3514ac7868e)) (q (w 0x20f264fc5d30bae 0x2b1c1b34cbf9192 0x331e177829d066a 0x1bda67dc5230d45) (w 0x331c4038d2f069e 0x1c0a5edcbdb1042 0x6441b64cc783a6 0x148c40a829d1a0b)))))))) (q (q (q (q (q (q (q (w 0xbbc2e985d70d46 0xa7465f829d09c6 0x20e41c08a8c997f 0x26c24183ed151b) (w 0xe9c39c88150fee 0x29a40c981970742 0x22c410f875906d6 0x20ac0e88563053a)) (q (w 0x940e4421f842e 0x1b6c5a481369163 0x44c17f834906be 0x97411b83050eb2) (w 0x1ef410185c9036e 0x148c2a088149693 0xd7c41e86a309fa 0x174c2eb8347069e))) (q (q (w 0x52c17282369a3b 0x4240898759060a 0xa741b582ff030e 0x201c65f821f0586) (w 0x12da172cbdb0f7a 0x1bd427e83a1091a 0x11745aa86a307da 0xd3c68e86df107a)) (q (w 0x98417283470692 0x15cc2b883810836 0x17242e985d71692 0xb0c5a785630fb6) (w 0x20ac0e88cbf043e 0xbbc5ed87bd042e 0x2243814d2f900e 0xb446978229141e)))) (q (q (q (w 0x201c65f8327043e 0x1d62697cbdb0f7a 0x1c0c074808518b2 0x8a41108a0f05ea) (w 0x183468e422180c6 0x8845a482e50ae2 0x2d3c69787f71806 0xc9c10f82c305a2)) (q (w 0x158c1778807197e 0x20ac5ed87bd03a2 0xc140a9421f842e 0x8860c3818b0eb2) (w 0x62c11081210eb1 0xa74563836b0f7a 0x88610f8bdb05de 0x62c39c80970eb1))) (q (q (w 0x884563836b031e 0x87e14e82ef043e 0x2b1c1a786491079 0x8a619b83668443) (w 0xbb2172c84b1089 0x94412382ef868a 0x2d260cb836a958f 0x1b1a5edc6b10d8d)) (q (w 0xb342c586b1074e 0xd1c18182fd0c4a 0x1b1e10b882b0fb6 0x201a2ffc3a70bfd) (w 0x8846954cbf8a5e 0x1ab403d4d1d853a 0xc0c0cb811700f7 0x45c5064d2b86d6))))) (q (q (q (q (w 0x9741b64a0d875a 0x259c03d86db032e 0x34ac1a4834d141a 0x172468e88071926) (w 0x20ac05d829d0fb6 0xaea12ec021042e 0x87e1268247043e 0x33b4034806f0d8d)) (q (w 0x85c415829d03de 0x201c0f785fe8d8f 0x1a6c34f864909fa 0x1b1a68ec5d30bae) (w 0xa7468e83471692 0x822363c2171056 0x1b1c0f78ced04ba 0x93412382030572))) (q (q (w 0x97610b882b053a 0x341215cc29d1a59 0x1bdc3de82ed064e 0x1a6c3188649100e) (w 0x175c2dd88210572 0x88c33f829d0ba6 0x87c12e87a50456 0xcd44f987bc8573)) (q (w 0x44c17d875906ce 0x201c1d385ff097a 0x1a7c318864909fa 0xa742e985d70d36) (w 0x201a363c2171056 0x229429d8ce909fe 0x9842f08675065a 0x17d430d85f71072)))) (q (q (q (w 0xd1c1b3846d196e 0x172415c87f70d8e 0x85c415829d0fb6 0x9743d2822b0446) (w 0x176c41c425d843e 0x1aaa15cc5b91042 0x243427e86a30c82 0xd1c29a85d30bae)) (q (w 0x9743fb819112ee 0x19d42de86aa8ceb 0x91c29a825d0576 0x1b6a12ec21f049a) (w 0x1b1e0e486758d9a 0x11d438086e51571 0x186c014841316aa 0x158c14e85710ade))) (q (q (w 0x20842ed82171056 0x20e405d83cf0b76 0x1c0c0818b968827 0x168e0d085a31706) (w 0x1d62372c34719f5 0xa742d186f78b36 0x4c41eb45a39072 0x201c1c083a711ba)) (q (w 0x148c35186490afe 0x17542e885d30bae 0x552098c2171056 0xd1c098875918ba) (w 0xcdc1b68367030e 0x1fdc2df85a30f7a 0x8b4111822b0826 0x1a9415e82bb1072)))))) (q (q (q (q (q (w 0x85c14e824d048e 0x4c612e8815043e 0x87e2e9834717ed 0x34ca115c18b06d5) (w 0x97440a8131043e 0x190429186988263 0x8b619388c8843f 0x4c412ec59d1079)) (q (w 0x104e31882ec8263 0x7fa2cec077041d 0x30620ffc0530432 0x934100821980be) (w 0x124c32482170262 0x84610d82108b47 0x934518882103fa 0x4c40f385d50ba2))) (q (q (w 0x8420fec2171056 0x84609885d50ba2 0x1fdc2d181fd100d 0x1b8438a41fd84ba) (w 0x7f454683ee84bb 0x28bc1d0824d03fe 0x158c09881e70436 0x20ac69482111042)) (q (w 0x6dc16c4131842e 0x7fe2fb88a483fb 0x15ea108c6410cb5 0x14fa10bc5d50ba2) (w 0x190c670421b8322 0x1c060df89de8b47 0x175412685d30b45 0x20842ed87008b47)))) (q (q (q (w 0xd3c67c47019a1a 0x1c562e985d7068e 0x1c546118857100d 0xc1c3de830b0eb2) (w 0x1e9438087bc92ef 0x2a361578b488e03 0x87e2e985d7043d 0x205410f8cd11079)) (q (w 0x1c041848759151a 0x25dc3d285a31056 0x19e238ac8390e2a 0x1c5432e49778cc2) (w 0x17cc08988c48e2b 0xd3c3444ab9874e 0x20ac670c5f31833 0x14142ea85d30642))) (q (q (w 0x33a641e8a3f100e 0x33a260cc5051831 0xc243804ce98422 0xc844158ce90616) (w 0x1c0641c85d50ba6 0x190c674cc1f1055 0x1c0440a86a5107a 0x20f267cc8390e2a)) (q (w 0x1ef419b86a51526 0x1c0440a8cf90d2e 0x3432380c7151072 0x1a5c380882113a2) (w 0xabc4a8470199f2 0x190c609882a92a3 0x84441e86610cb6 0x295430d42119072))))) (q (q (q (q (w 0x2a345d5834d0dc2 0x26fc157833b065a 0x172418387a50d66 0x20540cb82110fb6) (w 0x15a438087590d4a 0x2a3641c87150bb6 0x18fc2738c650951 0x9442eb848b0a7e)) (q (w 0x1a8c27e84b90baa 0x175c0898c23068e 0xda2632c1970ba6 0xcdc63288070442) (w 0x193c41c8a8d0f7a 0x1a9440a81970422 0x2a3638087590e2a 0xc1c3d282af19dd))) (q (q (w 0x20ac10887010eb2 0x20842ea85d302f6 0xcdc4994701951a 0x6dc38087bd19df) (w 0x20e45468821042e 0x20ac1578cea8e03 0x20e418385a30f4a 0x2a36380883d0422)) (q (w 0x1ef467cc33713f9 0x1c0441e8661151a 0x168c6744a8d9072 0x20f41088839060e) (w 0x168467445a38e02 0x85c2d18d0d0426 0x1c0441e8a8d1042 0x1c5441c82110c9e)))) (q (q (q (w 0x29f2108c5d50ba6 0xe7c2534213874e 0x13f467942179772 0x193e0f78a208b47) (w 0x1c0642286231805 0x20f410988a7100d 0x20842de87f71182 0x8442d9882b0b72)) (q (w 0x23064e787f68e2b 0x6640aa80970e71 0x1ef40818543030e 0x13cc236867d066e) (w 0x1fdc3d288c10eb2 0x2a3627d84a69443 0xae440a8a211071 0x1e9438a85bd0d4a))) (q (q (w 0x307c41c42b98422 0x16cc41582b9107a 0x345215cc2110f4a 0x2914683471586b6) (w 0xae455288389443 0x229267dc191148b 0x20522eec5df0bba 0x20f22efccfb16d2)) (q (w 0x341e41c85df15f6 0x87a68ac3a713d5 0x139c33b421f8d4a 0x29160c58a449a3b) (w 0x5545ff8b7d0e05 0x1e1c08185a7172e 0x1ef410885b1033a 0x29143ac8839176e))))))) (q (q (q (q (q (q (w 0xae467d88151042 0x2914675882a948b 0x20e441082b9055e 0x20aa522c5df107a) (w 0x168c6834b7d9a2a 0x29142d585b70812 0x2df43fb45a38422 0x201c10885ab0b6e)) (q (w 0xae42ef883d0b46 0x87c40a42b9948a 0x168e1c08a02843f 0xc1c3de8c65197d) (w 0x194c328883d1626 0x1e922efc2110572 0xd1c0cb85df11d2 0x194c328883d0d36))) (q (q (w 0xae42e985d70422 0xd9a10fc83d043e 0x1ef42efc2af1a4e 0x1d6418583090f4a) (w 0x20f434d8347043e 0x194432985d30bae 0x33a210fc2110572 0x20e410f82110b66)) (q (w 0x28866928a208ca3 0x11c42ae819f0e71 0x2bec49884fd08ba 0x16c43fb82af0ca6) (w 0x16ac4108a21102a 0x20e432887a50422 0x33a415c821f0eb2 0xf22108c21f1072)))) (q (q (q (w 0xabc1b3465180b2 0x1ef41a785de9263 0x84418583090f4a 0x2d4a108c2b9043e) (w 0x6dc2bf421f81da 0x177e08581368573 0x28862b98b5b0add 0x1ae2163c2c705b1)) (q (w 0x34c6564a45958a 0xd3c1b44ac5804a 0xe0c56085429627 0xd2c5704ac188ca) (w 0x2df63068a3896b7 0x1e9415786f71071 0x2ffe24185568def 0x319636d81ed12cd))) (q (q (w 0x19da64fc649193d 0x295265fc663099e 0x33a629f854109d2 0x33ee08681110d75) (w 0x341e332832f0cf1 0x229268ac5fb0db5 0x1784452425984b2 0x20ac2c283ab0c2e)) (q (w 0x187c2468d3112ae 0xd3425e84b90a46 0x1724089834916ae 0x20f43ac88150fb6) (w 0x259a693c83915f6 0x1b6c026848f003e 0x12f425c813b026e 0xd84089834916ae))))) (q (q (q (q (w 0x172469382ab0546 0x1d6462d87590fb6 0x34a611088069a4f 0x16d44ca4d2b9a4e) (w 0x42461882fe932b 0x17542eb849311ee 0x34b6324851b1863 0xcec697c2ab06cd)) (q (w 0x2124696883c9a67 0x349c4038839102a 0x96c30a4d279a56 0x2d8c6934d2b8c32) (w 0x2292693c8390eb2 0x1146854d2d8546 0x150a685c113008e 0x34de2348d3589e2))) (q (q (w 0x34e63ed85c90db9 0xb2c69dc6d70da1 0xbfc2fd804d03ea 0x29a46688a390606) (w 0x1724330834f12ae 0x1d6441c86f70406 0x29a41b086189a7b 0x34fe21b843b0882)) (q (w 0xd7c1b087650cf9 0x321c4154d418bc2 0x74461285af0fee 0x135465f85db1042) (w 0x74641c8d270dee 0x20ac21d84411189 0x135627e8d311a72 0x2f8419d80cb00f9)))) (q (q (q (w 0x1c1c35886d70d86 0x20ac1fa850f0e0a 0xd241a68d3109aa 0x7c68581d11636) (w 0x44c69e81370276 0x1bdc10187db0b92 0x20e43ac8d2709fa 0x1f640387bd0d0e)) (q (w 0x13540f9866318cd 0x34c46a080ed1056 0x34f469f88dd0602 0xcdc16281131846) (w 0x349c27e87db0b92 0x1f441c8759100e 0x19dc20a861483a3 0x7f411844d58bc2))) (q (q (w 0x79c0318311066e 0xb1408983010276 0x201c03e82d503a2 0x20e437b87590262) (w 0x192c415407d8422 0x13f41108cd11862 0x2d2a0e8c8391a4e 0x74403e4311886e)) (q (w 0x327c1a38c3083a3 0x13f40e8883d0c92 0x1f603e88151a4e 0x22920e8cd3b03e9) (w 0x1414694468789aa 0x265446046c39a4e 0x1b0c668882b0c96 0x349c37b8505100e)))))) (q (q (q (q (q (w 0x1b0e41c875900fa 0xd1c37bc6ab0d3d 0x14d427e88c18ba6 0x1f410886c3107a) (w 0x255c34349959a4e 0x25c4415858503e2 0xc0c1d082cb03ce 0x2654534886105fe)) (q (w 0x91c28184ff0226 0x17542e482510f0e 0x1d6403e8d270fb6 0x1616361883d1072) (w 0x201c32486ab0d31 0x175c361883d0b0a 0x14d469384fd0ba6 0x1b7a03ec21100fa))) (q (q (w 0x21621a5c3510696 0x19da2c2c5f313e2 0xcb465385e10eca 0x255c3ed85c906ce) (w 0x1a1e33086850bf6 0x183c33b84e70ab1 0x1a1433f86a70d0e 0x183e27e82110cc2)) (q (w 0x83408b802112cd 0x183a343cc930412 0xd3c57d807d033a 0x21405c460f9072) (w 0x102412684b30296 0x5fc68c807d060a 0xd6c03e840d1272 0x2cd20bfc24d04a2)))) (q (q (q (w 0x2e4415814d0116 0xe8469089eb1a26 0x24e40bf84c30f4a 0x9343c38121033a) (w 0x2bec27e867f0812 0x1f430788071072 0x5fe081807c8173 0x552307c0fb0299)) (q (w 0x67403e46c38062 0x1d960b183688eb3 0xcdc47c834f11ba 0x2e43de8839132b) (w 0x18c4a640b9902a 0xc0a5a5c7a503ce 0xf8c2d04c3183ce 0xab4676882b12e2))) (q (q (w 0x174c12380990e72 0x1f42ea82510f0e 0x33b44154c6780c6 0xf5c4e58820993f) (w 0x7bc1d38a310416 0x1fdc66d85a91056 0x174420485d318ce 0x174603184b10baa)) (q (w 0x7bc1a28a6b0415 0x174431886471056 0x94412380631696 0x1f40a687a502fe) (w 0x21b22e8c75902fe 0x28c62ed89cb89ce 0x33641ee8821095e 0x16a42d0805d078e))))) (q (q (q (q (w 0x29ae2ea84090ba6 0x20ac0f786e50605 0x12c42e985d714d6 0xcf448746e58212) (w 0x20ac27381ef0602 0x1b9431786470952 0x1e942e881091a36 0x20f441c817f049a)) (q (w 0x1c0a2e8c8150172 0x55449180910fba 0x1d642e88305172e 0x174640a807d02fe) (w 0xd9c0318d31193d 0x1e9418782af02aa 0x1ef446e80e900fa 0x2f0c30d46e58422))) (q (q (w 0x1c0e12f845904ae 0x32cc36d866513f9 0xb643ed85c90e06 0xbfc13c804912ce) (w 0x1d643ed83671236 0x237416282d9004a 0x1f7c5bf490f866e 0xd3435181a50c5e)) (q (w 0x1c0c48783470692 0x1f6c2e485d30bae 0xb64012875901d2 0x20e4291833711ba) (w 0x1b9410180ef058a 0xcdc46e87590a46 0x2e441e88151072 0x1f22e8c5d10f7a)))) (q (q (q (w 0x20f42e888070fb2 0x2bec41c40b98172 0x2e441e8505107a 0x1b960c880b88ba3) (w 0x2b0a381c61d0b11 0x1d6616282d9037e 0x20ac0d281ef1925 0x1d6401281bf0372)) (q (w 0x1f6c2e488dd05b2 0x45442d4759858a 0x20565d980b88fbf 0x32f2487c1910a85) (w 0x1ae403d83270332 0x8240db802105e6 0x28342ff8ced1926 0x20ac31884fd03de))) (q (q (w 0x175c680869b0d3e 0x4ac3ed85c90ba6 0x2f1405c85d100fa 0x5fc29a86ab055e) (w 0x29ae05c82111072 0x79c17d8c7b12e1 0x17541288787048e 0x47c6638ac68bab)) (q (w 0x1a6c25986310236 0xda415983470e72 0x17442e985d706da 0xcf403e830502fe) (w 0x29ac35587a50dca 0x8443de85351072 0xd24452417f8172 0x6943ef87f68ba7)))))))))) (q (q (q (w 0xd241a686db0eb2 0xd9c0de81bf0372 0xb143ed85c905b2 0x171468645d782fe) (w 0x13f441087591a62 0x175c0df8349069a 0xb1419a82d906ce 0x5fc3d282af05aa)) (q (w 0x45c4b345d78422 0x1d666498b570e73 0x1ae441081c30dbd 0x20ac24783ad19fe) (w 0xbec2ea84b9097a 0x175c2e887db0b92 0xb1416d82d9004a 0xaac40a45d582fe))) (q (w 0xd342ea87590db6 0x943ed85c90692 0x5fc16282db05b2 0x5fc19a80b902da) (w 0xb93 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(21,7674638256168252850309),(25,66800826099900788803485832),(37,56631425687559),(61,178283313818643190094904737796),(62,1925272),(81,120960708944025),(88,50781046356990708696547462),(92,1925216),(94,5903647236803349586053),(101,32988368936977),(113,1153045214363123867),(114,14161494171),(140,10256777048638680662034),(152,1925297),(182,6510067772),(183,1153061707440586897),(184,609136020754357694537387278470),(188,125908847091913),(189,9408961004756541432034),(191,15771295796),(194,67103426624814250410000526),(210,144296340689158281091032394228289358675972),(211,7674633757517434462344),(212,905324692319305875),(213,1153045214430617760),(214,1076477972109123718),(228,10773132750418941878276),(229,10773348923201055662084),(230,10773348927599102173188),(231,14315123789751604518916),(232,262474118076930293647676858374),(239,810742502202318980),(240,564564133936083052866097709209),(241,1026919682362613892),(242,1026919682631049348),(245,56631425884201),(250,10847144907794660253702),(253,95668787273862),(254,90713736257586),(255,2251609940426824538008949281472556),(256,126455515504774),(264,2040043),(265,572013784303591497),(267,1026941675414061256),(268,1108003719927357575),(269,6510329948),(271,144296838723706290206013813650359027146756),(272,15772344383),(276,68723637919792),(277,4161142809),(278,12684615728),(287,1806001728584532012),(300,2150158270771006118243477641109550),(302,1652879341253935148),(310,828761849185280148),(318,56631627227183),(320,3355828239),(322,120960038019220),(326,1053947328648847525),(330,8302025743298712887456),(332,77380661420849021262217422),(333,16040902799),(340,140202431144134),(348,1062975421309026341),(351,11879645328),(352,1071984270166769830),(355,32989308690468),(361,102266662445202),(366,454892702778335252),(370,4685936917166730846270),(375,6863017557269138473124),(380,125908846977172),(392,52232104517700),(398,34087612186641),(399,76776050837994528946167976),(400,9187550532977523703905),(401,119859586490514),(402,4161183776),(421,1819524075560099884),(439,80273342496835),(442,1108007568822427798),(443,828746454143139973),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(452,1459208065542299652),(453,1459221259950268420),(456,8560226111637156855941),(463,1026932878649892996),(471,12027664488512367419398),(472,12027736546106405347334),(483,963883583378350214),(484,1035941177416278150),(485,1035945575462789254),(486,1035945575865442438),(507,70126147096801536703266948),(509,15053020595190753755202),(511,923326993851793540),(513,55528894382125),(514,932334193106534532),(517,986377388634980484),(519,119860593524899),(521,1112492474403037348),(531,14094540948),(535,68726859538480),(536,1941645),(543,69824827482185),(545,1121531560635859113),(546,68726389776452),(556,563000534513369133),(569,125907571515539),(572,8781650092015966797969),(584,1801492083522560018),(601,6678482547142590365841),(607,549711270910478344856752283790),(609,122060220711062),(612,140202162593927),(618,68727664918605),(624,1031445274437263513),(625,12818284592),(648,12913288357382778961998),(665,12950091770787864870978),(691,15436906723),(693,4501460462632102674469),(699,1049450876786745509),(706,69825901150270),(713,1076488417469587590),(714,10805035068),(716,486444288650321940),(717,8389001241),(718,328789163828871193),(721,9932873797),(723,125357748822163),(740,15771353175),(744,17047576663),(745,262470492037476332793527386156),(750,269902968825080357342314709038),(751,17593863929875),(757,307042378892567893171361120322),(759,15906472108),(766,2576168108166508387948204992708652),(767,463922444504735782),(768,13503584176538181550126),(772,131407076245678),(773,139654017433774),(775,720660063086338184),(776,499952891260706848),(807,495452589698654249),(808,1035941177416278159),(811,1148554809748234424),(821,15053110685878018891834),(824,139654822838458),(826,1319612968828518444),(835,119989097627484737488863255),(838,311992929939422362203222278210),(840,9482775003198496850098),(843,1121531562716209305),(847,1153061708313116862),(848,131401304367238),(854,1193490186344906756),(855,53332622934041),(856,1769950938648330244),(857,8412530502476195242009),(858,69825297104934),(859,1751958533056086060),(860,1823994134176776196),(861,1842008532686258180),(862,7748447747163028619411),(863,178283314408939000453610389508),(865,7268845915344198598789),(866,572010484829143110),(867,262460819671553603842240454660),(870,3252517),(873,3252519),(874,252559716987521837668862312452),(875,1769972931565568044),(876,14352044320389790793794),(877,1783483730447679532),(878,311992929976338370547801489474),(879,1819512527466643500),(880,1842030525603495980),(882,1925153),(883,3252549),(884,3318085),(887,3252551),(888,3318087),(889,252563344724350999821138575364),(890,14942340130748496445506),(891,9408956501156377116862),(892,14610298737421724516418),(893,3285359),(894,3318111),(896,495452590168531017),(897,67627347927078),(900,80273342496875),(901,756685010740740136),(903,4160929811),(904,1026900988382969956),(905,900800198816596040),(906,76774980881791812292165767),(907,80273342496892),(908,1143994578694602878),(909,963850593599782998),(910,1035908187637710950),(911,684627416702812184),(913,4990047236500344315685013342699654),(914,4746623651983288989274405549965447),(917,8560226109437798326425),(918,12081062043),(924,14647106643978392584196),(928,1031445275041407124),(932,887310291930628229),(933,1008886589873487968),(944,8560320698774741164228),(946,51131451932693),(948,1121531560635736217),(949,810728206269186100),(951,8449491581455825870908),(952,3557179428),(954,1040449724912705683),(956,8117535747722457980998),(958,9999654948),(960,1121523862712123545),(965,136904097587350),(967,1121520016703504534),(971,2150098844208105591415719610859524),(983,2150098844208105591415721020260358),(995,68915560935102388437680265),(997,1117012568181407864),(999,9408893443614701092999),(1000,68726255394893),(1001,1148555906038276244),(1002,7416419872882147139734),(1003,828761848245551251),(1004,17114521753),(1006,900821092691943571),(1009,1116972980930379896),(1011,756688860038086696),(1013,68726255329297),(1050,8486403092793753395252),(1058,463922444504809545),(1059,463924093772251215),(1060,69827377741886),(1061,69825297276990),(1062,1013430876867526816),(1063,1148536116574019782),(1064,56629546762262),(1065,463922444504735766),(1066,47834259308569),(1067,140754200363223),(1068,69827176489022),(1069,119989355976491107170304004),(1070,1153061708313116883),(1071,328780366661992465),(1072,8254898198),(1073,51682885484566),(1074,16846127252),(1075,4161183766),(1076,1148539965200285846),(1077,140202162667673),(1078,8389492828),(1079,84122774044758),(1080,1013428127551529110),(1081,115462211281029),(1082,1013411081497002120),(1083,60480052568134),(1084,120960373399705),(1085,1148553160883421371),(1086,833250051756556328),(1087,1013394038865428616),(1088,17114521750),(1089,810730404755193908),(1090,1153058407294894249),(1091,8707894651363880632489),(1092,1040449725517078678),(1093,9224493560170953719986),(1094,572017632124526614),(1095,7933005284632488460420),(1096,123709152665801),(1097,564561413225786108994502443156),(1098,8523825246),(1099,1153058407294869673),(1100,1112492474403037332),(1101,3557064724),(1102,136905774579798),(1103,756688860037414952),(1104,84122639761460),(1105,1143998427991883828),(1106,262470492037476332793191841836),(1107,140754200223928),(1108,103366442524819),(1109,896315842521899142),(1110,14765711508),(1111,70125040170545079710187655),(1112,10773132750418941878293),(1113,75264266387692935362191528),(1114,9076843046387410083975),(1115,1108003719927636103),(1116,1044936279962443912),(1117,9408852891972372971662),(1118,123709488152726),(1119,69825498669118),(1120,9408956499507109675071),(1121,1153061707440586905),(1122,495452589698629654),(1123,69825901346878),(1124,8523317296),(1125,67623992074260),(1126,69825498636310),(1127,328789163828887577),(1128,68727664771125),(1129,3557179412),(1130,434196),(1131,69827377766453),(1132,1004420927826411592),(1133,68726255484988),(1134,4026966036),(1135,434201),(1136,15053034108739421585474),(1137,9076816019291618558130),(1138,14430011540),(1139,905307647808536721),(1140,4161085472),(1141,8523161632),(1142,810740302977540228),(1143,4026925081),(1144,121504424476732),(1145,936859236700397701),(1146,8523218976),(1147,135254830145686),(1148,69827377725500),(1149,139646432878617),(1150,69827176489054),(1151,8523235366),(1152,3557163040),(1153,53332622778385),(1154,454896551270432809),(1155,68723033915428),(1156,6510051345),(1157,1044961022799585444),(1158,53332622778400),(1159,6510313552),(1160,8389001248),(1161,12818202662),(1162,8523595798),(1163,129202885140614),(1164,563003284634468369),(1165,4161183782),(1166,56631627259945),(1167,8634121187518869766340),(1168,8744801638214412869768),(1169,7416419872882147139732),(1170,463926290513526825),(1171,115461875466333),(1172,68725986951200),(1173,68727664902197),(1174,11207589910),(1175,8634121187518869766277),(1176,4161241129),(1177,4026966052),(1178,68726255222820),(1179,7248412713),(1180,9371945884229978734734),(1181,9408947487359716966578),(1182,8523259942),(1183,53332488560672),(1184,68723637919776),(1185,1121523316177813670),(1186,563003283896442905),(1187,8560320698774472663204),(1188,633902378211967181993612247202),(1189,68723033899040),(1190,2751774728),(1191,7896107230754913959961),(1192,6912548900),(1193,572010484829044761),(1194,3557081110),(1195,8389607469),(1196,11878760480),(1197,29139205824520),(1198,4686036011750017957937),(1199,140754200363239),(1200,68723033841696),(1201,83015275585544),(1202,114905475416096),(1203,1787965337157812228),(1204,135255031472281),(1205,75866773703903567129059420),(1206,8412616086262680977468),(1207,77078245480477032680317118),(1209,328801260268757017),(1210,563017029805252677),(1211,69827377856572),(1212,436899746289025041),(1213,53331213467716),(1214,563009333827764284),(1215,9076811512392852299974),(1216,1035926878865449012),(1217,756683907134595081),(1218,17593863831559),(1219,328780366661976069),(1220,14093623317),(1221,1108009218089869510),(1222,47832111562777),(1223,1121531562716209321),(1224,135254360244374),(1225,47833453740054),(1226,8523849781),(1227,572010484829044758),(1228,47833453740057),(1229,328785314934104086),(1230,1044961022799282309),(1231,1548463),(1232,67103426624814251081089166),(1233,47833453846550),(1234,8191322730618124664967),(1235,9187514494832574906515),(1236,4026794001),(1237,563000534983155732),(1238,68723033915412),(1239,68723033915417),(1240,563000534983155737),(1241,563003283762225177),(1242,68725986730009),(1243,8389042201),(1244,29139205824534),(1245,10133848102),(1246,125908846542981),(1247,4026867744),(1248,328785314934104084),(1249,9445881521099733999806),(1250,9371909852130196578344),(1251,67626274054214),(1252,62870046267194771252543621),(1253,14832083052),(1254,53332488560665),(1255,68725986893849),(1256,1121531562716111001),(1257,1153058409375146137),(1258,999887088206897294),(1259,628929156448322688293152292880),(1260,68727664844892),(1261,68727664451629),(1262,32988100558865),(1263,59380540940324),(1264,1121531562515046584),(1265,1026936177184374916),(1266,139654017376430),(1267,136904701452472),(1268,60480052314153),(1269,69825901150249),(1270,828754151395762311),(1271,6789217068524942598277),(1272,67627347927110),(1273,828761849185206425),(1274,9445746396615486808224),(1275,1153045213624926303),(1276,69827377872990),(1277,1153045214095081632),(1278,68727664844860),(1279,828750302635278469),(1280,1112490273768939653),(1281,13154549853),(1282,136904701681848),(1283,846777897163571353),(1284,40136737955848),(1285,40136738152465),(1286,56630687612935),(1287,846777897163235461),(1288,283148828649031044570458329201318871220356),(1289,115461875736729),(1290,69827377815646),(1291,1022418282630906004),(1292,118210654806169),(1293,1013430327111630998),(1294,69827377856604),(1295,360328106927792145),(1296,88255311515560969450618884),(1297,572013782424223761),(1298,8560329696077853819015),(1299,1148541614467727510),(1300,69826236964912),(1301,77681785940469776760602760),(1302,828761849185247365),(1303,56631627399206),(1304,14832083045),(1305,981897982155882520),(1306,8117382633035467374724),(1307,1153045214430232671),(1308,69827377872958),(1309,15435874365),(1310,13422362685),(1311,136904768676024),(1312,77682892794679637919211686),(1313,90712460959761),(1314,122407539720160235898421252),(1315,563005482785480745),(1316,12683968544),(1317,563009333827960868),(1318,53331213451272),(1319,139654017458350),(1320,1787965337627713540),(1321,69825901404201),(1322,15053020599039849799746),(1323,17593863831557),(1324,60480052568105),(1325,2324505948611653345288),(1326,876592),(1327,68726255132717),(1328,4160954387),(1329,69825498669088),(1330,77078171589914098054824056),(1331,16039673904),(1332,47833453936665),(1334,1148553159339819206),(1335,56631426072617),(1336,1148536116574019785),(1337,1153061706366836926),(1338,7674777890300112208007),(1339,120960373399685),(1340,1823994134646661126),(1341,127008694264015),(1342,69825901404230),(1343,8523227183),(1344,27490542338055),(1345,1144034165945630846),(1346,9371972879435973804068),(1347,876624),(1348,15034196175),(1349,8389042196),(1350,1008926177392951492),(1351,1044961021591625926),(1352,876604),(1353,69827377799228),(1354,8389484636),(1355,490945691871838240),(1356,118211393142934),(1357,8389361723),(1358,8389607521),(1359,1044949476249239685),(1360,9408965508355497582782),(1361,8389361709),(1362,8388943904),(1363,1117010915222388856),(1364,69827176046639),(1365,127008492937417),(1366,3288719382),(1367,27491079413798),(1368,68725651120160),(1369,563009333827960900),(1370,9150490359409638965264),(1371,127008492937366),(1372,572013783363952665),(1373,122609975935100),(1374,59380540940356),(1375,55531578957860),(1376,3726683708984293662752),(1378,2150098843603384418180325745795078),(1380,120960709066900),(1381,572024229395554336),(1382,8388976672),(1383,135254830145734),(1384,846776247694688277),(1385,22542136057863),(1386,1026940575633997924),(1387,77078245489489180878422206),(1388,815233455969321084),(1389,90712930852872),(1390,118207567093831),(1391,118210788319255),(1392,69826370846779),(1393,123159933763732),(1394,579421832775745762476176982148),(1395,1819512527466668073),(1396,314468809833471633322033012780),(1397,981902380337037398),(1398,563005484933161020),(1399,3154452512),(1400,8389091360),(1401,1108007568553853078),(1402,56631627382820),(1403,74960817064825511073480744),(1404,55528894308372),(1405,8523849822),(1406,108306794856456),(1407,945837290507780104),(1408,122602056712224),(1409,262470492037476336092465086468),(1410,68725987065888),(1411,70730573144651400432124101),(1412,70730573144653599589597332),(1413,131400163115070),(1414,8523849825),(1415,1108003719927685270),(1416,122602056654880),(1417,8523317280),(1418,1130504673687797908),(1419,9076798001593969074199),(1420,609136625549340423124380074134),(1421,8389115936),(1422,454892702778163205),(1423,118210990350469),(1424,1044947826981871749),(1425,74357535088955371162083490),(1426,68726725247067),(1427,68722698330144),(1428,1108003719927685318),(1429,115461875736723),(1430,8560226109437932347527),(1431,74357498236005667501834374),(1432,8523235350),(1433,10133946406),(1434,8523395679379461947524),(1435,9371914346387263750270),(1436,52292129844532700460974216),(1437,68726255386665),(1438,563005485268672553),(1439,563005485268672560),(1440,1144051211060379832),(1441,436889300592959505),(1442,328780366661992455),(1443,563005485335814217),(1444,53330475089945),(1446,8560081976655523119113),(1447,6912622639),(1448,56628204453895),(1449,17614360195764927892965315670062546948),(1450,56631426162767),(1451,51682885287958),(1452,8523259926),(1453,8523726907),(1454,68725651431484),(1455,1076486768202145926),(1456,905331838540906661),(1457,68725987065881),(1458,905324690909896837),(1459,1153045213558153376),(1460,140204444491960),(1461,828750302635278483),(1462,7416419879479216906373),(1463,756688860172288040),(1464,1157548812446998676),(1465,122601385640006),(1466,6789217058628868055173),(1467,68726255288380),(1468,5192928283521803745930055792517254),(1469,140754200355045),(1470,572025879468318782),(1471,68726255288373),(1472,68726255484981),(1473,6789217058628868120709),(1474,59380137852945),(1475,63778253305456582278062212),(1476,53332488224785),(1477,74357424376962982666748038),(1478,463926292795433001),(1479,828750302635163783),(1480,101165338599559),(1481,56631426146377),(1482,1049447026616762533),(1483,828750302635262087),(1484,68915560935102388437680260),(1485,69827377799260),(1486,1121526065091354820),(1487,815243901531111464),(1488,1121527164602982497),(1489,14765711556),(1490,9445854463213723517081),(1491,125908847050953),(1492,40136738021393),(1493,563003285842878496),(1494,563003284903239712),(1495,47833453633555),(1496,69824827269145),(1497,6509994032),(1498,9224480049372071608498),(1499,68726255165481),(1500,14765670533),(1501,53332488618009),(1502,9187528000683587739782),(1503,53329870921750),(1504,53327991848980),(1507,2150190453584290749503065928286212),(1508,123708817047700),(1509,1153045214564941977),(1510,77380661294717441678770326),(1511,77379554490082365961142422),(1512,8523849776),(1513,6510157891),(1514,123709488177287),(1515,1013431976714698897),(1516,7382573073),(1517,25994340200031293565616132),(1518,9445881514501254799550),(1519,589329584920792348176835461254),(1520,463918595274121235),(1521,15906472125),(1522,8523849820),(1523,1040449725517054102),(1524,71335183677961894102401192),(1525,8449514099453962723388),(1526,7416419872881677353108),(1527,77078097838972647616594086),(1528,8523849769),(1529,70125593482758460514418760),(1530,125908175888532),(1531,1153061708313141438),(1532,8560329699926145007752),(1533,1108007568822427783),(1534,1062977070777835684),(1535,8302034753246343725201),(1536,140204444549345),(1537,495452590436966473),(1538,140754200355017),(1539,123159933804692),(1540,99516138307731),(1541,1108007568553951367),(1542,999917328668999815),(1543,136904097587335),(1544,1121523864993865881),(1545,8523825255),(1546,628947897455209185317934907527),(1547,9076838537839242788999),(1548,69826371133527),(1549,76775608134141813517041800),(1550,6308945987),(1551,8523849831),(1552,1153045214430625999),(1553,47832916992025),(1554,129207985840297),(1555,69825901010985),(1556,47830903496712),(1557,69827377766487),(1558,8449491560009442959410),(1559,81917643235378),(1560,11207688214),(1561,4161142801),(1562,8560329692229227577479),(1563,138003609215111),(1564,1220661),(1565,8634089656273023344775),(1566,1024017),(1567,4161241113),(1568,8389115929),(1569,8523849753),(1570,14765162643),(1571,1121531562649125033),(1572,127008023060630),(1573,1153058408234393753),(1574,4026925073),(1575,7382630441),(1576,495452590638293065),(1577,1044962122512498852),(1578,125907571474579),(1579,999887088542466111),(1580,47830433693704),(1581,51682885484569),(1582,9999712309),(1583,10000244789),(1584,8560329696078257004680),(1585,12818587708),(1586,2150098843603384418182525842767876),(1588,67103426629303556386209934),(1589,563017029805056045),(1590,8449626711987856973988),(1591,1044945627757215877),(1592,47834259144711),(1593,423386199231766547),(1594,1153058410314768537),(1595,9371914347487110922366),(1596,572010484829143062),(1598,121504558719036),(1599,8389402718),(1600,68726255484964),(1601,8560302670631463428232),(1602,950360688592978068),(1603,463918595878494230),(1604,55531914502217),(1605,55530907869257),(1606,8117513257767505510534),(1607,125908511432852),(1608,42706601713198246966761859185775157416),(1609,5838782483),(1610,1153061705090981983),(1611,68726725287996),(1612,1008890439305035872),(1613,5369094183),(1614,122060220211335),(1616,1040455223679312073),(1617,69826371084375),(1618,69826370846742),(1619,2576128491667288936085707345477676),(1620,8634089656273022886021),(1621,124809335308436),(1622,262463237744553761983627837444),(1623,55617081717386495296479377),(1624,900799098633592913),(1625,2028404386586195586886435954900998),(1626,572017631654699070),(1627,60479649685552),(1628,1008926177124515936),(1629,262470492037476332790507159556),(1630,1819512527600820256),(1631,68726725271643),(1632,549710364806472495737670254724),(1633,69827176529999),(1634,423386199232208969),(1636,8560329705974398263431),(1637,119687567288493311217205314),(1638,120959769190533),(1639,990907379897245829),(1640,69827377815614),(1641,454892702644117512),(1642,9076870067985174806567),(1643,1062976521022226633),(1646,1463728156904374316),(1647,9076870068535266394247),(1648,8523669598),(1649,391853302507315220),(1650,56629010014249),(1651,828750302635253896),(1652,123315045764145496331927584),(1653,572025879065829424),(1654,56628070391816),(1655,8389042212),(1656,1121522215726686392),(1657,9187514498681872695496),(1658,2535571103424878000936832075251758),(1659,56628405936150),(1660,68727664844853),(1661,15089828501747556081668),(1662,216195324652494865),(1664,9445881521099197178046),(1665,1071984270166507591),(1666,6510051376),(1667,68726724976693),(1668,1062977070778040357),(1669,47830433603591),(1671,1062975421308764293),(1672,51682885648403),(1674,14610393324560650289196),(1675,828750302635262099),(1678,121504424476780),(1679,574472187722252698120187379848),(1681,7342691439533838475398),(1682,69825498636313),(1685,7382630445),(1686,262470492037476332793191866412),(1687,4161241133),(1689,8389115949),(1690,53331683287072),(1691,6510190624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739507,get4 s2739507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23022eac1f31419 0x172427e85d10a6a 0x2e40b680b90422 0x16220bfc17f066a) (w 0xda2108c27f050e 0x5fc40382210dca 0x246c10282d88443 0x1b22102c2c506ce)) (q (w 0x2bf2003c119000e 0x139c10d411980c6 0x5fc403807d0146 0x88419a87bd0172) (w 0x86e22e83ea8173 0xc72110c91700f9 0xe844f545c98332 0x21a4325883d1056))) (q (q (w 0x1e9424984c3098a 0x2e427e817f100e 0xc140f282348ba3 0x2fb4612839507ba) (w 0xf2410084ab013a 0x102412682470442 0x1c5403e84930262 0x130c26288690c96)) (q (w 0x94412685d10926 0x13f40bf8807081a 0x5fc40381210172 0x6ec36f407d80fa) (w 0x10dc30c40b98dea 0xeb425d41318882 0x88667d86bb02ff 0x82a123c4d30c51)))) (q (q (q (w 0x199433c424d809a 0x1026159861a84a3 0x103619981c305bd 0xb02269c0870e2d) (w 0xcb412845d19616 0x18a61578a5c8baf 0x1b2600f8025041d 0x1b960dc833305bd)) (q (w 0x1b6a030c0ad00c1 0xb1a150c2a70542 0x11c12642c7865e 0x124021820a849b) (w 0x23b2105c24d0976 0x45406a424d806a 0xcbe08a84ba81ab 0x1c561d4806907ad))) (q (q (w 0xec2387c1150e1d 0x5a43b2475983de 0x94e03e82528ecb 0x24ba392c07d0e49) (w 0x1f448f478780fa 0xa3603e828c8f4b 0x3a3dec07d1291 0x1f400a400f80fa)) (q (w 0x6603e8018802b 0x2c223e7c07d0f9d 0x1f458347db80fa 0x1fde03e8ae48fbf) (w 0x30ea403c07d1165 0x1f4654481580fa 0x208654a883680fb 0x1daa415c11b0e2d))))) (q (q (q (q (w 0xd3436f4839801e 0x22ce57486dc907b 0x3c460c0190e2d 0x23b623e8477102a) (w 0x245e23e84771505 0xfaa48fc6330d31 0xe8425d492f8136 0x25c61628c709293)) (q (w 0x20e600c80151071 0xfd61fa83f90a1d 0xfe600780190e15 0x60a506c35904a5) (w 0x47c05b8a6b98d2 0x2b1e19b867c9587 0x314a572c62105b1 0x544604afd8b5e))) (q (q (w 0x95c1b348c1801e 0x1b7a583c2d91966 0x19ea584c3290666 0xea425d4b0b95ca) (w 0x1a7c14d81829697 0x1ef4129864706ae 0xa6c1ac8bcc8537 0x2d2e08b8b4a8537)) (q (w 0xda25e1c09702a9 0x75457e4bc5865a 0x309636581ca979b 0x4f42a080630435) (w 0x14a42988cb88437 0xfe600a83f89877 0x314e1a682a306d5 0x1c3c633c27f03e9)))) (q (q (q (w 0x35c3b54c699926 0x327e2fd868498f7 0x185a654c25f05b1 0x1b4c37c4cc78bf6) (w 0x336e20a83d499b3 0x16cc391c7230b49 0x34364f285a099ff 0xfa32bc5b90cad)) (q (w 0x34662c08d138862 0x346e08d811f0fc5 0x348623d84810f95 0x4da4bcc19912f1) (w 0x14843e54d278226 0x34c604287189a53 0x211c1fd85d50d75 0x24404287169a73))) (q (q (w 0x34f608d87109a77 0x15ec69fc4290bdd 0x331a6a1c57d1a83 0x190c6234cc79552) (w 0x35160c58136988f 0x15ec69fc2731a7d 0x285c17a857d1a8f 0x17f26a4c1d50b72)) (q (w 0xeac25e45fd95d2 0x7c42c44d4b8a06 0x178467a4d4d8bee 0x353e08d876a99eb) (w 0x185a6a8cc9b0da9 0x217a6a9c61b0872 0xb3c129485f8326 0x20ae08f882a9aab)))))) (q (q (q (q (q (w 0xfbc1f984470799 0x35662f882c09aaf 0x15f26adc603078d 0x46c38c4d5d8c5a) (w 0xa2c1004d5f823e 0x358611d82370517 0x196a6b1c3a71189 0x6545c44d658b72)) (q (w 0x26a60c989a8832b 0x33fa6b3c30b1109 0x7cc6564cff8c86 0x35661d08d589ad3) (w 0x4f233ac6750395 0xd346564d6b8316 0xacc5c24d6d8692 0x20f61a4883c970b))) (q (q (w 0x288a6b7c02105bd 0xc2c5b44a238566 0x5fe08b817e9ae3 0x19724a4c9490b3d) (w 0x6b45974d738b6e 0x35d637287ae835b 0x16926bbc5b70ca9 0x27445c4d7980b6)) (q (w 0x343668685a49173 0x6400780150e25 0x2f3e2908bce9af7 0x15ea6bec00903bd) (w 0x35626bfcbe904ca 0xd5c5064d5983ce 0x283623b8c2086af 0x33c063828f0575)))) (q (q (q (w 0x3086032813a851f 0x2c226c0c1971381 0x17d40ff4d838546 0x36160dc82d883ff) (w 0x8326c3c60310b9 0x6845ff406980d2 0x1f5618587d497ff 0x1ea58cc64b1631)) (q (w 0xdcc379407b8006 0x35616680d486e7 0x2b0a379c3071a91 0x6645c44ac38022) (w 0x33d62e58cf49713 0x7fa2eec5cb0bb9 0x1463441ff8b9a 0x35624780d498d3))) (q (q (w 0x2702561c4071585 0x61c51b49c18316 0x2d9e0ce8b66946f 0xdca694c5171a51) (w 0x18026a4c5f90be6 0x64c09d425d84ba 0x7bc4a64d8980e2 0x16ac301817a9b17)) (q (w 0x1f1c0a84d8d8aca 0xaac15186e08f8f 0x1ad46ac86889b1f 0x353a35ac5050d8a) (w 0x1ba441e46c5823e 0x36460848b589a9f 0x364e09e80770f25 0x103416f81c70f2d))))) (q (q (q (q (w 0x365623d8556881b 0x2e84157846d14cd 0x365e01c84ae94cf 0xdaa6ccc39d133a) (w 0x327a6c1c3691b06 0x2cc0c14d9b86a2 0x242a6cfc5211b3b 0x12a26d0c5650b5a)) (q (w 0x95c30d4da3820e 0x16cc32a4da584be 0x14c429488389b4f 0x36ae155834a9b53) (w 0x36b62b281d71339 0x1b7a206cb090819 0xdb26d7c32b0672 0x1be26d5c3691b56))) (q (q (w 0x12e442d848d1916 0x322e20f839e90b7 0x29a2030c08100c1 0x44c65285f11a06) (w 0x2232618c1131862 0x22364a98b571ab2 0xccc16f825706d9 0x1414089888c96af)) (q (w 0x141442586b4911b 0x5400c83788d6b 0x340e1ce8399081e 0x1f7c00c837d0959) (w 0x35662078015001e 0x30826d8c19706d1 0x4445a24c218222 0x6fc0dc81a48223)))) (q (q (q (w 0x1254207837a8373 0xef41ca838d092e 0xfc41f984a9076a 0x6c41be4b458b62) (w 0x18e424b85a5116a 0x12a4257803107be 0x2d1632185b1168a 0x6e600182c50371)) (q (w 0x36ce01b8031018d 0x123425c4db5873e 0x179468a4db78a12 0xa84233861b0c32) (w 0x123c68842a18df2 0x2ece1578bb29a23 0x155a68ac45d126d 0x1f46ac89c908ae))) (q (q (w 0x12bc1cd8037073a 0x1c9a22bc4a9092a 0x1ae26acc2af0566 0x4043a54db981de) (w 0x2b40634dbb81f6 0x107c22580149b7b 0x2a0608b8a809b7f 0x370607780f70d71)) (q (w 0x23226e1c30b188d 0x2c226e2c2af066a 0x12542544b099b82 0x18bc31881e09b83) (w 0x2c7607b8b1c83c3 0x17fa6e3c495094d 0x3cc6934c95992a 0x372e0898bbe9b93))))))) (q (q (q (q (q (q (w 0x349a6e6c623096d 0x125431f4dcf831a 0x6cc0da840f1ba3 0x375608384ac9ba7) (w 0x196229ec46d0a79 0x189c6434dd78616 0x2e926ecc1ef0602 0x44c6a24ba58612)) (q (w 0x37761d38a689bb7 0x26626efc1ef1331 0x16a26f0c1ef074e 0x378e30381f90786) (w 0x2f845c9848d1975 0x11dc2aa4de5990e 0x37a606b81069bcf 0x26e26f5c47d0aa9))) (q (q (w 0x37b608989b98316 0xdf26f7c0771851 0x2dc22d440f881e 0x37c628f855c816f) (w 0x214c42282fb1095 0xa0c45245ff8bfe 0x214e0c687549097 0x32f26f9c1971851)) (q (w 0x119469a4cbd9b5e 0x2bbe5778cbc9a6b 0x12a40a68497170d 0x2cc0194cbd999a) (w 0x47c08d83789beb 0x32f66668cbd095e 0x27726fbc18d0e8d 0xabc4644df9864e)))) (q (q (q (w 0x37f607589669bf7 0x373a6ffc09907e5 0x40c2564e0181d2 0x380e0748ce2895b) (w 0xdb41b482ab1079 0x381e03f814a9c0b 0x21da52bc06b14ad 0xdb21d5c5f50756)) (q (w 0xfca704c339054a 0x8841b94e0b8b5a 0x4dc09d80eb00ca 0x19652b8cfb0976) (w 0x15fc2c085650b89 0x83c1c085d9036e 0xac403a8a1f0c36 0x18e42bf4373879e))) (q (q (w 0x13fc275853e943f 0x383e6d78e049c1b 0x58c46e4e118546 0x13ac52a416582ca) (w 0x328a709c5410a7e 0x314c6d74ca38be6 0x385e37a8e159c0a 0x243242dc3a310b5)) (q (w 0x16ec1f94e198322 0x6a70dc393013a 0x4c0d781b1195e 0x1ce2657c017001a) (w 0xd240e84739822a 0x38764338301069a 0xf641ea80230715 0x387c3738cca9c3f))))) (q (q (q (q (w 0x1ac4247832e9c43 0xf6401180790d82 0xc1d385d507aa 0x64469b8e16865f) (w 0x2a1e2368a868d83 0x15d2485c5bb1215 0x24b2711c0210046 0x24b636d82350e72)) (q (w 0x4f2712c00f06f9 0x4041fb4d6f9ade 0x38a60748af89c4f 0xd9c6ba86250421) (w 0x35d6157833505b6 0x1d7a477c32711dd 0x148405b4e2b9146 0x36ee08f8dba9c5b))) (q (q (w 0x2d422cac3470b29 0x20f436d86b90e72 0x12d42c34e2f8692 0x329434286890c3a) (w 0x41438f44b5869e 0x34c607d8d309c63 0x31ca192c18b0649 0x29e47074c73891e)) (q (w 0x1754719c18b1a8a 0x119c1c583d69c6b 0x231417d858c9c6f 0x38ee0f88e329c73) (w 0x1ac41c2806d07ad 0x110428786dd0e0a 0x231425e848d0b9a 0x44c2ea88550006)))) (q (q (q (w 0x1dc21c2cbe1074e 0x36ba382c1bf058a 0x29e41b6836b04fe 0x12f23b8c18b1a8a) (w 0xd3c618485b90b6 0x38f60c3855697c3 0x261e53c89870d71 0x4ea71fc0e91bb5)) (q (w 0x390e0898e418316 0x2412687c1dd1a1d 0x26fa16ec2dd1612 0x372c3a64e458322) (w 0x17fe28285fe9c8f 0xcd44df4e498ebe 0x393603b8e429c97 0x1eaa6f9c0771be5))) (q (q (w 0x27144864e4f869e 0x39462f88c4e938b 0x392e0c88e4b0f85 0x71c36b832905b1) (w 0x100c0fa86d50da2 0x246c38782ff022e 0x24ac41b41c7858a 0x1fd2729c5cf0b96)) (q (w 0x13cc4104a87950e 0x24ac3dd4821906e 0x395e67a86789cab 0x1e4c722c33d1c89) (w 0x1f0a72cc3090616 0x39643da86a51bf6 0xc2c3e08793067a 0x7a46324dfb8612)))))) (q (q (q (q (q (w 0x396e2ec892a98cb 0x37ec72ec3351261 0x259c27686f89cbf 0x15946844e618006) (w 0x27f42ec879f05b2 0x307c3d086611256 0x1ea43ce86a50f56 0xcd4329830b1cbe)) (q (w 0x1e72684cdfb058a 0xb6272fce4f1802 0x3dc0dcc2c50372 0x398e1a6834901de) (w 0x3dc3ec81b90ffd 0x204c1a4834d01de 0xb1419a8c0105b6 0x194c6848e5f1bf6))) (q (q (w 0x13dc25441b98616 0x145c27b85569ccb 0x48428e878a9ccf 0xb1416d8e63101a) (w 0x129a731c34f1076 0x3652713c4af1c4e 0x398c40d4d958a42 0x34241a78e5f0372)) (q (w 0x37ec19a86530616 0x2d5421b8dcc8373 0x342627988da96ab 0x2c5e09d8b1707b1) (w 0x37360d981b50c7d 0x130431f858f0acd 0x1c0e38186848b1f 0x9be2bd826f17d1)))) (q (q (q (w 0x2fa622380150791 0x397e28385f90d11 0x398e2f185db1965 0x39a609d801f026d) (w 0x7ce0f983ad1331 0x2c9a0e2c1c50ae1 0x1b452643ad854a 0x17ac2f2841b16a6)) (q (w 0x106e280846d0c2a 0x190c2b285ab0b3d 0x17ae27c84a68bcb 0xcfc6c24b279a06) (w 0x38e071832296a7 0xdaa6c2c4e907f5 0x1146564e6b955a 0xc0c734813b0596))) (q (q (w 0x32b65308e6b05fe 0x39b61bd837d0981 0x212465381610635 0x93c121834482c3) (w 0x1c62738c3791cdf 0x11c41b94e738fb2 0x39d62d5857c86e7 0x39de332866319e9)) (q (w 0x6dc3108e5b0b01 0x396e19b82df05b6 0x3a431c82b905bd 0x139c2ec82f9174e) (w 0xae61c9867b0cf2 0x20e273cc6b30f35 0x17ba73dc52b0a4a 0x1dfc2be857b071e))))) (q (q (q (q (w 0x6bc121878d176e 0x90c1774e7d836a 0xbbe12781af0366 0x39f273fc34f0d09) (w 0x25c15e4e7d8b6e 0x4c12182331ac2 0xaf612481b1035e 0x32be14e82b3195d)) (q (w 0x2edc3bf85ab1a85 0x350e0da81af0486 0x6d40d88d0d0f05 0x1d8a686c6450492) (w 0x343449e81ef1822 0x3400b86970ed6 0x1f643c886450026 0x16cc6a1870a9823))) (q (q (w 0x3400b8c1f0f06 0xc241774d0d8026 0x3044686876705df 0x30463c687d90f22) (w 0x1daa686cc1f0f19 0x5c3c482ef19ca 0x1632740c013001a 0x19da64ac3a7192a)) (q (w 0x1bc67a8d3909de 0x1dec422894d09fe 0x1a942fa861d0c46 0x3254649858d0b16) (w 0x1dfc73e8713074e 0xd341a4878d176e 0x1db40f78e81068e 0x1c6460887770f0a)))) (q (q (q (w 0x1e24177876b1a1a 0x4c00680170e86 0x1dec3528bf680df 0xd1c62885f1167e) (w 0x8a43c6494d8f1a 0x16e43898711129a 0xc2c65782bd0b7a 0x30443bb806f0ec6)) (q (w 0x1c642c182ef0ed6 0x4c00b87431a1a 0x22e2037c789001a 0x4c67f830b0b66) (w 0x1e3215ec1b50362 0x1e0c15e870b1a86 0x3044177876b00de 0x3400b87430f12))) (q (q (w 0xd3c739406f8026 0x4c0068017057b 0x13dc681839e85df 0x40c43c8a13084e) (w 0x42417f82c50ece 0x124c006851b11ee 0xa745a687628f13 0x11b465b8c4f07b2)) (q (w 0x1dea45cc1b1035e 0x3438988b90f12 0x28e438c80170026 0xe841df85f105de) (w 0x6c432585a50b42 0x5c009800d036a 0x1c8a177c7830f1a 0x1c8e0da81b10026)))))))) (q (q (q (q (q (q (q (w 0xb0420384531341 0x13f43bd819d17be 0x28e442486b50be2 0x4c12781b50362) (w 0x1e441ad834f002e 0xbbc3bb87230c8e 0x1e0c12782490f1a 0x157423d801a8493)) (q (w 0x16bc38586a706e6 0xbbe009800d002e 0x129c1adc4e717c9 0x1c4c31782ef073e) (w 0x1e3400b8013001a 0x155a177c67f07fa 0xbbc2d4844706b6 0x13f4282877b033a))) (q (q (w 0x19340da81b11092 0x9e467a42ef8f1a 0x1a8c1a3836705fa 0x19f4310865f0cc6) (w 0x1e343b68a9b0cf6 0x4c00b87190c8e 0x12da1adc783001a 0x336a35ac48d099e)) (q (w 0x297c69647238832 0x2b9c3b185af0e22 0x1bd4009800d002e 0x387a3c4c7850eda) (w 0x1e2412885db0c26 0x1be4373833d06ce 0xe8435a876d0e46 0x1e0c38c86470b52)))) (q (q (q (w 0x4c3c681b1036a 0x184e3c2800d002e 0x42425e85390db9 0x1db41278017030a) (w 0xdb421984070f0a 0x184c1a383490f12 0x114c1ad86b50e46 0x191c2d483a1089e)) (q (w 0x1e0c0da81b10e32 0x5c009878d067a 0xbba0c2c433001a 0x1c4c3c18185069e) (w 0x4c00680170492 0x1e241658160830b 0xda453f825b083a 0x232433c850b0a12))) (q (q (w 0x198447c8895069e 0xf1c2d486470f22 0x1ddc3c6833d030a 0x1e143b681b50362) (w 0x58612480130f06 0x212427e886f0989 0x1e3400684930962 0x4c00b800d1ce6)) (q (w 0x4c0068017057a 0xaf6299850c830b 0x1e0c0b0864b0309 0x61628d8ace82c3) (w 0x1dfa177c34f1471 0x18543b185db0b5e 0xd3c652435b989e 0xe643368dd2897b))))) (q (q (q (q (w 0x185c2ec857f1a06 0x5c2d7870b055e 0x6d40d78013001a 0x94433187888a67) (w 0x1c442ed89fd0c2e 0xd6c233845f0a66 0x4c00680170c06 0x1e421adc5910be2)) (q (w 0x1e3419e835b05de 0x1c4c12481610be2 0x1e0c009800d002e 0x926157842e82c3) (w 0x16b42da87110e16 0xd6e009800d002e 0xabc22e872b0ec5 0x25f430b86150702))) (q (q (w 0xcf46d087110bb6 0x4c006801706b6 0x1e340b08783035e 0x27f4388435b8be2) (w 0x6bc19e8da10a67 0x4c3c686610f06 0x19f229cc00d002e 0x40c2c8c4af09ce)) (q (w 0xcf45db85db0ece 0x16d41ee87110e16 0x191c2d085a90b5a 0xd6c3c685390e32) (w 0x6d40d8878302c2 0x586009800d002e 0xb6c31082b90a65 0x5c07481030ed6)))) (q (q (q (w 0xbca0d8c013001a 0x6bc0d98243068a 0x168c33e424f849e 0x2fac38885db16fe) (w 0xcf40d8824f0ed6 0x3400b878d035e 0x6bc2bd41b18026 0x176c3c6424f836a)) (q (w 0x110439c86f886b7 0x187c3318c87096e 0xd6c55e8679070e 0x1db42b18c51168e) (w 0x1e3419e83a70f0a 0x15f41cc85ee86b7 0xd6c3bf824f849e 0xd6e0da81af0486))) (q (q (w 0x1b8c70f846d0db9 0x300c25b84410db2 0x187c33086630e46 0x1db433c867d0c3a) (w 0xf763c683a70f0a 0x13f43bd819d0aad 0x19ec25b84e70a6e 0x11742c3861d0c46)) (q (w 0x17642bf838107aa 0x6d40d7833d07ba 0x18341d3878d0efe 0x17642bf838107aa) (w 0x6d40d7877f07ba 0x1c4c3c6833d074e 0x5c03781610362 0xf763a18013001a)))))) (q (q (q (q (q (w 0x160c32685690b7d 0x6c438983dd06b6 0x3400b874302c2 0x1642037c06f0026) (w 0xe7a0b0c3810ada 0x19246e641b1884e 0x23e433d87190cbe 0x237407484a909ce)) (q (w 0x5c0068493067a 0x644589435b8026 0x1c6c1ad878c87bb 0xd6e009800d002e) (w 0x40c5098e7105e5 0x6cc249835b0ece 0x3400b871b035e 0x1be3a1806f0026))) (q (q (w 0x27d21adc46d1251 0x273c037453389f2 0xd3c3c845398f1a 0x6bc121824e8b23) (w 0x34243c6424f836a 0x16fc19382f28b7f 0x3a40d781b30ece 0x292c2d185748b7f)) (q (w 0xb5c0b0897c8aeb 0x1e342ed85bf0aea 0x13a459242d781d2 0x211c11083fb0aeb) (w 0x104421687410916 0x1c742bf85d90bde 0x323c6d083930eee 0x5c12180f501da)))) (q (q (q (w 0x6d40d78013001a 0x3a43c687850eda 0x15fc2ec8c968443 0xc9c3c681b50726) (w 0x1d9c0d781b305e6 0x1bc16b877f0442 0x88629c877301d2 0x118452a80650eed)) (q (w 0x150c30f866302f2 0x13cc0c68677085a 0xe4c2bf85d90bde 0x90c12785bb0e16) (w 0x1e143b681b5035e 0x343c685390ee6 0x1bc3bf8013002e 0x1d9c6e786b280cb))) (q (q (w 0x1bc2b4870b0b32 0x1e3411080650bb6 0x6d60098017001a 0x388c5c2810b0d7d) (w 0x65c09b813d0086 0x1942ed806f0eda 0x80c29c878d0442 0x30044f24065836a)) (q (w 0x190c2d589430b42 0x8862108558836b 0x1984121c33d13f9 0xb5e157859a849f) (w 0x27f229cc3371525 0x13dc2ac45a38cbe 0x40c71f871e8b7f 0x39bc0d781b305e6))))) (q (q (q (q (w 0x184e0098017001a 0x6be0d781b315a1 0x2c6c0848a270b21 0x1943bd8493026e) (w 0x1bc0d7818b0f1a 0x4c309871b1cde 0x2322032c00d002e 0x6be330834f12ba)) (q (w 0x1dac03789b70f19 0x4c00b800d00ca 0x4e3258968801b 0x22f2032c6450981) (w 0x334438c41b38242 0x130432586490e3a 0x1c5c006837d06f6 0x64465c45918a3a))) (q (q (w 0xffc202840b0b22 0xd3c38c4591801a 0x164233bc6490c27 0x14bc26546138c26) (w 0x12c40cb8a3310de 0x1c4c0c28cb88e27 0x102c2c886770c26 0xdf41ff840506f6)) (q (w 0xdec0c24591801a 0x1daa0c2c649001a 0x39b2309ca19066a 0x1c4e00686490a5e) (w 0x32e2395c483125d 0x13f428e86890c22 0x2294560841a8c23 0x1bf421d83af0a1a)))) (q (q (q (w 0x135c36f85870de2 0x216457086210c3a 0x1c742f988c719a2 0x43c30884cb0c96) (w 0xaac1518cad0212 0x1c241a7836b14c2 0x10141bd840b06de 0x12c4006837d07fe)) (q (w 0x43e38987190b22 0x16441bc861306d1 0x10141ff810f1466 0x131a1d7c00d0816) (w 0x28cc1d7867710de 0x10141bd840b021e 0x12c4006837d07fe 0x119c22f82bc821f))) (q (q (w 0x167c14b860a857b 0x146c03243af8b4a 0x135e37d87068837 0xae22c3c5b1165d) (w 0x2fd407483411196 0x292c0748a028573 0x1c442ed81bf0b32 0x341be83790572)) (q (w 0x16462db87a48573 0x1c5a2ccc4830035 0x10142058d7b0572 0x2b9215cc00d07fe) (w 0x18464ed833f0386 0x70c33184f503fd 0x341c4fe867d0c2a 0x184e1a085db13be))))))) (q (q (q (q (q (q (w 0x341be8379094d 0xffc20584fa8cef 0x1c4237dc677001a 0xfbc22e85bb0c26) (w 0x1c5c083809d07d6 0xdec1bc836f0956 0x1c2c16a8d7b06fa 0x102c1ff84050572)) (q (w 0x2740834613801a 0x1c742da83ef0956 0xdf41bd83790c26 0xffc202840b1af6) (w 0xae438582d5001a 0x6c0c48d268573 0x1c7c07484fb0e56 0xde450984a70956))) (q (q (w 0x43c575837d06f6 0xffc202840b1af6 0x6e15c876b001a 0x18c038859907d5) (w 0x1c7c0748c5909f6 0xde450984a70956 0x43c575837d06f6 0xffc202840b1af6)) (q (w 0x1c2c15c876b001a 0x190c2c3401b8036 0x161e1838c468573 0x37922ccc641131d) (w 0xe1c1c1811303e6 0x1c442ed85630ade 0x6c1b785990b72 0x284c38f85870e3a)))) (q (q (q (w 0xffc202810f15d6 0xde41be87090816 0x1e922ccc717001a 0x17cc46246138b72) (w 0x1c741d385990e32 0x1c7c089801b0b0e 0x2bac1bc837d1426 0x102c1ff8405021e)) (q (w 0x380c2554599801a 0x1c7c2cc870b0e0f 0x6c1bc837d1426 0xffc202810f15d6) (w 0x15fa2ccc00d0816 0x1c7a389c1df0bde 0x79c16289d1131a 0x43c5758cff0b66))) (q (q (w 0x1dac1e7840b080a 0x341ff801b0b32 0x35c4546472b86fe 0x1c7464381131466) (w 0x2bac1be86410e56 0x6c2058405021e 0x1ce6006837907fe 0x84c38e86430e55)) (q (w 0x184c38887390e32 0x43c575837906fe 0x3420583ff080a 0x347425342138036) (w 0x3430f837d06f2 0x184c38887170bb6 0xffc1bc821306fe 0x148c62b4213801a))))) (q (q (q (q (w 0x2da409f81471262 0x9140ae84ab020e 0xd045238ad50e26 0x10143b5870b0e2e) (w 0xdfc1ff85990426 0x341bc837d0816 0x57447c871882bb 0x129c27387170682)) (q (w 0x1dac006837d06f2 0xde4546415d8b32 0x102c1ff815d06fa 0x92c169415d801a) (w 0x139c1a089b08427 0x1c4e2f98c028c27 0xde416a86131ba9 0x1c7c006871706fa))) (q (q (w 0x2bac55c801a8c27 0x102c1ff8405021e 0x331c452472b801a 0x13d427683310686) (w 0x1c444ec85db13fa 0x10fc395871d179a 0xde41b787090cc2 0x10140878aeb0e2e)) (q (w 0x6c006840b07fe 0x1c441218716887f 0x90e0068379179a 0x9fc1d18cd903e9) (w 0x21845a588550602 0x187c3318b470226 0x1c4412186210c3a 0xdbc384871d179a)))) (q (q (q (w 0x43c575871706f2 0x3420583ff080a 0xe120fac70b0036 0x1dac21f81f50a6a) (w 0x43c575870b0c26 0x3420583ff080a 0x7d637d871f0036 0x2bac1be83790e0d)) (q (w 0x102c1ff8405021e 0x7d438f801b001a 0x19dc27388d08037 0xdf41bc8a130ed6) (w 0x7d600d800d0e2e 0x176c56a81fd0afd 0xdfc1a0867d0bb2 0xffc202871706f2))) (q (q (w 0x7d4310800d0816 0x90c509876a8487 0x3400d837d06f2 0xde41be89270487) (w 0x12b43b58c2f001a 0x188412184e70ce6 0xdf438b801b03ea 0x2b0a00dc00d06f2)) (q (w 0x302a0fac521033a 0x144c60542438a32 0xe1630f84ba86df 0x1e921ffc66d1ba1) (w 0x12b61f4843f8ec2 0x184e09885f913f1 0x1c6a339c1010955 0x1c6a33bc0f901fe)))))) (q (q (q (q (q (w 0xd9237dc08b00fe 0x8462b1821104fa 0x205400c800f02b9 0x6ac2af851508fa) (w 0x1eaa0aec6a50ab2 0x15dc255427d937e 0x6644ee4577884e 0x11ec2408a828e0f)) (q (w 0x1c462a886a88e13 0x383a0d8c1b11425 0x210a085c10b130e 0x3a409a471b86b6) (w 0x1dc61486b2826b 0x1ce619389be8e57 0x1bd23a0c1091335 0x13bc2a147438a06))) (q (q (w 0x1db657a88308ec3 0xfda3bfc03d1b2d 0x1cfa1fbcbf50726 0x149c1ba47838336) (w 0x1e265db88428f0b 0x4040178a2b0efd 0x21661578228908f 0x357c0a98d31029d)) (q (w 0x4040178154912b 0x2cda44ac19d112a 0xe425548b9824a 0x124c462c03d117b) (w 0x2c2c4c482de91a3 0x21c2493c843066e 0x224427b8a831172 0x17ac541492f8926)))) (q (q (q (w 0x124c28c85131a06 0x86c56f81368bd7 0x226c715421b831a 0x323c4a6c0e9036e) (w 0x1c641dd821a92bb 0x206c3be87c301fa 0xe4c0db895d125e 0x323c01c80e902f2)) (q (w 0x86c4e087fc8437 0x24be07481d50f56 0x1d7c497889b0f85 0x2fa2497c0e9036e) (w 0x15642ae84f709f2 0x24bc44d88a292bb 0x2842451c1b701d2 0x7540ec814d051a))) (q (q (w 0x1f0c0ce818302b2 0x109c5f481b7124e 0x114c10d8791166a 0x340c1e0871901ce) (w 0x18c426184a909ee 0xf463b85eb098a 0x39e24988a30956 0x61c2a1846f0f05)) (q (w 0x31dc25484e7029a 0x1ff424984ab007a 0x39c40d821b1146 0x12ac1c08a4c82b3) (w 0x86c45187fd0926 0x56403180e71036 0x13642278d0281cf 0x192c2498b35098e))))) (q (q (q (q (w 0x167c22a84c082b3 0x1dc3d5428d8c96 0xf445c43c183aa 0x11be45184930956) (w 0x11b41ea8add0a75 0x86c27383810ffa 0x124c25584a908de 0xf043e147839146)) (q (w 0x210c1d089b707ae 0x1e0c40d85eb0986 0x124c255838108de 0x1d7c10d87fd1146) (w 0x1dc58b40e781ce 0xf066bc8b2e8437 0x11be32583bf12fd 0x17ae24988c51171))) (q (q (w 0xe043c1c8890ed9 0x38ac3af8a1913c6 0x6dc0f182d50d66 0x1eac41384930962) (w 0x228e46880e70bd6 0x303245ec4931179 0x3f454187190a32 0x129c25584f909ee)) (q (w 0x78e24988bd03c6 0x14743c88b350ed9 0xf41c08827036e 0x17ac451881b03c6) (w 0x124c73241e381ce 0x124c0db87828bd7 0x124c4f18381104e 0x1e0e01e88b9007a)))) (q (q (q (w 0x33a451c3a112f5 0xeba064c0c902ee 0x8542d241778446 0x132c0bb80c9044e) (w 0x1cfc418864b1146 0x15cc5a185610ac6 0x1d7c1c08493036e 0x25343c140c99036)) (q (w 0x1db4413417781ce 0x10ac20f80c8842b 0x1ff41cf851d0a5a 0x4ac10a8c49166a) (w 0x209c0db879102ee 0x39c0f1803d0702 0x210a064c03d1172 0x6dc25384e71902))) (q (q (w 0x39c41380c90926 0x98412d836c8193 0x5de033898481cf 0x209a0f1c4971655) (w 0x12ac5fa83810ae6 0x82210ac48b0c46 0x85410582af0ee2 0x1fa40db811301d2)) (q (w 0x3514064880d1076 0x82e064880d0226 0x19ec33c86e111c1 0xbfc43083a30596) (w 0xa941b0886314d2 0x167409d829f06c6 0x20ec10587fd00ee 0x44c42181b70fd2))))))))) (q (q (q (q (q (q (q (q (w 0x2a12105c0c9101a 0x19e43e1861d03aa 0x390210ac1b71266 0x1b5c3688c671a16) (w 0xbfc1a683490602 0xcf433c42238226 0x209a152c8430c42 0x33bc3e181d50bb6)) (q (w 0x82c3d581b71086 0x277c19d822286c3 0x209c41d8361042a 0x210c67787c303aa) (w 0x1eac0db80c9101a 0x176c15240c98416 0x1f0c0ea88270192 0x6dc10587ab19de))) (q (q (w 0xcf442140c99086 0x246444a881a8417 0x2fb425987fd0e7e 0x38ac18281d31abe) (w 0x1d7c0db8cef0f86 0x1f0a10ac8430192 0x85413e422399de 0x88a10ac843067a)) (q (w 0xabc1074223860a 0x9f63d581b700c6 0x31c13280350151 0x2a0c38480b3019a) (w 0x2ce2152c4f909ee 0x1c6412681df015a 0x357c0a680fb0206 0x206c13e82a50efe)))) (q (q (q (w 0x1d7c0c781910e7e 0x93610a81870192 0x64440d82231129 0x8541268843036e) (w 0x532064c0c90ebe 0x85603182071376 0xdd2111c33d1899 0x159473a424d8a26)) (q (w 0xa961ca867284fb 0xd8624b80fd0951 0x144c06c862b09c9 0x36624985eb049a) (w 0x240498e0b0799 0x10ae19e8b12873f 0x2062259c51d1981 0x1676421857396d2))) (q (q (w 0x2ee425585510d85 0xab40c783648bd7 0x1ea439e834f066a 0x228438b8d3b00fe) (w 0x54c0a789ff01f6 0xd9629a859d033a 0x552339cc391141 0x46c361c19d1a76)) (q (w 0x1ea21b2c67306ca 0x16741a783651cba 0x6740aa46738a6a 0x1b0e3ee86c28da3) (w 0x22842ce822d1131 0x14d433987c1055e 0x27ca116c3650f52 0xde41f380e10aee))))) (q (q (q (q (w 0x15440a78b9702aa 0x2dc21f3c4a91426 0x9b44f98b97172a 0xf9c31e849706fa) (w 0x211c64285ea84db 0x8b432d826d84da 0x1f044508365174a 0x41a116c78d0ce6)) (q (w 0x12a45dc8de901b2 0x131a06cc49909ee 0x13cc4874365823a 0x16762db8a8e87cf) (w 0x17ae3fb83b3001d 0x1ca2339c3991791 0x29cc23d83471866 0x156427c84f71072))) (q (q (w 0x307c3e185231186 0x2dec3dc819d055e 0x1b5e326887d1bf6 0x1db633089d90f6d) (w 0x16e441a89eb0f25 0x1f0c3dc876d1ae6 0x19645b4822d0c86 0x1db632e88a70f66)) (q (w 0x230a36bc6d70f81 0x176c5cd87c31a2a 0x21f43e086d70f6e 0x20e23b6c64d0eda) (w 0x274a3b8c48108f6 0x1b5c5b447838b72 0x1b5c60f87c28daf 0x1b5e3e08b7b0f72)))) (q (q (q (w 0x18b444883930b21 0x307c3e047e98c5e 0x1fde36b86a50f86 0x2812423c4fd15f5) (w 0x1b5c3fb87b91bf6 0x1fde0d081548daf 0x1f0a430c6a51b0d 0x1a946eb48639526)) (q (w 0x22663228ace912b 0x20e2450c5230f85 0x93c3db48a389f2 0x1f0445086d7117b) (w 0x2f2c273876c9143 0x4743b5476d9142 0x93c3e048a18246 0x1b5c3db86a50f86))) (q (q (w 0x247c2d446d78eda 0x23161df8b288edb 0x2cd409381251cd9 0x2386004810691a3) (w 0x1d1a48cc2ad0419 0x1f0448fc6d705ae 0x24be3f587c0924f 0x1dc24a6c1091105)) (q (w 0x1f0c0b789c30cda 0x62c1b48347069e 0x1d1c4978729067a 0x1edc3e086450dae) (w 0x16e416b8792925f 0x1d1c3e0892f0caa 0x1e4a497c6450dae 0x164c20d4927924e)))))) (q (q (q (q (q (w 0x156a20dc635186e 0xb2c632497f98fa 0xa9e153861a930b 0x20e24c6c38111c9) (w 0x137c31f498f964e 0x36e06b80db098a 0x136c0ac80e10c7d 0x124c06d84a90956)) (q (w 0x31ea0acc5650c96 0x9341b784a91772 0x124c237898f09ee 0x2c0ac424d8c96) (w 0x18fc109860a82b3 0xf1426f8e7b0b52 0x192c24982191816 0x6346c942138802))) (q (q (w 0x2aac3a38afd0f62 0x136407481010072 0x1dac1ce8bb90956 0x124c3b381590426) (w 0x84e12687b50aca 0x41c1e288a1098d 0x1d1a263c64b0ed6 0x1ec426380fb1b02)) (q (w 0x16bc2d680390f26 0x3a421685790afe 0x20e46818427094e 0x1ed42b284930426) (w 0x192c24988c5049a 0xaa45fd83c88073 0x936092876a8427 0x131e036806712cd)))) (q (q (q (w 0x8741ec82c11069 0x111c3d880a1045e 0x1dc441c844b08ee 0x18c008800b08ba) (w 0x534254842109ee 0x2c0ce86c5029e 0x20e210ec0fb092e 0xdd226fc4771942)) (q (w 0x117448746c58242 0x2b40be48a189ce 0x213e42e884e918b 0x1dc4487cc3d0e51) (w 0x22843da84f71343 0x111c42748a18f82 0x1914362484f8896 0x190461587c28d8b))) (q (q (w 0xd5c0c049b18f82 0x27064df87928303 0x2fd41c986390b21 0x1b6c3738e1e8b23) (w 0x2a6c0ff86190546 0x133422e87bb0f5a 0x2e9c3d885e10bc6 0x125445085db0f6e)) (q (w 0x101c2898cf28dcf 0x17cc1a58a3893b3 0x1ecc37a82a90f86 0x1b9c1d08835074a) (w 0x17843db8ba70f62 0x1eec3d685e30bb6 0x160c24a84cd1142 0x20d415487b28697))))) (q (q (q (q (w 0xd2c43644cd8742 0x1ca42ed84088697 0x11745d384830f6e 0x13341ea46e79142) (w 0x117419e81af0f86 0x125437383810f62 0x125445084a70b06 0x1b9e27987b4899b)) (q (w 0xd2e3e0834b099a 0x3a40808d450e8d 0xe0419e897c899b 0x37c20584cd095e) (w 0x121447b836f0212 0x1edc2728aab0bb6 0x22843b380391cf6 0x191c24a8401080e))) (q (q (w 0x1ab403c40398cda 0xe841ea83d90046 0xabc06a81f700c2 0xd1c0748367061e) (w 0x2e440568183029a 0x4ac0d0807f023e 0x2ec0ab864d0f5a 0x246d18041067a)) (q (w 0x1254272845d0022 0x121c24288a10cda 0x1ecc3d88401080e 0x1cb434840238072) (w 0x18542ed87b70aca 0xd1c34e86a30be2 0x102a030c6471636 0x62c3a3821d1772)))) (q (q (q (w 0x1d9c242802300c2 0x1ecc200840708ba 0xd2c3dc87c10072 0x2284336849509ca) (w 0xcf454b867c8047 0x2d4201cc19109e6 0x14b441c404b8096 0x22840bc40618a4e)) (q (w 0x2ee04383ea80f3 0x1b7a06ac48302dd 0x24c5c340df94f2 0x87603f8dbc82af) (w 0x102e2ae88a10ab1 0x1f0a243c3c517cd 0x2c0426244cd8fb2 0x12c433f88828d5b))) (q (q (w 0x67420548358242 0x1a9c01c87b50a3a 0x20d63e088350c9a 0x133419e88f90f81) (w 0x1f0436b87b509e6 0xdea266c8350f7e 0x2264607878b01ae 0x23de5448cf2906b)) (q (w 0x276e2498127090d 0x212a126c1270499 0x28e417f83030596 0x212e57d850115d2) (w 0x12a42738be50f81 0x42442549dd8926 0x1ee2425c7bb0f5a 0x212c262864b0bfa))))))) (q (q (q (q (q (q (w 0x14fc5658a6309fa 0x63447c83310686 0x13e43da87c10cc2 0x124c3dd87ad09ce) (w 0xcc620884cd0e8e 0x2ba432589811471 0x98427e8501098a 0x1eec3d68a1d15f6)) (q (w 0x98627988f90926 0x2b2a1a1c7b50822 0x1d1c3308343031a 0xd0e3e087b5099a) (w 0xec08380110965 0x129c1e783fd0ece 0xd0c19889dd099a 0x22441a1403b8926))) (q (q (w 0xec3d843318926 0x22f43e0403b8662 0x100424983fd131e 0x4dc2668df68663) (w 0xec08483310f6a 0x277407484cd0e8e 0xcc600888e08077 0x34d40368a510df1)) (q (w 0x20e42f584330f62 0x6343b387bb0f5a 0x287420b82608687 0x14fc5dd87c10a0e) (w 0x3a409b810909ce 0x13343a3818d13ba 0x129c69184e484c3 0x18ac1a182610967)))) (q (q (q (w 0x124c3b384c3098a 0x42409e8a630076 0x3a43a3818d026e 0x18426689dd0662) (w 0x146441c42618076 0xcc42643438a26 0x18c39487710166 0x4dc09c81870312)) (q (w 0x62607484cd0e8e 0x1ca40cf80330529 0x114c223806300e6 0x61c4ea8a6a80e7) (w 0x114c3d88073027a 0x62408484c310e2 0x20e407484cd0e8e 0x9843da834313ba))) (q (q (w 0x133406c403b8076 0xee13087b50076 0x1f0a039c66d0531 0x62601d80d98a5e) (w 0x612130c6e70f81 0x302c5dc84a901ae 0x6163248493144e 0x124c5dc88351159)) (q (w 0x1f0c0c28260852b 0x61627381890076 0x27020c4c4f71145 0x236c3e04261977a) (w 0x37a401683f28687 0xd0c3db8c8f0726 0x29c40c2833d04c2 0x1f0401d87c30926))))) (q (q (q (q (w 0x9862668747032e 0x24fa1a1c6a5125d 0xd0c3da8197030a 0x1f0c26687470f7e) (w 0x1c0a2fec7b10076 0x1d72373c34f0be6 0x398a381c7a90616 0x19ec33e861d0096)) (q (w 0xd0416288dd01de 0x212e21a8b548097 0x228e4ab862116a5 0x22f61e3844f12dd) (w 0x2cbc4128b8d105d 0x238600487a9133a 0x23842e3839d1425 0xb8443987fb117a))) (q (q (w 0x18c431b863b0c7a 0x22f600484b10c9a 0x24622e3c64d0b8d 0x246603888e183de) (w 0x2e940cf875d0e7a 0x301441788970f52 0x3cc57c492f8aa2 0x24fc5b3875c927f)) (q (w 0x210c5d8880a927f 0x221460088570e06 0x1f0449f87a90b7a 0x13dc4608551125e) (w 0x1274471488589f2 0x238e07e82f2893b 0x7642bd827305e5 0x15f44ce8378925f)))) (q (q (q (w 0x24fc0ee801a927f 0x25be0ec8c6c927f 0xffe30183ff0029 0x17b44c0cd030af1) (w 0x3ec0808404931f 0x13dc27c83f89383 0x1c9c6ac8c4c93ab 0x3f471849dd867a)) (q (w 0x27d6156822293cb 0x399a501c39f03bd 0x105c4524a11833a 0xdb41b4867d04f6) (w 0x264a20bcab11536 0x259a4c9c047008a 0x381a531ca571842 0x96c33c4a6b823e))) (q (q (w 0x1f2a542c33b06ce 0x36b2546c4f709f2 0x148c61d4a8f8b5e 0x2b063228696952f) (w 0x2792362c5270d89 0x67c6cf49e58206 0x2b4627c8dea9597 0xd921b7c49906dd)) (q (w 0x147c43043658936 0x213e295884e90c3 0x2342146c3bf0519 0x11f426f48d18c96) (w 0xa6e006829a89bf 0x6c20dac5650369 0x333422b41b18206 0x2b7e1a68e6a88af)))))) (q (q (q (q (q (w 0x105a42dcc1d10b5 0x80c1b94417952a 0x2a5604e83f086e7 0x32a2e5c5cb1ca9) (w 0x3c00d40cb8676 0x198c267867a95c3 0x181c52783e895cf 0x181e2d88321076a)) (q (w 0x20ba527c2570ae1 0x1da432288031856 0x2ba40ce881095d3 0x280408f871c95d3) (w 0x1da457487d519ce 0x1fcc3aa830b013a 0x82655782088e3b 0xc5e18b831505fd))) (q (q (w 0x1594257842d0f49 0x1e0c51681b08fab 0xc2432c86310c5e 0x2a4c3f847838f62) (w 0x1fec08186f3147a 0x1ec41848b690ffa 0x190c60f87f28de7 0x1dcc081826d0cb6)) (q (w 0x1fec1848b690ffa 0x2e92379c7b10de6 0x1bce3d886f30f06 0x1dce324851b1815) (w 0x1e0e27b84f91af5 0x27ea18ec18f0639 0x1b6a110c51d0442 0x92c15d44c7898e)))) (q (q (q (w 0x38dc1ec4a01848a 0x2ba60848cf6955f 0x156433684211181 0x190429188c31386) (w 0xd1c1a78bcf1086 0x16a44174af5833a 0x1c0c225844719ca 0x18cc3368b691182)) (q (w 0x230257ec6410256 0x2bf434c844b09ee 0x148c46185590842 0x246c0f3819d0c82) (w 0x31d43e04af595ea 0x16fe28b85be95fb 0x20bc4828b9d1049 0x210c211841f19c2))) (q (q (w 0x6ac27e85231182 0x2820d5c2c50ab2 0x5f40a680e30016 0x11ec5e781f51382) (w 0x151421088c1089a 0x6742df88ed0356 0x4ac381830b0f1a 0x8b418487c1066a)) (q (w 0x6ae28e829481c7 0xd3c62388c7105d 0x1f643ae454589fa 0x2c96427855c9603) (w 0x1a7c42781730ab9 0x13e427b85931182 0x22643c58c0f1646 0x1a94322878d052a))))) (q (q (q (q (w 0x237c60087c10a36 0x10842ae45939602 0x44c3ae484f8ab2 0x202a591c80b045a) (w 0x15cc42185f31ac6 0x38ca593cc47105e 0x7cc6a687e5106e 0x110c3f488250ac6)) (q (w 0x1d744178b270ff6 0x1ea429a822d188e 0x21da221cb231016 0x17cc2a280650742) (w 0x20bc24985931086 0x196c2dc8825188e 0x1963d484430c8a 0x1f02221c1a11785))) (q (q (w 0xd3c3818307064a 0x1ea403285931086 0xc1c4dc87c0864b 0xc9440587030226) (w 0x2414032c7a900ca 0x38c2af4325858a 0x2094339813f0372 0xc243e08335064a)) (q (w 0x1484460822d09f2 0x4fe29a819d0a2e 0xd3c09f8c5b0eb9 0x4fe27e85231086) (w 0x15162408d890e79 0x4fc2a28e3d1bdd 0x1d7427c80650226 0x21de184822c8a8b)))) (q (q (q (w 0x393403245458a8a 0x21de43b89058eba 0x20945bd8ce5105d 0x14d419a81b9064a) (w 0xc243e0834f00ca 0x308c3e04325920a 0xc9411688770eba 0x2ba457a4325869e)) (q (w 0x19043528afd00ca 0x38e07188c290ef 0x2092482c4f91181 0x2dec156807519a6) (w 0x1f43fd882f0e7a 0x16fc38b88ed10ee 0x50c461811f0236 0x190457e80650cb2))) (q (q (w 0x111c46040e381c6 0x6cc362822113f6 0xc943fd4221833a 0x202c071884311da) (w 0x38e0ce85bf0442 0x157428b85211209 0x38e0ce80e30abe 0x1b9a110cc9d1981)) (q (w 0x6e4116487783de 0x8aa071c53501c6 0x194115c2af069e 0x1e3a482c0e30eba) (w 0x18cc66a478f8212 0x112c1a386990606 0x13dc4608a73088e 0x15142ae8559105e)))))))) (q (q (q (q (q (q (q (w 0x80c186813f1bc2 0x44c352864100ca 0x241442185931016 0x230209fc0e30eba) (w 0x13dc27c88ed1be2 0x1a9409f87fb02ba 0x278209fc9051086 0x17cc52c88250fd2)) (q (w 0x210c03289e7105e 0x13dc18f415d96d2 0x1f0416182950b1e 0x24545ac82ff09fa) (w 0x233c0f7882f140a 0x124c51f878f055e 0x1fec192880b0c8a 0x2da4421834f02ba))) (q (q (w 0x194101878d027e 0x202a09fc0e30eba 0x241442185931852 0x38c3ae806500ee) (w 0x23020aec13f030e 0x28344e18ad10cda 0x7bc18183470a46 0x3014412882f110a)) (q (w 0x210c32086a51aee 0x1fec09f8065120a 0x38c3ae811302ba 0x164c482884280cb) (w 0x352032c0651016 0xe7447240e38d4a 0x5760f78850827f 0xc7e24a84f7174d)))) (q (q (q (w 0x34ea192c3190cd5 0x66c0aa45458fba 0x163a2c9c73d0b1f 0x18f4439458f81fe) (w 0x1d43fd8a070c67 0xab41b6820f064e 0x6dc3d4858f0e7a 0x61c0aa458f8f82)) (q (w 0x163e3e080ff0b1e 0xbd419387070b25 0x3fc16a87a90b1e 0x1cf419387068b1f) (w 0x1ea42c7808b141e 0x18bc2d58b2e8b1f 0xf1c59745938c72 0x1e3e5a78e2e8cd7))) (q (q (w 0x1a72269c09309a5 0x1fea3eec66d0a52 0x385a2ffc82f0bfe 0x150c28184ff09e2) (w 0x6443f4c46d121a 0x1f9441b8819110b 0xc1436149058ff6 0x18cc51646c3920a)) (q (w 0x1b0c5f6882b0c67 0x2dd441546c3860a 0x24560a78155120b 0x226a4c9c0431325) (w 0x1c5a4dcc9331612 0x384a38bc08b00fe 0x259c35d89c39996 0xb4456d82f28d77))))) (q (q (q (q (w 0x2fc23887fb09a6 0x210c29181830156 0xc741938347069e 0x18c157818f137e) (w 0x1ea4081819d029a 0x76417940ab860a 0x1a9c1b38357064e 0x1484565855d068e)) (q (w 0x1af40ad8d0308f6 0x169c24b82d103c6 0x2ac39e88e70e2e 0xc143d4878d055e) (w 0x40c184819d029a 0xdcc2b688248157 0x11c430d820f1416 0x344c68740bf80ea))) (q (q (w 0xfcc1da85c103ba 0x18e446088ed07d6 0xe5443984f909ee 0x40c182878d197a) (w 0x514415819d0612 0x3940c0456d8156 0x1a9c50080a50956 0x157406689c91b66)) (q (w 0x230403e85210166 0x1cf422b84f909ee 0x5142b687fb017e 0x67405582af1056) (w 0x40c18287a90f1a 0x13dc43c407d8612 0x1f440c40ab892a 0x1b44482814e80fb)))) (q (q (q (w 0x1f440c8103033a 0x248c2a2815480fb 0x245205fc103060a 0xd1c45e41818206) (w 0xf417982c305fe 0x2334421882b0206 0x1f408481211016 0xf0201ec309107e)) (q (w 0x7741d0882f0b8e 0x18e417984bb190e 0x12ac317863d0916 0x202c4158103007a) (w 0x2fc3fd81090242 0xf60c08309107e 0xfc24a80a709f5 0x2fba053c4ab095e))) (q (q (w 0x125425d88c10742 0xf06323848b0c72 0x136c26c8c6315ad 0x20bc1e0887915c6) (w 0xdc41280b1171a 0x1cf4053839b073a 0xf419382e70e0e 0x48440588cd1086)) (q (w 0x42408f81451056 0x2fc3d485350206 0x1fec0c0830900fa 0x1af40ad8ae2806f) (w 0x5ac060403d892e 0x66415687070a86 0xf438b873d1962 0x40c01b814d00c6)))))) (q (q (q (q (q (w 0x2fc03e87a90a6a 0x53401e84d2806f 0xdc03e85350206 0x2304225885c807b) (w 0x13f41f584210d56 0x12ec25c88430742 0x202c2458495119a 0x20ac090839510e6)) (q (w 0x32f401e8109028a 0x1f429a81030f1a 0xde01b81810612 0x5445f681a909a5) (w 0x1b0c2c7403d8206 0x50c41581211016 0x29e01b807d0206 0x150426784f10e85))) (q (q (w 0x383445240b18a86 0xd34058846b08c6 0xce419585c915de 0x1f43f2883706da) (w 0x1b0c3d482ad030e 0xdc0cd873d0206 0xf43a48220806f 0x2864053878d02a2)) (q (w 0x124c57184d91512 0x28c081807d0a6a 0x1ea201ec0371016 0x20bc01e830513d6) (w 0x1e14261864b0742 0x1f64571884309b2 0xdc40580a30926 0x1f429a8103014e)))) (q (q (q (w 0xf60cd8a6a806f 0x1f608e849b144d 0x1b02053ca790bbd 0x2c61a788bf1cbe) (w 0x2c205fc003106e 0xedc1f840b18006 0xfec52a87608183 0x50e674850309fe)) (q (w 0x1eca0adc03b0f85 0xf244c5416b899a 0x7fc60141819072 0x19f430e86630bc2) (w 0x138c35141998cf6 0x1ee415186470c06 0x19f40cc865f1cee 0x1eb45518a9b0cf6))) (q (q (w 0xa1c1b341998866 0x1bfc11184750c32 0x178473b86d90546 0x1eec33d867d0cc6) (w 0x62421981990f5a 0x1ed426687b309ce 0x1ca42418bd68353 0x8863d881ff987a)) (q (w 0x15c2111c4cd0e8d 0x187433182870172 0x10e412889fd06ce 0x24dc3e882af085e) (w 0x1eec3e0833d0bb6 0xef459640b98f5a 0x176c2ba8a5484a3 0x16dc05c87b685cf))))) (q (q (q (q (w 0xce61518b488657 0x2f1469986e10285 0x1eb43e08339032e 0x2c6c3e043398f76) (w 0xf264d182fe8783 0x12ba1e0c18b0781 0xf043a3442f8736 0xd3c3e143c18dae)) (q (w 0xd3471a44399802 0x1b5c3a387ad0226 0x115e3dd87b90782 0x115c2d984390781) (w 0xf0448f87928783 0x300443143c18f82 0x19146bb85bd0f6e 0xf043d987c1067a))) (q (q (w 0x1edc67587c28873 0x16cc2dc83430f72 0xacc21c87b10caa 0x1474205819f0e52) (w 0xf043d986450f82 0xdbc0c04343924e 0x6063b8848108f6 0x1ecc1a186a502b5)) (q (w 0x9843da415b8782 0xa5445083bb02b6 0x39ec3b385eb06ea 0x19142de86550d52) (w 0x1aa473d889902b6 0x56c32285bd0caa 0x1604216817884c3 0xe3c03c83f3044a)))) (q (q (q (w 0x1e62de8cf104c2 0x934087849b0989 0x98604a8390844b 0xeec53e80d90449) (w 0x195206cc6450742 0x1914261852f0d52 0xee406c87b8844b 0x56c130824d044a)) (q (w 0x36603c87b70b7a 0x36423f8b850e51 0x1edc2ed815b0f6a 0x1ee206cc7c100f2) (w 0xee42f58a9f0696 0x25406c85bd0ece 0x130473d86a8844b 0x19140ad86390caa))) (q (q (w 0x2541128c6e84c3 0x39ec1d742258b7a 0x43c24d828d0982 0x19141dc82611992) (w 0x38449d42618b7a 0x43c24c83750f86 0xe841dd85eb14fa 0x1ee42b380611132)) (q (w 0x1edc06c822504c2 0x186322876700f2 0x17f203cc65316f1 0x18603080d98c9a) (w 0x43e249883513c5 0x2e43db830d19e1 0x36426680610f26 0xd3456686e080c3))))))) (q (q (q (q (w 0x1eec0a183390692 0x1843d987c10f5a 0x2e60ad87b5032e 0x1f0206cc33d1a11) (w 0x29ba0a1c46d07ce 0x108c50142258c4a 0x2e743d284ad04e2 0x190c5a0426184fa)) (q (w 0x56c0a187b484e3 0x1da419587928287 0x1ec405c87470cb6 0x1843d989b10286) (w 0x1ed472c815b0f6a 0x1f0405c874702b6 0x2e67288ba080c3 0x1f020a1c3470791))) (q (q (w 0x1ecc282815b98fe 0x122c5b986a2851b 0xec146432b8c6a 0xcf420b85428077) (w 0x18c6b5428d89e6 0x15fc0eb85c48673 0xd3435b43438af2 0xa9e2f182a68697)) (q (w 0x1d1c074894d1a89 0xe3e25884cd191e 0x1ed21c8c50119e9 0x140c0ad403b8076) (w 0x13fc146415b8f6a 0x1f043d6819118fe 0xa320adc15b0f6a 0x56c0b543c18322)))) (q (q (q (w 0x65c0c2853e82d7 0x1ecc3da816b0e8e 0xcf4573416b82b6 0x1eec232868d02d6) (w 0x2eec21b803b0f5a 0x6143a387c102d6 0x5ae3da815b0f66 0x314c3db86e105cd)) (q (w 0x2ac40b587b1071e 0x6145dd87c11536 0x1ecc01d87ad0f76 0x1d1c3da819702b6) (w 0xee0ad87b3099a 0x26840adc8a11b81 0xea0b5c7c10076 0x7fc011418583ea))) (w 0x1f046d481851072 0x40407d876b1142 0xec03087bf02d6 0x2d7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,212945636320730506980732485636),(6,163),(7,119860593524869),(9,127008694263961),(10,119860593524871),(12,119860593524883),(13,9798992004),(17,631416523499147818687896952884),(21,7674638256168252850309),(25,66800826099900788803485832),(27,12147957884),(28,1024097),(29,15033860148),(30,828746454008995975),(37,4612149939770971562024),(48,16711581748),(50,16711950460),(52,328789163828887559),(55,1335320),(57,77380661402825826122817742),(60,42374213584613603465623160883712041094),(61,21761550277852453192908804),(62,1148541614467260563),(81,120960708944025),(83,14942159954874007183366),(85,123709756448921),(88,8523694177),(91,8781650092566125265031),(92,9187519006121870884905),(93,7674750867053080682631),(94,5903647236803349586053),(95,8523841633),(96,8560226112736668483719),(100,17047003262),(101,68722496839697),(106,1153061707440529553),(108,8389435489),(109,74357276821027540949966995),(111,262463237744553761984097722374),(113,1148554809278275729),(114,14161494171),(115,7315234848),(133,262465353659885986167436533766),(135,75264044986225605880332420),(136,391853301903335431),(140,108311089848390),(152,6375989296),(154,671053938342150152),(159,125908510998661),(161,105009199497238),(171,7785431311701242953865),(172,8523427206779433664659),(173,986403229440049204),(174,56629546786838),(176,5460799251301416796197),(178,6241558561),(181,9408780842076258639924),(182,6510067772),(183,1153061707440586897),(184,609136020754357694537387278470),(187,40134322102279),(188,125908847091913),(189,9408961004756541432034),(191,56630687973383),(192,4990042282926392593854348961914932),(196,1013431426019131444),(202,53332488167441),(204,42373645573137786657773455884081922100),(210,144296340689158281091032394228289358675972),(211,7674633757517434462344),(212,5172564161108411717642870537551924),(213,1121520017039089826),(214,4990064567963310287404148496597126),(215,8523849788),(216,8412661163496614076548),(217,123709488152729),(218,9187519006130461589670),(220,1157562005848268896),(226,486444291670253573),(227,2150187988283678258524364005031976),(228,10773132750418941878276),(229,10773348923201055662084),(230,10773348927599102173188),(231,14315123789751604518916),(232,262474118076930293647676858374),(239,810742502202318980),(240,74659581981825655412949145),(241,13154820243),(242,1026919682631049348),(245,56631425884201),(249,56630687506439),(250,123708950913159),(253,95668787273862),(254,90713736257586),(256,126455515504774),(258,34088887427113),(260,225205822643552292),(261,17046683709),(264,463926290983280672),(265,631423777459952433327421112520),(266,48362678154831957504335881),(267,1026941675414061256),(268,1108003719927357575),(269,4990022472863264430258460295430169),(270,7674566194725924208775),(271,144296838723706290206013813650359027146756),(272,68010268698582500575346740),(273,118209580007448),(274,56629546868777),(276,68723637919792),(277,8523161625),(278,1121520014622662780),(287,1806001728584532012),(289,9076811512392852299911),(291,441403896880578610),(292,68726859538473),(294,968372886065676340),(295,8523849829),(296,8560329696077853892743),(297,102266259734690),(300,2150158270771006118243477641109550),(302,311994441502579288907440308268),(304,2776758597639668821717555888510087047442399385),(310,5213156216205652856548465168294036),(311,71335183677961894102368397),(312,1144051210053746872),(318,1121523316177797284),(320,3355828239),(322,120960038019220),(325,126455716831366),(326,4612122917074501124128),(327,62870489056614781230874760),(330,1121518367771648162),(332,77380661420849021262217422),(333,9445881505701604622486),(336,8032148671855894959514784274792489),(338,115462211051653),(339,68724845813801),(340,140202431144134),(348,75264155684696749931561094),(350,262472306053458114634521845826),(351,11879645328),(352,1071984270166769830),(355,68723436593188),(361,102266662445202),(363,8388943897),(366,262473816140654823666065154054),(370,4685936917166730846270),(375,8523849838),(380,125908846977172),(392,52232104517700),(395,4094124054),(398,4161085457),(399,125909182669001),(400,9187550532977523703905),(401,119859586490514),(402,15053110685878018891839),(405,77078097870489597529219142),(407,31133049948873631759269904),(408,98966248267911),(412,9194119188),(417,614089594595439601950572183685),(421,1751958533391728684),(427,140200551743650),(429,68725986893856),(432,14765432979),(434,1108003719121936531),(439,1108009218089869447),(441,1117018606568546321),(442,1108007568822427798),(443,828746454143139973),(444,887298196832829572),(445,896305396087570564),(446,950348591616016516),(447,124804368744580),(450,67625804152854),(452,1459208065542299652),(453,1459221259950268420),(456,2576175537620391169643820341477422),(463,4645201700444790253693602452676741),(469,56631627538511),(470,68722496970784),(471,76775866388575340004491462),(472,12027736546106405347334),(480,563003285775695938),(483,963883583378350214),(484,47833453936662),(485,1035945575462789254),(486,1035945575865442438),(494,8523620412),(499,8389402704),(506,1576329145255452749),(507,70126147051756743531069572),(508,981897982156013608),(509,15053020595190753755202),(511,631423777792034362898391646343),(513,55528894382125),(514,932334193106534532),(516,7248412689),(518,1000287592003346619396503273478),(519,65894242622850078675615876),(521,1112492474403037348),(525,5172635970095348083144870864806088),(531,14094540948),(533,8523849760),(535,120960037585029),(536,1941645),(543,1044961022799651012),(545,8301863588419735814289),(546,68726389776452),(556,563000534513369133),(567,1040455223410835663),(569,125907571515539),(572,8781650092015966797969),(579,1040449725516660871),(584,1801492083522560018),(590,9076816019291618295955),(601,5071152112789361013403091452731526),(602,69826371182679),(606,8523726870),(607,549711270910478344856752283790),(609,122060220711062),(611,2150116177182228783602249391816713),(612,140202162593927),(614,118209580834868),(618,68727664918605),(619,3006815),(623,69823768085966836477624372),(624,1031445274437263513),(648,12913288357382778961998),(665,1153045213423935648),(668,69827377799221),(670,436900847076057120),(691,15436906723),(693,4501460462632102674469),(697,1148554806526181472),(699,1049454175321366676),(706,69825901150270),(707,136904701288617),(712,1121522214988488852),(713,75264155698213046371811462),(714,12819111996),(716,1121495822816559236),(717,8389001241),(718,1121522215256924358),(721,137997098721340),(723,125357748822163),(735,140752589643936),(741,98964436107371),(744,70126220825214540153864254),(745,262470492037476332793527386156),(746,6912925703),(747,8389492795),(750,32946955232168386186657838),(754,1121527164602982598),(757,8043748802220925706402),(759,15906472108),(767,8486403063659178500183),(768,13503584176538181550126),(771,628948804112657879697423106145),(772,131407076245678),(773,139654017433774),(775,720660063086338184),(776,68726255165485),(777,69827377618992),(788,876585),(793,905324692319314053),(807,495452589698654249),(808,1035941177416278159),(811,9408960999808268959913),(821,4990047236500344315688311944708230),(824,139654822838458),(825,125909182554260),(826,262473513614020486333089488900),(827,7896021699202881994838),(835,119989097627484737488863255),(838,311992929939422362203222278210),(840,9482775003198496850098),(843,1121531562716209305),(847,1153061708313116862),(848,131401304367238),(854,74356870952089780981727264),(855,53332622934041),(856,1769950938648330244),(857,8412530502476195242009),(858,51133398310982),(859,1751958533056086060),(860,1823994134176776196),(861,2150175604651639207684296268627972),(863,178283314408939000453610389508),(866,136903896260761),(867,262460819671553603842240454660),(868,26391030702085),(870,3252517),(872,1013411081496985736),(873,3252519),(874,252559716987521837668862312452),(877,1783483730447679532),(878,311992929976338370547801489474),(879,1819512527466643500),(880,1842030525603495980),(882,29140078370836),(883,8523669542),(884,3318085),(887,3252551),(888,3318087),(889,9187491968584946090036),(890,14942340130748496445506),(891,9408956501156377116862),(892,14610298737421724516418),(893,7895895594564756512854),(894,3318111),(896,495452590168531017),(897,1121498020362649624),(898,6778429481),(899,53330340814865),(900,9371959419221404950654),(901,756685010740740136),(903,5838979091),(904,141304291631265),(905,572013784102264905),(906,391853304319385607),(908,1143994578694602878),(909,1143983581094813728),(910,75264118534462735378874392),(911,684627416702812184),(913,51132458672198),(914,539804728798110070748749037703),(917,68915449876277844597014553),(918,12081062043),(924,12683911200),(928,680083678659084313),(932,887310291930628229),(933,1008886589873487968),(940,98530332314965985013850118),(946,6241632277),(948,1121531560635736217),(950,633902378211985201343145492646),(951,8449491581455825870908),(952,8302016732799110881332),(953,1148541614467727495),(954,1040449724912705683),(956,8117535747722457980998),(958,9999654948),(959,14765301893),(960,1121523862712123545),(961,1013431426019295304),(962,135254628819094),(963,1044961022799609989),(964,1143983581363085353),(965,136904097587350),(967,2150190459931741683865219334553604),(971,2150098844208105591415719610859524),(978,1044961022799610052),(983,2150098844208105591415721020260358),(990,77380661402821424854696098),(995,564556275180358766081812381844),(997,1117012568181407864),(999,1148541615004549255),(1000,68726255394893),(1001,1148555906038276244),(1002,8744801653060839964820),(1003,828761848245551251),(1004,17114521753),(1005,8412697197792869286036),(1006,1153061708849963198),(1007,8412697195593711812805),(1009,1116972980930379896),(1011,756688860038086696),(1012,3911146640623935176736),(1013,68726255329297),(1019,8301863579623307223176),(1027,9187519004480523280552),(1034,1013429776953188487),(1040,876641),(1050,9187478466033005797508),(1052,981897982156111924),(1054,222108462866476),(1058,463922444504809545),(1059,14966317181),(1060,69827377741886),(1061,56630687965263),(1062,1013430876867526816),(1063,1153045214564819104),(1064,56629546762262),(1065,1035911484024823841),(1066,47834259308569),(1067,140754200363223),(1068,68723637919785),(1069,32040260885476761086902276),(1070,1153061708313116883),(1071,40133852315665),(1072,9408961000907780808911),(1074,16846127252),(1075,4161183766),(1076,1148539965200285846),(1077,140202162667673),(1078,8389492828),(1079,84122774044758),(1080,1013428127551529110),(1081,115462211281029),(1082,1013411081497002120),(1083,8523669545),(1085,1148553160883421371),(1086,833250051756556328),(1087,1013394038865428616),(1088,17114521750),(1089,810730404755193908),(1090,477434892654288962),(1091,8707894651363880632489),(1092,1040449725517078678),(1093,9224493560170953719986),(1094,8560329651540653170713),(1095,7933005284632488460420),(1096,123709152665801),(1097,564561413225786108994502443156),(1098,9408961009154117673113),(1099,1153058407294869673),(1100,136904097587398),(1101,3557064724),(1102,136905774579798),(1103,756688860037414952),(1105,68723033874473),(1106,262470492037476332793191841836),(1107,140754200223928),(1108,103366442524819),(1109,896315842521899142),(1110,14765711508),(1111,70125040170545079710187655),(1112,10773132750418941878293),(1113,2150173131189928839054456693186604),(1114,9076843046387410083975),(1115,1108003719927636103),(1116,1144032512986611838),(1117,9408852891972372971662),(1120,119860593524860),(1121,1153061707440586905),(1122,8191075029339883053191),(1123,69825901346878),(1124,8523317296),(1125,67623992074260),(1127,328789163828887577),(1128,1040453574143000708),(1129,3557179412),(1130,434196),(1131,69827377766453),(1132,1004420927826411592),(1133,68726255484988),(1134,4026966036),(1135,434201),(1136,56627600433160),(1137,846776247694688403),(1138,14430011540),(1140,4161085472),(1141,8523161632),(1143,12683968537),(1144,121504424476732),(1145,936859236700397701),(1146,8523218976),(1147,75264118782212949673697480),(1148,69827377725500),(1149,139646432878617),(1150,69827176489054),(1151,8523235366),(1152,3557163040),(1153,53332622778385),(1155,68723033915428),(1156,6510051345),(1157,1031448572972048548),(1158,53332622778400),(1159,98965711200308),(1160,8389001248),(1161,12818202662),(1163,9371959419221405409406),(1164,56627600498705),(1165,4161183782),(1166,56631627259945),(1168,8744801638214412869768),(1170,463926290513526825),(1172,68725986951200),(1173,68727664902197),(1174,21193736436933694979928052975757345856722871615492),(1175,70126147164347284642439316),(1176,4161241129),(1177,4026966052),(1178,68726255222820),(1179,7248412713),(1180,9371945884229978734734),(1182,8523259942),(1183,70126147164347283568476294),(1184,68723637919776),(1185,1121523316177813670),(1186,563003283896442905),(1187,8560320698774472663204),(1188,609138438975003871652071751702),(1189,68723033899040),(1191,7896107230754913959961),(1192,6912548900),(1193,572010484829044761),(1194,3557081110),(1195,8389607469),(1196,11878760480),(1197,29139205824520),(1198,77379738971042148947386528),(1199,140754200363239),(1200,68723033841696),(1201,83015275585544),(1202,114905475416096),(1203,1787965337157812228),(1204,135255031472281),(1205,75866773703903567129059420),(1206,8412616086262680977468),(1207,8449626711987857039533),(1208,47834259169287),(1209,328801260268757017),(1210,563017029805252677),(1211,69827377856572),(1212,53332488560657),(1213,53331213467716),(1214,563009333827764284),(1215,633893310382759229058416877628),(1216,8707908163813708087502),(1217,756683907134595081),(1218,262463237486290336104581316612),(1219,122406432757871134803902470),(1220,14093623317),(1222,14429618245),(1223,70126147164367627486863533),(1224,135254360244374),(1225,5838544903),(1226,8523849781),(1227,572010484829044758),(1228,47833453740057),(1229,328785314934104086),(1230,1044961022799282309),(1231,1548463),(1234,8191322730618124664967),(1235,9187514494832574906515),(1236,4026736657),(1237,563000534983155732),(1238,68723033915412),(1239,68723033915417),(1241,563003283762225177),(1242,68725986730009),(1243,8389042201),(1244,3911007010341976834054),(1245,10133848102),(1246,125908846542981),(1247,4026867744),(1248,932334193576419462),(1249,1010278759624158793230117781536),(1250,76774685508650568893399072),(1251,67626274054214),(1252,62870046267194771252543621),(1253,14832083052),(1254,53332488560665),(1255,68725986893849),(1256,1121531562716111001),(1257,1153058409375146137),(1258,1013431426019033128),(1259,628929156448322688293152292880),(1260,9187514500331408646344),(1261,15503908999),(1262,92368641433640),(1263,59380540940324),(1264,1121531562515046584),(1265,1026936177184374916),(1266,99515802632216),(1267,136904701452472),(1268,60480052314153),(1269,69825901150249),(1270,828754151395762311),(1271,6789217068524942598277),(1272,67627347927110),(1273,828761849185206425),(1274,8388943889),(1275,1153045213624926303),(1276,69827377872990),(1278,68727664844860),(1279,828750302635278469),(1282,136904701681848),(1283,846777897163571353),(1284,40136737955848),(1288,123709756670105),(1289,115461875736729),(1290,69827377815646),(1291,1022418282630906004),(1292,118210654806169),(1293,1013430327111630998),(1294,69827377856604),(1295,1062975420302393508),(1296,88255311515560969450618884),(1297,69825901174801),(1298,8560329696077853819015),(1300,69826236964912),(1301,77681785940469776760602760),(1303,56631627399206),(1304,14832083045),(1305,981897982155882520),(1306,8117382633035467374724),(1307,1153045214429700129),(1308,69827377872958),(1309,15435874365),(1310,13422362685),(1312,77682892794679637919211686),(1313,90712460959761),(1314,122407539720160235898421252),(1315,563005482785480745),(1316,12683968544),(1317,563009333827960868),(1318,53331213451272),(1319,486444291670286381),(1320,1787965337627713540),(1321,69825901404201),(1322,15053020599039849799746),(1323,22542136057861),(1325,2324505948611653345288),(1326,876592),(1327,68726255132717),(1328,4160954387),(1329,119989097627480888594079762),(1330,77078171589914098054824056),(1331,9187519006121870827561),(1332,47833453936665),(1334,1148553159339819206),(1335,56631426072617),(1336,1148536116574019785),(1338,7674777890300112208007),(1339,120960373399685),(1340,1823994134646661126),(1341,127008694264015),(1343,8523227183),(1344,47832111587335),(1345,1144034165945630846),(1346,68727664525357),(1347,13422649441),(1348,15034196175),(1349,8389042196),(1350,1117016417478754424),(1351,127008962322565),(1352,876604),(1353,69827377799228),(1354,8560226109437932544153),(1355,140202699489376),(1356,118211393142934),(1357,8389361723),(1358,8389607521),(1360,9408965508355497582782),(1361,8389361709),(1362,8388943904),(1363,1117010915222388856),(1364,69827176046639),(1365,127008492937417),(1366,3288719382),(1367,11953940559863398596612),(1368,68725651120160),(1369,563009333827960900),(1370,9150490359409638965264),(1371,127008492937366),(1372,572013783363952665),(1373,122609975935100),(1374,59380540940356),(1375,55531578957860),(1376,1121523864993964185),(1377,999912927468396679),(1378,2150098843603384418180325745795078),(1379,68726725247029),(1380,120960709066900),(1381,1013423728363749521),(1382,8388976672),(1383,135254830145734),(1385,22542136057863),(1386,1026940575633997924),(1387,77078245489489180878422206),(1388,815233455969321084),(1389,90712930852872),(1390,118207567093831),(1391,3154378774),(1392,981897982155833478),(1393,123159933763732),(1394,67623992074276),(1395,68725852823612),(1397,981902380337037398),(1398,563005484933161020),(1399,222108462686240),(1400,8389091360),(1401,1108007568553853078),(1403,74960817064825511073480744),(1404,55528894308372),(1405,8523849822),(1407,945837290507780104),(1408,140202161963032),(1409,262470492037476336092465086468),(1410,68725987065888),(1411,2028404387190916764624879892971526),(1413,563000534983155748),(1414,8523849825),(1415,1108003719927685270),(1416,122602056654880),(1417,8523317280),(1418,1130504673687797908),(1419,4990022472863264430258459691393032),(1420,70126220933327874010955926),(1421,8389115936),(1422,55528894382085),(1423,118210990350469),(1424,1044947826981871749),(1426,77380661308245835431665824),(1431,74357498236005667501834374),(1432,8523235350),(1433,10133946406),(1434,8523395679379461947524),(1437,68726255386665),(1438,563005485268672553),(1442,9187519001181518635156),(1443,563005485335814217),(1444,53330475089945),(1445,47834259333127),(1447,6912622639),(1449,562979093835259945),(1451,29140078297108),(1452,8523259926),(1453,8523726907),(1454,68725651431484),(1455,1076486768202145926),(1456,905331838540906661),(1457,68725987065881),(1458,905324690909896837),(1459,1153045213558153369),(1460,140204444491960),(1461,828750302635278483),(1462,7416419879479216906373),(1463,756688860172288040),(1466,6789217058628868055173),(1467,68726255288380),(1469,140754200355045),(1470,572025879468318782),(1472,68726255484981),(1473,6789217058628868120709),(1476,6510313489),(1477,74357424376962982666748038),(1478,463926292795433001),(1479,828750302635163783),(1480,101165338599559),(1481,56631426146377),(1483,828750302635262087),(1484,68915560935102388437680260),(1485,69827377799260),(1486,1121526065091354820),(1487,815243901531111464),(1488,1121527164602982497),(1489,14765711556),(1490,1153058405952585881),(1491,125908847050953),(1492,40136738021393),(1493,563003285842878496),(1494,563003284903239712),(1495,47833453633555),(1497,6509994025),(1498,9224480049372071608498),(1499,68726255165481),(1500,14765670533),(1501,53332488618009),(1503,53329870921750),(1504,53327991848980),(1507,2150190453584290749503065928286212),(1512,8523849776),(1513,6510157891),(1514,123709488177287),(1515,1013431976714698897),(1516,7382573073),(1517,25994340200031293565616132),(1518,9445881514501254799550),(1520,1044962115666501657),(1521,15906472125),(1528,8523849769),(1529,70125593482758460514418760),(1530,125908175888532),(1532,8560329699926145007752),(1534,1062977070777835684),(1535,8302034753246343667857),(1536,140204444549345),(1537,495452590436966473),(1538,140754200355017),(1539,123159933804692),(1540,99516138307731),(1541,1108007568553951367),(1543,136904097587335),(1545,8523825255),(1546,628947897455209185317934907527),(1547,9076838537839242788999),(1548,69826371133527),(1549,76775608134141813517041800),(1551,8523849831),(1552,391835709717291015),(1553,47832916992025),(1554,14315123785353289572356),(1555,69825901010985),(1557,69827377766487),(1558,8449491560009442959410),(1559,81917643235378),(1560,8560329651539981877273),(1562,8560329692229227577479),(1563,138003609215111),(1564,1220661),(1566,1024017),(1567,4161241113),(1568,8389115929),(1569,8523849753),(1570,14765162643),(1571,136904701313193),(1572,127008023060630),(1573,1153058408234393753),(1574,4026925073),(1575,7382630441),(1577,385056),(1578,125907571474579),(1580,47830433693704),(1582,9999712309),(1583,10000244789),(1584,8560329696078257004680),(1586,262463237744544753136515039236),(1588,1324114371378741267),(1589,563017029805056045),(1592,47834259144711),(1593,51682885181459),(1594,1153058410314768537),(1595,9371914347487110922366),(1596,572010484829143062),(1599,8389402718),(1601,8560302670631463428232),(1602,950360688592978068),(1603,463918595878494230),(1604,55531914502217),(1605,1026935627428962436),(1606,8117513257767505510534),(1607,125908511432852),(1608,42706601713198246966761859185775157416),(1609,5838782483),(1611,68726725287996),(1612,1008890439305035872),(1613,5369094183),(1614,122060220211335),(1615,69827176153135),(1617,69825901322327),(1619,2576128491667288936085707345477676),(1620,490925348289396781),(1621,124809335308436),(1622,32038969469252771090997270),(1625,2028404386586195586886435954900998),(1626,572017631654699070),(1627,60479649685552),(1628,1008926177124515936),(1629,262470492037476332790507159556),(1631,68726725271643),(1633,69827176529999),(1634,423386199232208969),(1637,119687567288493311217205314),(1638,120959769190533),(1639,990907379897245829),(1640,69827377815614),(1643,1062976521022226633),(1646,1463728156904374316),(1647,9076870068535266394247),(1649,391853302507315220),(1654,56628070391816),(1655,8389042212),(1657,9187514498681872695496),(1658,37782953658532082238308398),(1659,56628405936150),(1660,68727664844853),(1661,15089828501747556081668),(1662,216195324652494865),(1664,9445881521099197178046),(1665,125908712800453),(1666,6510051376),(1667,68726724976693),(1668,68726255525948),(1669,47830433603591),(1671,1062975421308903557),(1672,6308945939),(1675,828750302635262099),(1676,70126147029229947958919301),(1677,1116976830361927800),(1679,574472187722252698120187379848),(1680,9150598490336890331256),(1682,69825498636313),(1683,47830903496724),(1684,1117016417612955768),(1685,7382630445),(1686,262470492037476332793191866412),(1687,4161241133),(1689,8389115949),(1691,6510190624),(1694,8412404431376664789092),(1695,15906414781),(1696,8560320698773935587492),(1698,1677901844),(1699,8560320698773935726756),(1700,38387490274247046858850308),(1701,463924093772226582),(1703,178677753569324),(1704,252563948965760251819355848708),(1705,7248404528),(1706,815249950523097250),(1707,70126184003803232857030790),(1708,11275468849),(1709,77077839584549018143350918),(1710,1112516666678870180),(1712,70126183868677649702387846),(1714,1121531562514907305),(1715,1153058407294771353),(1716,2150190453584585906418744278794244),(1718,32038969473756369778688004),(1719,2213847997219260760069),(1722,32040334546333572513562630),(1723,1153058410315161801),(1726,810742502202318983),(1727,71335183677961894102442152),(1728,436889298781020180),(1729,1819512527735136288),(1730,1010196854899879905402200621122),(1732,22541666271249),(1733,6912548872),(1734,1148554809681158351),(1735,224857241894961),(1736,10134478901),(1738,1013430876330262673),(1740,1044961022799741061),(1741,8523825199),(1742,8191286718314249896081),(1744,127008962584740),(1746,5369077797),(1747,1153058410315178153),(1749,1819524075560075296),(1751,222108462850094),(1752,53330475188249),(1753,7674732831760427630725),(1754,564563529583925776382690467982),(1755,69825095983126),(1756,14942159966418610733060),(1757,1008890439305175136),(1759,1076480171736342663),(1761,136904701190297),(1762,8523259945),(1763,14765744324),(1764,47832312840217),(1765,53332152852505),(1767,53332152623124),(1771,1153058410314670233),(1772,463918595274252310),(1773,5838675988),(1774,463918595274424345),(1775,463918595072925721),(1776,463918595274252313),(1777,9076838540037728886919),(1779,9445746397716005118153),(1780,810731505945059460),(1782,5838905369),(1785,436896997510029337),(1786,66800826311576018872311944),(1788,103906600550417),(1790,14647012045846095118340),(1791,8560226109437798195345),(1792,81920126541849),(1794,222108462841888),(1796,3020234784),(1798,53332421566496),(1800,222108462751776),(1802,27112849440),(1803,3911115110478942584864),(1804,6510329929),(1805,1031438677367398553),(1806,262474117892480867309090684934),(1807,11953940563712092479558),(1808,17614299425299583302691257629165535298),(1810,65894242622850079749456006),(1811,70126147137333933349601433),(1812,81920394698793),(1813,1143996227424518168),(1814,8781663603365007376519),(1817,3911007006492276736006),(1820,495452589698629695),(1821,32040334546325874858442758),(1823,9999933465),(1824,1677901832),(1825,5838675976),(1826,8389402665),(1827,7379382229959333969973),(1828,76772397819651454069710872),(1829,1144013269855117353),(1830,47833655091225),(1831,139649251532840),(1833,876597),(1835,309521885379608565241174507566),(1837,8560320682276428357652),(1840,309517049787010576661472133124),(1843,123709756670112),(1844,17593863946245),(1851,4612240021110173220910),(1852,68916667739741308687400985),(1855,8523825262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0b58481121d 0x56c41c416b8f82 0x1ec4074847d08ee 0xec0c9885f1a4e) (w 0x5ac3a387b30226 0x120c28a802282b7 0x1efc0ad87290ee2 0x6220adc03b00c2)) (q (w 0x67c2ab84e70332 0xec3d987c1067a 0xec29187b102b6 0x5ae291803a82b7) (w 0x178470b818b0e8d 0x19f421981a90cc6 0x88427381890cf6 0x56c1e7816b067a))) (q (q (w 0xec29a87ad0f76 0x30f43e0415b8f82 0x56e3e1815b0e52 0x217c39480230ee1) (w 0x56c26f87b10a36 0xec3e180610f7e 0x602011c15b0446 0x56c324803b0906)) (q (w 0x8e011890f0f86 0x56a030c40700e5 0xa740154073899a 0x62412680b30b36) (w 0x67c0ad84b11106 0x8c01d80730e8e 0xec0ad819f109a 0x64c48840238046)))) (q (q (q (w 0x8c394802b8566 0x8e3e0815b0446 0x56c01181091101 0xcf40d740238f86) (w 0x8e01187c10077 0x2b0a039c4530ca1 0x31421284850892 0x316056807f019a)) (q (w 0x25d20adc1e90411 0x147c575416b8832 0x17c1f741818a2a 0x62607e8ad8830b) (w 0x6661b782430029 0x19a416583530635 0x7fe4b382a08353 0x1a72104c99b0ff5))) (q (q (w 0xc92110c6470cda 0x88e18c86810dc2 0x5340a78097061d 0x93608f8d3c8487) (w 0x10ba150c52b14c9 0x48c24342e789f2 0xc6e3e980228633 0x26120a0c14116e9)) (q (w 0x2e940114325859a 0xe3e0438b8e86df 0x6a205c11b0035 0x18220bcb9901f2) (w 0x3724011442f8a4a 0x11260db877c8873 0x35a2144ca7f0511 0xb14433830104fe))))) (q (q (q (q (w 0xa1627c828484ff 0x49443844578206 0x119601b875c88c7 0x9f2202c02d0809) (w 0x11ae2d585651a82 0x6e4186447583be 0xbac3ea8b9c88ff 0x28142d58da10726)) (q (w 0xe742168b9c890b 0x16ac2b28d990f0e 0x1ea453387fa8933 0x1336310892a895b) (w 0x134e44582450ce1 0x88226fc0651031 0x139c56342218a2a 0x1406081826c89c7))) (q (q (w 0xb6a2a2c33b0dc1 0x3643d444cd899a 0x11b43a086ac8adb 0x15d635980228ae3) (w 0x1fc42c7c46d07cd 0x1726279886c8b8f 0x22222efc0d90b8d 0x52418645fd8c72)) (q (w 0x1c6230cc0551156 0x14c60d4651916a 0x15944a182b9052e 0x19c64d4873e8cd3) (w 0x1d7a146cae70519 0x161c4e8802311f6 0x8a340c6430b62 0x125c1b084a91c52)))) (q (q (q (w 0x1af638280228d5b 0x209c360c5db10d9 0x139c42180c91b42 0x209c34087ab0d5a) (w 0x238a356c0c91b42 0x20c38c46c385a2 0x120c35446d7811e 0x16c460282510db3)) (q (w 0xe5436c83f28dff 0x30142d886ff0036 0x41418646d98d5a 0x206a37fcccd095e) (w 0x210c2a6845d07ce 0xef400d86ff0e2f 0xfc2394c3f307de 0xe5400d83bd0e2e))) (q (q (w 0x190c32d86810e52 0x1c5e2d886ad180a 0x3a457c8cfd1c55 0xb0431c81e70952) (w 0x209c244844b0642 0x1eac15680c91b42 0x6c1de83f1071a 0x196c3408729072a)) (q (w 0x16c43568c050c86 0x1b6439f881b0e2e 0x1b6459d80648db3 0x6c1de83f108ba) (w 0x16c432d8729072a 0x36844138c050c86 0x1ab434087ab0192 0x15346e389168db3)))))) (q (q (q (q (q (w 0x18e445a837c8e2f 0x16c432d84a70dfe 0xb438c47298c86 0x18e416084ab00a6) (w 0x108424486070896 0xf9438b881b0e52 0x16c4602879107c2 0x1a0435686d90dae)) (q (w 0xf866fc82f2805b 0x18f43af830d0326 0x186438c84ab0126 0x3243c883e9077a) (w 0x1eac32185b10cb6 0x1b6436b873f0d02 0xf821f2c02d0d5a 0xc343d580c9094a))) (q (q (w 0x22d431d865b0d02 0x1cfc0c986430b62 0x1c64043875f0dae 0x1b6435683e5072a) (w 0xc3409a8b44861b 0x31240c9880d0226 0x1c6404380510ebe 0x1cfc01683e5072a)) (q (w 0x1ab436c80630dae 0xb546c08e2a805b 0x3a440d802d0ffa 0x8a09ac81b1c96) (w 0x1eac42185871516 0x257a09ac0e9026a 0x4ea186c5b30d52 0xc432843e180c6)))) (q (q (q (w 0xc3618687aa87cb 0x2582303cdf30ebd 0x392c18646198322 0x321425446519036) (w 0x194430386818612 0x4d4456880d061a 0xb43fe80c91036 0x157c6488556826b)) (q (w 0xe8439f81870e12 0xc9c1eb89a906da 0x32143af82f300ee 0x1a0431e8639092a) (w 0x1ff406486430952 0x161c3d582af005a 0xb467187fc861b 0x6ac40646078f56))) (q (q (w 0xc340748e2b0c0e 0xe043c882d50b0e 0x1e2441341ab826a 0x281423f8b7a861b) (w 0x26b4421447f861a 0x6ac01182c501d2 0x69c290860a8c0f 0x19c4384819f0aae)) (q (w 0xf943af81131292 0x203432185b313a2 0x125c31c848b115a 0x8c19b84a9092a) (w 0x4d430388430356 0x69c23f87aa834f 0x4d429a81ab0046 0x69e2ed8ab2826b))))) (q (q (q (q (w 0x6ae273820b0cf9 0x16ac2bd85d91086 0xe040d3420b8aca 0xf96421813509ce) (w 0x209a23fc1970e55 0x4d4064820b07ca 0x2e942cd875e826b 0xabc18680231086)) (q (w 0x369c3d5420b8406 0x4d413e86430416 0x121c38c420b8192 0x124c07d810118ee) (w 0x151c357881a87cb 0x1e44087848789fa 0x82c064827d005a 0xf943af8ba309ce))) (q (q (w 0x1e2a016c13511ca 0x2efa087c4e7090e 0x414011810f0212 0x23941f2875f005a) (w 0xb610581351746 0x11bc27b84f91505 0x124c5d1802d1036 0x6ac253402d826a)) (q (w 0x9f441388430bb6 0x8a087c0c9026a 0x6e43d589f3061a 0x32409a827d1b86) (w 0x43c31e820b0a6a 0x1eac2c38438821f 0x2034421818b05ae 0x43c3af802d805a)))) (q (q (q (w 0xc245db8022821f 0x370c3d5884304e2 0x209c087802d0ebe 0xb6064813504fa) (w 0xc36a80450275 0x80c07a80ed0226 0xc040cb8c23069a 0x2f042c182c50226)) (q (w 0x161c011410f8226 0x53a087c10f026b 0x178469641ab8816 0x82e155867d1536) (w 0xcdc27785e10cf9 0x1bd40c88e0484e3 0xc28184ff04e2 0x26c4964271866e))) (q (q (w 0xd341a4829d0556 0x24341b4836d0e9a 0x940db87570006 0x64416282db05b2) (w 0x16cc13889090e42 0x43e08783370eae 0x1d4a138cdbf07e1 0x43c09a430d81b2)) (q (w 0x4d613c81c6821f 0x234213cc33507b9 0x2e043a943dd8a5e 0x13cc1ee8a8f07cb) (w 0x1bc3a788570d52 0x16cc18587030a6a 0x43c10183070046 0x43e18582030e06))))))) (q (q (q (q (q (q (w 0x137c01689950045 0x43c3a886550d4a 0x16cc321830b060e 0x45c01286b8821f) (w 0xb6416d8403107a 0xc48d83011926 0x43c62343dd858a 0x4240f38b18821f)) (q (w 0x6a21ccb59127a 0x61c4df44878246 0x16cc29185588b67 0x1d4c19e8a93005a) (w 0x176c4e5810f0e8a 0x93c01645b38ea6 0x16ce3a985b30d4a 0x16ac6008bd10059))) (q (q (w 0x1d14157875d0b66 0xd3412e45b3821e 0xc941814607869e 0x1d42192c00305fe) (w 0xd3c01645b38b66 0x19463018bdc8c17 0x213c1fc8bb715a9 0x8c29184df033a)) (q (w 0x8845bd865118ea 0x8861a386430d4a 0x203c0118bb709bd 0x1e743218b7b18ea) (w 0x43c2d9860b0442 0x203c0dc8a048ce3 0x137c3ce8337148e 0x1d2c16884168d03)))) (q (q (q (w 0x1ab661e8732882f 0x1fac40746d78336 0x2e4420b46d98fde 0x105e36c87331706) (w 0xc2450289e70dae 0x19c426f86810046 0x16cc087860b0442 0x2edc20b80228443)) (q (w 0x28144f3879d101e 0x105e26f86d709be 0xc24011822909bd 0x16cc3ce82af082e) (w 0x1f1a114c10f0442 0x105e31e8b3501fe 0x182e30184470ed9 0x31d2243c4871669))) (q (q (w 0x1bc32186970a02 0x14062d98229021e 0x8c29c88590f3d 0x88426f8a050a02) (w 0x6e45bd4501821e 0x8c19b8a930f3e 0x8c42c84df0612 0x88426f85010612)) (q (w 0x2b120dcc10f0b66 0xb6416d82a30092 0xd9c699891b05fe 0x199419b82c50006) (w 0x2dec3d1879f19f2 0x190c3528c750046 0x1a9463a802310b2 0x190c26f81b9005a))))) (q (q (q (q (w 0x16cc114810f0442 0x56c54082dc8373 0x6fe0df82c50006 0x190c2d8869704c1) (w 0x8866c683930aca 0x35f2114c24505a5 0x1e9433586970bda 0x16ac6c68b9d04fa)) (q (w 0x2cd2122c6430aca 0x1264130c487023a 0x48454c42d38d26 0x43c722874485bb) (w 0x58449a44878372 0x6e20b0c5db12fa 0x66c10e45018322 0xa3c1358d7e843b))) (q (q (w 0x6b404c8697019e 0x190c2b285ab1742 0xde2147c1b9021e 0x2641ca824d0c1e) (w 0x171c0cd85b11bfe 0xa3c126c06f0372 0x876243819b043a 0x190c34b843104dd)) (q (w 0x9be08785ab0aca 0x2b403f89590199 0x64419e824d0336 0x121c0dc821d04de) (w 0x87611483fe815b 0x1e0432a86a908ea 0x159429a810f0c86 0x440dc8ba10b56)))) (q (q (q (w 0x76467780228453 0x1a5c0ef424d836e 0x190c114824d03bf 0x1a42114c5ab021e) (w 0x77a126c6051aaa 0x263c2d5810f0c86 0x10041fe85ab0aca 0x77c4a3827c83bf)) (q (w 0x43c32181ad0452 0x2e842d58565090e 0x22d451241df8372 0xcdc0fe8da08453) (w 0x77c34b8023058a 0x77e2d584870c86 0x6b41da8397073d 0x2e840ef8009165e))) (q (q (w 0x43c32185650b56 0x5ea0efc4870372 0x1c1a0fec643035a 0x77c3cf8735067a) (w 0x2b60dc810f015a 0x77e22e83e70371 0xc1028a811ad9 0x77c056426f858a)) (q (w 0x77e34b8022815b 0x66c5c88b830355 0x2b406c81b88357 0x40e0818022815b) (w 0xcdc617428f976e 0x29b4354439782c2 0x201c1dc8c050c72 0x6e429a810f0c86)))))) (q (q (q (q (q (w 0x14bc20b439f815a 0x312c50286a910d6 0x6e429a810f0612 0x105e056812100de) (w 0xb2056c7d90159 0x8c19b80ad1626 0x1d4a056c501082e 0x6e42368b3d0172)) (q (w 0x2b43a2839f0e9a 0x17f440340ad821e 0xe7e05688248173 0xe7c5d082d316f5) (w 0x872169c06f0372 0x7f423a83990022 0x1a5c1108499048a 0x16ac2b2810f0c86))) (q (q (w 0xb4c41281b91742 0x7f6056875d015a 0x2dea10ecd5906d5 0x14d40fe839f0d52) (w 0xdc35e41b98372 0x43c3d481b90eba 0x19a42f240ad815a 0x399c00a410f8b62)) (q (w 0x15242a583610036 0x6e643988910a8e 0x24e20fec34f0439 0x7e402b83f10aa6) (w 0x15e1de805b00a6 0xb040fcc5f105dd 0x6e41de80570443 0x30140328c01005a)))) (q (q (q (w 0x6202bc0230b62 0x15c00d836109ee 0x15e01188731122 0xb0422d80b503f5) (w 0x27c1b0854703f2 0x161c056812b0036 0x30040168065180a 0xed42d8847707e2)) (q (w 0x27c0298220813f 0x15c23b83b507e2 0x3004016806510e6 0xdf202bc0230b62) (w 0x190c1148b45020a 0x27e24b86390b62 0x11f423b88151c49 0x13e41da800e816b))) (q (q (w 0x8a404f837d0572 0x18e424a8497016a 0x161c321800d00ae 0x60a02bc5b10046) (w 0x5ec34a86930d42 0x3c59086a90346 0xdf415c8129076a 0x30142c380ad0256)) (q (w 0x124c24a86390b62 0xfba04fc00d092e 0x103a094c3bd116a 0x4a404f417b801e) (w 0x190c2d88639093e 0x12ac00688aa813f 0x6e6006837a8253 0x265c01681430d45))))) (q (q (q (q (w 0x161c73c81090c86 0x1b044074143815a 0x30240a181f989be 0x136426d84dd0b2e) (w 0x6e41688019093a 0xef4094838d0726 0x190c1d083b50772 0x4a604f887309ce)) (q (w 0x50e27386c109bd 0x8860f18393101e 0x1acc3cd81250171 0x78c1c98587015a) (w 0x91619e87a88453 0x65c1b4819711d2 0x26fc3d18e0485a7 0x44c0cb8e68873f))) (q (q (w 0x65c610440f815a 0x236c3d44417815a 0x105c35c44758f3e 0x2b40cb8003073e) (w 0x1ae2207c40f08ea 0x20f473480031842 0x1b0c5b082551042 0xb4c2078327048a)) (q (w 0xe4c06884e7032e 0x2b4089858703c6 0xfc2110c2210452 0xb04029822992ca) (w 0x13c0be42d38c06 0x117412883f10346 0x5426c84dd0a86 0xb4169812b084e)))) (q (q (q (w 0x16c427380ad111a 0x10840418488881f 0x8a220bc3e907de 0x105c252840f00a2) (w 0x2234016801b05a6 0x27c43984e7015a 0x15c11085b10252 0x86452042298046)) (q (w 0x6c24286b30f36 0x16c46028587015a 0x2fe2169c8730c86 0x14426c82c104e2) (w 0x1c2c05c8aab0432 0xb4c08786b30f36 0x190c4398587015a 0x65c114410f8b62))) (q (q (w 0x4a404f80ad021e 0x27e01180570442 0x27c0a18485101d 0x1e7204fc0570046) (w 0x43e2c38819154a 0x43a094c3950dfd 0x2b2087c0ad0316 0x36fc2cf41439c02)) (q (w 0x12a42578639092a 0x2b40a186b28433 0x8866e780ac8287 0x8843cd8493116d) (w 0x3a41758da10286 0x190c32d85870432 0x8843cd41438b62 0x1a4c34a81828433)))))))) (q (q (q (q (q (q (q (w 0x8643598c19005a 0x68c2f88587015a 0x14c07480b90582 0xfc45a28051009e) (w 0x4ac0a1859d04a2 0x16c46028587015a 0xdfc15c404f821e 0x196c0948361009e)) (q (w 0x13e2c386430b62 0x4a402783bd0371 0x196c02b809f06c2 0x8c2c386430b62) (w 0x1e744b987ee809f 0xb44a98e7880a7 0x1144029832100f2 0xf1c1c0839d089e))) (q (q (w 0x18e424984af190a 0x29dc082877f0c6a 0x2b432183a10036 0x1a6202bc3610b0e) (w 0x65c4e286030a62 0xa4c0fd40798f32 0x27e301869b0b52 0x1e4359811318f1)) (q (w 0x203c54984de80f3 0x3c04f802d00f2 0x2cbc1cd83270ca6 0x164c25782f3190a) (w 0x122c31c84950926 0x4143bf86350c7a 0x161c056864314ee 0x3e1b0801b00ae)))) (q (q (q (w 0x1e7a02bc2d709bd 0x177c10440798ada 0x65c03c86b30226 0x161c056810f013f) (w 0x27c05640b98b56 0x18f45cc409f8b0e 0x338c3ff410f93c6 0x1ffa094c79d0fde)) (q (w 0x2b43ce87ef1c9a 0x3c4ed809f0b0e 0xb8c34886a88287 0x190c32d895f0952) (w 0xbac13e41838aca 0xffc35441a3895e 0x60c31e81a30732 0x257c0a185650bca))) (q (q (w 0x3c32180b90cb6 0x281468181a28173 0x14c42a8e788373 0xe842c380ad0702) (w 0x12540dc848b078a 0x14e00780b90786 0x12bc074809f0251 0x2b424a81b900a6)) (q (w 0x2e41e283c30b0e 0x60c2d04053801e 0x14c0a185650b56 0x190c00780b900be) (w 0x12a4175846a801f 0x340c0da84950482 0x159449f83c300be 0x28140d1800d06c2))))) (q (q (q (q (w 0x134c23540538b56 0x281425482eb05c6 0xaec39281fc813f 0x27c31e84a3125e) (w 0x378c2258557030e 0xebc2f28c15080e 0x22d4600802d00a6 0x24fc50281a30732)) (q (w 0xd8432185650b56 0x14e007800d0b0e 0xb204fc1131b11 0x14d405684df1886) (w 0x2e6011804f001e 0x3c1fe8861042d 0x9dc3de412980a6 0x12042128423057e))) (q (q (w 0x5417582e90c0a 0x129c6e384af10ba 0x161c32185551916 0x4a43528053001a) (w 0x148c00783610036 0xb9c3ef4143801e 0x29dc0828495095e 0x3c05c81290286)) (q (w 0x14e011804f00a6 0x29dc082877f1909 0x4a67278c3e8173 0x14d426f8bf10059) (w 0x914094414396d2 0x14c5b481430253 0x8c2c380ad001e 0xcf426f400f809e)))) (q (q (q (w 0xb427388f90a6a 0x14e29a84df0d4a 0x17c430182ef0059 0x1cd20a1c53509be) (w 0x11ec5cd8801013e 0x31c13480a8813f 0x27c71640a9819a 0x137c056802d0252)) (q (w 0xf0c0a18b7b0a6a 0x113402d817c8307 0x2dc191854f0c16 0xf0c0c187cf0ca2) (w 0x2de27381430c86 0x1a642bb863712d5 0x14d426f864310c2 0x6c082814312be))) (q (q (w 0x23aa0a1cb7b0b4e 0x4a404f855d030e 0x161c0568143005a 0x14845bd853509be) (w 0x13dc2c384e7016e 0x14c5bd85a709f2 0x27e00a8ae0805b 0x169c04f8a7b0059)) (q (w 0x13e427b805316f6 0x203c3608572805b 0x139c50280ad139a 0x8c027800f005a) (w 0x1e603c879c80a7 0x3c01680530d51 0x190c0118659009e 0x1fc406c87fa80a7)))))) (q (q (q (q (q (w 0x281402980b78fde 0x8c027800f005a 0x2dc23f81f880a7 0xb42738079015a) (w 0x15c05640798b0e 0x1254216898080af 0x764170824d07fe 0x172425640b78aca)) (q (w 0x6b405b857b0bb2 0x16ac2b2800d0c86 0xb445da40b79742 0x2dc60784930036) (w 0x15c5d086930d16 0x1aa454485870c86 0x1e45bd8499005a 0x1e744e6879880af))) (q (q (w 0x2b401684e700ae 0x91447c402d8b0e 0x14a03cc7a900af 0x8c027800f005a) (w 0xb600c809e801f 0x5ea027c935101d 0x2c344054053802a 0x2b446f800e813f)) (q (w 0x2b623e802c801f 0x19e205bc3371625 0x8a094c33f1952 0x19643a6830711be) (w 0x16f435286411bae 0x106c34f41439802 0x146c35286410d3a 0x60e183802282f7)))) (q (q (q (w 0x3c3f98a150ff9 0x1920d1c4fd0286 0x22bc1f841ad908e 0x18cc1b085990112) (w 0x225c2a485470192 0x1d7a0dac5bd060e 0xb20dcc09d135e 0xfc41c6844f0a2e)) (q (w 0x145c48b41f987e6 0x8c16281b903f2 0x50c0d685bd036a 0x1920d1c0650346) (w 0x3c3f981ad983e 0x1c720dac1430ffa 0x14d426f800f183e 0x17c2a98a948373))) (q (q (w 0x32411b8d6113da 0x27418585bd001e 0x50c0dc875f1ace 0x13dc6e341b9836a) (w 0x6d42de83f3122e 0x111426f41f98286 0x209c00788310a6a 0x6d40fc83810726)) (q (w 0x3f43eb41f98286 0x1e2c40641fb860e 0x3cc09981090226 0x64c06481fb0046) (w 0x26c044873f0e32 0x68c0fc8063012a 0x50e0a181b50372 0x64e24d81250989))))) (q (q (q (q (w 0x2d20d1cc5f0951 0xc7c5d383f3092e 0x307c51d41b58726 0x6e4007818b1626) (w 0x50e29a84df0286 0x30601688150181 0x7e63ce8c010f55 0xfda0fdc3490695)) (q (w 0x55c34b8d570012 0x16dc00784ab0c5e 0x227a0fec4730726 0x1d8c0fe80e91516) (w 0x120c4ee41fd8962 0x85e1ca8d568413 0x866007895d1131 0x3c320851500c1))) (q (q (w 0x176c2f08e1e80c3 0x8a66818ba28443 0x1f9c21083bb0175 0xe342498ae3094e) (w 0x32cc2f386f88177 0x3bc07b8c7112ce 0x237433e861f0cc6 0xb141a084590cf6)) (q (w 0x227c6e78744849b 0x10d44e3425181d2 0x9a61a0824d0cf6 0x1ea2138c7d90f55) (w 0x14c46ce427789e6 0xa4e31a84aa84fb 0xb7215cc5230f55 0x3a447242bf8766)))) (q (q (q (w 0xb4e573850e8583 0xf0216ec1a70f3d 0x11840cb8bab0f2a 0xcdc572892a85c3) (w 0x1eac727884885c7 0xba61c98e2685cf 0x176c3cf856519ad 0x15c3d542ef8bb2)) (q (w 0x1ea445684e710d6 0x31d202bc7e70926 0x14f43cc43078d4a 0x2ec27e84f30322) (w 0x100429a87e7181e 0x2ee3d48493084e 0x3c3cc8b1119e5 0x139c4d54321832e))) (q (q (w 0xff4190838d1746 0x124c213833d01d2 0xda42978e4e8643 0xc840118105106a) (w 0xcf405d8745032e 0x1ea43b18493084e 0x946128879a8177 0x140c37a8245073d)) (q (w 0x1e540cb8bab16c6 0x104405d879b0f46 0x6ac6ac43218f52 0x21f419e819106da) (w 0x193419087450647 0x1ea405d82510046 0xcdc27989aa8643 0x332c0bf89668697))))))) (q (q (q (q (q (q (w 0x1e843d187950a7e 0x13cc07780f7001e 0x104407484270916 0xc840c8879b0696) (w 0x227a05dc0bb0f52 0x5fe07487a90696 0x1e2c587852707f1 0x8a190c4930c8a)) (q (w 0xc840938b9f016e 0x26ac01140b7832e 0xa5460784e7173e 0xcf407487630a5e) (w 0x2ec3a280b70f56 0x94205bc7a902fe 0x1d1405b833d1366 0x2f205bc7a902fe))) (q (q (w 0x149410940bd8336 0x14b41fc4127880e 0x3c47b817f89b2 0x2dc45680bb0a6a) (w 0x17ac070849c8427 0x1e2c60788990e16 0x159c0bf86450ec6 0x22b41098c8f072a)) (q (w 0x2dc05d800f11ca 0x38616880228177 0x1e620bfc4e90a7d 0x1d143cf884503fa) (w 0x19ec07985db0c3e 0x3c3d089ab158e 0x2ec13b82450f36 0x1b3466541fd8f52)))) (q (q (q (w 0x3dc2ed85e10396 0x7f44d58b0b158e 0x1e6c3d18795159a 0x2ec13b8191048a) (w 0x193419141fd8f52 0xb842a142138046 0x6440fe82130e8a 0x2dc05d879b04ee)) (q (w 0x3cc5ab40b78f52 0x95c57241fd8316 0xccc073836d1256 0x84e0918c4881cf) (w 0x94611a82eb0471 0x8a13bc3090045 0xbc401142d185da 0xbb6179802285c3))) (q (q (w 0x41a178c2f50045 0x3e4011410785aa 0x3f607e802281f3 0x8a07fc0ff0045) (w 0xbac0114105820a 0xbce182802285d7 0x8a0e9c1d30045 0x75401142cf859e)) (q (w 0x7660ec802283ab 0xc3a0eec1dd0045 0xb540f242f585aa 0xc1616a872c83cb) (w 0x8a184ca130045 0x27bc011430f9432 0xc8e50b80228643 0x8a1bfca350045))))) (q (q (q (q (w 0x21cc01143998b4e 0xe7e5b680228737 0x8a1d7c4e10045 0x224c01143b39896) (w 0xf0e58f8022877b 0x8a051c0a30045 0x1e0401143c5991a 0xfde4558022878f)) (q (w 0x8a1fccccf0045 0x78401143ff8826 0x101e687802283c3 0x8a207c2d51bd1) (w 0x281c01144119582 0x6c60d880228827 0x8a1b0c3610045 0x22a401141e383c6))) (q (q (w 0x9b613680228837 0x8a212c2d50b95 0x25bc0114435927e 0x11364f280228897) (w 0x8a198c2d50661 0xdc01140ab8156 0x11ae58a8022806f 0x8a23acc850045)) (q (w 0x19dc011446588ca 0x90e16a824288fb 0x8a23fc6c30045 0x62401141418282) (w 0x115e22b80228313 0x8a242cc750045 0x43c01141ab8356 0x2e605c8022821f)))) (q (q (q (w 0x8a16ac2d505d1 0x94401142e9860e 0x29fc6d78c3e8047 0x9460c5834f11ea) (w 0x32fc18a8aa904b1 0x28e44bb8cc30c2e 0x96633084d513f2 0x14ea126c4f30499)) (q (w 0x173c126850304d2 0xd0400184f30cf6 0x9a65bb8752849b 0x1d7428f8a311bcd) (w 0x1d4c03082851466 0x1d6c32086a51aee 0x121e032883e860f 0x126604188f30fc5))) (q (q (w 0x1e942dd82d70f4d 0xe4c5fa85910c72 0x126e1428487060e 0x208c24fc33d02c1) (w 0x12b6243849b0947 0x134e33782cf0c7d 0x87226dc6c10e69 0xa4c34e8347030e)) (q (w 0x157432083cf0286 0x184016851f08ee 0x207210ec6a5050a 0x136c16e89190d82) (w 0x3c071821d0702 0x379c27383cf0286 0x1a94030802d0a3e 0xc1c24d84ad050a)))))) (q (q (q (q (q (w 0x11dc05640e3890e 0x10d431c8bf4815b 0xfa41f9805507ee 0x10c450f414383c6) (w 0x774082803f0956 0x2bca10ec1e30fc6 0xcb42a242dd8c92 0x319403486b8860f)) (q (w 0xfa62498a7080d3 0x224223bc1011379 0x12cc00c449b8926 0x41c43884c3002e) (w 0x124c3158bb9081e 0x17cc25e40178936 0x21c450d8014895b 0x5c1ba44b38776))) (q (q (w 0x35c43880190a26 0x4624d801106c2 0x2f542498bb90035 0x48c25940118022) (w 0x3ec03784a706f2 0x126c249812b199a 0x4624984a90022 0x13e427b84630031)) (q (w 0x327420240178022 0x6a00cc4a507d6 0x64255839517aa 0xb405685eb0a32) (w 0x13e427b8493001a 0x23d2008c0170022 0x89417e4017855a 0x1be12d8a4e8033)))) (q (q (q (w 0x69c54d80290d8d 0xb8206bc5db1496 0x146c59242258c62 0x660f7801884b7) (w 0x7bc3cd86a913a5 0x3c401867f11fe 0x1e6a17ec5b70a6a 0xbf444e8769137e)) (q (w 0x160217ec2c50322 0x53a1b0c5bb03aa 0x2384401437590de 0x1cc43cd8063001e) (w 0x2e00580910df6 0x110c1bcc7eb0e61 0xc2c08086d0880b 0xc04084887e8887))) (q (q (w 0x9dc3684463858a 0x200c0f784628937 0x126c221879b001e 0x1e6a005c00b0202) (w 0x2252221c8010e0a 0x200c60f880d113a 0x110c185822d001e 0x40c20244639012)) (q (w 0x200409581b9045a 0x78432d41b984ee 0xdbc081826d021e 0x2c3bb81b904ee) (w 0x2032087c80908c6 0x200c0f78b690dce 0x2840a641b9801e 0x2bac0fa847b1382))))) (q (q (q (q (w 0x67429188c3109e 0x22740308d7710de 0x2e0058777101a 0x2a050c4e7146d) (w 0x6e413b82c511fe 0x1e6c007880303de 0x202c60f880c8017 0x200c00586a50373)) (q (w 0x2e404810f001e 0x2c18586570371 0x20240078803021e 0x2c04f87fe8017) (w 0x1fb40d58378813f 0x27442dc88010206 0x43e404830b0ed2 0x20020dcc49713c5))) (q (q (w 0x20244e885b9072e 0x43e0878337058a 0x43a0f0c1fb1849 0x202c404809f113a) (w 0x43e4fa8730813f 0x202c04f879b0336 0x9b604f8442845b 0x1ffc17e858f0fd9)) (q (w 0x9b440583370016 0xb0c4dd400b9012 0x9dc116832113fe 0x200c3cd81ef0016) (w 0x9b604f8809001e 0x53c23e807f021d 0x8b4136886f02a6 0x20243cd800b04ee)))) (q (q (q (w 0x246a005c80b013e 0x19d204fc283050e 0x116433e86650bb6 0x11ec054410f8cf6) (w 0xbd40a8422d87fa 0x5cc17a815484db 0x9d401f42c384da 0x1a8a0edc1db0afe)) (q (w 0x2d9c27d42758586 0xbe424a86a707fa 0xedc22789c104ea 0xfac1f985b708a2) (w 0x11cc0ab8e1b0726 0x9d6006862f0c6a 0x76c13a85ef080d 0xff41db89c106f6))) (q (q (w 0x340ab83eb0c72 0xa320edc39308e6 0x1e74122853f0a06 0x28ec4df42758f36) (w 0x61c0db827512a2 0x10b40a680370afe 0xebc081845709ce 0x14c70d86390006)) (q (w 0x76c1e6805d092a 0xfac1f985ad0926 0x11cc00681570726 0x16dc250826c851b) (w 0x16b424983cd00ba 0x55c1c983eb07e6 0x11cc0ed828d001a 0x30e417c41db9c36))))))))) (q (q (q (q (q (q (q (q (w 0x13ea0edc28d03b6 0x76c05a826d8842 0xa362398495001a 0xb6c3d7862503d5) (w 0x204440983410dca 0xbf61a582c38f3a 0x20dc3d48d75105d 0x3a42d6804105fa)) (q (w 0x333417c82d506fa 0x76c05a8003051a 0xa362398495001a 0xfbc211844700a5) (w 0x18e41c985bb110e 0x11cc0068157092a 0xeba0abc28d03b6 0x76c05a815704da))) (q (q (w 0x2d6239800d092a 0x55e1a58b890e79 0x139c0ab82c31031 0x29d401641578082) (w 0xe4c18f84f9102a 0x11cc00d8087174e 0xca0edc0b5054a 0x2312146c3eb00b2)) (q (w 0x9b426c84dd023e 0xc0ab819b051a 0x30d20abc08701d2 0x30c11c428d8b5a) (w 0x51c0be40c382a6 0x122426c84dd0186 0x9b402e805f00b2 0x386c1f78a890842)))) (q (q (q (w 0x2fd418481570b76 0x6c0ed8087051a 0x2d45d382a508e6 0x125402940b58726) (w 0xcdc2664053892e 0x51e0c5875a8187 0x44c0994157816a 0x18c0ab895a8267)) (q (w 0x11fa146c0b50eb6 0x7541598af71492 0x55c3d38ab5012a 0x4f40b481948587) (w 0x2b6c23f41699352 0x20c3f18739055e 0xb0c0b4873b011e 0x2d43ad806302ae))) (q (q (w 0x3a40994083851a 0x18c0ab80b50eb6 0x20c40b80111012 0x15fc2ec8a28811f) (w 0x126439d82b11486 0x16ec1f1882d0f4e 0x210431c87a50b5a 0x23c33980e317ea)) (q (w 0x2b405a875b0726 0x20e0418817063e 0xe4c041828d03c5 0x23e07586ba8107) (w 0x323c1e180fd0035 0x2a341db821c82d3 0xe4c18f80ad07d6 0x67c45d41958106))))) (q (q (q (q (w 0x1cec1a3834f1082 0xabc099807106d6 0x3a43d3805d00b2 0xbe405c85bb06fa) (w 0x20240a183eb174e 0x44056819503c6 0x1d6c1c9800d063e 0x1660418157016a)) (q (w 0xe4c253848b10a9 0x2d43ad81791012 0x244441f405d8742 0x55c2dd87a7055e) (w 0x205c1f3883e80e3 0xe4c03883ed08ba 0x16602e80590106 0x2d43ad859b107d))) (q (q (w 0x10b4490405d855e 0x1743d385bb06c2 0x166041839300b2 0x8c08281850fc5) (w 0x2f8c13582ed08fe 0x242c31d842d0bde 0xe4c2dd81d506c2 0x2d418940238106)) (q (w 0x1d6a011c02300b2 0x202405a80e91b9e 0x270a02cc02302f2 0x295c0868cfb14c6) (w 0x23c6a2405d9a6e 0x295c6108d3700ba 0x2d43ad87e100bb 0x5e440481571066)))) (q (q (q (w 0x242a038c7a70046 0x164655807103aa 0x20fa02cc0230726 0x6d42dd87a705ae) (w 0x340118059102e 0x8e04180b50eb6 0x19f433d860d13e1 0x1e5413a87a880b3)) (q (w 0x1ea4279879d0322 0xbd408140718a6a 0x15c64e89a510ea 0x19340ce851d0242) (w 0x4ec13d84c680af 0x2a6c58d859b1562 0x3ac25484e70316 0x15c3a287950f46))) (q (q (w 0x3a43d480110f32 0x1d140848d450926 0x11745eb408380ae 0xe041eb83d51306) (w 0x1e2047c799094e 0x130c1d0808f09ce 0x4402b87450926 0x147404188810f56)) (q (w 0x19ec331820a80af 0x1e8c122859b00f3 0xca041c7a90f2a 0x148405985570672) (w 0xce074847b033e 0x40403f80af0151 0xcc3a289c10342 0xce23d83fd0ec6)))))) (q (q (q (q (q (w 0x12e42f485e71165 0x19f41b3879f0cc6 0x9143b7867b16ba 0x10cc29a87950f46) (w 0x42402b879b0f52 0xcc25784e7053a 0x31c0668db3006a 0xcc23d814d045a)) (q (w 0x1e41b340338342 0x2b2c2738347048a 0xcc0458b6f1b2a 0x1ea421987950f46) (w 0x20a019c0b30342 0x1d140cf8d9509ce 0x1ea2019c4330066 0xce0198727187a))) (q (q (w 0x12a201acbff13b9 0x2754142807980a6 0xd469387448107 0x3a44ea81870a46) (w 0x1e6c3d480330106 0x148c2ab403580ae 0xd601989d5006a 0xbbc27e8a150f41)) (q (w 0x1eac35389770aaa 0xcf44ea864d006a 0x1ea410487a90066 0xe8c0108cba806b) (w 0x129c1c083d507b6 0xb24393848100a6 0xb6c61e84f509da 0x40c02089ab05be)))) (q (q (q (w 0x1e8c074833d0fce 0x10622e89d50f2a 0x14e257841f00f1 0x14a020c9d50082) (w 0x275402087451c7e 0xd43cc87a90066 0x1a9a020c0570f36 0x6842af85570a46)) (q (w 0x10401989d50c9a 0x14e3d48c3d0e4e 0x4444c38dab0571 0x1e543d184fd18e6) (w 0x14c3a28bd70316 0x1041228c3d0e4e 0xcc4ea80350f32 0xce02b879b0f52))) (q (q (w 0xcc3ce84b100e1 0x18c4c683d6806b 0x9c2020c14d0742 0x1e74279824511f2) (w 0xd601a879b0066 0x150c1e0843718fd 0x14e279867b0cc6 0xd43a28197048a)) (q (w 0x1ea4019879d0f2a 0x5ec0b982188067 0x7e428d86a51102 0x2ec3ce80110f56) (w 0x1ea201ac0330f4e 0x914273803511f2 0xcc3d38763052a 0x1e9c05d879d0a3a))))) (q (q (q (q (w 0xd4472b40358066 0x2d6c3428ca30a16 0xd43cd879511fa 0x3c3d085f30cc2) (w 0xd612280330f4e 0x156402bc19f13b9 0x1e9c01a87ab0d4a 0x11ec4ee40718066)) (q (w 0x1c44ea80570aba 0x1e9c01a87ab0d4a 0xcc3d380650066 0xcc05b87a6806b) (w 0xb9a01ac0350f3a 0x148c3d4803509fa 0x1e9c05b879d006a 0x1c3c58340338066))) (q (q (w 0xb6412f8616806b 0x94202bc3330556 0x2762038c18b130e 0x1244334079801e) (w 0x188422c40499236 0xc03486de8107 0x5dc530807080d3 0x3872038c34f0316)) (q (w 0x23e162800501a6 0x1e3c17d848f190d 0xd2403440a98006 0x66c06240af869a) (w 0x2d6c1a88ca6816f 0x17cc6688a1509aa 0x19ea05dc66112ae 0x356c2d240c59312)))) (q (q (q (w 0x11c420440c78b42 0x34e11d8032819b 0xb82086c1d50065 0x1f8a088c0f901c2) (w 0xca091c11d0246 0xbc00d41339aca 0x203a017cb9702aa 0x13d436e4157816a)) (q (w 0x188c33d84b709da 0x27a42c585f50c3a 0xca0bdc1ef074e 0x4744d34085810a) (w 0x31446e411d801e 0x6161a08c96818b 0x6a0cac2370065 0x4d448d41b58eea))) (q (q (w 0x14b42938cb8826b 0x7f413d879683ab 0x4dc1b6804306d2 0x4de0798335027a) (w 0x7e60c8818b0ea1 0x139c1af8b7d1439 0x61c22e855b12fe 0x206c00887fc83fb)) (q (w 0x1494295802c8413 0x5fe573817e8417 0x1820c0c51b0301 0x14740ea40618d4a) (w 0x8660078cf283ab 0x10ba10ec5cf0849 0x173c11142378c92 0x5060a281408447))))))) (q (q (q (q (q (q (w 0x3652093c649024d 0x34130423b833e 0x9462e6825c848b 0x36a12ec00f15ad) (w 0x3421a40db81ba 0x9861b88b0281bb 0x1bda138c5cd0c0d 0x191c0634275801e)) (q (w 0xa36317832a818f 0xca158c00317b5 0xb0e32e82b98616 0xca15bc2b70065) (w 0x16f401942c98b72 0xb9e2d7803285ab 0xca177c5bb0065 0xad401942f98b6a))) (q (q (w 0x25e04b8032856b 0xca04dc09b0065 0x244019409d813a 0x23604680328123) (w 0xca040c0810065 0x74c01940898112 0x8be117803283a7 0xca0fbc1f70065)) (q (w 0x25401941d783ae 0x89e1138032812b 0xca179c2f30065 0x8cc01941838306) (w 0x8c611880328467 0xca11cc2390065 0x80c15d4033846a 0xaee10185c4846b)))) (q (q (q (w 0x170217ec2030b85 0x80c17a430b8406 0xbd6086857c8407 0xfba189c2b90cb5) (w 0xcdc4d54321813a 0xadc04680ce8657 0x35bc09b40a5814a 0x9d2067c0f3066a)) (q (w 0x20a2079c3590c0a 0x27209bc833001e 0x9d60a7814d0406 0xdda004c009042d) (w 0x13e451942178122 0x13dc016433989ee 0xd661998d2e86a3 0x1d2a1b0c2a91971))) (q (q (w 0x102a1b7c3c303c6 0x18f41844371823e 0xde616a865a86ef 0x3bc137437b8572) (w 0x9be46e8b5301ee 0xcd440987d90ffe 0x6ac356437d858a 0xe5e13b85730206)) (q (w 0x17c431289131541 0xebe0f789e914de 0xc4e16486410625 0x27f407488cb0205) (w 0x40c0b043b782c2 0x237407481608783 0x15940eb899c879b 0x9b41f543db85ce))))) (q (q (q (q (w 0xaa465c838d094e 0x1272154c3e90926 0x38457183b90ace 0xf1444783f702d2) (w 0x1dec1cd82a90776 0xd82154c4930c92 0xd861f4838d07be 0x1461dd80511321)) (q (w 0x1924154836106de 0xb540c1865a8553 0x50c316843e86c3 0xdbe1c985b713c2) (w 0xe6e4638add0b09 0x7421efc39d061d 0x4341e342838506 0x3fc0e982f087c7))) (q (q (w 0xf8e16483e287cf 0x5821f6c4931715 0xcf41e04405866e 0xf0615c8573080a) (w 0xf02202c7131035 0x158c3f784051b76 0x6a1e0c00f1022 0x5444f18085092e)) (q (w 0xae440783c1042e 0x66c5118732842f 0x12ac1ce8c99029e 0xb2440d865b0c5e) (w 0x235407482170626 0x1fbc15c800f1022 0x40c1f182168783 0xa2c0ca42178782)))) (q (q (q (w 0x105436e428b81a6 0x3c25880088783 0xf8e10b82d5013a 0x3a416a88d5078d) (w 0x654145805b02a2 0xb5404e82b9001e 0x102605a8216880b 0x102e0818c9902a1)) (q (w 0x80408f8c3902a1 0x79412082650472 0xae400784090816 0xf8c20282d5013a) (w 0xc7439941e5842e 0x2ccc1a781530336 0x190440d81ef069e 0x79400788110cb6))) (q (q (w 0x5cc23586a282a7 0x32641cf80ff02ea 0x277c2c481b70be2 0x190440c8bb70bb6) (w 0x7940f78a531036 0x20442db880f0ac6 0x206207fc153001e 0x203c07f8151051e)) (q (w 0x3fe0f281530b6e 0x249407c80e10779 0xab464c81570ad2 0x26404987330036) (w 0x3c40880ff010e 0x2edc40c408783ca 0x21c13b80b5101e 0xdf440c408783ca)))))) (q (q (q (q (q (w 0x1cca049c1e5072e 0x53c0c3819b002e 0x5c0848dd8802f 0x1fbc0f282770206) (w 0x206c0078811010e 0x309c40840178126 0x24c40d8017001e 0xec40c401783ca)) (q (w 0xbcc04b814a810f 0x2ab414f87330212 0xda41b38187031e 0x40c40c834d067a) (w 0x2d3c09a8b068127 0x81402483670e1e 0xcdc04cc34d058a 0x206440987cd0126))) (q (q (w 0xa4013889a8127 0x12ec21d84b8804f 0x2d45db880e81f3 0x44400d40ff8fde) (w 0x4d60428091044e 0x1eba054c2f70151 0x1bac1c5871502c6 0x24c40987cd0dc2)) (q (w 0x3fc19b89bf1146 0xd240a5c8190bc2 0x54e0de881910b2 0x26fc0a981630185) (w 0x3312061c819066e 0x2b1c33d8e770262 0x52a0a9c33716ba 0xb8c16382df0d92)))) (q (q (q (w 0xabc07f81530186 0x206419b80930f9a 0x3fe67788188187 0x1b2c0fd80490069) (w 0xb1454580250396 0xcdc40987cd04ae 0xd606180ff1032 0x2a2c0128163021d)) (q (w 0xcdc0498813058a 0xd44a580c301fe 0xf410040359032 0xb9c09a87330462) (w 0x99c139857b187a 0xbcc17883230482 0x4d4119403d821a 0x1a6c14882970462))) (q (q (w 0x134c01e835704a6 0x11d4112846b0646 0x206c3bd810d05e6 0x5c3558819010e) (w 0xf640780350206 0x1d2c2f1801d015d 0x13f424b86171a22 0x340412e8bb50be2)) (q (w 0x5ec1b388110c8e 0xb3c11a80b7067a 0x204c3e6824b0cde 0xdcc39982af0d56) (w 0x206401a80b50fde 0xd5c4078017007a 0x24e043881b0ef6 0x2be0ee834505d9))))) (q (q (q (q (w 0x1a6c42286051021 0xc2431786350916 0x9f427e85291a06 0xd5c0cd86ab0536) (w 0x1ccc043881b0ef6 0xd405a87ef06e6 0x2de4078017007a 0x32641ce8377015d)) (q (w 0x1dec0498253016e 0x24e40780350206 0x115454b8d030895 0xd1c34e869b0fba) (w 0x18dc31d833d06ce 0x203c04982af0c62 0x206c3558035007a 0x2be00b8819010e))) (q (q (w 0x101c6818c9904f9 0x191c2b287dd0afe 0xd9c1a3817b1022 0x2bc176832704e6) (w 0x24c0ec8aa5030e 0x2d43f783730e66 0xd4081803d055e 0x206c40987cd101e)) (q (w 0x5c3558819010e 0x206419e8819076e 0x140768796802f 0x146c3b98170800b) (w 0x378441740358c92 0x12a42138350807b 0x26dc3aa409387ee 0x193c3a640af905e)))) (q (q (q (w 0x148401640b78eaa 0x13dc05640c38b7e 0x6a076c55d0ab2 0x360a07fc0850122) (w 0x5c3ff414b8d72 0x55e6c783fa82a7 0x52e0018a610295 0x18d461b8b5f0981)) (q (w 0x58e324869d0d3e 0x10320b8c4d1048d 0x229437a83490eca 0x5c6162840302e2) (w 0x9fa0bdc06f1079 0x20f40e5c1e1148a 0x17d42e941d98692 0x2f641b385e3050e))) (q (q (w 0x39820f2c2b3019a 0xcbc42586dd1a22 0x43c35a872303ca 0x178c6a741e5804a) (w 0x80623880cd0442 0x2934010801f1135 0x42413f401f804e 0x8160c88e0c804f)) (q (w 0x38cc11e834d1959 0x62c08985d5042f 0x65402f828a844f 0x6560a9875080bf) (w 0x8ce0f080491965 0xc00f846d1aa1 0x11842818540846b 0x6441028d371c2e)))))))) (q (q (q (q (q (q (w 0x1b4c6348966840b 0x187c4b881d08473 0x18444fe83dd1a0e 0x78411ec3370bb6) (w 0x1442120c2c5120e 0x91e220860109ae 0xeba125ca511c65 0x131426186350742)) (q (w 0x33dc08482658c92 0xf6421e8c4e84e7 0x26e2143c07708be 0x12e20adc2c502b6) (w 0x24dc6a9867d0782 0x255c2f1861f0cc6 0x1a1a145c2af0676 0x4c4169428f85f6))) (q (q (w 0x1ac3648c588523 0xd7c03b8a5a80d7 0x2ebc09882910762 0x7bc0f68c651a22) (w 0x1bf43788349055e 0x4c6089828b107a 0x324c10689930d71 0x44c145883d0262)) (q (w 0x1ac19282af00d6 0x4c608982af0516 0xac20e7c1fb039d 0x1c82021c043025e) (w 0x237c3a840d581aa 0xf4c4b182dc825f 0x1ae470842918742 0x163417d8e32852f)))) (q (q (q (w 0xa7e32686aa8537 0x236040808d0035 0x1f643ae81f906b5 0x20f400286b8855b) (w 0x17c465b805706ba 0x52c62983470d3e 0x65c48684fd058a 0xe942b18e1e800b)) (q (w 0x20f434686e91726 0x17c430a8d2b083a 0x133c33f83470d3e 0xa5c5a4405789fa) (w 0x1b4033819714c2 0x10ec3748e1e8297 0x1854346883d0bb6 0x197c2f88bad12ae))) (q (q (w 0x15c34e869f105e 0x13f458b814b068e 0x2734236890d099e 0x124c32484b10cfe) (w 0x65c543829f0006 0x28f40bf4057855a 0x255c370892914aa 0xd1c1a4869d0cbe)) (q (w 0x19fc46c8a870c92 0x36c20a5c7fb18a6 0x1d340cb814b147a 0x1f6414f800300ae) (w 0x2c5c036824a80af 0xa6a036c7ef1026 0x255c36d806d0522 0x1a7434f865f0be2))))) (q (q (q (q (w 0x124c32483470692 0x5dc62988130a5e 0x1fbc00188111032 0x1d4414f88191636) (w 0x1f640fc80570fb2 0x3a4545844c80af 0x192460582990526 0x1b63ae852f0926)) (q (w 0x223c00d808907d5 0xf0c25381e304da 0xb41c6800d0926 0xe3446f806c8297) (w 0x19343558237005a 0x1aac11b814b07d2 0x19343ec805707d2 0x14e19e805280af))) (q (q (w 0xd1c550865f0189 0x424249833710ce 0x192456784511102 0x1b624980351602) (w 0x1d541ea833d00b1 0x139c23287d90e9a 0x113447283810952 0xe8403684930ee6)) (q (w 0x1b63248057159e 0x38ec428414b91be 0x5fe001882f106e 0xe7439a819f1b69) (w 0x69c0f1c1250036 0xf5c5d4806702fe 0x139c47283810212 0x78a033c4930952)))) (q (q (q (w 0x1fcc3fd8445187a 0xfdc472838100ce 0xe8403984470296 0xd43b98acf07fa) (w 0x124c32480571102 0x13a033c00d00da 0xb8419381b7021a 0x13e07e80e10836)) (q (w 0x341d083f70ef1 0x1d54279804a80db 0x19c00880568097 0xc025875c80af) (w 0x14e0c880528097 0xc3ae80678ea2 0x65c0bb800480e7 0x1934002c6ab003e))) (q (q (w 0x168c0f0401f9ca6 0x3d4073814b84ba 0xcdc5458197068e 0x7c3fd8cef128a) (w 0x15c55580730006 0x219a00fc7d91ca6 0x52a073c941025a 0x1ef412a80e7068e)) (q (w 0xcdc54580f501e6 0x394c00f881919de 0x15c32487d900e6 0x7e006864d0d56) (w 0x340c56484490af9 0xc145da407385ce 0x1924039866d09ca 0x1d4a039c5650926)))))) (q (q (q (q (q (w 0xce419b8073079a 0x15c249846f0eba 0x7e46f87d9003e 0x119400187d900cd) (w 0xa8c1234067803e 0x2434236861b0c2a 0x6a039c197139a 0xc44092838107f2)) (q (w 0x1074036868d0996 0x243403984e7099e 0x160c33f84b1139a 0x19242498c17003e) (w 0x65c02b8aab150e 0x1b402987fa80db 0x38ca036c0571556 0x5dc62980738216))) (q (q (w 0xc03687ef1026 0x4ac0fc80571556 0x11bc049406780ce 0x124c3248773159e) (w 0x7c033806d801a 0x1274571401f80ae 0x19e053898680af 0x143fd409382ee)) (q (w 0x2a1c001864d0eba 0x26dc3a840058fb2 0x1f6413980ae814f 0x2aac00240af803e) (w 0x163ec812f015e 0x14053801f0c32 0x1b8c55740058fb2 0x2be0028464814f)))) (q (q (q (w 0x124c324846d0435 0x1fec0578197003e 0x5a42ba8464815f 0x192425880af1816) (w 0xe4002801f0926 0x3842b38056815f 0x223c0b483f7078a 0x2aac1e18c0b0982)) (q (w 0x15e00684930c92 0x7b40fc806715dd 0x1f3440982af119e 0x7c00280570fde) (w 0x1605787d90ea2 0x7ec0de8207014d 0xe8410e8bb719de 0x25544518649159e))) (q (q (w 0x22040848b0110ce 0xb0409c4057803e 0x15c4b980770702 0xe844408109003e) (w 0x6a02bc649159e 0x1cdc03e81a11b66 0xf5c03a815d0eaa 0x111c22988810212)) (q (w 0xe84472838112e6 0x13dc213802d08de 0x1dcc02b83f70952 0x142498649159e) (w 0x1fca02bc00d003e 0x12a43c1846f02ba 0x1d343fd89b707ee 0x4400f80570fb2))))) (q (q (q (q (w 0x220408484930ee6 0x143248acf0742 0x40400d4005801a 0x162978004803f) (w 0x15e2498103084d 0x19e2e785cd1cfd 0x1d61aa809f0d11 0x1f6016856701b5)) (q (w 0x29e2738c391159 0x87a057c2e70af5 0x2a2c1a482ab004a 0x25141b68b4f1266) (w 0xde206dc2c5066e 0x36441cd40e78e06 0x120401640f3869e 0xe3403e40f588f6))) (q (q (w 0x41c1f68b0f02f2 0x22b45dc8331081e 0x191400784931746 0x41e46f875a80fb) (w 0x2102085c0f31059 0xf6c00d412d8fb2 0x4be249864b182e 0x8a209cc64b182d)) (q (w 0xa520a5c5130a32 0x326c1444179801a 0x1fe20bfc3550502 0x11a445241a1939a) (w 0x6f63c2802c834f 0x94a0f0c54d07e5 0x341e241e3801a 0x7ee00688d083db)))) (q (q (w 0x20d20acc00d02b1 0x341bf4207801a 0x50e00681428437 0x41a006c00d06dd) (w 0x42e08588410fb2 0x4b40c8842b107d 0x41a096c817020e 0x4b4085864b12d2)) (w 0x217 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,17114521721),(3,212945636320730506980732485636),(4,8560325195776761331845),(5,117658012811350),(6,1121522214787022900),(7,2040039),(8,15101255881),(9,127008694263961),(10,119860593524871),(11,123155570753623),(12,56629546958889),(13,9798992004),(15,84122639941766),(17,1117018615159128116),(19,3062906324572005821166662866583556),(21,8388812817),(22,14631420108),(23,6789145001034830217362),(25,8560081975006121230376),(26,77077507516134644034158792),(27,10268672052),(28,1024097),(29,1040509),(30,8486060768093842776089),(32,64987105329087717628346441),(33,3172943575015552524292),(36,4161183751),(37,8486186874379625103384),(39,67706634962336230041616424),(40,1108003719323132039),(41,8389402690),(43,118211258556468),(44,4612149939771978334268),(46,32040113279987426999402521),(47,70126183936239890450153512),(48,140204444491995),(50,16711950460),(51,1040491),(52,2150116174764008209491517925113860),(53,391839558611968005),(54,9408879932815751962676),(55,55531914272813),(56,572015431691812889),(57,32039227741685301045829638),(58,69825297031215),(60,1121520016971981000),(61,21761550277852453192908804),(62,1121517267923959861),(64,79723788034088),(65,563017579560869933),(66,84121834545192),(67,15033426016),(68,110510113611816),(70,80274080735272),(71,32040297594293682069217299),(72,84121834528808),(73,1823997985688911897),(74,110510113595432),(75,84122371432488),(76,3911101593081916858415),(77,110510650499112),(78,110511187370024),(79,7449518127),(80,1153045206041075745),(81,120960708714548),(82,7674624745369370665000),(83,14429167669),(84,262474421378417961215692431364),(85,123709756219444),(86,123709689569481),(87,8707903660214080274472),(88,8523694177),(90,15369576601),(91,69520614010078283704901656),(92,120958628175924),(93,4686036002956676620354),(94,689133216293068933),(95,8523841633),(96,70125999554378543873982599),(97,1153045214631919776),(98,945824649412313141),(99,631419546256495281921452195974),(100,17047003262),(101,68722496839697),(102,7248355345),(103,477417847942021145),(105,8560118009300698333224),(106,77380661308234286330216464),(107,309517050082221519043347972136),(108,8389435489),(109,309517050156031021033374089241),(110,8560320698770512724020),(111,262463237744553761984097722374),(112,12013690932),(113,9408852898019150037112),(114,14161494171),(115,9187586544724930265112),(118,1153045214564786336),(121,118206023655477),(122,123709689569425),(124,47834259382294),(126,10000425012),(127,84122438541352),(129,10268876852),(130,10000310324),(131,136349643374645),(133,136353871233077),(134,125905154768936),(135,20771337597356400662571190830609244164),(136,828752501658509364),(140,108311089848390),(142,1121514518138265747),(145,9150553418602596302968),(147,1148544363515273416),(148,563017027187785773),(151,8523427208428700975144),(152,311998672742920923460126711833),(153,1121531562514907176),(154,8597011484801921089576),(155,8053940326),(156,1040453574143393927),(159,125908510998661),(160,689133765310586932),(161,8560320688878599569460),(163,136349643374625),(165,1031448024693047511),(169,123159664861280),(171,32039854985043497655418929),(172,1040457422702567571),(173,3911007010341641289734),(174,56629546786838),(176,81372249890876),(177,77380661330763833568460990),(178,6241558561),(180,1031442525657808948),(181,68727664648261),(182,6510067772),(183,1153061707440586897),(184,17614319710184462237963221587445792774),(187,40134322102279),(188,136904097628375),(189,14905446648649733365809),(191,572017631184699439),(192,1148541615004549206),(193,136901613223976),(194,68726725287989),(196,81922609872948),(201,135254830145683),(202,123159664394264),(204,9076811512392852275335),(208,9150485846462619680793),(209,120960372940853),(210,144296340689158281091032394228289358675972),(211,2150175605558518093897895155974188),(212,69823015378970),(213,828746454008995892),(214,136904298192999),(215,8523849788),(216,8412661163494734856244),(217,123709488152729),(218,8523364146484884848772),(220,1026930676136566916),(222,1108003719659225238),(223,477437091677380649),(226,486444291670253573),(227,2150187988283678258524364005031976),(228,10773132750418941878276),(229,4516045199541174904832100624824719644232400900),(230,10773348927599102173188),(231,32040223852357781819793412),(232,262474118076930293647676858374),(233,90718635196456),(234,122609976574048),(235,125905155432488),(236,17614360195766439160911289001315549188),(237,125909182521497),(238,125905155432500),(239,1121531562715979828),(240,77682044212921551390539912),(241,12483674284),(242,424670587348652596069241071663923966787250691693848974122013300006918),(245,56631425884201),(246,990907380098187316),(249,56630687506439),(250,123708950913159),(251,127004801294376),(252,15033630753),(253,127008492937348),(254,77379554490038381133307937),(255,172881056492390894614820572913055528173572),(256,4612163440124761726993),(257,136351857418281),(258,58280626544706),(259,1121518367435563140),(260,1144032511308595272),(261,140202699579596),(264,463926290983280672),(265,1040449724912705671),(266,48362678154831957504335881),(267,3911006998795695341574),(268,1121518367436030152),(269,990876039654703156),(270,8389484597),(272,11954053169645963780166),(273,4575346525265165926444),(274,1112490274037334068),(275,477438191189114905),(277,8523161625),(278,68009715026025071334457476),(279,128105520898088),(280,6789194543930004275240),(281,144296340263212822622718607234413545799684),(282,252569087158806578371603087366),(284,119989651124392436487471108),(285,123709823770769),(286,309517050119155558829336674344),(287,1806001728584532012),(288,20771337622123362066509587348862599172),(289,74959304463343812181368885),(290,1040453574142926980),(292,68726859538473),(294,563003285574164520),(295,8523849829),(296,38085258954455229361668140),(300,4686036005156035575874),(301,9445881507353758130336),(304,32039854985043498058162180),(306,9408839394916714733609),(308,8412399913478956482584),(311,37782842964546944621756457),(312,4095636594410694066220),(314,74960817127884703157878837),(315,136901614051380),(316,8523620405),(318,9408771827179080302737),(319,2150190453584585937943940529537028),(321,274854729018971232707811794950),(322,123708817088660),(323,43435608580121),(325,2555893127110008204985358291902486),(326,9408911450314413629510),(327,119989097627492984295858199),(336,9408956492909435781240),(338,115462211051653),(339,68724845813801),(340,9408848402119391969332),(346,97318524297256),(347,97318390079528),(348,136901614051368),(349,1117020816129196073),(350,262472306053458114634521845826),(351,118211393167513),(353,1153058409375014952),(356,136904835899432),(359,12550823988),(360,846777896962129972),(362,136904835670056),(363,8388943897),(368,828760198978109492),(370,4685936917166730846270),(371,128108608659496),(372,9408961009154117541940),(373,101715899752500),(375,128108474212392),(376,846777896022474804),(377,101715093651496),(378,8560320698773867495464),(380,128108608430120),(382,1049465172316979241),(387,1842040974185308206),(388,115461875507252),(389,1117020816129425449),(390,1026904286313586712),(391,118210654576692),(393,1148554809546317864),(395,4094124054),(396,1040449725516685447),(397,1148555906038005812),(399,125909182669001),(400,8560194582591139160104),(405,68725651185684),(407,31133049948873631759269904),(417,614089594595439601950572183685),(421,68725986730004),(428,4161183789),(429,68725986893856),(432,1121531560634777640),(434,1108003719121936531),(440,10268893316),(441,1117018606568546321),(442,6789122479188066992214),(444,1121531560635858984),(445,1121531560635605032),(450,67625804152854),(452,1459208065542299652),(455,905324690909896839),(456,2576175537620391169643820341477422),(460,125357748543540),(461,968356391780409406),(469,56631627538511),(470,68722496970784),(472,12027736546106405347334),(473,1153058408234164276),(475,84121028960316),(478,564561413225772584451523641396),(481,118210989957172),(483,1121523861571182644),(484,47833453936662),(485,1035945575462789254),(486,68726255222837),(493,127008962027560),(495,1031442522436575284),(496,75318694191126),(498,8412399913480567037976),(499,6936804518167793008680),(506,1576329145255452749),(511,1112492474402897972),(513,55528894382125),(515,1062975421308510260),(520,1121523864993734708),(521,846777896962039860),(523,574471886228703599404045074567),(531,14094540948),(533,8523849760),(536,1941645),(540,70126220933327874010636341),(543,1044961022799651012),(546,68726389776452),(555,1013422629590343732),(556,563000534513369133),(562,8321925144),(567,1040455223410835663),(570,950360687451996212),(571,125908846583941),(572,8781650092015966797969),(575,103365100068916),(578,1153058410314539060),(579,15100510328),(584,1801492083522560018),(590,9076816019291618295955),(591,9933135973),(593,1117018061846585464),(598,8523669526),(602,69826371182679),(606,8523726870),(607,549711270910478344856752283790),(609,122060220711062),(612,140202162593927),(623,16711123040),(625,121504424362037),(648,12913288357382778961998),(665,1153045213423935648),(691,15436906723),(693,4501460462632102674469),(696,609131486839280781825302331417),(697,1148554806526181472),(698,8412152194057900466201),(711,8389402697),(712,1121522214988488852),(714,12819111996),(717,8389001241),(735,140752589643936),(744,70126220825214540153864254),(746,6912925703),(747,8389492795),(750,32946955232168386186657838),(759,15906472108),(767,8486403063659178500183),(772,131407076245678),(777,69827377618992),(788,876585),(825,125909182554260),(855,53332622934041),(856,1769950938648330244),(859,1751958533056086060),(860,1823994134176776196),(863,178283314408939000453610389508),(866,136903896260761),(874,252559716987521837668862312452),(877,1783483730447679532),(878,311992929976338370547801489474),(879,1819512527466643500),(884,3318085),(887,3252551),(889,9187491968584946090036),(890,14942340130748496445506),(892,14610298737421724516418),(894,3318111),(896,495452590168531017),(898,6778429481),(899,53330340814865),(903,5838979091),(904,141304291631265),(909,1143983581094813728),(911,684627416702812184),(913,51132458672198),(932,887310291930628229),(940,98530332314965985013850118),(946,6241632277),(951,8449491581455825870908),(953,1148541614467727495),(967,2150190459931741683865219334553604),(978,1044961022799610052),(997,1117012568181407864),(1000,68726255394893),(1004,17114521753),(1005,8412697197792869286036),(1012,3911146640623935176736),(1013,68726255329297),(1019,8301863579623307223176),(1040,876641),(1054,222108462866476),(1058,463922444504809545),(1060,69827377741886),(1064,56629546762262),(1065,1035911484024823841),(1066,47834259308569),(1069,32040260885476761086902276),(1071,40133852315665),(1074,16846127252),(1075,4161183766),(1076,1148539965200285846),(1078,8389492828),(1079,84122774044758),(1082,1013411081497002120),(1083,8523669545),(1085,1148553160883421371),(1087,1013394038865428616),(1088,17114521750),(1090,477434892654288962),(1106,262470492037476332793191841836),(1107,140754200223928),(1112,10773132750418941878293),(1114,9076843046387410083975),(1115,1108003719927636103),(1116,1144032512986611838),(1120,119860593524860),(1121,1153061707440586905),(1124,8523317296),(1129,3557179412),(1131,69827377766453),(1132,1004420927826411592),(1134,4026966036),(1135,434201),(1138,14430011540),(1143,12683968537),(1144,121504424476732),(1148,69827377725500),(1151,8523235366),(1152,3557163040),(1153,53332622778385),(1156,6510051345),(1158,53332622778400),(1166,56631627259945),(1176,4161241129),(1177,4026966052),(1178,68726255222820),(1179,7248412713),(1182,8523259942),(1184,68723637919776),(1191,7896107230754913959961),(1192,6912548900),(1194,3557081110),(1195,8389607469),(1200,68723033841696),(1203,1787965337157812228),(1206,8412616086262680977468),(1211,69827377856572),(1212,53332488560657),(1213,53331213467716),(1214,563009333827764284),(1216,8707908163813708087502),(1225,5838544903),(1226,8523849781),(1228,47833453740057),(1231,1548463),(1242,68725986730009),(1243,8389042201),(1247,4026867744),(1252,62870046267194771252543621),(1254,53332488560665),(1255,68725986893849),(1259,628929156448322688293152292880),(1263,59380540940324),(1265,1026936177184374916),(1269,69825901150249),(1270,828754151395762311),(1274,8388943889),(1275,1153045213624926303),(1278,68727664844860),(1284,40136737955848),(1288,123709756670105),(1290,69827377815646),(1294,69827377856604),(1296,88255311515560969450618884),(1301,77681785940469776760602760),(1303,56631627399206),(1308,69827377872958),(1309,15435874365),(1310,13422362685),(1318,53331213451272),(1326,876592),(1327,68726255132717),(1328,4160954387),(1332,47833453936665),(1335,56631426072617),(1340,1823994134646661126),(1344,47832111587335),(1346,68727664525357),(1347,13422649441),(1348,15034196175),(1349,8389042196),(1350,1117016417478754424),(1352,876604),(1353,69827377799228),(1357,8389361723),(1358,8389607521),(1361,8389361709),(1363,1117010915222388856),(1368,68725651120160),(1371,127008492937366),(1372,572013783363952665),(1373,122609975935100),(1374,59380540940356),(1375,55531578957860),(1381,1013423728363749521),(1385,22542136057863),(1391,3154378774),(1393,123159933763732),(1395,68725852823612),(1398,563005484933161020),(1400,8389091360),(1405,8523849822),(1407,945837290507780104),(1410,68725987065888),(1411,2028404387190916764624879892971526),(1415,1108003719927685270),(1421,8389115936),(1422,55528894382085),(1432,8523235350),(1443,563005485335814217),(1445,47834259333127),(1447,6912622639),(1452,8523259926),(1458,905324690909896837),(1459,1153045213558153369),(1460,140204444491960),(1461,828750302635278483),(1477,74357424376962982666748038),(1478,463926292795433001),(1480,101165338599559),(1481,56631426146377),(1483,828750302635262087),(1493,563003285842878496),(1495,47833453633555),(1497,6509994025),(1498,9224480049372071608498),(1499,68726255165481),(1500,14765670533),(1501,53332488618009),(1507,2150190453584290749503065928286212),(1513,6510157891),(1516,7382573073),(1520,1044962115666501657),(1521,15906472125),(1529,70125593482758460514418760),(1530,125908175888532),(1534,1062977070777835684),(1535,8302034753246343667857),(1537,495452590436966473),(1539,123159933804692),(1543,136904097587335),(1545,8523825255),(1551,8523849831),(1555,69825901010985),(1557,69827377766487),(1558,8449491560009442959410),(1560,8560329651539981877273),(1564,1220661),(1566,1024017),(1567,4161241113),(1568,8389115929),(1569,8523849753),(1570,14765162643),(1572,127008023060630),(1574,4026925073),(1575,7382630441),(1577,385056),(1578,125907571474579),(1582,9999712309),(1583,10000244789),(1584,8560329696078257004680),(1589,563017029805056045),(1592,47834259144711),(1599,8389402718),(1601,8560302670631463428232),(1604,55531914502217),(1607,125908511432852),(1609,5838782483),(1615,69827176153135),(1619,2576128491667288936085707345477676),(1625,2028404386586195586886435954900998),(1626,572017631654699070),(1631,68726725271643),(1638,120959769190533),(1640,69827377815614),(1646,1463728156904374316),(1647,9076870068535266394247),(1654,56628070391816),(1655,8389042212),(1658,37782953658532082238308398),(1665,125908712800453),(1666,6510051376),(1668,68726255525948),(1669,47830433603591),(1675,828750302635262099),(1676,70126147029229947958919301),(1677,1116976830361927800),(1679,574472187722252698120187379848),(1680,9150598490336890331256),(1682,69825498636313),(1684,1117016417612955768),(1691,6510190624),(1695,15906414781),(1698,1677901844),(1699,8560320698773935726756),(1700,38387490274247046858850308),(1701,463924093772226582),(1705,7248404528),(1710,1112516666678870180),(1730,1010196854899879905402200621122),(1733,6912548872),(1741,8523825199),(1744,127008962584740),(1746,5369077797),(1755,69825095983126),(1756,14942159966418610733060),(1762,8523259945),(1764,47832312840217),(1765,53332152852505),(1767,53332152623124),(1772,463918595274252310),(1773,5838675988),(1774,463918595274424345),(1775,463918595072925721),(1776,463918595274252313),(1782,5838905369),(1786,66800826311576018872311944),(1790,14647012045846095118340),(1794,222108462841888),(1796,3020234784),(1798,53332421566496),(1802,27112849440),(1803,3911115110478942584864),(1804,6510329929),(1807,11953940563712092479558),(1808,17614299425299583302691257629165535298),(1813,1143996227424518168),(1820,495452589698629695),(1824,1677901832),(1825,5838675976),(1826,8389402665),(1827,7379382229959333969973),(1828,76772397819651454069710872),(1833,876597),(1837,8560320682276428357652),(1840,309517049787010576661472133124),(1844,17593863946245),(1851,4612240021110173220910),(1855,8523825262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1407780f7000d 0x4b605389cc800f 0x42c00780f30ea9 0x86210fc12d0ebe) (w 0x5e629781791512 0x2c3c60781250e3d 0x12ac2138d030416 0x124c19580e9027e)) (q (w 0x49c053875d0c8a 0x4b4085800f043e 0x29c096875d07ca 0x1fd43e280da824b) (w 0x1d340cb800f0fe6 0x36e092810b0ff6 0x137a092c0f50ab9 0x307c3af412d936e))) (q (q (w 0x137c007812d0eaa 0x2a242978218825b 0x165203ec10b00fa 0x1a9412d8163066e) (w 0x3c03e80350a36 0x36c096849309be 0x13e401640358216 0x20c203ec5190296)) (q (w 0x109a06dc00f04f2 0x2e2c587801518ba 0x191419a81210d8a 0x42c01a8493001e) (w 0xd604d8c82802b 0xcac0748c8f07c9 0x5405388df0eba 0x29e48e88268137)))) (q (q (q (w 0x26a096c64506f5 0x4b20a5c015016a 0x58e007881d0e0a 0x58c053cc27014d) (w 0x5404d814b025a 0x2edc41741638216 0x99210cc00f103a 0x4b410c81210a5e)) (q (w 0x5404d814b02c6 0x13cc0d040158216 0x2be2b280ae8137 0x67c2ab8df51519) (w 0x3ec00f410b8a46 0x13fc0c88e16803f 0x1bd4702412d8a06 0x1f8469b812c8297))) (q (q (w 0x58e00a88091066 0x150427584610295 0x58c19a853f1a6e 0x2a720a5c8330fc2) (w 0x5520b1c8a50cca 0x52a0cfcb91003e 0x27b4118414b8322 0x68607d801f01fe)) (q (w 0x1cec57d80f513ed 0x16fc41f842b031e 0x41c0a58817033a 0x53210cc8410d4e) (w 0x346c0ce883f18be 0x41c0a5881708ee 0x3fc0a48c44843f 0xd0a0a4c107043e))))) (q (q (q (q (w 0xfc25584310c72 0x346c1ed839d03ae 0x30f439d403f829a 0x7c01f809703af) (w 0x6740a48a8d03ea 0x52c40b883f020e 0x3d424a81a28293 0x138c291819d0aae)) (q (w 0x208c2ed8c3d0e76 0x205c10c883f020e 0x2dac07f41a38296 0x67423b821f1a36) (w 0x87e083814b102e 0xfc0a780911a35 0x87c54681f5003e 0x41c0ce81a30292))) (q (q (w 0x75a01fc14b102e 0x41c0a5881717fe 0x76c41185db09c6 0x205c01f883f0a46) (w 0xfe083814b0432 0x317c0a741498406 0x52c40b819d107e 0x1dba0a4c149020e)) (q (w 0x55401788230062 0x346c41f8101176e 0x52419a819d0236 0x52c40b803f0406) (w 0x63c215402f820e 0x202c46b880c8063 0x141458285fe807f 0x5401f802f001e)))) (q (q (q (w 0x40438d87fc8203 0x6546e487fe8203 0x41e0c380150202 0x6344298e490e99) (w 0x3c00a803f0202 0x37b43ff403f805e 0x5401f8101832a 0xacc0d089d6807f)) (q (w 0x2ecc15c8901053a 0x64401782790192 0x41c01f800b002e 0x273c405403f802a) (w 0x41e00a800b0e9e 0x46e6e5858f0eb9 0x526007858f105d 0x209409685631911))) (q (q (w 0xd6c70c8313106e 0xcd44df802f0292 0xae40cf411b8236 0x64408d412d812e) (w 0x41e0838003007e 0x25b208dce470fd9 0xc4a0a4c4f30682 0x46c0c8814912c2)) (q (w 0x4b208dc02f002a 0x46c01f41498336 0x40201fc1070ff6 0x1d3a01fc03f002a) (w 0x54405800b136e 0x36e06d802e820f 0x46e3af81490e7d 0x526017890904f2)))))) (q (q (q (q (q (w 0x309c05380b50ebd 0x29c19a8148814f 0xfc0838dcb01b6 0x36e32080e6814f) (w 0x39e3ae80b51049 0xcd401789bf01b5 0xfc05381911b96 0x10ac3af40a7820e)) (q (w 0x258416a82c281b7 0x36e6e586a901b6 0x100421686391301 0x16445fa84af07fa) (w 0xb541c9834b01d2 0x3bc3c7816c8293 0xae40a483e48297 0xbc32084f306f2))) (q (q (w 0xfc06d8961136a 0x6440178107014e 0x29e30f8678807f 0xfe00a803f0201) (w 0x1d3a06dc0f502dd 0x137c017400b8016 0xc441841018a6a 0x6740968b690e6e)) (q (w 0x307c00787550572 0x30f406d87208063 0x1863af86a500c2 0x2da408d82b31899) (w 0xc419a80610572 0xcd4162826e8063 0xc41578a5d01b7 0x2c01f802f0202)))) (q (q (q (w 0x6a00ac01511be 0x3882017c0950112 0x6e400d40318a6e 0x8d40218954807f) (w 0x3bc526897b008e 0xb1404f817e8087 0x17e42838682808f 0x204c3e680ce812b)) (q (w 0x2a1c067409f83f2 0x27c0c68bd3079e 0x1d441ad875c813f 0x387a04fc1f9013e) (w 0x199c15e40cf8746 0x11e6cd804700ea 0x1d62468ae70971 0x6a446e815f06d1))) (q (q (w 0x12402381d10652 0xb1447f834f06b2 0xc04f8535008f 0x1d3c002875f0eae) (w 0x692080c01511be 0x175c2f78255011e 0x2bc2be85d90852 0x8f43a9856505ce)) (q (w 0x33bc04c81b7004a 0x1d5c00182c51516 0x41e3ae83370eaa 0x185430b845f02ad) (w 0x237c08381008237 0x14079875e8203 0x40446f80150e9e 0x1d5c00180ba81e7))))) (q (q (q (q (w 0x3cc46f81010eba 0x2d3c0f28cee8177 0xb142ea83371516 0x1d5c001809f0a6a) (w 0x3cc080875d074e 0x1d7204fc8df0176 0x54002875f132a 0x2ee46f874f11be)) (q (w 0x1d7404f875701b5 0x200a04fc8df0176 0x202a05dc831000a 0x206a079c843000a) (w 0x20ea080c7ff000a 0x6a083c805000a 0x1104422412d8332 0x187430f8e611806))) (q (q (w 0x116409481c10e46 0xb142ea8933022a 0x4a208ac33f074e 0xe9c1628115070a) (w 0x209c0028800822b 0x79c27e85d08253 0x5261a7893d0872 0x30a0afc0050411)) (q (w 0x1ff2076c0ed0a66 0x2ff20b7c7ed000a 0x13bc6c2417f85de 0x20e0418c6a831b) (w 0x1a8c32f88f110c9 0x67e19b83cc8333 0x3a41f98c55005d 0xe4c18f8e5b015a)))) (q (q (q (w 0x27c3a6819f0ea6 0x1d4a0d0c8df0eba 0x1d340d082ef033e 0x1d4446f875d013e) (w 0x17640c241a191be 0x6842b283930af2 0x27c46f874d05f2 0x1d4c2ed81848347)) (q (w 0x12c0d088df0346 0x237c3ae88df0342 0xb141a08c2c8097 0x1d745db87530726) (w 0x12c04f88df0e9a 0x914289807c8097 0x4c025409f87b6 0xc00388d2830b))) (q (q (w 0x124162804b0256 0x5405d8007869e 0x68600381008093 0x68e400819f1015) (w 0x6160d181850091 0x1fbc1dc82f90291 0x204c0d18003008e 0x540c281011022)) (q (w 0x9540478232808f 0x6dc01280af0bde 0x237407486731266 0xb142b48003066e) (w 0x2014401880b0293 0x27c0234185808e 0x684024804b030a 0xcd404c4047802a))))))) (q (q (q (q (q (q (w 0x26544128837038e 0x1260238003069e 0x27e666839503c1 0xdc419a8c5d0299) (w 0x27417c80ed013e 0x2c1a04fc04b033a 0x36941d4808f0482 0x155c1c0845d07aa)) (q (w 0x148c08784e7095e 0x1fc441380e9004a 0xf3454580991266 0x394c1628003066e) (w 0x12c0238017033a 0x24407d81b881db 0x2bfa07dc04b01fe 0x31c02680450c72))) (q (q (w 0xd241a681e703a2 0x42408f886712aa 0x31e02580fb029a 0x12c07f822f1a2d) (w 0x123422f86f481f7 0x1340228c7107b2 0x216c0e886fd07ea 0x741a4834d107a)) (q (w 0x4241b8886712aa 0x100c06380fb029a 0x3b442188250ff6 0x12c4001819d013e) (w 0x12461c8e53058a 0x76023804b002e 0x18c39e83811411 0x19cc0a682430f4a)))) (q (q (q (w 0x1fec61c819d06e2 0x747298148808b 0x114023804b002e 0x542b282e70c9a) (w 0x5c00e83db016a 0x20ba00ec04b008e 0x11600e881d033e 0x19940c78ab10349)) (q (w 0x125c25480c509ce 0x90c07f873701a2 0xe740ce8371029a 0x2a2c616802501d2) (w 0x15a41628cef0132 0xc3268337008a 0x5400e882f1052 0x760258047002e))) (q (q (w 0x84c19083950369 0x90a022c2f90772 0xc10240478336 0x160c024c01d1ca6) (w 0x15f41c08042813f 0xb6416d81b7004a 0x15942c1801d058a 0x27c0b7833505ce)) (q (w 0xe400e40c5802a 0x88c248856a818f 0x74162890d0086 0x9ec1a4823f004a) (w 0x23c0c8890102da 0x100c06382d905b6 0x160c083801d058a 0x3140948335002a))))) (q (q (q (q (w 0x10e00a809f02de 0x10c2c182790039 0x11405a81a28087 0x10e04f804b0086) (w 0x11609082bf0379 0x1064018856302e1 0x11b419783d512f2 0x12c09580030a06)) (q (w 0xe9c1628b4f0baa 0x240c236832e8063 0x93441787fb0062 0x10c025812b1ca6) (w 0x43c05487648063 0xc08a85d5178e 0x9419b82c5169e 0x32ca047ccef1516))) (q (q (w 0x11741e68da501de 0xcdc16280030aae 0x148c025819d1516 0x2a6c6dc86de813f) (w 0x175404f84e70106 0x941628b4f0006 0x23c3fe8cef1516 0x1cf2047ce53003a)) (q (w 0xda4084818f0486 0xb14025864d05fe 0x2a45e3409f802a 0x2cc1ce822c8153) (w 0x284425588c1012e 0x33422e86730e7a 0x70c12f8da5104a 0x38e42f8828d0152)))) (q (q (q (w 0x24cc012809f068e 0xe9c0ce833505b6 0x210c3fd8c390baa 0xb140018e53011e) (w 0xc40a9804b003a 0x14442a1401d8096 0x5b407781d88063 0xcd416d8933004a)) (q (w 0x2ec40282c50006 0x23e00e80150086 0xccc49982571a09 0x30f4398408f811e) (w 0x67400a864d0486 0x5941b640a98096 0xd2413f845904ae 0x3bc054810910ce))) (q (q (w 0xcdc5458933004a 0x23c3ff880b18be 0x2ec40282c50006 0x7600a8043003a) (w 0x9d40418a9b004d 0xc326818702ca 0x5446e80ef0096 0x95c3c74027866e)) (q (w 0x3bc013836d1282 0x23744998e53004a 0xcdc16280031872 0x52a013c01d0092) (w 0xc19a88d3163a 0x219a041c2c50806 0x42458e80ef0f1e 0x67419a827511ba)))))) (q (q (q (q (q (w 0x30e4201808302a6 0x124013883701ce 0xb1409580030c9a 0x9e00a804b003a) (w 0x7405a819f0251 0x202c00a80270096 0x9e4ca801d804e 0x54c0ce8335013d)) (q (w 0x30e41a782e50a0a 0x12c013882f0ff6 0x9d2024c01d0086 0x20c0848153033a) (w 0x20dc3268c3916b2 0x54025812b01ce 0x10c0248027105e 0x1c00e4027803a))) (q (q (w 0x72c36f401d804e 0x3bc1b6834904ae 0x20ec001819102da 0x9441882c5169e) (w 0x1419a893311ba 0x9600a801d0086 0x6cc090819d0081 0x3a4012810102be)) (q (w 0x12c4025833511ba 0x12c40038015003a 0x12c4003401d803a 0x1cfc0908046800f) (w 0xcd446e870701d2 0x14326804b000e 0x402003c015003a 0x5400e84b11b8a)))) (q (q (q (w 0x15400f4007800e 0x19341018875029e 0x1c0ce81210366 0x1e00a801d0096) (w 0xd2407780f70349 0x234c704815b0132 0xcd40df819102da 0x20dc001880b1502)) (q (w 0x7e00e8007058a 0x22c19a8c4d0e79 0x30e40a7815506e2 0x12c0038153033a) (w 0x1934101801f055e 0xe400fc015003a 0x6741ce8374804b 0xcdc5db8801185a))) (q (q (w 0x12c00e800718be 0x36c00e4027858a 0x193410e8203004e 0x54c00a801f003a) (w 0x1e0258007004a 0x563fe80b5104d 0x6a00ec07f0035 0x192c18c83bf06ca)) (q (w 0x960038036803f 0x89a013c0bf01e5 0x81201bc8370fca 0x9e01388370fca) (w 0x3cc00880710ff5 0x20dc3f2875d1016 0x9e0138819004a 0x12b441782e717c1))))) (q (q (q (q (w 0x943ae80270226 0x7dc45a80328083 0x2f8c135847f01ba 0x191c17a84290bde) (w 0x20bc2b282e7015e 0x4340208843006e 0x1c01380250eba 0x1340ff8d488083)) (q (w 0x298418185f9062e 0x12f44648db714d2 0xabc0358113069e 0x16b421f81428087) (w 0x11e00385650726 0x11c3fd80771c81 0x44c0208037105e 0x106012875d004e))) (q (q (w 0x5a41778d5d116d 0x1c08684930726 0x12f4084839a8093 0x1fba025c5f3069e) (w 0x19c05840558162 0x1c0c1813280d7 0x16dc02883ee80e3 0x19141c981690776)) (q (w 0x65c2b84051800e 0x943ae849300ff 0x1c402887fb09be 0x20e020883f0c8a) (w 0x4fa045c64500e1 0x1dc6c5408f820a 0x106020883e8133 0x3494421864100e1)))) (q (q (q (w 0x1d74041880b09be 0x105a04fc041004a 0x129c1d081891512 0x10fc31c8ddf0956) (w 0x1fec1c985b70286 0x202c012875d00ca 0x104007882f0106 0x202c01e8007013e)) (q (w 0x3c012875d0106 0x54201ec09f0082 0x6c042823100b6 0xb3c1a2839d04ce) (w 0x11d417081110612 0x43408182f305e2 0xcf44bb4041800e 0x33443aa80af0bb2))) (q (q (w 0x43401e8041069e 0x2b40a1405b800e 0x1c1c982ef063e 0x56400f8d028107) (w 0xc3c24983190036 0xf200fc00707be 0xcf449840858076 0x16e02d834f007a)) (q (w 0xb9c0578d3f0af9 0x5ba04fc007021a 0x2a601e80b50b1e 0xb344ab81eb00d1) (w 0x85431086250596 0x25446768021033a 0xf2034c2af020e 0xd3473b40b1987a)))))))) (q (q (q (q (q (q (q (w 0x2fe498867b0cfa 0x3d42ab833d09ce 0x6740c080b10e62 0x1a405d801f101a) (w 0x2ac339802d0866 0xc0b780a90202 0x1c01e80b50206 0x1a601c803c803f)) (q (w 0xdc4054c39d1a31 0x6dc031819d029a 0x160c4a88ced0576 0x1c05a82af0206) (w 0x2cc25f8aca8163 0x27d4498872f068e 0x180c0ce887b147a 0x147c05887f30c8e))) (q (q (w 0xf405a8569002a 0x2ac0818673005a 0x4640a64015800e 0x5742b081090f4a) (w 0xe9c15d819d14de 0x28ec05f40b18b06 0xdcc39b823b09ce 0x2ee01e84330006)) (q (w 0x67406181250e7d 0x19cc05586a706e6 0x66205fc0070206 0x180c19e8931068e) (w 0x2ec05f851f0c8e 0x19cc01680b50162 0x5401e80ab0206 0x10400f8069002e)))) (q (q (q (w 0x2ed200ac00700b6 0x6c34780e501c2 0x40c05e827d02fa 0x180c323887b0166) (w 0x48c434401f800e 0x124c02b83df0542 0x54a058c0070016 0x2d43fc803d0b1e)) (q (w 0x77405440bb8962 0x1a545658d1b028a 0x6ac05988c308b6 0xf2c61e873b1a42) (w 0x2d401e85830576 0x19cc3e581f51a52 0x2a600380ab0206 0x346c20384311391))) (q (q (w 0x348405988c3003e 0x20b42b28c3d0e76 0x34a43e581f50152 0x2ec0558673033a) (w 0x5442080b10962 0x16c01e81030082 0x1a43a84015800e 0x20c3a6401f802a)) (q (w 0x8841968cdc8083 0x8041b385f70bc6 0x11c41598bd9019a 0x12dc30680a68153) (w 0x16427686dd0e02 0xcbc233845f067a 0x1d5c00183a70152 0x1d7c002874f0a6a))))) (q (q (q (q (w 0x7dc040803280b3 0x33413580dd0e42 0x176421485ef08fe 0xb9c057809f05ea) (w 0x43402c87550aca 0x7c003803d0082 0x10600a875b00b6 0x27d4428811700f5)) (q (w 0x18c01083eb0742 0x1d34157895119da 0x143a781ef1926 0x1d54056807b8ebe) (w 0x1d341c98047063e 0xa3c36d4047807a 0x1874157834912ae 0x2dc53780190bee))) (q (q (w 0xc2c183a71bb2 0x143a783cf0eae 0x178437480ce8103 0x313c49b883d04e2) (w 0x255a053c349054e 0x2a637c86db0cc6 0xa3c14580751149 0x29c233845f0152)) (q (w 0xcf4498834d0692 0x14d43ab8003055e 0x1d7c002874f0102 0x10400f80470eb6) (w 0xf42b480150eb6 0x2541c8401580b6 0x19843fa87ef04b2 0x17644028258803f)))) (q (q (q (w 0xd5400f817f0092 0x33442f98a1506a6 0x1c0868003007a 0x1243fa8054803f) (w 0x1fb41778bf28083 0x4342b4801f0082 0x14c01e401f800e 0x7e001801f0202)) (q (w 0x10607080fd05c1 0x4ba023c9cf0079 0xbd4214847f03aa 0x159417380af013e) (w 0x4340238c1f1022 0x11e003801f007a 0xf402389cf0ffd 0x402023c015003e))) (q (q (w 0x5400f8047139e 0x89c408401f807a 0x204c08680031b42 0x29e47024047800e) (w 0x7e46ed833d02ee 0x1fbc09588130006 0x5401e801f008e 0x28f461f401f80d2)) (q (w 0x126003808e808f 0x1ae436f80cb0d7d 0x2bc456f80eb1a16 0x62c6a2813b1cd2) (w 0xb2c1d4828280ab 0xf2454283030b9a 0x2ae41a78e7f1662 0x11a02dc1130cc2)))))) (q (q (q (q (q (w 0x11e041816f069e 0x32fc2ec80af1475 0xc1c2fc870d0a1a 0x2bec73f8cd1193e) (w 0x1984033834f035e 0x19e003803d021a 0x62c034c0931c09 0xc0338107067a)) (q (w 0x11e0238535007a 0x381409d8d0b14f1 0x1fd419e818b1a8a 0x1a2033c1130006) (w 0x19c19e818b1522 0xf402380830006 0x205a00fc015003e 0x1fe400a803d139e))) (q (q (w 0x11e003801f0046 0x337c2cf8a8d03d9 0x1594173864b08de 0x39fc2f885f3105a) (w 0x1c01e84930cc2 0x2104553888080cf 0x2024023804900ce 0x1c0204047803e)) (q (w 0x178c0b382628083 0x1b7c0e682ab1546 0x376c0788a790d9e 0xe9c4cc81f1067a) (w 0xc2b4882d03e6 0x2bc401187f91066 0x54023803d003e 0xf840194023800e)))) (q (q (q (w 0x11fc13580dd03ee 0x27c17a84290bde 0x8c2b282e7015e 0x11c00a8113021a) (w 0x7c0958147000e 0xb5c01e401f802a 0x5600a801f0047 0x324c5d780f90eb1)) (q (w 0xc3778967091e 0x10c098401f8226 0x24da023c6290067 0x1aa4242406799ea) (w 0x303a034c0070ebe 0x47402b801b0416 0x304c3aa4075800e 0x15c09686a88103))) (q (q (w 0x19840408485023a 0x124007803d0cfe 0x5402886450926 0x39143a84081800e) (w 0x12401e806900ea 0x20404580510c8a 0x64c00d4069802a 0x1d603c807d181e)) (q (w 0x124322805100d2 0x1a600a864d0016 0x2b8a03ecc430079 0x1ff4093852f040e) (w 0x20604c8493001e 0x2043f9807f1021 0x1d400786450926 0x144045804900fa))))) (q (q (q (q (w 0x3572024c0150c8a 0x1c41ff862d1a8e 0x5408681830592 0x17644364051800e) (w 0x129c17584e70b02 0x50c21f863917ea 0xf41c985b7001a 0x253c006c007002a)) (q (w 0x124401805103de 0x12600a800f00d2 0xcf40d587070e5d 0x1c3a6810304ee) (w 0x5401e800d0b1e 0x6ac39f400d80a2 0x40c13b8b69187a 0x1840038015007a))) (q (q (w 0x5401e800d032a 0x3604280490962 0x560c6830706d9 0x3602880230019) (w 0xb82011c00705a1 0x1c178403d800e 0x14600380fc8093 0x382030c0070209)) (q (w 0x1c0e44069800e 0x1d600382ce80e3 0xc3a03ec00703bd 0x1c18d407f800e) (w 0x20e00383988103 0xeca042c0070ae9 0x1c1de408b800e 0x25600383c2811f)))) (q (q (q (w 0xf1a04cc0070145 0x1c1ff409f800e 0x2be0038e2a8147 0x104a058c0070821) (w 0x1c0d840b3800e 0x2de0038a20816b 0x11d205dc0070de5 0x1c23240bf800e)) (q (w 0x31600381408187 0x2aa063c00708ad 0x1c08140ab800e 0x33600384848197) (w 0xba2067c0070435 0x1c13b40d1800e 0x2e600380b881b7 0x89206bc00701ad))) (q (q (w 0x1c0c140dd800e 0x39600382f281c3 0x4d2073c00703a5 0x1c1f340ed800e) (w 0x3c6003836081df 0xaa207bc0071161 0x1c03640fb800e 0x3f600381ce80db)) (q (w 0x15a027c007009d 0x19040684007800e 0xdc45b5801a80af 0x1fe2068c38f16ca) (w 0x20fa05dc74d0176 0x40440b40ff89be 0x5e3a880170207 0x278c0228631011d))))))) (q (q (q (q (q (q (w 0x1fc00381210e92 0x11600684930196 0x2adc1d089eb1021 0x1140ea84c301ca) (w 0x6a003c0070242 0x1d42028c05100c2 0x310440c4007800e 0x1ac3ff834f000e)) (q (w 0x1ae32280f0800f 0x30a03fcc2b000d 0x1e03f80071a4a 0x209203fc63d13c5) (w 0x1c043408f801a 0x2b4c734801e800f 0x44003401f8226 0x5540488370810f))) (q (q (w 0x3940ce8091829e 0x343a980cb000e 0x24e001809281e3 0x1445dc84f70fb5) (w 0x147409c81fb08de 0x262082c00d0926 0x26607680cb1456 0x2460ce80cb0121)) (q (w 0x3440a780c5007d 0x32c0ce8155172e 0x32c43f403f801a 0x3460728090818b) (w 0xda2086c0db007d 0x1c42488f90142 0x19fc353834f067a 0x21dc40e40a18186)))) (q (q (q (w 0x28ec549410f801a 0x3c035810f10ee 0x284326800b004a 0x9417e8098804b) (w 0x3c06d808b0162 0x1c050864d0016 0x33440324025801a 0x940d6875480d7)) (q (w 0x9600380a1001e 0x1a025c04b105d 0xec043804b020a 0x4f2025c80b0077) (w 0x1c401080f706c6 0x1f4455f86cb0c36 0xcb419d88a50d6e 0x25dc26785fb0bf2))) (q (q (w 0x944248a39143a 0x176c1a788050f92 0x3401d88010096 0x1c2012c0250456) (w 0xa401dc6b70d96 0x17cc25a80248097 0x942fc8cb480e3 0x1b542ee81c4810f)) (q (w 0x17ec31282cb03a2 0x12f45988303009a 0x30c0898a691b6e 0x1c3c03888370fca) (w 0xd3c012808f010e 0x13402180c2809b 0x10e01288370fca 0x189400081d111fd))))) (q (q (q (q (w 0x5ac55f856f0076 0xcec2e685fb194e 0x25dc51c8849065a 0x198401285db143a) (w 0x61a78043183e 0x30c402d82f90fe1 0x94000881d01e2 0x341a78043183e)) (q (w 0xcb40fe80668003 0x13f4284893106d6 0x28e442486130bf6 0x1c1a78001055e) (w 0x193402186a7004a 0x2072000c0030cfe 0x208c007834f00d6 0x960068001000e))) (q (q (w 0xee07080e50eb5 0x14d4012824f01fd 0x203a000c001000e 0x1d4c072803f00a6) (w 0x4a4113800d011e 0x34001881f1046 0x143af40078002 0x39401d80258e9e)) (q (w 0x401240438002 0x39c05f82a4804b 0x32c04e815110de 0x24345c98030809b) (w 0x1bf4026816f08da 0xfc00b81911c2a 0x1c2b18107004a 0x1d6a018c0010086)))) (q (q (q (w 0x10c018800b008a 0x2cc077807e8017 0x9a018c00d01ca 0x373a01bc0c3006e) (w 0x1160cb8e1514f2 0xe401bc037107d 0x10640148388809b 0x176c22289df01ae)) (q (w 0x844037883d0dd2 0xcf40c5859b187e 0x41e781070ac6 0x16e003800b006e) (w 0x166c049817b1881 0x41c02d816f0316 0x2c01b80070ac6 0x1a424e405b8002))) (q (q (w 0x14400d84a915c6 0x4404a84930992 0x442088090c92 0x3402d85830ace) (w 0xdc02d800b0136 0x23941c084448017 0x1c249877300a2 0x20240058103006e)) (q (w 0x2e000805b1082 0x198c27a875704c1 0x277c4fe867d0052 0xcf413485db0756) (w 0x4600683cf01a2 0x16200dc0d10e99 0x5c008801b01a2 0x2c01b800300a6)))))) (q (q (q (q (q (w 0x5a008c001000e 0x1bc06f401b8122 0x3514548821115e2 0x158c19e818b0b36) (w 0x44001811303e6 0x460058007006e 0x6a02cc50318fd 0x443ad803b009a)) (q (w 0x120c085401b8002 0x144044802b0e76 0x17a433e402b81c6 0x2bb4279833d02c6) (w 0x2c6c1a684f3067a 0x205a026c0591756 0xc0a3804d0056 0x21044198037000e))) (q (q (w 0x2c008801b0256 0xa46fe402b8002 0x25f45a380a91bb6 0xcf42ed83ab126a) (w 0x7cc419856315e2 0x1fe41d3899903e2 0xdc005801b0056 0x62c0088003000e)) (q (w 0x14c08140078036 0x20340038831020a 0x22e4624400b8002 0x1c418800b012a) (w 0x44218001101a 0x14c00b400b8006 0x394421803f0023 0x15200dc0010ebe)))) (q (q (q (w 0x210c089883b079e 0x5dc10b40298002 0xa43fe81130316 0xc41d800b0036) (w 0x244008400b8002 0xc3a780431016 0x16000800b000a 0x30f41c080350e41)) (q (w 0xbe4029801704d2 0x30c19e80070eaa 0x42005c001001a 0x4061800b01a2) (w 0xb40568c608017 0x2e001800a8023 0x1be41d18441096d 0x198c5a5811b0472))) (q (q (w 0xe0c1c385d70c3e 0x1d3413485db13fa 0x5c06887530eae 0x2c001800700a6) (w 0x3400280c3067a 0x12c4be40058002 0xcf452f82a3126a 0x62c2cd8af10bb6)) (q (w 0x41c00280f30037 0xa600680010252 0xf4405b881f00e5 0x189c42a80f90762) (w 0x1b3c37683010c4a 0x264c53c86b10daa 0x4ec56f8e6901d6 0x1c089818b1a8a))))) (q (q (q (q (w 0x3400280290006 0x208a014c83f000b 0x34015c33d1a12 0x40c28d806c806b) (w 0x21044048029006a 0x40038005105a 0xd641988848053 0xa400587f90006)) (q (w 0x118470b400b800a 0x13c40cb8e0d0a82 0xdc2818e16806f 0xde0cb8e0d09e2) (w 0x38345dd84691c2d 0xdc3578503032e 0xa40058833006f 0x42005c0050006))) (q (q (w 0x32c17c809d050a 0x25c3fb40118156 0x1cec3f5883e8053 0x32c00887f90052) (w 0x20b4411803b0eb6 0x140058817000e 0x20cc00d4007801a 0x14411883f000e)) (q (w 0x32404f4005801a 0x1c445dc40078002 0x37406682d5016a 0x2bc0038155017e) (w 0x1d7c00280e10192 0x1a005c001001a 0x3843af800b01da 0x542005c001000a)))) (q (q (q (w 0x2a2430440118196 0x2044cf80b90d46 0x32c1b8817302ea 0x32c1bc803102aa) (w 0x3845b48641001e 0x38400880050016 0x3b432d4011800a 0x38400586410022)) (q (w 0xc340614011800a 0x3400887510037 0x2c00280e116d2 0x4600088428017) (w 0x1aa4133899f1a3d 0x1974051805f01a6 0x3c16a8379005e 0xa600280e10082))) (q (q (w 0x27341a681570029 0xeac6ee8bab15e2 0x1aa45a388a7101a 0xc0708535032e) (w 0x20c42b1800b1076 0x44138005001e 0x2941a2402f801a 0x278c25480750aa2)) (q (w 0x14070803d0092 0x14741034031801a 0x1cfc07a803100c2 0x124c4538079187a) (w 0xc6000800501c2 0x78c03a88ef0045 0x8c414e82b5056e 0x266439f81e7011a))))))))) (q (q (q (q (q (q (w 0x203408983a710be 0x1ff4017881b0062 0x32402080110052 0x14070800f1062) (w 0x301a008c0010016 0x81a011c00f024e 0x14d401180611576 0xad40f140298002)) (q (w 0x124118807504ce 0x112017c0e1007a 0xc600181f3106e 0xa4405800f105e) (w 0x14070864106f2 0x442b980110016 0x81a014c00501c2 0x14d4011806111b2))) (q (q (w 0x1343f640238002 0x1fd400181970046 0x19041bc800b0fe2 0xa400280e10022) (w 0x2da43f74023801a 0x190407083790046 0xa2011c0050022 0x2c011819706b6)) (q (w 0xf65b481788077 0x2340db80e9005d 0xcf402789351bb6 0x1fac4cc873303ce) (w 0x203c01e87ff074e 0x3c01d8b691022 0x1407080110016 0x3401183cf0052)))) (q (q (q (w 0x144fa80d4800b 0x1f400782fc8017 0x31405e801c8023 0x1a9417e8654803b) (w 0x14006800f0c82 0x401c88428047 0xeda014c0011036 0x14c061402f867a)) (q (w 0x5e00b80398006 0x3ea01dc0010c9a 0x6e00687d90036 0x343a680110ff1) (w 0x46324801b000a 0xec00880390329 0x65c02e40118052 0x343148003010a))) (q (q (w 0xcc40c401b800a 0x18a4001801b0202 0x21200dc001000a 0xa6002800d0062) (w 0xc0148137006d 0xa6002800d010a 0xae006801b0055 0x541d681a70a85)) (q (w 0x352c1b5834d1042 0x2eac5788003055e 0x140428113032e 0x36440e4015801a) (w 0xa4015800f002a 0x5600680110036 0x31c01686a716cd 0x19343fe875f0156))))) (q (q (q (q (w 0x3f2014c0010022 0x28bc00c84e71546 0xfc406083a1019e 0x254403180210012) (w 0xc2c15781ef19da 0x31c314864d0b06 0x3400280ab015a 0xe0422e807a8013)) (q (w 0x1d4c2ed8445126e 0x400280c30012 0x28f40b04009801a 0x1fc43a680cb0186) (w 0x57c004800d0033 0x2600080110a6a 0x180c61e84790e69 0xbc006881d076a))) (q (q (w 0x2ac063802d0a3e 0xd9c0dd82708043 0x354c015c33d126a 0x1d4c2ed82490bae) (w 0x1406182af0042 0xa40048011001a 0x2102004c00d0032 0x66000875f021a)) (q (w 0x3406580570945 0x1d6c352800a8043 0x2ec00c80c30042 0x2062004c0110012) (w 0x2e002800d010a 0x22008c0151031 0x14008801585ae 0x1b6c00f80268023)))) (q (q (q (w 0xdb41b58c53062a 0x1441b818b1c12 0x2400282af090e 0xb5c00240098022) (w 0x1400a80088023 0x3409488228013 0x1f6440440158002 0x1c3af40198eb6)) (q (w 0xd404240078002 0x14001801b102e 0x65c3f4401b801a 0xabc52e8de11022) (w 0x6c007800b000a 0x2e00480030186 0x1d4200bc001002d 0x1c320807d0b1e))) (q (q (w 0xf3c00b800f05fa 0x34002800b0012 0x20c2005c00b0022 0x23940098381157a) (w 0x543af80af101a 0xbc01240118002 0x542ed80110032 0x127a008c00b0186)) (q (w 0x40618827015e 0x117c73b4013801a 0x139c053867b0cfa 0x3d408485571bb2) (w 0xd9c39a834d003a 0x674291833d187a 0x1d4c06580ab0106 0xc1e782af103e)))))) (q (q (q (w 0x44004800b0186 0x4e00680050026 0x354c2eb8b8d0055 0x30c12482af0bb6) (w 0x240088013000a 0x390c013883e8023 0x922009c00500ee 0x7a42eb828704a2)) (q (w 0x83c10681bb03de 0x42ed8077055e 0x60098015000a 0x140018535008d) (w 0x2400880130002 0x8c00340018016 0x34002800f05fa 0x40058009079e))) (q (w 0x1416b80648007 0x180010016 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h27 h28 h32 h44 h52 h56 h58 h59 h64 h78 h79 h96 h106 h108 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z988 u91 91),(R u101 Z1891 101),Z2832⟩,⟨Z173,(R u21 Z1141 21),Z2052,Z3227⟩,⟨(R u106 Z500 106),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2385,Z3690⟩,⟨(R u79 Z774 79),Z1712,(R Z2593 u122 122),Z4003⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4143,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1027,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨Z190,(R u56 Z1189 56),(R u106 Z2150 106),Z3262⟩,⟨(R u79 Z545 79),(R u85 Z1484 85),(R u79 Z2417 79),Z3895⟩,⟨Z821,Z1765,Z2642,Z4027⟩⟩,⟨⟨⟨Z88,Z4166,Z88,Z88⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z3026 121)⟩,⟨(R Z379 u136 136),(R (R Z1234 u96 96) u120 120),(R Z2217 u108 108),Z3352⟩,⟨Z596,(R u14 Z1519 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3920⟩,⟨Z900,Z1809,(R Z2695 u120 120),(R Z4048 u126 126)⟩⟩,⟨⟨Z139,(R u21 Z1085 21),(R u56 Z2019 56),(R u57 Z3106 57)⟩,⟨(R u65 Z446 65),Z1316,(R u101 Z2317 101),Z3525⟩,⟨(R u14 Z675 14),(R u32 Z1614 32),Z2488,Z3981⟩,⟨Z932,Z1851,(R u56 Z2767 56),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R Z2855 u120 120)⟩,⟨Z177,(R Z1154 u151 151),(R Z2061 u120 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1436,Z2394,Z3755⟩,⟨(R u14 Z788 14),(R Z1734 u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4012⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1032,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z298 u69 69) u78 78),(R u32 Z1196 32),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨(R Z562 u91 91),(R u32 Z1501 32),(R u79 Z2424 79),Z3901⟩,⟨(R u21 (R u1 Z842 1) 21),Z1774,Z2646,(R Z4032 u126 126)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1065 85),(R u101 Z1986 101),(R u121 Z3037 121)⟩,⟨Z402,(R u57 Z1245 57),(R Z2221 u108 108),Z3427⟩,⟨Z605,(R u32 (R u27 Z1554 27) 32),Z2469,Z3926⟩,⟨Z904,Z1814,Z2700,Z4083⟩⟩,⟨⟨Z151,(R u85 Z1105 85),(R u56 Z2025 56),(R u57 Z3118 57)⟩,⟨Z459,Z1326,Z2332,Z3639⟩,⟨(R u14 Z690 14),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2541,Z3989⟩,⟨(R u27 Z941 27),(R Z1865 u108 108),Z2771,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,Z1905,(R u56 Z2869 56)⟩,⟨Z181,(R u85 Z1159 85),(R Z2086 u42 42),Z3242⟩,⟨Z521,(R (R Z1443 u91 91) u96 96),(R Z2408 u15 15),Z3822⟩,⟨(R u32 (R u14 Z793 14) 32),Z1751,Z2625,Z4016⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1036,(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨(R u79 Z334 79),(R u56 Z1201 56),Z2170,Z3319⟩,⟨Z576,(R u14 Z1510 14),(R u79 Z2428 79),Z3908⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,Z2681,Z4038⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1073 85),(R u101 Z1996 101),Z3087⟩,⟨Z406,(R u121 Z1271 121),(R u37 Z2281 37),Z3500⟩,⟨(R Z615 u108 108),(R u32 Z1562 32),Z2477,Z3931⟩,⟨Z920,Z1822,(R u101 (R u85 Z2736 85) 101),Z4087⟩⟩,⟨⟨Z158,(R u85 Z1109 85),(R u56 Z2030 56),(R Z3155 u126 126)⟩,⟨(R u14 Z470 14),(R Z1338 u122 122),(R u14 Z2344 14),Z3649⟩,⟨(R u79 Z754 79),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u27 Z954 27),(R Z1869 u108 108),Z2806,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4139 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1021,(R u37 Z1910 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z185,(R u85 Z1170 85),(R u121 Z2102 121),Z3258⟩,⟨(R Z534 u15 15),(R u21 Z1462 21),Z2413,Z3866⟩,⟨(R u32 Z797 32),(R u106 Z1755 106),Z2636,Z4022⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4159 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨(R Z349 u69 69),(R Z1229 u96 96),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 (R u14 Z1514 14) 32),Z2439,Z3913⟩,⟨Z894,Z1799,Z2688,Z4043⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),(R u101 Z2000 101),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u65 Z437 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3519⟩,⟨(R u79 Z656 79),(R u79 Z1599 79),(R Z2484 u108 108),Z3935⟩,⟨Z927,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2753,Z4091⟩⟩,⟨⟨Z162,(R u21 Z1130 21),Z2044,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z488,(R u27 Z1355 27),(R u106 Z2366 106),Z3665⟩,⟨(R u79 Z763 79),(R u101 (R u65 Z1692 65) 101),(R Z2588 u122 122),Z3999⟩,⟨Z981,(R u37 Z1875 37),(R u56 Z2814 56),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,Z989,(R u101 Z1892 101),Z2849⟩,⟨Z174,(R u21 Z1142 21),Z2055,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z501 106),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2387,Z3703⟩,⟨(R u79 Z775 79),Z1724,Z2594,Z4004⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4145,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1028,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨(R Z270 u5 5),(R u56 (R u32 Z1191 32) 56),(R u106 Z2152 106),Z3263⟩,⟨Z547,(R u85 Z1487 85),(R u79 Z2418 79),Z3898⟩,⟨(R (R Z829 u78 78) u96 96),Z1770,Z2643,Z4028⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4167 u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u121 Z3027 121)⟩,⟨Z399,Z1235,(R Z2218 u108 108),Z3355⟩,⟨Z597,(R u14 Z1520 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3921⟩,⟨Z901,Z1810,(R Z2696 u120 120),Z4049⟩⟩,⟨⟨Z141,(R Z1102 u150 150),Z2020,(R u57 Z3111 57)⟩,⟨(R u65 Z449 65),Z1317,(R u101 Z2320 101),Z3632⟩,⟨(R u14 Z684 14),(R u32 Z1620 32),(R u57 Z2490 57),Z3982⟩,⟨Z933,Z1854,(R u56 Z2768 56),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4131 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R Z2856 u120 120)⟩,⟨Z178,(R u85 Z1156 85),Z2064,Z3239⟩,⟨(R u27 Z515 27),Z1440,Z2399,Z3756⟩,⟨(R u32 (R u14 Z789 14) 32),(R Z1737 u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4013 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1033,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z300,(R u56 (R u32 Z1197 32) 56),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨Z565,(R u32 (R u14 Z1503 14) 32),Z2425,Z3904⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,Z2675,Z4033⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨Z403,(R u57 (R u27 Z1248 27) 57),Z2222,Z3488⟩,⟨Z612,(R u32 Z1557 32),Z2471,Z3927⟩,⟨Z906,Z1815,(R u37 (R u21 Z2710 21) 37),Z4084⟩⟩,⟨⟨Z155,(R u85 Z1106 85),Z2026,Z3129⟩,⟨(R u14 Z460 14),Z1328,(R u14 Z2333 14),Z3641⟩,⟨(R u14 Z691 14),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2551,Z3990⟩,⟨Z943,(R Z1866 u108 108),Z2778,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R u37 Z1906 37),(R u56 Z2875 56)⟩,⟨Z182,(R u85 Z1166 85),(R u121 (R u106 Z2093 106) 121),Z3245⟩,⟨(R u27 Z522 27),(R (R Z1445 u91 91) u96 96),Z2409,Z3823⟩,⟨(R u32 Z794 32),(R u106 Z1752 106),Z2626,Z4017⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4156,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1037,Z1958,(R u121 Z2939 121)⟩,⟨(R u79 Z335 79),(R u56 (R u32 Z1202 32) 56),Z2183,Z3321⟩,⟨(R (R Z586 u28 28) u140 140),(R u32 Z1511 32),Z2429,Z3909⟩,⟨(R u85 (R u65 Z873 65) 85),Z1796,Z2682,Z4040⟩⟩,⟨⟨(R u65 Z117 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z3096⟩,⟨(R u1 Z408 1),(R Z1282 u91 91),(R u37 Z2284 37),Z3501⟩,⟨(R Z616 u108 108),(R u27 Z1566 27),Z2481,Z3932⟩,⟨Z923,Z1825,(R u101 (R u85 Z2742 85) 101),Z4088⟩⟩,⟨⟨Z159,(R u85 Z1111 85),(R u56 Z2031 56),Z3168⟩,⟨(R u14 Z471 14),(R Z1339 u122 122),(R u14 Z2345 14),Z3651⟩,⟨(R u79 Z756 79),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3994⟩,⟨(R u27 Z956 27),(R Z1870 u108 108),(R u56 Z2811 56),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4140,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u37 Z1911 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z186,(R u85 Z1171 85),(R u121 Z2106 121),Z3259⟩,⟨(R u79 Z539 79),(R Z1470 u157 157),Z2414,Z3868⟩,⟨(R u79 Z808 79),(R u106 Z1756 106),Z2639,Z4024⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4160,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨Z353,(R (R Z1230 u96 96) u120 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1515 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3915⟩,⟨Z896,Z1800,Z2689,Z4044⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),Z2009,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u65 Z440 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3521⟩,⟨(R u79 Z657 79),(R (R Z1601 u91 91) u96 96),Z2485,Z3937⟩,⟨Z928,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2764 56),Z4092⟩⟩,⟨⟨Z163,(R u21 Z1131 21),Z2046,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z489 106),(R u27 Z1358 27),(R (R Z2379 u78 78) u126 126),Z3668⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R Z2589 u122 122),Z4000⟩,⟨(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),(R u56 Z2815 56),(R Z4112 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u101 Z1894 101),Z2850⟩,⟨Z175,(R u21 Z1143 21),(R Z2058 u120 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z505 106),Z1434,Z2388,Z3752⟩,⟨(R u79 Z776 79),Z1725,Z2613,Z4007⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4146 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1029,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨Z285,(R u32 Z1193 32),(R u106 Z2161 106),Z3296⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2420,Z3899⟩,⟨Z830,Z1771,Z2644,Z4029⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1062 85),(R Z1983 u167 167),(R u121 Z3028 121)⟩,⟨Z400,(R u57 (R u27 Z1239 27) 57),(R Z2219 u108 108),Z3372⟩,⟨Z599,(R (R (R Z1550 u78 78) u96 96) u126 126),Z2463,Z3922⟩,⟨Z902,Z1811,(R Z2698 u120 120),Z4079⟩⟩,⟨⟨Z149,(R u85 Z1103 85),Z2022,(R u57 Z3112 57)⟩,⟨(R u65 Z450 65),Z1322,Z2325,Z3633⟩,⟨(R u14 Z687 14),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u121 Z2516 121),Z3983⟩,⟨Z934,Z1857,(R u56 Z2769 56),(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1901 101),(R u56 Z2862 56)⟩,⟨Z179,(R u85 Z1157 85),(R u57 Z2076 57),Z3240⟩,⟨Z516,(R (R Z1441 u91 91) u96 96),(R Z2404 u15 15),Z3757⟩,⟨(R u14 Z790 14),(R u106 Z1749 106),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4014 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4151,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1034,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨(R u79 Z331 79),(R u32 Z1199 32),(R (R u106 Z2168 106) u122 122),Z3317⟩,⟨Z566,(R u32 Z1504 32),(R u79 Z2426 79),Z3905⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,Z2676,Z4036⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1068 85),(R u101 Z1988 101),Z3052⟩,⟨Z404,(R u57 (R u27 Z1251 27) 57),Z2276,Z3491⟩,⟨(R Z613 u108 108),(R u32 (R u27 Z1558 27) 32),Z2475,Z3928⟩,⟨Z907,Z1817,(R u37 (R u21 Z2716 21) 37),Z4085⟩⟩,⟨⟨Z156,(R u85 Z1107 85),(R u56 Z2028 56),(R u121 Z3143 121)⟩,⟨Z462,(R Z1336 u122 122),(R u14 Z2339 14),Z3644⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2560,Z3991⟩,⟨(R u27 Z944 27),Z1867,Z2798,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1018,(R u37 Z1907 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z183,(R u85 Z1167 85),(R u121 (R u106 Z2096 106) 121),Z3246⟩,⟨(R u27 Z528 27),(R u21 Z1449 21),Z2411,Z3825⟩,⟨Z795,(R u106 Z1753 106),Z2630,Z4020⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4157,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1038,(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨Z336,Z1214,Z2188,Z3322⟩,⟨(R (R Z587 u44 44) u140 140),(R u32 (R u14 Z1512 14) 32),Z2435,Z3910⟩,⟨(R u85 (R u65 Z875 65) 85),Z1797,Z2683,Z4041⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R u101 Z1998 101),(R (R Z3099 u108 108) u122 122)⟩,⟨(R Z429 u137 137),Z1288,(R u37 Z2287 37),Z3505⟩,⟨(R Z617 u108 108),(R u27 Z1571 27),(R Z2482 u108 108),Z3933⟩,⟨Z924,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z4089⟩⟩,⟨⟨Z160,(R u85 Z1112 85),Z2033,Z3178⟩,⟨Z473,(R Z1340 u122 122),(R u14 Z2349 14),Z3661⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3997⟩,⟨Z959,(R u37 Z1873 37),(R u56 Z2812 56),Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4141,Z35,Z35⟩,Z1023,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨Z187,Z1182,(R u121 Z2109 121),Z3260⟩,⟨Z542,(R u85 Z1481 85),(R u79 Z2415 79),Z3870⟩,⟨(R u79 Z810 79),(R u106 Z1758 106),Z2640,Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4161,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨Z369,(R (R Z1232 u96 96) u120 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 (R u14 Z1516 14) 32),(R (R Z2457 u44 44) u176 176),(R Z3916 u126 126)⟩,⟨Z897,Z1801,Z2693,Z4045⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1081 21),Z2011,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z441 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3522⟩,⟨(R (R Z669 u69 69) u78 78),(R u32 Z1608 32),(R Z2486 u108 108),(R Z3938 u126 126)⟩,⟨Z929,Z1847,(R u56 Z2765 56),Z4093⟩⟩,⟨⟨Z164,(R u21 Z1133 21),Z2048,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u106 Z495 106),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2382,Z3670⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),(R Z2591 u122 122),Z4001⟩,⟨(R Z984 u91 91),(R u101 Z1889 101),Z2823,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u101 Z1895 101),Z2851⟩,⟨Z176,(R u21 Z1144 21),(R Z2060 u120 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z506 u78 78),Z1435,Z2390,Z3754⟩,⟨Z777,Z1728,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1031,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z286,(R u56 Z1195 56),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨(R u79 Z556 79),Z1500,(R u79 Z2421 79),Z3900⟩,⟨(R u21 (R u1 Z836 1) 21),Z1773,Z2645,Z4031⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1064 85),(R u101 Z1985 101),(R u121 Z3036 121)⟩,⟨Z401,(R u57 Z1242 57),(R Z2220 u108 108),Z3424⟩,⟨Z603,Z1553,Z2464,Z3923⟩,⟨Z903,Z1813,(R Z2699 u120 120),Z4080⟩⟩,⟨⟨Z150,(R u85 Z1104 85),(R u56 Z2023 56),(R u57 Z3117 57)⟩,⟨Z455,Z1325,Z2329,Z3635⟩,⟨(R u14 Z689 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2537,Z3984⟩,⟨Z936,Z1860,Z2770,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R u56 Z2863 56)⟩,⟨Z180,(R u85 Z1158 85),(R u57 Z2080 57),Z3241⟩,⟨(R u27 Z520 27),(R (R Z1442 u91 91) u96 96),(R Z2406 u15 15),Z3816⟩,⟨(R u32 (R u14 Z791 14) 32),Z1750,Z2623,Z4015⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1035,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨Z333,(R u56 (R u32 Z1200 32) 56),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3318⟩,⟨Z567,Z1507,(R u79 Z2427 79),Z3906⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,Z2677,Z4037⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1069 85),(R u101 Z1995 101),Z3085⟩,⟨Z405,(R u121 Z1268 121),(R u37 Z2278 37),Z3495⟩,⟨(R Z614 u108 108),(R u32 (R u27 Z1560 27) 32),Z2476,Z3930⟩,⟨Z908,Z1818,(R u37 (R u21 Z2720 21) 37),Z4086⟩⟩,⟨⟨Z157,(R u85 Z1108 85),Z2029,(R u121 Z3144 121)⟩,⟨(R u14 Z465 14),(R Z1337 u122 122),Z2343,Z3645⟩,⟨(R u79 Z751 79),Z1659,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u27 Z945 27),(R Z1868 u108 108),(R (R Z2803 u120 120) u126 126),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u37 Z1908 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z184,(R u85 Z1168 85),(R u121 (R u106 Z2100 106) 121),Z3247⟩,⟨(R u27 Z532 27),(R u21 Z1452 21),(R u79 Z2412 79),Z3854⟩,⟨(R u32 Z796 32),Z1754,Z2632,Z4021⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4158 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1039,(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨(R u79 Z344 79),Z1220,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2437,Z3911⟩,⟨Z883,Z1798,Z2687,Z4042⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1077 21),(R u101 Z1999 101),(R Z3100 u122 122)⟩,⟨(R u65 Z434 65),Z1305,(R u37 Z2290 37),Z3517⟩,⟨Z618,(R u79 Z1595 79),(R Z2483 u108 108),Z3934⟩,⟨Z925,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z4090⟩⟩,⟨⟨Z161,Z1128,Z2042,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z476 14),(R u27 Z1352 27),(R u106 Z2356 106),Z3663⟩,⟨(R u79 Z759 79),(R u37 (R u1 Z1678 1) 37),Z2583,Z3998⟩,⟨Z972,(R u37 Z1874 37),(R u56 Z2813 56),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4142,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1026,(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨Z188,(R u32 Z1187 32),(R u106 Z2148 106),Z3261⟩,⟨(R u79 Z543 79),(R u85 Z1482 85),Z2416,Z3872⟩,⟨(R u79 Z812 79),Z1761,Z2641,Z4026⟩⟩,⟨⟨⟨Z87,(R Z4165 u126 126),Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z378 u136 136),(R (R Z1233 u96 96) u120 120),Z2207,Z3351⟩,⟨Z594,Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3917⟩,⟨Z898,Z1808,(R Z2694 u120 120),Z4047⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1083 21),(R u56 Z2017 56),Z3105⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3524⟩,⟨(R u14 Z672 14),(R u32 Z1609 32),(R Z2487 u108 108),Z3939⟩,⟨Z930,Z1848,(R u56 Z2766 56),Z4094⟩⟩,⟨⟨Z172,(R u21 Z1140 21),Z2050,Z3211⟩,⟨Z499,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2383,Z3689⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),(R Z2592 u122 122),Z4002⟩,⟨Z985,(R u101 Z1890 101),Z2824,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
