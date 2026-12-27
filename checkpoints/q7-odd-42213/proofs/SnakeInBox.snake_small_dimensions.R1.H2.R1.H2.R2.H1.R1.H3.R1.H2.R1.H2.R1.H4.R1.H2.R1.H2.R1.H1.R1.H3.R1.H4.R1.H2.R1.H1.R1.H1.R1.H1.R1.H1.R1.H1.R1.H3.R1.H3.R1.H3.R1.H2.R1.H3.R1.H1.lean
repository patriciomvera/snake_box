import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2693038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228003) (lf 57349) (lf 57349)) (lf 6912548903) (lf 15638077637) (lf 128108608659625)) (node (node (lf 9731907719) (lf 16644292728) (lf 9731907719) (lf 9731907719)) (lf 12685025453) (lf 13893165199) (lf 62129856946257)) (node (node (lf 1220629) (lf 1925187) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 423386199232135190) (lf 1007675)) (node (lf 155037179535378) (lf 516155) (lf 122610245099679) (lf 3244321))) (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 12175328519692063703106) (lf 16712016041)) (node (node (lf 9731940485) (lf 15301640227) (lf 9731940485) (lf 9731940485)) (lf 4228243471) (lf 14027448465) (lf 9445818464107209818288)) (node (node (lf 117110136283283) (lf 136353669906516) (lf 117110136283283) (lf 117110136283283)) (lf 4228276263) (lf 6376087635) (lf 8255299647)) (node (lf 120958896783508) (lf 140750240546992) (lf 141302345490653) (lf 3326251))) (node (node (node (lf 1105927) (lf 16912613392) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 116559507521576) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 6107619411) (lf 2023651)) (node (node (lf 47830433718279) (lf 16913268832) (lf 47830433718279) (lf 47830433718279)) (lf 1116994424494424216) (lf 1567303803656110156) (lf 17249018081)) (node (lf 319523) (lf 11953940561512599404548) (lf 59380406698020) (lf 3293509))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 5436465223) (lf 62129856897071)) (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 50583239688212) (lf 16980549813)) (node (node (lf 18143619768341) (lf 2064491) (lf 18143619768341) (lf 18143619768341)) (lf 12685107381) (lf 16980353237) (lf 3178765)) (node (lf 88255274414894044026257412) (lf 12027736546106338197510) (lf 61029808136231) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 114362498449544) (lf 16712016103)) (node (node (lf 84122371432581) (lf 12080021539) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 1712209) (lf 62129789829200)) (node (node (lf 29138736029701) (lf 16107724912) (lf 29138736029701) (lf 29138736029701)) (lf 32988906012692) (lf 122609976533143) (lf 1135045110511911098)) (node (lf 14698143899) (lf 105015844126878) (lf 1008928926708908190) (lf 3195173))) (node (node (node (lf 4630814725) (lf 98965710602256) (lf 4630814725) (lf 4630814725)) (lf 26391030824968) (lf 1925325) (lf 909419)) (node (node (lf 13758734477) (lf 876579) (lf 13758734477) (lf 13758734477)) (lf 12819243183) (lf 16174948557) (lf 1007699)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 4161159206) (lf 16846135515) (lf 8188182590)) (node (lf 122608365592719) (lf 581699) (lf 1153045214564942032) (lf 3309873))) (node (node (node (lf 4764803079) (lf 92369177608216) (lf 4764803079) (lf 4764803079)) (lf 368675) (lf 14027432133) (lf 139104396091597)) (node (node (lf 1771031555610981269512) (lf 126455112319016) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11215841098488869093392) (lf 14698586323) (lf 2056403)) (node (node (lf 10256777027746147745798) (lf 131956697071716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 8254890043) (lf 15101305051) (lf 3187075)) (node (lf 1368227) (lf 15369674949) (lf 130307766132901) (lf 3227975))) (node (node (node (lf 13356032135) (lf 11275583528) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 7449731143) (lf 7449927727)) (node (node (lf 1812127763) (lf 136351522422836) (lf 1812127763) (lf 1812127763)) (lf 16174686353) (lf 1098999269653364884) (lf 16712130791)) (node (node (lf 17593863946260) (lf 16913465464) (lf 17593863946260) (lf 17593863946260)) (lf 16980091067) (lf 6510338139) (lf 3244303)) (node (lf 125906229469349) (lf 15503909063) (lf 60480052314150) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 127557309071496) (lf 16175145189)) (node (node (lf 10268778629) (lf 1335363) (lf 10268778629) (lf 10268778629)) (lf 8707709976289488437388) (lf 62128917192781) (lf 132507192107185)) (node (node (lf 10182836929063844724740) (lf 2064579) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 101716973740181) (lf 1108003719927611542) (lf 139104127525053)) (node (lf 981886983952621714) (lf 17248542897) (lf 53332690051153) (lf 3227943))) (node (node (node (lf 13221568645) (lf 117657408552976) (lf 13221568645) (lf 13221568645)) (lf 97318121808009) (lf 1794243) (lf 1958123)) (node (node (lf 96216999387271) (lf 16107044899) (lf 96216999387271) (lf 96216999387271)) (lf 16040452263) (lf 16175079633) (lf 679987)) (node (node (lf 14295408773) (lf 136353804124246) (lf 14295408773) (lf 14295408773)) (lf 12416622761) (lf 14698569883) (lf 141304224751857)) (node (lf 999903581552459918) (lf 1630403) (lf 6913040483) (lf 3277117))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 14832738501) (lf 139104127590573)) (node (node (lf 2951695242168969052168) (lf 136350717116456) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11879702673) (lf 14698569875) (lf 1728691)) (node (node (lf 118208171548823) (lf 15772467302) (lf 118208171548823) (lf 118208171548823)) (lf 12819341499) (lf 123709890928845) (lf 3260675)) (node (lf 29140078370853) (lf 117111747289221) (lf 8707908163813707907236) (lf 3195211))) (node (node (node (lf 22541666164743) (lf 14228373588) (lf 22541666164743) (lf 22541666164743)) (lf 4094042157) (lf 7449731087) (lf 132507192058031)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 1761367) (lf 1153058410315284712)) (node (lf 101715094462613) (lf 1548461) (lf 6376087639) (lf 3211543)) (node (lf 125905692565637) (lf 118211393151111) (lf 9076870068535266394278) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 876621) (lf 15638241449)) (node (node (lf 11342585993) (lf 14362001443) (lf 11342585993) (lf 11342585993)) (lf 7449485359) (lf 12396644407632502292496) (lf 141303419314353)) (node (node (lf 99516071190675) (lf 126458065109076) (lf 99516071190675) (lf 99516071190675)) (lf 9002857885867424759956) (lf 6376104027) (lf 9445872513899808129212)) (node (lf 14832328845) (lf 104466222612656) (lf 53332622934096) (lf 3195179))) (node (node (node (lf 11074183301) (lf 9664552976) (lf 11074183301) (lf 11074183301)) (lf 128105521225897) (lf 5436448837) (lf 62129722662989)) (node (node (lf 113811198713999) (lf 2064547) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 1728595) (lf 2007267)) (node (node (lf 1237015) (lf 15033262176) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 53332555817045) (lf 17249050865)) (node (lf 158336117121048) (lf 55531042086981) (lf 59930162520101) (lf 3178821))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 936828446616682632) (lf 116560312827956) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318390276241) (lf 51132995510293) (lf 16712114389)) (node (node (lf 711652314142883974) (lf 16107044971) (lf 711652314142883974) (lf 711652314142883974)) (lf 9224227824150620029082) (lf 15101305037) (lf 3178761)) (node (lf 55528088969221) (lf 56630687948871) (lf 1892455) (lf 3342667))) (node (node (node (lf 9739988966106397196292) (lf 15436333158) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234853) (lf 16040730831) (lf 1080995317913796782)) (node (node (lf 12013723795) (lf 15301640259) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 51682885648454) (lf 1153058410315186360)) (node (lf 101165338640520) (lf 139100905971885) (lf 123710025195679) (lf 3277083)) (node (lf 8412526040113556504708) (lf 15637995717) (lf 9076870067985174806694) (lf 3293535))))) (node (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (lf 3154436103) (lf 14027366537) (lf 136905372803303)) (node (node (lf 92919001325703) (lf 2064542) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 16040845519) (lf 62129856946225)) (node (node (lf 29138736029715) (lf 1597547) (lf 29138736029715) (lf 29138736029715)) (lf 29140480991253) (lf 122609976631495) (lf 16980599003)) (node (lf 155037179789339) (lf 516143) (lf 122609976598687) (lf 3293473))) (node (node (node (lf 1409392645) (lf 10604380176) (lf 1409392645) (lf 1409392645)) (lf 26391030841380) (lf 1695949) (lf 9150666052579048063144)) (node (node (lf 11611021453) (lf 15302156388) (lf 11611021453) (lf 11611021453)) (lf 7449600047) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 10268876933) (lf 16913170516) (lf 10268876933) (lf 10268876933)) (lf 4228276247) (lf 8255168603) (lf 8255168575)) (node (lf 120958896783500) (lf 140750106329264) (lf 1153045214564942032) (lf 3178801))) (node (node (node (lf 1006706695) (lf 10604445720) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123400) (lf 7315628109) (lf 139104396091621)) (node (node (lf 26940249612301) (lf 117659019165736) (lf 26940249612301) (lf 26940249612301)) (lf 62125695672361) (lf 5839151123) (lf 2023635)) (node (node (lf 5838675991) (lf 126459138850916) (lf 5838675991) (lf 5838675991)) (lf 1531963) (lf 1567305453124878412) (lf 17248952545)) (node (lf 417827) (lf 14295867589) (lf 55531914428452) (lf 3342661))) (node (node (node (lf 13355835527) (lf 16912678936) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 6376005711) (lf 7584211023)) (node (node (lf 1543675923) (lf 12080472116) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 121510330671253) (lf 16443547861)) (node (node (lf 13745439023113) (lf 2064619) (lf 13745439023113) (lf 13745439023113)) (lf 1548475) (lf 16980353229) (lf 3244301)) (node (lf 99517413531813) (lf 14430101703) (lf 60480052543558) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 1044949476048404616) (lf 136904835915945)) (node (node (lf 92918464454789) (lf 12080930868) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 62128917192783) (lf 62129789829168)) (node (node (lf 46730922074117) (lf 16643981379) (lf 46730922074117) (lf 46730922074117)) (lf 29140413874196) (lf 1108007568553951430) (lf 139105067180253)) (node (lf 14698111123) (lf 12819341489) (lf 1008928926440472734) (lf 3227941))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 1695939) (lf 876643)) (node (node (lf 918828891648401540) (lf 1925155) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040468655) (lf 14027432081) (lf 1007667)) (node (node (lf 117108257235077) (lf 14362173526) (lf 117108257235077) (lf 117108257235077)) (lf 4161159190) (lf 14832853147) (lf 8188051518)) (node (lf 855771350710796430) (lf 680003) (lf 140752589668560) (lf 3326257))) (node (node (node (lf 1543626759) (lf 98966247473176) (lf 1543626759) (lf 1543626759)) (lf 483373) (lf 14832771277) (lf 139104396091565)) (node (node (lf 2951623176328392572936) (lf 11275165736) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11216124826914795126800) (lf 14295916691) (lf 2056371)) (node (node (lf 87421443301523) (lf 136354743648356) (lf 87421443301523) (lf 87421443301523)) (lf 4228341787) (lf 139103053766869) (lf 3195139)) (node (lf 1466531) (lf 14295801989) (lf 128108474179749) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 12080889908) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 5302181903) (lf 7449731119)) (node (node (lf 3422740499) (lf 16912908340) (lf 3422740499) (lf 3422740499)) (lf 8855234388183685070992) (lf 1098995421161226388) (lf 16712130775)) (node (lf 13745371906056) (lf 12685058221) (lf 53332690001999) (lf 3178773)) (node (lf 125905424130181) (lf 14430036103) (lf 128108608413863) (lf 3342675)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 647245) (lf 132506789388457)) (node (node (lf 11342520453) (lf 1597603) (lf 11342520453) (lf 11342520453)) (lf 3288719399) (lf 53331750395921) (lf 141303419363537)) (node (node (lf 10182981044251920580612) (lf 117661971955796) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 101716973625493) (lf 1108007568553853078) (lf 9445872513900345131228)) (node (lf 10403094669) (lf 12685090993) (lf 53332690051105) (lf 3260711))) (node (node (node (lf 10000375941) (lf 123154966773776) (lf 10000375941) (lf 10000375941)) (lf 128104984289445) (lf 1925339) (lf 1925347)) (node (node (lf 113809185431687) (lf 16107462768) (lf 113809185431687) (lf 113809185431687)) (lf 12819226767) (lf 15101206673) (lf 67076786634802)) (node (node (lf 14295670933) (lf 16913186902) (lf 14295670933) (lf 14295670933)) (lf 12416622745) (lf 16846119067) (lf 141304224751841)) (node (lf 999903581552427150) (lf 1728707) (lf 106993846205060452603936802) (lf 3309885))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 876591) (lf 15906480325) (lf 139104127393965)) (node (node (lf 2951695242168969035784) (lf 16912810024) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16174686383) (lf 1744981) (lf 9224480056518695862450)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 12685107355) (lf 139103322218709) (lf 3293443)) (node (lf 55528357437477) (lf 125908377182341) (lf 9003056068993060733092) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 14362591318) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 4058707078566841466894) (lf 132507191861423)) (node (node (lf 10403094675) (lf 14362894422) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 52232641470535) (lf 9445854497302812360888)) (node (lf 828746454143238280) (lf 16980091053) (lf 6376054863) (lf 3277079)) (node (lf 125906229436549) (lf 127008023044231) (lf 8781695141208057757862) (lf 3293533)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 745551) (lf 16712081641)) (node (node (lf 11342651529) (lf 14362632278) (lf 11342651529) (lf 11342651529)) (lf 4228243495) (lf 12396716465226540220432) (lf 9445818464107210014928)) (node (node (lf 117108257235091) (lf 14227955796) (lf 117108257235091) (lf 117108257235091)) (lf 9002839869819446395028) (lf 6241869907) (lf 9335178535360133824700)) (node (lf 14832279693) (lf 1153025970829459632) (lf 53332622934048) (lf 3244331))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 6789194545579406164104) (lf 6241787981) (lf 62129722662957)) (node (node (lf 96217938911367) (lf 98967321215016) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 5839167571) (lf 2007251)) (node (node (lf 1677910035) (lf 15772418144) (lf 1677910035) (lf 1677910035)) (lf 16711622825) (lf 53332555767885) (lf 17249050849)) (node (lf 158336117121040) (lf 46734412128261) (lf 55531981545509) (lf 3195205))) (node (node (node (lf 11208302727) (lf 10201423896) (lf 11208302727) (lf 11208302727)) (lf 1417379) (lf 15906480269) (lf 1957999)) (node (node (lf 936845489248256140) (lf 117659824472116) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030833321) (lf 50583239802948) (lf 16712114357)) (node (node (lf 963853893275631750) (lf 16108052592) (lf 963853893275631750) (lf 963853893275631750)) (lf 1548349) (lf 16980386013) (lf 3211529)) (node (lf 55528894341157) (lf 56630687883271) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 9740061023700435124228) (lf 1294443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4094009357) (lf 14027448463) (lf 1080995317913600174)) (node (node (lf 12013756563) (lf 15302418532) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 51682885648406) (lf 1153058410180968632)) (node (lf 101165338624136) (lf 16980091061) (lf 123710025162959) (lf 3293467)) (node (lf 1368103) (lf 15638077639) (lf 132506789404901) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 15638077577) (lf 16175145191)) (node (node (lf 10268778631) (lf 11274616867) (lf 10268778631) (lf 10268778631)) (lf 12684992677) (lf 16040714383) (lf 62129856716849)) (node (node (lf 46730922074131) (lf 1925315) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 122609976631447) (lf 16980598971)) (node (lf 10671579283) (lf 12819325087) (lf 1008928926708973774) (lf 3326241))) (node (node (node (lf 2483200005) (lf 10939924496) (lf 2483200005) (lf 2483200005)) (lf 22542538801160) (lf 1679555) (lf 1925227)) (node (node (lf 13758505101) (lf 15435874339) (lf 13758505101) (lf 13758505101)) (lf 4058562945784431820814) (lf 132505178595473) (lf 9445818463007429755056)) (node (node (lf 12147957909) (lf 123159664394326) (lf 12147957909) (lf 12147957909)) (lf 3422871575) (lf 4501428942933745877018) (lf 7449862207)) (node (lf 120958896734348) (lf 1597507) (lf 123709958095056) (lf 3211569))) (node (node (node (lf 1543577607) (lf 10200834072) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034107016) (lf 6241755149) (lf 132507057823949)) (node (node (lf 26940249612297) (lf 123156577386536) (lf 26940249612297) (lf 26940249612297)) (lf 62125695672337) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 5838659603) (lf 15301697636) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 123709890978005) (lf 1157563659344281824)) (node (lf 811043) (lf 15369609413) (lf 59380406452260) (lf 3162439))) (node (node (node (lf 11208417415) (lf 1294371) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 7449747535) (lf 7584210991)) (node (node (lf 1812111379) (lf 15772057652) (lf 1812111379) (lf 1812111379)) (lf 16174686377) (lf 1098999269653364932) (lf 16443547829)) (node (node (lf 18143619768329) (lf 136355548954736) (lf 18143619768329) (lf 18143619768329)) (lf 16980091067) (lf 1826911) (lf 3293453)) (node (lf 125905692598437) (lf 15503843527) (lf 60480052543526) (lf 3227987)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 127556637982856) (lf 15638257833)) (node (node (lf 9731907717) (lf 548899) (lf 9731907717) (lf 9731907717)) (lf 15906349229) (lf 53331750412305) (lf 62129789599792)) (node (node (lf 46732801155093) (lf 16644595832) (lf 46732801155093) (lf 46732801155093)) (lf 32988905898004) (lf 999917328870719638) (lf 141304224653533)) (node (lf 102815008776339) (lf 12819308721) (lf 1004422578034032798) (lf 3309861))) (node (node (node (lf 10000343173) (lf 13087408144) (lf 10000343173) (lf 10000343173)) (lf 97318121824393) (lf 1794255) (lf 1007723)) (node (node (lf 1216014783430647814) (lf 1335403) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12819226791) (lf 132506252353741) (lf 811091)) (node (node (lf 117110136316053) (lf 15772336214) (lf 117110136316053) (lf 117110136316053)) (lf 3355754518) (lf 14967070931) (lf 67077592039486)) (node (lf 999886538786652302) (lf 811075) (lf 140752589652176) (lf 3178813))) (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 876589) (lf 15906513101) (lf 132507057627309)) (node (node (lf 2951695233922430500872) (lf 15771959336) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702697) (lf 14698602707) (lf 1859795)) (node (node (lf 118207768879251) (lf 16913301604) (lf 118207768879251) (lf 118207768879251)) (lf 8254906427) (lf 14832853205) (lf 3227907)) (node (lf 1859747) (lf 15369543813) (lf 9003074085041039229124) (lf 3342663))) (node (node (node (lf 1122313) (lf 1294403) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 7449862223) (lf 110620845065368920025317422)) (node (node (lf 5570224147) (lf 14227767363) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 9003002017000365523092) (lf 16577781975)) (node (lf 17593863946248) (lf 1548469) (lf 6510338135) (lf 3227925)) (node (lf 99517413499013) (lf 15503777927) (lf 131407143297191) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 630851) (lf 16712016101)) (node (node (lf 92919001391241) (lf 14227767331) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 62127843418129) (lf 132507057856721)) (node (node (lf 10182981059645083369476) (lf 123159530176596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 6936804533563976614036) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (lf 12684845205) (lf 17248526513) (lf 53332689952801) (lf 3309863))) (node (node (node (lf 11074117765) (lf 125353990062096) (lf 11074117765) (lf 11074117765)) (lf 101716168319113) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 96217938927759) (lf 16644333688) (lf 96217938927759) (lf 96217938927759)) (lf 16040583343) (lf 16174948497) (lf 2023669)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 16711622837) (lf 9224371956933029675162) (lf 17249050873)) (node (lf 53328528744465) (lf 1859779) (lf 15504023779) (lf 3326269))) (node (node (node (lf 2582715319200744800263) (lf 123155503644696) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 483363) (lf 13758931085) (lf 8855504637150434525356)) (node (node (lf 97316511015053) (lf 12080144436) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849681) (lf 51132995625029) (lf 16980582645)) (node (node (lf 118208171532435) (lf 136354877866086) (lf 118208171532435) (lf 118208171532435)) (lf 12819325083) (lf 15101305045) (lf 3326211)) (node (lf 29139809902597) (lf 8412670172895966150788) (lf 9003074083391570215076) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 15033679968) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 14027448519) (lf 131407143362735)) (node (node (lf 12013707411) (lf 15033172035) (lf 12013707411) (lf 12013707411)) (lf 483379) (lf 52232641470487) (lf 1153058410315284664)) (node (lf 84122707067016) (lf 2072765) (lf 12913153249393756520526) (lf 3326231)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 9076843046387410583718) (lf 3342685)))) (node (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 876623) (lf 136905372803241)) (node (node (lf 1155085) (lf 15033172003) (lf 1155085) (lf 1155085)) (lf 3154436111) (lf 15101206735) (lf 9445818464107210014896)) (node (node (lf 12147925139) (lf 15772319828) (lf 12147925139) (lf 12147925139)) (lf 9002857884217955877012) (lf 8255152219) (lf 9445872510601273245884)) (node (lf 103364428988556) (lf 140750240579768) (lf 53332622835744) (lf 3260715))) (node (node (node (lf 13221798021) (lf 131951059927056) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123428) (lf 7315529805) (lf 62129722466349)) (node (node (lf 113811198828687) (lf 11274838056) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 6107603027) (lf 2007219)) (node (node (lf 47830433718291) (lf 131956428636256) (lf 47830433718291) (lf 47830433718291)) (lf 16711622809) (lf 1567305453124927572) (lf 141303956250849)) (node (lf 1335331) (lf 55531042021381) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 13355786375) (lf 15771828248) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 8707854109071898083468) (lf 7584211047)) (node (node (lf 936845489248256136) (lf 123157382692916) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879686289) (lf 50583239802900) (lf 16980549861)) (node (node (lf 963857191810515078) (lf 16643981419) (lf 963857191810515078) (lf 963857191810515078)) (lf 173726931304492) (lf 139103053717709) (lf 3227913)) (node (lf 55528894275589) (lf 12027736550504854511682) (lf 61029808365607) (lf 3211601))) (node (node (node (lf 9740061028098481635332) (lf 1925278) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 7315365933) (lf 14966972615) (lf 1076488969238724782)) (node (node (lf 14161240211) (lf 15435874371) (lf 14161240211) (lf 14161240211)) (lf 12550824083) (lf 47834259308566) (lf 2056315)) (node (lf 1269787) (lf 16980091053) (lf 123710025162911) (lf 3326235)) (node (lf 3154452519) (lf 14027382921) (lf 136904835916005) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 6912532487) (lf 127557309087940) (lf 132506789404841)) (node (node (lf 11342520455) (lf 11275624488) (lf 11342520455) (lf 11342520455)) (lf 11611185293) (lf 8781650092566125265038) (lf 62129722499121)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 32988906012708) (lf 118211661586583) (lf 16846119099)) (node (lf 12550660251) (lf 12819226783) (lf 1008928926708973726) (lf 3178789))) (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (lf 26391030841352) (lf 1794253) (lf 893035)) (node (node (lf 13758472325) (lf 15436374118) (lf 13758472325) (lf 13758472325)) (lf 11879702695) (lf 15101206733) (lf 1007715)) (node (node (lf 14295441557) (lf 125358687682646) (lf 14295441557) (lf 14295441557)) (lf 4228177943) (lf 14967087323) (lf 8188182622)) (node (lf 105014032031887) (lf 565315) (lf 140752589668572) (lf 3244337))) (node (node (node (lf 2617319431) (lf 10939990040) (lf 2617319431) (lf 2617319431)) (lf 385069) (lf 3984911095072614285324) (lf 132507057823917)) (node (node (lf 44533509529617) (lf 125355600674856) (lf 44533509529617) (lf 44533509529617)) (lf 62125695639569) (lf 14430150867) (lf 2056419)) (node (node (lf 5838659591) (lf 15772450916) (lf 5838659591) (lf 5838659591)) (lf 4094124083) (lf 139103322218715) (lf 3162371)) (node (lf 1351843) (lf 13758931077) (lf 130307766132933) (lf 3211591))) (node (node (node (lf 13355901063) (lf 1335454) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 6375989319) (lf 7449927759)) (node (node (lf 5570207763) (lf 131953475846196) (lf 5570207763) (lf 5570207763)) (lf 132503030800529) (lf 990909030104334484) (lf 16443416757)) (node (node (lf 18143619751945) (lf 16913399920) (lf 18143619751945) (lf 18143619751945)) (lf 139100906021045) (lf 53332690034775) (lf 3211535)) (node (lf 99517145063557) (lf 13893165191) (lf 56631426072614) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 127004935774343) (lf 127557309087880) (lf 136905372803301)) (node (node (lf 92919001325701) (lf 1597475) (lf 92919001325701) (lf 92919001325701)) (lf 15906218125) (lf 62127843434513) (lf 62129655382064)) (node (node (lf 46732801122309) (lf 2064451) (lf 46732801122309) (lf 46732801122309)) (lf 101716973740197) (lf 1108007568553951382) (lf 139104664395965)) (node (lf 120407194820755) (lf 17248542905) (lf 1843297) (lf 3211559))) (node (node (node (lf 11074084997) (lf 116557896908816) (lf 11074084997) (lf 11074084997)) (lf 128104984289447) (lf 1925327) (lf 1941739)) (node (node (lf 87420906365063) (lf 1925283) (lf 87420906365063) (lf 87420906365063)) (lf 11745419407) (lf 132505178579089) (lf 811059)) (node (node (lf 12147925125) (lf 131955757547606) (lf 12147925125) (lf 12147925125)) (lf 4161060886) (lf 14967070875) (lf 7382745150)) (node (lf 999903581552459926) (lf 1614019) (lf 1859683) (lf 3244349))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (lf 385059) (lf 14027432077) (lf 139104127590605)) (node (node (lf 2951695242168969052172) (lf 131952670539816) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132503030849705) (lf 14430134419) (lf 1859763)) (node (node (lf 87421443301511) (lf 15435915366) (lf 87421443301511) (lf 87421443301511)) (lf 4501284810151336230938) (lf 16980353243) (lf 3252619)) (node (lf 1351717) (lf 125908377247941) (lf 9003074085041039229092) (lf 3162443))) (node (node (node (lf 13745036271623) (lf 1597598) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 6375989263) (lf 132507192058063)) (node (node (lf 3025491222364862709779) (lf 14228676692) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 434227) (lf 1098999269653250196) (lf 2039929)) (node (lf 17593863929864) (lf 16980091061) (lf 6510338127) (lf 3277077)) (node (lf 125906229502117) (lf 127008023109831) (lf 9076870068535266394310) (lf 3244381)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 1035923583015338118) (lf 745549) (lf 136904835899561)) (node (node (lf 10268844169) (lf 14228414548) (lf 10268844169) (lf 10268844169)) (lf 3288719375) (lf 62128917192721) (lf 141303419347121)) (node (node (lf 10268876947) (lf 125358553464916) (lf 10268876947) (lf 10268876947)) (lf 9002857885867424759972) (lf 1794139) (lf 9445872513900345000124)) (node (lf 14832328853) (lf 17248493745) (lf 53332555735073) (lf 3162411))) (node (node (node (lf 13221601413) (lf 126453501706256) (lf 13221601413) (lf 13221601413)) (lf 101716705222793) (lf 1679437) (lf 1941613)) (node (node (lf 113810124972175) (lf 2064419) (lf 113810124972175) (lf 113810124972175)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 2056437)) (node (node (lf 7822230218758660702340) (lf 126458870415456) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614280873) (lf 1810525) (lf 141304224686305)) (node (lf 158331889188880) (lf 1613893) (lf 1876069) (lf 3350935))) (node (node (node (lf 9597689991) (lf 125354526933016) (lf 9597689991) (lf 9597689991)) (lf 10994736881380318609442) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 792713258540826760) (lf 13087703092) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686313) (lf 46734814781461) (lf 16712114405)) (node (node (lf 118208171532423) (lf 16913317990) (lf 118208171532423) (lf 118208171532423)) (lf 16845856923) (lf 139103322218701) (lf 3350935)) (node (lf 55528894308389) (lf 1630279) (lf 9003074085041038983332) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 15302115428) (lf 22541666230281) (lf 22541666230281)) (lf 3020201997) (lf 14966989007) (lf 1080995317913796814)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 417811) (lf 52232641372183) (lf 1121531563521933496)) (node (lf 101165338640532) (lf 12685058221) (lf 123710025195735) (lf 3244315)) (node (lf 8412490009117514285188) (lf 14027382981) (lf 9076870068535266164902) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 876635) (lf 16175145129)) (node (node (lf 1207006484530044932) (lf 15033720928) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 7449468967) (lf 16174948559) (lf 8892402629997261095088)) (node (node (lf 14295408787) (lf 131955623329876) (lf 14295408787) (lf 14295408787)) (lf 9002857885867424645268) (lf 6241869851) (lf 8255299679)) (node (lf 120956615032972) (lf 140750240579760) (lf 53332488618016) (lf 3309867))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 6241755205) (lf 13429734148749316948012)) (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688721) (lf 5704933395) (lf 2056439)) (node (node (lf 1677910023) (lf 136354475212896) (lf 1677910023) (lf 1677910023)) (lf 136901614182553) (lf 1567305453124927564) (lf 17249018097)) (node (lf 303139) (lf 11953868503918561476612) (lf 59380406698052) (lf 3260741))) (node (node (node (lf 10134610055) (lf 131951596797976) (lf 10134610055) (lf 10134610055)) (lf 1925293) (lf 1695823) (lf 62129856897103)) (node (node (lf 936845489248239752) (lf 125356405981236) (lf 936845489248239752) (lf 936845489248239752)) (lf 16174686381) (lf 46734747664404) (lf 16980549845)) (node (node (lf 1253401) (lf 16644923512) (lf 1253401) (lf 1253401)) (lf 173726931255340) (lf 14832804045) (lf 3326217)) (node (lf 88255274378863047984037892) (lf 12027664488512300269574) (lf 56631493189671) (lf 3244369))) (node (node (node (lf 92918464454791) (lf 16107421808) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 16040714439) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 15436636262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837768498751226002) (lf 51682885550102) (lf 1007707)) (node (lf 155035032051730) (lf 1564735) (lf 123710025097375) (lf 3178785)) (node (lf 2751782919) (lf 15637995657) (lf 15638257893) (lf 3195235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a24b5c5610e35 0x1af418f496d821a 0x7b41bb8315862a 0x79c18a496f825e) (w 0x12ec27d4971825e 0x25d6354872a92e7 0x1c624bbc4550155 0xc2238cc71d0d6e)) (q (w 0x25e6177871d821a 0xdb44bdc3330631 0x179c357832c92fb 0x174435c85d692ff) (w 0xe0c0fe83288ba3 0x1e1c3cd81df04ae 0x1d1c3a687490e9e 0x50c0b445d7800a))) (q (q (w 0x260e35884fa9303 0x13a401d811f0031 0x1aec273498589ca 0x1b2427444e789de) (w 0x261e36f871309df 0x13724c4c2ef0655 0x4740ce498b8976 0x53c00c498d830a)) (q (w 0x1b0c289498f8296 0x15ec1f1850d8a1a 0x26461e584ea8a27 0x20543c94993826a) (w 0x23ac32188de8f27 0x190c48b499591ce 0x25024cbc91f1246 0x9aa4ccc7350e82)))) (q (q (q (w 0x178a4cdc385070e 0xce40bc499d8b62 0x1bec35a86f8933f 0x1bee40f87d08df3) (w 0x268619e833911a1 0x1bc24d1c6d50de1 0xfac03549a58db2 0x26a631086f8934f)) (q (w 0x26ae42b861510c1 0x17324d6c6430b99 0xfa42fa49af8c32 0x26ce1f485109363) (w 0x2684424833b10c1 0x26de00e830a936b 0x1c9a4dcc57d0a1d 0x26f627c89bb8d52))) (q (q (w 0x26fe19983311091 0x137a4e0c3c309c9 0x251c13549c38976 0x27160e381e303d2) (w 0x1be24e3c3eb0a19 0x1b1418c49c98c36 0x27363b881489397 0x21a24e7c2d704d5)) (q (w 0xbbc18549d18672 0xa8414e832893a7 0x27561e184e6853b 0x1c6a4ebc2e50745) (w 0x12c42d649d988b6 0x14dc31b871a93b7 0x1b6c36a88ea93bb 0x2786321871893bf))))) (q (q (q (q (w 0x278e35e86cb0e29 0x279636a86df1241 0x279e19983391175 0x27a637086df11b1) (w 0x27ae473812d123d 0x10843cf87fb0fad 0x1bac37a49ed84ae 0x27c617d831893df)) (q (w 0x11c44de49f38242 0x188437b447188d6 0x27d61f58018937b 0x1c5a4fbc1e30629) (w 0x27ee37089f986de 0x1e8612b87570f41 0x13a24fec6bb0a21 0x1abc2e149ff898e))) (q (q (w 0x280e1eb84f89403 0xb5c502c70504d5 0x19743974a07859a 0x282e36f84e89413) (w 0x157c21a4a0d8ac2 0x11242074a0f8a9a 0x1d5c3ba4a11881a 0x284e13f826a8eeb)) (q (w 0x243645a890d0031 0x28562b186490e31 0x1a2250bc3eb0a21 0xec44fa4a198cba) (w 0x71c0e4824093eb 0x287631b87189437 0x1caa50fc57d0a19 0x1aac3954a218dfe)))) (q (q (q (w 0x289635884de9447 0x90a3cfc79f04ad 0x27ea513c60d041e 0x114c34d4a298ab6) (w 0x149c22884349457 0x28b62d585ad08fa 0x62e268818b0a69 0x62517c12502f5)) (q (w 0x534437c86710de 0x21ca518c15102a6 0x28c444d88f3131e 0x187c1728242931f) (w 0x28d61ba83a29467 0xcd4109826305fd 0x261251bc1c90676 0x14a43694985941e))) (q (q (w 0xf0c09884e68a53 0x132c21a80190abe 0x27524c2c9850992 0x25c0ba4a0f8abe) (w 0x122403684109473 0x28f6091817a9477 0x6ac23e852f0b09 0xf242e94a3f8366)) (q (w 0x1c1e38386d29483 0xc22521c56d09f1 0xf944c24a458d62 0x217403481c90762) (w 0x206c3a649858db2 0x2926002879b148f 0x17342e982890cad 0xd9c1bc826a9497)))))) (q (q (q (q (q (w 0x1452387d286cf 0xa41124a478842 0x293e1778306949b 0x1702528c81b0fa5) (w 0x153c29a4a538d4e 0x295e0c4853494ab 0x173252ac18914a9 0x1abc1944a598c9e)) (q (w 0x2976177832894b7 0xda61b4837d04d5 0x1d5252fc1d70b85 0x1ac419447558eae) (w 0x136c35685be8eaf 0x298e25d8a4294c3 0x27c20adc0f702b5 0x1bf439549f1823a))) (q (q (w 0x75c1114a6586fe 0xfa4531885294cf 0x26161eb898510a2 0x29a626e80e502fd) (w 0x1712535c6e90de1 0xd6c1cf4a6d83ae 0x29c625d84f894df 0x196435182830d35)) (q (w 0x50c27f4a738d36 0xf5c53bc56d14eb 0xe841b8899a94f3 0xa9c1094a7b8746) (w 0x125c2ce4a7d8392 0x1d3c3a6800494ff 0x1d3e36b85cc8e9b 0x2a0615682a70735)))) (q (q (q (w 0x2a0e18586b109b9 0xe7a542c1fb0449 0x6ba543c2ad054e 0x1dc0b64a89830e) (w 0x2a362b688729517 0x9aa547c10109c1 0x61c0d14a91841a 0x2a5608689d29527)) (q (w 0x2a0a524ca4904ad 0x1e6c12b4a97821a 0x1f4e3e984208f37 0x2a661bb836104d5) (w 0x27ec54dc6cb0639 0x28de51b86d2953b 0xc6254fc5370349 0x4341854aa1850a))) (q (q (w 0x2a9605182909547 0xc72553c0a10349 0x19442e74aa985da 0x1d243a380049557) (w 0x1d261b683188e8f 0x2612556c14309f9 0x26161f4893314f2 0x2a8a53cc4bb1559)) (q (w 0x1bda557c1bf0386 0x4fc0b64ab1866a 0x1bc439a89849567 0x17ac37489850daa) (w 0x2ad6177832c930b 0x5ba55bc3d30ba5 0x75c1124ab98212 0x2af60c281a09577))))) (q (q (q (q (w 0x139255fc0a301b5 0xf4c2734ac188ae 0x2b162b688c29587 0x56e0d8815b0365) (w 0x1ba437b833d1309 0x22406c49858bd6 0x2b2609c8172958f 0x13a2565c6d90ded)) (q (w 0x6240d04acd8ac2 0x2b460c281aa959f 0x248c1f48a631265 0xf5c4c286d50db2) (w 0x298e09c832c930b 0x2b2a569c0f30359 0x131c2874ad5867e 0x108437d87f695af))) (q (q (w 0x2b1e0508ac68df7 0x5ea56cc2af017d 0x1b6c37b4adb8136 0xd8c1b8826a95bb) (w 0x2b862be85a495bf 0x1a2a571c4530b9d 0xbc2084ae58c6e 0x2ba626384ea95cf)) (q (w 0xc2c575c6af0b81 0x1a8c226869c95db 0x2bc628588da95df 0x2bce27e86ad0bc5) (w 0xe841ce82d11531 0x1c542e4831695eb 0x1be437a86bf0d8a 0x9fc18b4af78db6)))) (q (q (q (w 0x2be614187150d96 0x37257dc1ef1335 0x19743934afd816a 0x2c0636c86f495ff) (w 0x1ba42fe85b50be9 0x2c162bd850a9607 0x2c1e26685770a15 0x2c261b789631531)) (q (w 0x1eea585c5b10bc9 0x2c363ee87bb903e 0x97417c81f7062d 0x2c4623f867a961f) (w 0x1bda589c6ad0bcd 0x8042f44b158c12 0x2c2a58cc65d162f 0x19742f24b1b8cba))) (q (q (w 0x5ec017831a963b 0x19742f14b1f8252 0x2c8e32e868a9643 0x16b2592c6a70bc5) (w 0x1c52593c557094e 0xb7c4cd4b298c6e 0x16aa595c39d0746 0x15ec2d54b2d8afa)) (q (w 0x15642d64b2f8946 0x2cce2a485a69663 0x24451e4b358aee 0x5e40168176966f) (w 0x2cee36b86f69673 0x1be259ec6e90bfa 0x49418a4b3f8c06 0xa9e15383a09683))))))) (q (q (q (q (q (q (w 0x2d0e1b58a991336 0xe741d182dd1335 0xb4405a82b6968b 0xdac54c8b431336) (w 0x1b2c18c4b43968a 0x137c29b81010e2e 0x2c4c27e4b4789b6 0x2d262ad87169627)) (q (w 0xc525a5c18706b1 0x6825a6c02d005e 0x1941094b4f830e 0x190c38a4b51855a) (w 0x247c32e891896a7 0x2d5e39d8a2896ab 0x17d2509c2a91425 0xbe45094b5980ba))) (q (q (w 0xc7e1d18319063e 0xc5a5adc12d09d5 0x17e25aec6b90d9e 0x1d540024b5f8dda) (w 0x2d862bb850c8eab 0x103a5b1c0af01b9 0x2a8418d4b6587da 0x24003815c9543)) (q (w 0x2da601a81a496cf 0x1c525b5c5b10bcd 0x1c6a5b6c6370dfa 0x217a5b7c6370dfa) (w 0x121a5b8c821058e 0xf240fb4b73816e 0x247a5bac31b09d6 0x35a5bbc82f058e)))) (q (q (q (w 0x20d25bcc05b00c2 0xe825bdc949058e 0x154c2744b7d9336 0x2e062b285a696ff) (w 0x291a5c1c5b50bdd 0x17e25c2c3bd0772 0xc42754b878cb6 0x108452887bc9713)) (q (w 0xb7c1d14a518782 0x1b1c2ea436b86d6 0x1c525c6c7131717 0xc6418f86cb0c5e) (w 0x57218fc36f073a 0xa1c0fb415d85f6 0xdc4bb4b8f806a 0x2b660308ad892ef))) (q (q (w 0x2e3a5a8c1c916a1 0x72410a4b8f838e 0xbfe0e582fe842b 0x19f2384c6350e11) (w 0x18c433b467d8c62 0xfd61d883f48cef 0xf5233cc6310cf1 0x72410943d5875e)) (q (w 0x85e0e482168427 0x195233dc6310cf5 0x18bc32b46558c5e 0x196631786588caf) (w 0x7d20fbc1c703ed 0x71c0fc41f5838e 0x2e4637589a483f3 0x2c42509c1c71425))))) (q (q (q (q (w 0x4944be4b118c62 0x1906313864092fb 0x82231fc6270c7d 0xeac26242098382) (w 0xf061d383c0898b 0xf721efc3a907bd 0xea41f043dd8752 0xefe1d383be87c3)) (q (w 0x16ca336c6290cd9 0x6fc0ef45b38c56 0x7860df81e083bf 0x289a517c333145d) (w 0x1b8c5204a27810e 0x2aae36e8aaa9483 0x2c5255bc6e3156d 0x1b9c5ad4b158dd2))) (q (q (w 0x2e3636e8b8c96b7 0x28b21bcc37915f1 0x99c5874a2d875e 0x11c62b9847084cf) (w 0x175a57cc6e1168d 0x1d4c00245d7837e 0x1d2e3a580048ea7 0x95a002c7510009)) (q (w 0x1e6412b47518f2e 0x95e3ce82568f2f 0x10823ccc7cf0841 0x1f54210479d8fa2) (w 0x1f463eb84208f9f 0x1312210c7d90841 0x1f9426247d58fd2 0x1f663f384c48faf)))) (q (q (q (w 0x16ca262c7eb0989 0x20142d947e59002 0x1fa63ff85b28fcf 0x1f122d9c8030b65) (w 0x20743a847c5903a 0x1e6640e87988ea3 0x20223c4c81f0f11 0x207c3a547eb903e)) (q (w 0x1e5e40f87968e97 0x1fa23cec81f0f39 0x206c3ae47e9903e 0x1db640d876c8ebb) (w 0x1e423c5c81b0f15 0x206c3de47919036 0x1f2640d87c88f7b 0x1f923ebc81b0fad))) (q (q (w 0x20543df47e59036 0x1640a80048f7f 0x1f3a12bc81504ad 0x1fec3b247cf902a) (w 0x1dee3fd877a8ecb 0x1f023c1c7fb0f05 0x1fec3e547c18ff6 0x1f863fd87e08f97)) (q (w 0x1fe23f9c7fb0fe5 0x1fec3a947f98ff6 0x1f463fd87d08ea7 0x1df23eac7fb0fa9) (w 0x1edc3af477d8f6e 0x1ed63db87b48ebf 0x1eaa3c2c7b70f09 0x241400c47ab8f6e)))))) (q (q (q (q (q (w 0x10ae21580188f6f 0x621d9c3b30031 0x223c00c43af875e 0x1ffe48180188ff7) (w 0x621d2c3a50031 0xed400c43b18762 0x10962128018876b 0x62218c4310031)) (q (w 0x23ec00c4801917e 0x201647780189007 0x62404c9110031 0x23cc00c48159212) (w 0x207647f80189037 0x6240fc84f0031 0x235c00c484f91ee 0x664168018911f))) (q (q (w 0x10d200bc0170869 0x3421a482d9126 0x4e0098434801b 0x1eda21ac8af1059) (w 0x6f43fd47b7915e 0x1ffe45687fe8ff7 0xed21d2c8910749 0x7143f343b5839a)) (q (w 0x16ce0e285b28fcf 0x1f923f4c1c50fd1 0x221c40047e5838a 0x200e45188029003) (w 0x2022402c8971009 0x22cc40a48099172 0x206e44d881a902b 0x207a40ec8a71039)))) (q (q (q (w 0x227c427481f908e 0x213e445888e905b 0xde200cc8250031 0x75c57643798dc2) (w 0x75c5008306911f 0x132c1e583b29127 0x1b7c2a984e909ce 0xbcc1788a48917f)) (q (w 0x235e186830903aa 0x3400980171219 0x2bac18348ef92be 0x1954146871691e7) (w 0x139c22986c911ef 0x154c4c386df09d2 0x90413f81f891f7 0x23fe107860d144e))) (q (q (w 0x103a481c2ef0611 0x27b2482c4b10c3e 0x170c31382730882 0x197447049098b82) (w 0x79c18d491191ce 0x23de47b87129403 0x2bae16380770451 0x13b2576c1d7060d)) (q (w 0x196c3944b0f876e 0x2e4e176832a968f 0xbe45cac039062d 0xaa4135826784ce) (w 0xc7c1d1839d06f2 0x2e663dc83be972f 0xc545cdcb8f0349 0x12fc25e8a46973b))))) (q (q (q (q (w 0x2e86248859e973f 0x1ab418a81cf0b85 0x2e8e27084db0202 0x115c5d2c2890ca9) (w 0x1b1438a8717062e 0x159428a4ba78d7e 0x2eae51283089753 0x1c6438b82831409)) (q (w 0xdbc3708b96940b 0xe414481f6972f 0x1c5c36583170632 0x99c18c4bad8e32) (w 0xb44135426785f2 0x1b406f4baf85ba 0x8640e78b8f0452 0x2ece09d874c9763))) (q (q (w 0x5bc0b4807500e2 0x2ebc5d883150202 0x122c2b4882f0fa6 0x166c5d08489092e) (w 0x225448e88970b3e 0xe625dac91b11da 0xcac5d78bb786fe 0x8a403b8163105e)) (q (w 0xc5418c81cf05da 0x2ee648e88970202 0x37415980a304d5 0x2eee10c826701be) (w 0x246436483e90a29 0x18dc2b2865d0e36 0x1224347859d0d1a 0x20bc5d783991776)))) (q (q (q (w 0x5a403680770272 0x2ed429b8bb902de 0xdbc133891d112e 0x36a5dac2190dc2) (w 0x14dc057859f0912 0xa240f6871b100a 0x1b2c17d88711336 0x1b8418a8319171e)) (q (w 0xdbc1cc891d112e 0x1a1c52987289773 0xbd44844a538d0a 0x15bc1948bbb8d5e) (w 0x294c2cf859d0a32 0x4040b78221043e 0x2ddc1cc837f1772 0x8645da82b9057a))) (q (q (w 0x23b444a89170cfe 0x20406b4a5386de 0x263440280af176b 0xe644cd80a312de) (w 0x6d4438882f175e 0x99c48e889714a6 0x25be10c86e106de 0x16c432e82010bc9)) (q (w 0x2ee6376891914a7 0x17e24b7c91712de 0x2d405b83e90cf6 0x7ec10088711232) (w 0xc7417686cf065a 0x1e825decbb101ba 0x1994210832b05ea 0x15bc31d86390e4a)))))))) (q (q (q (q (q (q (q (w 0x1674347868d0a32 0x58c5de84890b3e 0x225448b867f00da 0x2efe080891b11da) (w 0x196c5e0c3e90bf1 0x1e6c36787010e52 0x7f43a6831d1232 0x7640fd8201064e)) (q (w 0x4fc07181cf03a6 0x2efc0b68229044e 0x23b444a89170202 0x74c3cf4bbf9236) (w 0xe0c19383810446 0x28862b48a209787 0x2f1624584910841 0x1a3c2b786390841))) (q (q (w 0x2f0c5108bc50b3a 0x1c409d87550ea6 0x2f1e0b7816900ea 0x34c2cf809d153d) (w 0x2efc4178077092e 0x225448b8bc70202 0x149254fc91b11da 0x16545e28bbf8dfe)) (q (w 0x1c843594bc98b2e 0x2f24347868d0b72 0x1e7c3a980e501ce 0xbb419583810f42) (w 0x7640ff81fd063a 0x8a411381cf03a6 0x396080816702c2 0x2f26113832702d5)))) (q (q (q (w 0x284057811d1009 0x59406f80dd177a 0x1d545e24bbd80da 0x764027813b1442) (w 0x8a4113816b1792 0x245c33f8489177a 0x21c448d88ed112a 0x3ba5dec1b5105e)) (q (w 0x1d4c28d851f05ee 0x1c40b285990842 0x1c943d0879f00ea 0x60228fc3811792) (w 0xd3c19580e981d2 0x1de41af870105ea 0x1f443e787ad0f3e 0x199428f8a210f32))) (q (q (w 0x1a3431d86390cc6 0x2a7c0728bbd0d1e 0x225448b86e10602 0x1c9a54fc91b11da) (w 0x2f2e5e28bbd8dfe 0x1c6a5e6c5950d0a 0x29418e86550d96 0x2f3e0d28b8f0146)) (q (w 0x18e43444bd18dc2 0x15a439287d117a7 0x1e7c5e685990ade 0x24225e6c3810f42) (w 0xbd410d872b0ade 0xcac19786ab0d5e 0x2f4429b8bcd1442 0x19fc10c810102c2))))) (q (q (q (q (w 0x1442484c2c3057a 0x64c5da4bd58d92 0x201405781570356 0x64e5e8812f023a) (w 0x2ed62ca86850e5d 0x2f5e0b5821f065d 0x2bc05b800d1009 0x4e40d781b3030a)) (q (w 0x2ed42cc856517ae 0x14dc2a78563179a 0x86443889090326 0x23b444a891d122e) (w 0x2ddc16182bd1236 0x15a45de4bd98cfe 0x2f6e3428bc5177b 0x15a43928bd30841))) (q (q (w 0x1e845ed859d0ade 0x1c043d04bdb8702 0x28843428bc50e52 0x14dc0c9887097bb) (w 0x2f645ed8bdd0b3e 0x2a7c15e82c316ee 0x23b444a89170432 0x2c2a0c9c67f1236)) (q (w 0x2ee40c94b778402 0x25bc48b838f072e 0x167c4ee868e8327 0x64e0c9891293bb) (w 0x1c145ecc2f91695 0x2f7e1cf8baf17b7 0x2a7e48b8bb9153d 0x21c44178bdf071a)))) (q (q (q (w 0x25bc48e8897036a 0x247444b8bde9773 0x5b4193822697c3 0x20bc5f2c07717c7) (w 0x21c25f3c87117c2 0x4ec5234be197c2 0x8c026846f17d3 0x89c2cf859d088a)) (q (w 0x125c06980d102da 0x28845f0882f00ee 0x2a7c5e3838d17ce 0x246c4768895122e) (w 0x2f02011cbb912de 0x7ec10d85c10b5e 0x11be17a8a4881a3 0x25be112832903b2))) (q (q (w 0x34632d868301a1 0x2a7e3448b6d0e51 0x80448c86ed01a1 0x8842e040d1922e) (w 0x4fc09d86af12de 0x1a0c068832f0652 0x246c4768895122e 0x2a7a068c2c3057a)) (q (w 0xe7c1bf80d117ba 0xae448d88ed112a 0x1b8401182c3057a 0x1a34392859c8047) (w 0x244c0c9802281a3 0x2e7c26e402386f6 0x64e2cb848b0922 0x18ec31c86630a3d)))))) (q (q (q (q (q (w 0x1c40c9868f0d1a 0xe0c0728bc900ea 0x1bfc534852481cb 0x1e843bc8bc5097a) (w 0x59c0c9451f84ae 0x1aca0c9c07500e2 0x2e7c3a987210b66 0x7fc19081050d16)) (q (w 0x2f2401282790402 0x147c0c98229044e 0x165c2ca848b0922 0x1aa4b7c3810706) (w 0x55c1f9826b0422 0x200c136806d015e 0x4bc08e87a11792 0x2f4421087050202))) (q (q (w 0x14dc29d85390e36 0x198c39289430b32 0x1a3c34686370cba 0x251c43b883512de) (w 0x19fc10c80e51146 0xe041c181b50dc2 0x189c314868a92df 0x7040df822294d3)) (q (w 0x40429b8bd0953f 0xe9c41584df09b6 0x2a7c4b78b6d8756 0x6d433f821914d2) (w 0x7fc0828a4892df 0x89c5e481d303b2 0x133452a4bb98452 0x3fa52ac7030b02)))) (q (q (q (w 0xbec5eec4cf02aa 0x20fa5f0c11d030a 0x257e45a895f175e 0x5fc29c8569177d) (w 0x2e7c3a687770fa6 0x2ee4085810500e2 0x2a7c1c08383178e 0x344248848b14d2)) (q (w 0xe5c1338bae977f 0x4ec3a98bc2978f 0x2f8c0b4807500e2 0xd2c1a685249787) (w 0x2e7c3aa8bb9178a 0x42c08281ff03fa 0x12440c98bc9044e 0x2f262cb85950916))) (q (q (w 0x2f9e26e81610655 0x165439589750d56 0x2e4c18e4beb8b2e 0x291a5c9c10102c2) (w 0x19025f6c1d90c72 0x13825f7c7d1101a 0x2fb45f7853b0882 0x7fc5c9816b0276)) (q (w 0x8a411381cf04f2 0x13725f6ca9f0dc2 0x1aac358872b0b26 0x2fb40b281670656) (w 0x2fac347868d0cc6 0x8645b68a2114d2 0x13725f6c1b50cfe 0xd3c0c08539097a))))) (q (q (q (q (w 0x1e7c3bc835f0e02 0xc943a980050f66 0x7f45c9816b0276 0x73c0e981d903fe) (w 0x1b841808229044e 0x41409f875497e3 0x2fce0b7816d0216 0x2fd609d810502d1)) (q (w 0x2fde03a80710ea9 0x10825f9cbf517e6 0x167c2ce853b0ade 0x2fee5f98bf9978a) (w 0x4045feca9b0e35 0x137c0e786370a6e 0x23e42e185bf09b6 0x2fec1d583a7075a))) (q (q (w 0x1b8454f8a2114d2 0xbd409d832a97ff 0x7fc0fe87a10eaa 0x8a411381d903a6) (w 0x300e17b832a9803 0x2fdc6004c058276 0x2fb45ff4bf7980a 0x2ffe08084de97db)) (q (w 0x23c4072c0e5177d 0x136a5dfcbed124e 0x1f0c1e08c018a72 0x2fcc0728bfb173e) (w 0x122c5f1807100ea 0x2f945b680d10922 0x1b8433f821912de 0x14e42b4859a92df)))) (q (q (q (w 0x2a7c4b78bec97cb 0x1b845df802314d2 0x25be0118a69153e 0x137a5dfc6b10655) (w 0x18e42de8663173e 0x59c0c9868f0d1a 0x88c113801f00e2 0x2fb603682288327)) (q (w 0x25da5fccbe517f1 0x6942768bd1051e 0x1b842b081330e36 0x19fc10c89778d96) (w 0x2e3c18e4c07898e 0x1b842b08133034a 0x301e10c8c071813 0x20c42b0813317a1))) (q (q (w 0x6d4603cc071817 0x3022606c67f0432 0x143b7497792ee 0x303e09984e89813) (w 0x131c608c6e10ac2 0x143c0ab83ae9827 0x7da60ac6c505f6 0xc745d88c1784fe)) (q (w 0xf2c2cd8565182a 0x86427484eb0a6e 0x7641df4c15898e 0x25da60cc5bf0b82) (w 0x1fb42a04977898e 0x307628c8c1b8f32 0x179a60fcc1312dd 0x4d41d24c218402))))))) (q (q (q (q (q (q (w 0x125c6054c238242 0x1082605c67f0432 0x11b428c8bf797ee 0x1a3c34680d10886) (w 0x29a454f859f0b3a 0x249c4788c0d1816 0x2702068c96f183e 0x1604477496f8aba)) (q (w 0x16c45904c0b8b06 0x3461bd80d0981b 0x307e2cb8bcd1769 0x1a245b7cb6f0e4d) (w 0x164c2108663184b 0x1e8429b853b0a72 0x2f3660f8381179a 0x2eea613c6ab0651))) (q (q (w 0x4e4197832b0436 0x2eee2b2856f0a2a 0x198c380853b13d9 0x2884397872b0b32) (w 0x2f5c09c850e9853 0x2eec1f488371212 0x288452982bd058e 0x4fc5c24bbb8aca)) (q (w 0x20dc4848bd709c2 0x164c2b78bbb0dda 0x2f346028a211852 0xb0c15e86e1183e) (w 0x86433f82c716da 0x5941124b8594a6 0x7040e181bf065a 0xcbc0ff87549777)))) (q (q (q (w 0xee41de81610842 0x164c2b784db09ba 0x12e46028a211852 0x1b845c28c1f179a) (w 0xb1c5b682c3057a 0x2e165dd82190cfe 0x18a434485950e4d 0x2e1460fc6270c5a)) (q (w 0x16541c0851e970b 0x1a2228fc597176a 0x14e421086410cc6 0xcb2615c80f0a76) (w 0x1ac43a68c2d83fe 0x136c085810502c2 0x1f44344844109c2 0x16642b4856f0e4a))) (q (q (w 0x1e843cf879b1856 0x30ae60f8bbb0702 0xcac08581ff08dd 0x11be6028bd7065e) (w 0x8044a186ed0a1d 0x137435884b90652 0x164c237813902c2 0x147c6158c290aca)) (q (w 0xb0c15e8c1f170a 0x86433f82c716da 0x23406f4b859776 0x2045b14bd78142) (w 0x20405789a696c7 0x30be25080de9857 0x30c6050808d001a 0x4bc618856317a1))))) (q (q (q (q (w 0x30d605180d69867 0x13841dc83bd173d 0x15bc61bc13f09ba 0x2424614846f0b26) (w 0xaf4370851f179a 0x19fc1638b6d0586 0x24ac49388310432 0x3441638b851132)) (q (w 0x1aca28fc37b0046 0xca42e1872309aa 0x70c0df81c51142 0x18a434449098382) (w 0x24245fd8b858c4e 0x24265f2859f0b3a 0x6fc0e285c11141 0xc8c26b86b2979b))) (q (q (w 0x16fc110816d02de 0x18ac4a287290b82 0x1a1c5e68bfb0c5a 0x24265f289090d0a) (w 0xb1c33f821916da 0xdec28f802301a2 0x147e09f8bb28047 0x4540b54b6d865a)) (q (w 0x7645b6832305ee 0x301a191c76d044a 0x344163867f0432 0x271a011c37b0046) (w 0x58461b40d182ae 0x30a423785930ade 0x243c5da82c3057a 0x248c5dd8c1f129a)))) (q (q (q (w 0x1d1415c839f06fe 0x248a3b6c58f0cfe 0xdb4487876d1212 0x242605788088edb) (w 0x2fda3b6c0230ed9 0x166433187250ad2 0x2db65348a9f0d1a 0x2ece54f8bc917d5)) (q (w 0x164c35c80e51851 0x18e432d8b6d0bf2 0x2ecc347868d0c76 0x7f44ab86ed07d2) (w 0x2a7c0c98a5303f6 0x243c4a6836d14d2 0x243c5f98bf881cb 0x8c0728a69153e))) (q (q (w 0x39601189230eda 0x1bb40c9ca5312ad 0x131c3738c0e8edb 0x2ece1bf839e96db) (w 0x202450bc157142d 0x4cc5f084eb0796 0x1db426386e71106 0x160c286476d929a)) (q (w 0x55c1f58013176b 0x157c1e588031793 0x131c27484eb0a9a 0x21dc0998be1128e) (w 0x1db40724bf78dce 0x1b4427440e58046 0x8c07289328edb 0x2f5c5b1890c8047)))))) (q (q (q (q (q (w 0x264e373899281cb 0x2fe60aa81571219 0x1e5a5fdc4c7181d 0xb2c23787a50702) (w 0x1ca2237c2730c4e 0x11ba603c2950532 0x1e741dc84e102c2 0x189c60382cb0f4a)) (q (w 0x2f9a60fc1b504e6 0x166435586a90e46 0xeac1d384da986f 0x15bc2b48c1e9873) (w 0x2eec61c8599186e 0xa5414c872e983f 0x203c3d582cb186f 0x307c21e85950c7e))) (q (q (w 0x2d1a60fc1b504e6 0x13c3a34c3b8dfa 0x16f40b682250382 0x136c03b810b020a) (w 0x1f8425e849b09ba 0x18fc403880d0f32 0x167c2cd843d08c6 0x20223f0c6271872)) (q (w 0x2f8425a8bd716c6 0x9cc60f87e0987b 0x307e051899a8fc3 0x55c4d38b790366) (w 0x30cc40a8081015e 0xdec4ad88b3107a 0x2dca61fca5517c2 0x192c4cd843507c6)))) (q (q (q (w 0x1ce4350862f0c92 0x1aa45f34c41896a 0xfec2854be78d56 0x1a8434e86bf0d92) (w 0x20944cd864b0e2a 0x1ca432d8c411076 0x1ce41cf837f17ce 0xdec3708a55187e)) (q (w 0x8043ab84dc9887 0x18140fb88791726 0x196c35086a30c96 0xe7c1bf8be70e52) (w 0x208c39c84b517ae 0xdec370821910fe 0x30cc5b188148eaf 0xe7c39c895b107a))) (q (q (w 0x16642448beb06fe 0x2f8452a8c430aca 0xdec0da82190eae 0x2e4e32d86a08eaf) (w 0x25645f3cbf30841 0x30ce314872897d7 0xdfc5f984210c5a 0xdec5f58739073e)) (q (w 0x118c1dc82b917ca 0x31165f987e29887 0x1c40b6804f0449 0x2f3461c8c42988f) (w 0x167c2cd87e114c2 0x310e01182b90eae 0x6d44418c3d1081 0x25845f28be6987b))))) (q (q (q (q (w 0x30f42cf859b08c6 0x29841dc8c4312ce 0xae401187e1179a 0x1fac3d247e19872) (w 0x10f4621c2cb0c7e 0x201c31f4c4984e6 0x9cc21e8c4b8f32 0x1d41124c4d8c4e)) (q (w 0x312e3138c4a989f 0x20bc1bf8c3b1881 0x1ce4609839f0e2a 0xdbc3708a55187e) (w 0x310660988709877 0x266a61dc1b51876 0x192c609839f112e 0xdbc6208c3f0e72))) (q (q (w 0x266c1cf4c3f8c5e 0x6d461f8c3a98a3 0x25de4bb891e9877 0x24744cd81a9157d) (w 0x304c1cf882f112e 0xdbc62089770e72 0x15942cc84890353 0x259a4bbc1b51876)) (q (w 0x4a61dc977187a 0x9cc6254c5387e2 0xa4c6138c0698ab 0x19b43934c27852a) (w 0x1e8a62bc6a70b62 0x171262cc2cb0ea2 0x86461d4c5b804e 0x30ee3f082b90046)))) (q (q (q (w 0x1f6e24d87990fb5 0x306262ec3810651 0x1f743dd879d075a 0x86c1944c5f8936) (w 0x31862df85c50d5e 0x9bc631c38118b1 0x317c21c85c518c2 0x1bb41f4850a98cb)) (q (w 0x31a6139863e98cf 0x1d4410d82f518b9 0xe9c1d688070b86 0x189c625863f111a) (w 0xefc3aa87c298bb 0x291a635c3a7004e 0x171431583ad03b2 0x31745e68c6b0b7e))) (q (q (w 0x5b42b480e3027e 0xaec523c49302de 0x306262ec0770582 0x1fac6348c5f0c56) (w 0x317e24d87dd0f76 0x9bc6038c6318c1 0x16fc2e28bcd0d4e 0x317c20c8439087a)) (q (w 0x3176231856918ba 0x317e0b6821f0659 0x3172630c02702dd 0x166c2cf87e10046) (w 0x73c55447e19876 0x30ee31585c09553 0x319403b82c1148d 0x291e613856908c6))))))))) (q (q (q (q (q (q (q (q (w 0x317614a8293065d 0x892631c2950651 0x126a632c1c1037e 0x302408a4b0d961a) (w 0x31b602885e69813 0xbd43a5813f18bd 0x31be1658c590f4a 0x31c603a810b02dd)) (q (w 0x2e7a639c5b10b81 0x30e426e84e10772 0x119c23685e298eb 0x318603a8c6098ef) (w 0x5bc0b680e30ea9 0x31b263cc22103b2 0x31044414c6d809e 0x1abc62485c09883))) (q (q (w 0x5b462f8c5d0442 0x31f621c83be98f7 0x2f32634c43d18d1 0x16fa127c24f1892) (w 0x76462d4c7f8b62 0x1d1c63c8c4e98b7 0x1712627c807101e 0x1502640c43f0886)) (q (w 0x1f3c3a687f1020a 0x1ce44834c838fa6 0x9cc6214c85921e 0x4fc09d874a9887) (w 0xb2c0b687a5190f 0x6fc137822103b2 0x31845f48c5e9913 0x17042e286af0c56)))) (q (q (q (w 0x311c6408c55179a 0x32c222809e979b 0x1d1c3b38761015a 0x5b409f813b0e96) (w 0x9bc11081d91912 0x14642b78bcd037e 0x16fa065c5930b22 0xc8c35784d908de)) (q (w 0x8840b5832f065a 0x9bc16587a70436 0x76416587a5190e 0x1eec1df422184de) (w 0xefa165c66d1022 0x106c2a087f10f7e 0x5ac62d84d90596 0x89210fc32d043e))) (q (q (w 0x1c9c10f8165064e 0x171435786a70e56 0x32046218c730b82 0x309c0da8bbb0442) (w 0x204c232866c843f 0x1a9c630874d0e4e 0x17042e28c470276 0x93c6448c7b18e6)) (q (w 0x16fa110cc271892 0x31a462b8c1909b2 0x31e462787c31032 0x2882127c43b0436) (w 0x93c1128bcd064e 0x5bc632813f0276 0x88403b848d02da 0x32c10f82218b3a))))) (q (q (q (q (w 0x8c1808c85184e 0xc0410f424f8fc2 0x87e3f085930046 0xeb420a8c430b7d) (w 0x164c61b821f074e 0x87e3f08023036a 0x32a165c64b1335 0xdbc54e40cb984e)) (q (w 0x30dc11043238dc2 0x87c3f080230196 0x16fc1b78a1c8197 0xe9c1d6890f043f) (w 0x1f8429b824f0196 0x18b431487268197 0x45629c81148443 0x1caa127c6a70e4d))) (q (q (w 0x110c2df44458e02 0x108429d8c0888df 0x1d54002876f022a 0x5b40b7813b027e) (w 0x1dbe3708a9c822b 0x17ba3d3c6e71245 0x16c463647bb87d2 0x204626384ec8fc3)) (q (w 0x15bc2ce84650e4d 0x2a763138c3a9033 0x1aca5ddcb6d11d9 0x38c6044bcd8b72) (w 0x302601e83ae97d3 0x7da60ccb6d10e1 0x1c45594c3b8c96 0x27ec37e88189567)))) (q (q (q (w 0x14e45f984210e72 0x251460989170a76 0x253429b88f91142 0x1c641658bde9827) (w 0x21dc41a837b0e72 0x14dc4a68c13036a 0x32c4a489471146 0x2b5c48b42cb8046)) (q (w 0x310e01282249827 0x3b608280ed09b9 0x250c1f986ed0a29 0x8945f082011006) (w 0x6c03a816f004a 0x2acc47c88a10eaa 0x311e43b813b0272 0x1abc624c7250651))) (q (q (w 0x8041ef85e70bd2 0x1f3460986ed1286 0x245c2638139188e 0x304e23185651566) (w 0x3400b80131005 0x32c5fb8916988f 0xe7c136899a97ef 0x2f94210849318de)) (q (w 0x309c4a6836f0e72 0x25144a388a310ee 0x2fd45f9859f08c6 0x25242cd88a111f2) (w 0x2532627cc710572 0xb2c5fb8c4f0eae 0x32e01182b90196 0xb2e0ec80750451)))))) (q (q (q (q (q (w 0xcb25fbc4c71365 0x13c5f44c4f843a 0x2a7c113816d02de 0x1e9e37087a698ab) (w 0x2c2262bc1351011 0x201262fc36f1172 0x30fa630cbe1015e 0x12d417487190352)) (q (w 0x247c41789230e72 0xdb43d3821917f6 0xc045dd8c5500ee 0x321410f41a98596) (w 0x87e1d383ad121e 0x6a606580230351 0x2c44044bbb8a6e 0x22e417c82fb04d6))) (q (q (w 0x2bc44140b192c6 0x2c418e811d1012 0x2ec406e80df0146 0x210425a82e917ae) (w 0x1dc036836d12ce 0x1ce45cd83228163 0x2e6c5e8883c9737 0xdfc61987d29737)) (q (w 0x2f461b6839f1032 0xba4169882504d5 0x1bf43828bd11867 0x1c644fd862f0c96) (w 0x1cba5e8c36d0e72 0x2f0c2b7859d08ca 0x4045e8895917d6 0x2c403b82191736)))) (q (q (q (w 0x31c45fa8ab30e9a 0x2422058c36d153e 0x2f5c06e888317c2 0x259c42084b505d2) (w 0x1b403b80b10dc2 0x18ac1a7879a8163 0xd7c31f85bf0d4e 0x74c0fe83250302)) (q (w 0x5bc114822709b2 0x202c0588be302da 0x143a687790f62 0x31c45fa8a9f043e) (w 0x2eec29d85391566 0x14dc06580230602 0x2f5c63080dc8163 0x247c41784b505d2))) (q (q (w 0x202a484cbfb1017 0x3064405c9090dce 0x234402490980da 0x2fec5f0882f0102) (w 0x246430289b09777 0x1ad435c86e7123e 0x306440582011776 0x4040d0480b83f6)) (q (w 0x242440582269777 0x21041748c3c9017 0x1caa484c1b512ce 0x30cc1b6839f06fe) (w 0x18bc32586fd0e0a 0xdb439c871913f6 0xbdc1c18a4897a3 0xcb419781d305ea))))) (q (q (q (q (w 0x2bc4d381fb0446 0x20f440a887f02ae 0x1c40b28bd112b2 0x4bc1658a9f00da) (w 0x8641b68b9b023a 0x2054615887e934f 0x7ec09c8bd1107a 0x4744d3822702d6)) (q (w 0x8645cd8101025e 0x6d4484836d043e 0x14dc0588593043f 0x3022058c0cb0046) (w 0x159428649a7838e 0x1e725e8c1391737 0x73c2e24be38ad2 0x10e421e8a6097d7))) (q (q (w 0x4e41eb8b9a97f7 0x1dc622849a9813 0x166c5fd84631872 0x2b40644c198b3e) (w 0x1f7c0fe809f0936 0x13c3a687630ed2 0x8a411380ed03a6 0x306461c8c7102da)) (q (w 0x167c2cd8bfb08c6 0x2c40658023153e 0x202a0d4c1a901db 0x8c06581a9036a) (w 0x202e1a2832a8ec7 0x31d260cc56f0e55 0xcb410e8a9d0ade 0x59c0b284dd0d62)))) (q (q (q (w 0x2f1c502416580e2 0xba4168895b1166 0xe045dc4c2b8dc2 0x7f4615883917e2) (w 0x1d5c10f8165044e 0xb2c61c836d1212 0x1d8c0da8219153e 0x2c406580230352)) (q (w 0x31f421c8b0c82cb 0xdb4362831c8353 0x315447686e715ae 0x4040b681390602) (w 0x87e11481cf02de 0x118c24d8be30fb9 0xca40b18bc28ec7 0x1714357821d065a))) (q (q (w 0x2a7c3b1843d0b7e 0xb2c23180770352 0x189c31585be8ec7 0x118c03b81a90ec6) (w 0x1fac31f47638596 0x170c24d81d30fba 0x1d8c1d684150b7e 0x118c16580770352)) (q (w 0x105638087288353 0x15940d482cb043d 0x32c011859f0b36 0x16bc2e141a98162) (w 0x2b404f80c8843f 0x8a411381d303fa 0x126c3b3876100ee 0x2fd43f1874b0e8e))))))) (q (q (q (q (q (q (w 0x3266388bf31566 0xeba076c0ed0351 0xc7436281cb142e 0x12d44c984eb1762) (w 0x4cc26386e705d2 0x2f2400c41a997c2 0x126e263883b1326 0x256c4c98bc91029)) (q (w 0x157c5f0849b0352 0x6d462084c70a9a 0xba43ab41a989a6 0x21c4441887f1046) (w 0x1d5c4bb449b836a 0x266c5ed47578432 0xb4c41d882504d6 0x2f7a3b0c2df05d2))) (q (q (w 0x20f45e38baf070a 0x1d5c3b0895b1166 0x6a424d89090dc2 0x3b41b681b50432) (w 0x32c01180b102ca 0x3b600b83b08163 0x9ac1698c5110ed 0x1c6438b864b0e0a)) (q (w 0x252439c89471146 0x20d20b2c6e106de 0x5b40808077182a 0x228c2698c1302d2) (w 0xa420d4c8770912 0x266c24dc0a30c96 0x20d4174839f1762 0x245c5f984210926)))) (q (q (q (w 0x118c2b488770352 0x14dc2cf859b0912 0x1b841b7873902ca 0x25144a388a3129a) (w 0x5964a488f91142 0x200a0d4c7c90fa5 0xba425a8bd716c6 0x6d443b883517c2)) (q (w 0x32c058894902ca 0x4c40d40b18046 0x32e4968017001a 0x4560b78c5b0229) (w 0x20c424f80b901b9 0xb4c08a806d00ee 0x1c0c065826b1032 0x192432586fd0e0a))) (q (q (w 0x14dc38c87170c6e 0x226444d892d0602 0x1b84493892b11e2 0x2f9a05cc73906de) (w 0x22646268a4717f6 0x167c231892b11e2 0x24cc05c859b0ad2 0x24a208ac927125e)) (q (w 0x7ec1eb85eb16d6 0x2f415b86a3090e 0x32c135899b0ce6 0x192432587050e06) (w 0x226c49687190e2e 0xdbc37085610e72 0x12242cd8565125e 0x31520b2c8730b3e))))) (q (q (q (q (w 0x594174883100ee 0x23c4497830109a6 0x2fec06441658596 0x118c08a81651226) (w 0x24cc05c859b0b3e 0x23c444c8023125e 0x2e4a05cc0b1124e 0x1bf40658729094a)) (q (w 0x1c6438a85630a9e 0x2f7c1bf899b0c96 0xba449986e10e72 0x6d4439883106da) (w 0x24bc496889b0172 0x2dd2011c0230162 0x1b9c17d81211542 0x12f426d40b19326))) (q (q (w 0x326380872c8173 0x4562b1854f11dd 0x5965fc8c0b0a19 0x2dda2f5c5b10b85) (w 0xba41cf472d8e4a 0x1d862638c668eaf 0x14323b1c7cd07bd 0x103a3f1c13907ae)) (q (w 0x23ba3f5c60507d2 0x36a412c49f0952 0x1c1438a49098142 0x291e231859a92ef) (w 0x9ac1b3864b0e29 0x2a8600989a686cf 0x2c362b785690fa1 0x2dd62b785690fa5)))) (q (q (q (w 0x2a625c9c4bd1801 0x2d145a18af5056a 0x14ec249859e9533 0xb7c169826a95eb) (w 0x72c0e383169687 0x145436685f49763 0xf8c1f580ec9773 0x5c009881481db)) (q (w 0x4841d84bc392b6 0x2f262638992978f 0x142a5efc3e90a19 0x103a5f1c3e30b06) (w 0xf542064be78102 0xac41094bf19422 0xc725f9c5f50bde 0xc42034bf586f6))) (q (q (w 0xf542034031881e 0x304e09084ea9803 0x88a5cacb950631 0x1642044c158402) (w 0xf1c25584089857 0x1f241ef4c33811a 0x2ca261ec56f16ea 0x86c3454c3f86b6)) (q (w 0xeca620c5c11616 0x294c43b4c45899e 0x1594531850c989b 0x259c0c9894c98a3) (w 0x1bdc39f87350c12 0x1bac36d83350dea 0x2d406d41938046 0x2bc06b4c5585aa)))))) (q (q (q (q (q (w 0x8c19a86f898c3 0x31be011873f0c36 0x1c545ca8c3b062d 0x310263cc6bf0d8a) (w 0x19ea620c5b10cba 0x2e9c37a4c7b88f2 0x31bc499873506de 0x8c36d8193066a)) (q (w 0x31be61c88ec8047 0xf7a63bcc770b39 0x1f044064c8780a6 0xfac1d94c898782) (w 0x291e523859e9917 0x147c646c2070659 0x323e3cf879b0ea6 0x119623284610bc5))) (q (q (w 0x42c2704c7798ee 0x3dc0c84c91877a 0x32561e481f69927 0x325e30d873f0df1) (w 0x15fc64cc49d0b55 0x6b415980be9937 0x66c06c4c9d835e 0x327e23e83f48337)) (q (w 0x5e408c80851001 0x4a40bd4ca182ee 0xc7a652c0911947 0x329e39d831f8dc2) (w 0x139a654c7370e25 0x190c3894cab8aa6 0x32be2e388f6995b 0x2d624dcc1511371)))) (q (q (q (w 0x19143524b5980b6 0x32ce00688009963 0x231265acb870e5d 0x2d40d54cb7958a) (w 0x1b5439a86f49973 0x32f624b868e9977 0x2cea65fc0850765 0xbec4004cc18c2a)) (q (w 0x33160a781789987 0x32ce00b80131965 0x7da63ccc79174d 0x5ea2e5c03d0b96) (w 0x3252663c17700b2 0x1ee41e04c958796 0x194438d4cc98e8e 0x199438089ec9997))) (q (q (w 0x13e4397872b08d2 0x333e26484ec999b 0x173a668c6e70631 0x1bca669c64703de) (w 0x12e45d44cd58dd2 0x45c09188009753 0x17bc4c285f099af 0x336e2da85ce99b3)) (q (w 0x200266ec4c70a21 0x32542734cdf823a 0xd8c5d78a7a992b 0x33860a184fa86c7) (w 0xe8a671c6630e4d 0xfa42034ce5975e 0x33a626384e499cf 0xe621b1c3631689))))) (q (q (q (q (w 0xf242724ceb975e 0x33be244868c99db 0x1a92678c5530e31 0x4bc66f4cf38962) (w 0x33d625885aa99bf 0x33de28c852109b9 0x33e60e081c30651 0x33ee1d583a91559)) (q (w 0xe9c1d5810d09bd 0x275e19889d699fb 0xe8c1ce83551425 0x169c39d890e86ab) (w 0x34060a8886c99ff 0x13a2681c7410b4d 0x1b64682c4e50076 0xc6417d89a69a0f))) (q (q (w 0xdd438b4d09862a 0x4ac07983a49a17 0x343e25885a29a1b 0x344609883cb09cd) (w 0x344e07981310749 0x34561d683a70b7d 0x290a68bc3e50bdd 0x1eea68cc3ab0752)) (q (w 0x34762da8d1b8dda 0x23e268fc57d10d9 0xea427e4d219a2a 0x8ac2f84d238756) (w 0x349629b8c388457 0x15544764d2791da 0x170c47c4d259a4a 0xdb418a81cf03e6)))) (q (q (q (w 0x34341d683a7074a 0x3ec4be4d298666 0x21b207dc6e71a52 0x2440bd4d29830a) (w 0x349c6868d29074a 0x34b604881749a57 0x1bb42884d2f874a 0xeb41d38a5e9a63)) (q (w 0x34d61e484ea9a67 0x34cc47c8d378dc6 0x343426388bd11aa 0x34ac19c8d2701f6) (w 0x34ee14481f49a73 0x1b8c69780fd1a69 0x34cc27e88f90272 0x235468683ab0752))) (q (q (w 0x349c69c88f101f6 0x3f66958339117a 0x28d2693c3750e31 0xce40bb4d2b85ca) (w 0x34cc07b88bd1a6b 0xf241e588f9074a 0x343427380fb11aa 0x343619c8ada81f7)) (q (w 0x4e468084fd11e1 0x34ba69cc3ab0752 0x1bb44d94d299a52 0xeb41d48c209367) (w 0x2ffc69c8d289843 0xe9c1d580fb11da 0xd5418a40fb81fa 0x7a4198831481fb)))))))) (q (q (q (q (q (q (q (w 0x174c2ff88fc86ab 0x34a645e83cd1842 0x23d46948aad0045 0xbec45e83a516ae) (w 0xc7419886cb0d9e 0x21341d583a9062a 0x34a61b786e101f6 0x73c1d683a70b85)) (q (w 0x17fc5f94d2f91f2 0x23f42da86ed07d2 0x22f467d88f11842 0xdbc6948d2f06aa) (w 0x34a648780fb109a 0x40461184df11d9 0x308e1d383ab1a52 0x243c4b5c6df12d5))) (q (q (w 0xe9c2df86370dfa 0xeac1d686b311f2 0x34be1ba890e9a53 0x213467e88ed1a52) (w 0x308c46a82ef01f6 0x30060188c009a73 0x34f667984b10c92 0x1b8c2b08d1309d1)) (q (w 0x23c467e88ed098e 0x235469c890f19f6 0x3ee07d884d1846 0x26f25bfc6df16fd) (w 0x1bf435949bd867e 0x5d2611c3ad0756 0xae09181a50056 0x344e29b856118dd)))) (q (q (q (w 0x143a69cc6eb0de1 0xcd418c4d3f8dd6 0x350e3048a6a9a83 0x1be26a2cc211179) (w 0x1aca6a3c33d0e82 0x180c3784d4985de 0x17f453546038dd2 0xea40a1850094d7)) (q (w 0x347c47845018756 0x14062b285011a3f 0x352e28580670a1d 0x32ea6a6c08502f1) (w 0x35463758d4f867a 0x182447e86211a89 0x1bac2638d4a9a8b 0x23b467e88d49aa7))) (q (q (w 0x1bac39a86f09aab 0x35166a2890f0daa 0x143423b84cd0025 0x1bac2078a110a22) (w 0x14526abc05b00ca 0x1cf43784d5982ae 0x190c2e74d5b8dd6 0x355e6ab85f49abb)) (q (w 0x23d26afcc7b081d 0x2fc26b0cd190e82 0x1ae436c86d716b2 0x1c30483ed0de2) (w 0x3ec6b08d638dd2 0x35026b0cd4511e2 0x14044264d418db6 0x186c2588d470b56))))) (q (q (q (q (w 0x140459089068a03 0x23d43a083ad0752 0x1732280cd6111fa 0x34642804b218792) (w 0x90a280cd4511e2 0x25ba6a2c0830672 0x3586263896f8dbe 0x20ac6b2c1b514fd)) (q (w 0x4041ba81a5014a 0x23b463784df0a6e 0x14bc2c180131ac2 0xe9c1d589010aca) (w 0x19fc3a2886d01a2 0xcaa642cc850b1e 0x7ec1974d678d56 0x23c464280fa9ad3))) (q (q (w 0x1406280884d1a32 0x160c0098d61121d 0x321648080d10a5e 0x2b321f8c3f10a29) (w 0x131c566c6df024e 0x35b608081749ad7 0x35be1d383ab09be 0x23b26b8c153010a)) (q (w 0xe626b8cd711ad6 0x35c44874d739336 0x346428088f11ae3 0x127c208450181f6) (w 0x35c66b880fa9aeb 0x13a26bbcd1911e1 0x35da298c5310a56 0x2a644364d719ae2)))) (q (q (q (w 0x2a6619889011122 0x187c5198069081d 0x16742448497120e 0x21c54c882b036a) (w 0x33ec0114a998662 0x33ec67488f09aef 0xe7a6bcc59b0a6e 0x2ebc04080d7183e)) (q (w 0xdb441580af030e 0x240444881b510da 0x22f46bb83c91af2 0x65c275482b9532) (w 0x6546944a9989ca 0x131c54c83c905de 0x213446a8cfb11e2 0x307e2c180d0832b))) (q (q (w 0x654298801310da 0x131c4808a990786 0x21344158cfb11e2 0x14c636f890e832b) (w 0x23c2415cc8510d9 0x14c40ca882b0ada 0x2a1c2fa88fc832b 0x35dc13585c91842)) (q (w 0x1afc36387050512 0x27ec1918719117a 0x2be429b81010662 0x23541f58c3909be) (w 0x2404448837519fa 0x23c448783a70756 0x21340ca88ed19f6 0x1b7c3708d54832b)))))) (q (q (q (q (q (w 0x35c40ca80fa8a63 0x1b7465641958a02 0xea45c084f88a03 0x23d42ad873b0756) (w 0x2140ba45c9832a 0x314a436c14f1057 0x55c2d48515089a 0x1c1429981910afa)) (q (w 0x14ce00786bf0d92 0x235436f8cfd11d9 0x1c642998a290e2e 0x2134480855b06ea) (w 0x193c69045338e76 0x172429988f091fb 0x14ce07d819511ea 0x35ba47ec63711f9))) (q (q (w 0x1ad435d851100ba 0x23b40a988fd0e36 0x156c6b5835306ae 0x15f42bd81910026) (w 0xd4e00789010a5e 0x271a1abc73b0b4d 0x23c4299815306a6 0x65447a80fb0b92)) (q (w 0x6562be80d081f7 0x243a1a9c4a70b49 0xdb40d040fb81f6 0x14ce17286a48a5f) (w 0x16b22e4c1011385 0x139a47ec4b10e86 0x28a609689c78792 0x25da54cc4cb09d1)))) (q (q (q (w 0xa3c32b49778c86 0x314e2658d369873 0x1692642c5b50ba5 0xccc6534cad8afe) (w 0x27e639d89f8994f 0x2d4a690c06d02e9 0xeac5ff4b538dba 0x6825ffc8ed074e)) (q (w 0x34945ff80fb1a5e 0x159427c8d1e97ff 0x15541d583a919fe 0x308c38d4bff97fe) (w 0x308e177890306b6 0x113427286c90e25 0x102267fc6df0892 0xa3432b4d1f8122))) (q (q (w 0x34a61f48bf29a4b 0x1bda697c5490a69 0xea427c4d558c16 0x346447a4d6f8756) (w 0x133c4d94bff97fe 0x1bac6ab8bf29ae3 0x5da6abc60907d2 0x29406f4d77824a)) (q (w 0x11e434e4d79895e 0x167a6bec6a51af7 0x139251dc16f1476 0xf242638d7f8ac2) (w 0x33ec478890f0a62 0x137c29b8bba9b03 0xdd46c088ed18de 0x243c07d83a70756))))) (q (q (q (q (w 0x23b45b688d49777 0xeac08084df1846 0x33ec4788d150c6e 0x23e41d3890f0a62) (w 0x27fc4784c239776 0x308c487853119f6 0x23541bd8bfc98df 0x308c63788ed19fa)) (q (w 0x243c2988d150c6e 0xe9c1d685c3039e 0x243c6898bbb11f2 0x2eee1e484068a63) (w 0x2145fec4770811 0x243a611c1530a1a 0x34040ba4c6f8ac2 0x31bc26d88ec99f7))) (q (q (w 0x31be1d383ab0a6e 0x17ba67ec1250341 0x26c67d4d0187da 0x35ac47684df0202) (w 0xe9c1d58d33117a 0x23c44878531109a 0xdec67e4cfb97fe 0x31bc298884d01f6)) (q (w 0x23e467d88d5121e 0x21361e48ce88a63 0x137c08083750341 0x23b407d83a70756) (w 0x14c448786dd109a 0x3ee6378bff11e2 0x1732298c4cd0a1d 0x1aec36685d31a76)))) (q (q (q (w 0x31be258841097ff 0x278267dc11b18a5 0x149c2c44d138e6e 0x154c36f84e49a2b) (w 0x4b4373831a9a67 0x360621385889ad7 0x5e26c1c5370e35 0xa1c0fa4d858136)) (q (w 0x36260c683589b0f 0xcb26c5c08d0811 0x5c4024d8d9306 0x363e48e8013001a) (w 0x364608c81291009 0x143428783f31889 0x48c4024c458dda 0xaac33d4d93822e))) (q (q (w 0x7a417c83169b2b 0x273e16689ce9b2f 0xf526ccc4bb09f9 0x10826cdc03b09c6) (w 0x2fda6cec4430a32 0xe0c4f64bf78dda 0xf40fa4d9f8702 0x173c3a782851b43)) (q (w 0x190c4f087130d8e 0x12845b94da38e62 0x95c3d8835c96e7 0x1c6212bc2a3068a) (w 0x1d523d8c3750e72 0x207a6d2c107021e 0x21740068013002e 0x2b4e0788ad29b4f))))))) (q (q (q (q (q (q (w 0x36a624e84a70025 0x50c4c1c9830655 0xd461a8826a9b57 0x36b60868561123d) (w 0x2f0e4ad800d1785 0x3d607a831105fd 0xc7a188c6e31099 0x1364481484d8e6a)) (q (w 0x36c61ba87149b5f 0x77a6d9c5511381 0x1d4c3c58147185a 0x13f26dac79f0f36) (w 0x36de0a3832d00a6 0x5da6dcc46107c1 0x36ee0e181c114c6 0x22c458ecb1d1149))) (q (q (w 0x7140e086110bfe 0x1b9c09a8a009b7b 0x36fe1638a9e9403 0x370608c81290ff5) (w 0x5ba4ddc9bb09f5 0x1bb45f94dc380ee 0x371e09c81789b8b 0x37260e181c10659)) (q (w 0x37246e3806d18c9 0x37040bb4dcb910a 0x372409c8dc70106 0x195438a4dc19b96) (w 0x37026e5c5571b8f 0x179c4524dc18666 0x15f428683d707d2 0x4e40a1889910ca)))) (q (q (q (w 0x21140e281c11b92 0x50c19648a59b82 0x37360f78aaa9b83 0x37060e181c11b81) (w 0x2a7c6e7c2b9073d 0xdbc19888851ba3 0x34da6e9ccf906fe 0xdfc67c4dd5898e)) (q (w 0x6f46cb89cf0736 0xdbc6e986e11156 0xe6c50387149baf 0x33e42e0837f0c6e) (w 0x22ac0de8dd71142 0x374c37081c5037e 0xae41cd48a186de 0x221467c8a9f06fe))) (q (q (w 0x22866e9836f1142 0x281e31b835b0e35 0x64c1588dbd0be9 0xcc4422867b110a) (w 0x229444e83330e72 0x140c37684f11142 0x2f7c2c189b30d9a 0xccc6e088448327)) (q (w 0x140c0c988988a07 0x1eee2da87ba8327 0x372409c81931a39 0x8c6de889910ca) (w 0x221428188a5113a 0x2c7419988450662 0x7140e087391162 0x1f3c3ec41939142))))) (q (q (q (q (w 0xe645ed89ce8a07 0x22861b788ab037a 0x2a7c452c2b90731 0xdfc43288a1110a) (w 0x22dc0c9836f19f2 0x22860488a2e8327 0x35da54fc1390a29 0x132c0584b1d8666)) (q (w 0x1b941b08d968163 0xf242764bdb8662 0xfb42fa4d1d8dc6 0x11342e64d77841e) (w 0x64c55788889b2f 0x36f639b89da955f 0x274a50ec35b1439 0x37260c98889037e))) (q (q (w 0x374e22d828f0ca9 0x1c5c38c81a50dba 0x6fc0e1830706b6 0x40439d81931112) (w 0x22dc2ad8dbd1b92 0x7140e186b30dfa 0x6dc2ce4dd78976 0x1ce44588bc51b7e)) (q (w 0x1e0c2b686ff1ba2 0xdfc1ae87b30f6a 0x954124888519f2 0x1acc45b88a9111a) (w 0x6fc183835b038a 0x12ec0c98889113a 0x7160e18aaf1bae 0x712124c53b1741)))) (q (q (q (w 0x2abc4228dbb0672 0x7140808dc8838b 0x9562b68598838b 0x13b2446c5610e2d) (w 0xce41ce489d8d92 0x132c0c680fe9153 0x20c4e787fb05fa 0xce40b98399011e)) (q (w 0x319207fc8ab037a 0xd6c07f88851a42 0x70c6e48101060e 0x22240e28895037e) (w 0x4e443288450326 0x70467c832d06fe 0x1b2456640ff8386 0x71623b85ac837b))) (q (q (w 0x15023fdc6ff0d65 0x370407f48658876 0x11843548a4281ff 0x12242ce48ab9032) (w 0x2abe14186549163 0x1be25d0c61b0de1 0x187639f861d0676 0x7060e181c114c5)) (q (w 0xce40368c651109 0x4040e0817702ea 0x22240df81c30616 0x5346b841bf8326) (w 0x1a9423c867c8383 0x131c4c841c38d3a 0x192425686a4910b 0x282e2638a0a94c7)))))) (q (q (q (q (q (w 0x43444a8c658ac2 0x372408081bf108a 0x64c44480ff1132 0xdd450a40ff916e) (w 0x6fe1ad83a28327 0x16ca422c7c50f71 0xeb43f245b3875a 0x1f9e1d687e68fcb)) (q (w 0x30e21d6c3ad0fd1 0x11446cd47e988b6 0x22563438c689113 0x34fa44cc6d913fd) (w 0x4b46c848b7898e 0x64e39c819293ff 0x33b261cc6e919b1 0x112c67f4c698dc6))) (q (q (w 0x25de36e897699b3 0x33f24fcc6e113f1 0x189c6ce4cf986da 0x2c600a80b099fb) (w 0x23fa426c3351099 0x1ad45d348ff800e 0x2fbe3138bee974f 0x2eb263cc6b518f1)) (q (w 0x1b5c6d14bad8dc2 0xd9e370836699ff 0x162a69ec7371a79 0x17da2c3c587085a) (w 0x23fa2c5c5f30d82 0x10ec5fd45f3810e 0x23fe3078cfe8bef 0x2fee206803b17e1)))) (q (q (q (w 0x33fe4688099107d 0x108269fc1d713a5 0x297a6b8c5390a76 0x5c5504a5f8b62) (w 0x4cc27789fa9543 0x6926c8c6df0ac2 0x367638c8d9b9ba6 0xd140718c6d1491)) (q (w 0x88c1858307052a 0x8041778a5d065a 0x9c41834a4981fe 0x8041778a490446) (w 0x26de07d82ef136e 0x75c2d88201044a 0x368e5bb86291493 0x8945bb8629136d))) (q (q (w 0x1aca4dbc5b10402 0x7741854dbb8fce 0x332607f8cc89b7f 0xb8632582e10d49) (w 0x25ca6e0c2010659 0x153c4fd4dc98286 0x1cc44d14dd18e06 0x376622987189baf)) (q (w 0xca26edc4b30b59 0x17926eec345068e 0x296e14c829514b6 0x377e49b8b771189) (w 0x311a6f0c14302d5 0x4f427d4c47928e 0x12c42aa85ac9bc7 0x113432a4de58e86))))) (q (q (q (q (w 0x2f1e09a8bc69bcf 0x37a60a282f70659 0x3fc3a3876b0221 0x78613781e08223) (w 0x37ae0a6811902ed 0x28ba6f6c1431b19 0x5c00c4def8136 0x37c641d8013001a)) (q (w 0x4420e2c1c50b4d 0x37ce0a18145028e 0x16a26fac55b0e35 0x16626fbc4ad0ab2) (w 0x1a326fcc51b0a42 0x338a6fdc293053e 0x4344474ce38d52 0x1a341398bee9bfb))) (q (q (w 0x14843ec4dff8d12 0xacc14583509c03 0x6bc0d6819f0342 0xca402781488517) (w 0x18ec4f641498656 0x3fc2e185c10882 0x1bb41f48b068567 0x362e1e58d8a86a3)) (q (w 0x380e37f85710e4d 0xf82702cd670e51 0xeec26f4e078f9a 0x169429b84dc8777) (w 0x15c42b989ec9c13 0xbc438e4e0b81fe 0x167421d859a8e3b 0x375e3758dd69c1b)))) (q (q (w 0x235a614c0ff1851 0x3fc3a348d781fe 0x1607f80048e8f 0x2e7a3a5c0ff0e95) (w 0x3fc3aa4b9f81fe 0x1d3607f874c8eab 0x1e7a3a9c0ff0ea5 0x3fc3d0479f81fe)) (q (w 0x1e6e07f879a8f43 0x1e5a3a8c0ff0ea1 0x3fc63a479781fe 0x27b607f89ec98eb) (w 0x320a62cc0ff18b1 0x3fc5f44c8381fe 0x17d3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(17,8412530502476195242009),(21,990895282383405189),(24,127557309087877),(88,959367887847751827),(92,50583642480708),(100,60479448268859),(101,981902380337037398),(104,122060220391559),(114,74961075454362627395952760),(116,155037179535383),(118,70730204196258027511496836),(122,102266997989525),(125,67),(126,77379886378340660414734484),(127,35),(136,19949194593122984313012228),(138,1139547059999326328),(164,10256777048638680662034),(173,67103279050846817460797574),(174,7896021713497137275014),(178,74961333834901890245099640),(197,1126021967399051411),(201,16980517069),(202,123709487833223),(205,8154397711225463095432),(212,12064648055249806393410),(222,139105066983577),(223,140749837828157),(224,127008022667411),(225,77380144848956866029813934),(226,140752589652175),(239,10773348923201055662084),(240,10773348927599706152964),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(260,10847144907794660253702),(265,95668787273862),(266,126455112851590),(267,126455515504774),(271,124801348304932),(272,876638),(277,609138438975003871658112262309),(292,508960089911697440),(295,7382786142),(298,53332488675408),(299,4095654600562732007458),(307,73752887558569537844977832),(325,579423041885843643565333463188),(334,3355828239),(339,1153025970560950439),(345,18777495625973433720823837405930176548),(357,454889953395154949),(368,77380587593332631719485585),(383,102266662445202),(392,125908847091925),(394,846777897163456660),(399,9445872477612232949908),(401,9445872497403442266260),(424,127008694296791),(425,123709958095053),(426,1031427680908943508),(427,139103322226908),(433,9445786909218037817489),(435,5192923331761462141452026243301538),(436,1139539361270186146),(437,1153054008107507885),(444,9445872477612233072813),(466,80273342496835),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,382851053470777349),(479,1459212463857246212),(480,1459221259950268420),(490,1026937276964839556),(494,1468229559387799623),(495,1468220762757849094),(496,1468229558850871302),(504,74357129229057803783684231),(506,1035945575865442438),(522,7382483003),(528,15053020595190753755202),(530,923326993851793540),(533,932334193106534532),(536,986377388634980484),(538,119860593524899),(546,6308741179),(562,56631426162767),(567,454917444675936324),(568,5839118351),(589,76473450268042321884119185),(610,15052948535398095282194),(627,120960574849172),(631,1130537661654278292),(640,9445872513900143747292),(641,2150158273189152981948456065581074),(646,122060220711062),(649,123709488226454),(655,14647012050794166018052),(660,74357940935342691024781490),(663,120958427021460),(664,1108007568822427798),(665,9445818463007429755049),(707,123160269340830),(709,1071984270166769830),(729,222108194734179),(740,81919455436868),(741,1049447026616762533),(744,1062977070777794724),(747,17614299348536116937945032780293390340),(757,56631627382820),(761,8523422683936004055175),(763,55531042119757),(769,1153058410181042407),(782,16712081577),(799,1639371844329504812),(800,1639370194458083372),(810,1080994217999302828),(811,1135039063399170220),(812,1135037413527748780),(822,13503521126143398363182),(827,131957436235982),(828,131957436235950),(829,131957436039342),(830,131407076245678),(892,140754200363192),(893,12950091770787864870978),(899,74357940935341590908985522),(900,138555311210682),(908,1153060608667254972),(910,382838957635182617),(918,463926293332221993),(931,1751936540138848260),(932,1098979476296319124),(933,1769950938648330244),(934,1787965337157812228),(935,9187541525778134745284),(936,1751958533056086060),(937,1823994134176776196),(938,1842008532686258180),(939,1153054008510218385),(942,3252489),(943,3350793),(944,127008492937429),(945,1837515932202229766),(946,3318029),(950,1098999269653110932),(951,77380587498732848476881044),(954,3350807),(957,3318043),(958,3350811),(961,3318049),(962,3350817),(964,3219749),(965,3252517),(968,3252519),(969,3285287),(971,1769972931565568044),(972,14352044320389790793794),(973,1783483730447679532),(974,14499618272979467206722),(975,1819512527466643500),(976,1842030525603495980),(979,16443154516),(981,3350833),(984,139104396083420),(986,3350845),(987,129202415255684),(989,9076870068535266418903),(990,3252549),(991,3285317),(992,3318085),(994,3187015),(996,3252551),(997,3318087),(999,14794766178158820032578),(1000,14942340130748496445506),(1001,14610298737421724516418),(1002,14942268070955837972498),(1003,14647120165776485146642),(1004,14757800630218742456338),(1005,277330608654923736974124138512),(1008,56631627014151),(1009,122060219670551),(1010,218259904036963),(1011,224307217989731),(1012,138554573168781),(1013,1085494518219407496),(1017,3318109),(1020,3318111),(1021,53882177339442),(1023,80273342496875),(1024,756685010740740136),(1025,1026900988382969956),(1026,954843394345042004),(1028,138548264091780),(1029,33539064479766),(1032,9003002018100078477460),(1034,1080944183911415920),(1036,67076719501344),(1037,963850593599782998),(1038,1035908187637710950),(1039,684627416702812184),(1042,1117025213370474616),(1045,84122707067015),(1046,1008886589873487968),(1058,2679109),(1062,1139547607070425236),(1063,810728206269186100),(1074,1567303803656110161),(1078,87421443276935),(1079,86871217586308),(1090,1098996520873787525),(1092,125359158239381),(1094,9445872513900344942780),(1095,486444288650321940),(1097,454900949786730537),(1098,200118431785009),(1100,1121517267924459668),(1102,9261364524271848161428),(1104,12147957893),(1106,104466222612529),(1108,1153025970829336729),(1109,436896998047211552),(1112,114905475432480),(1115,1121518367436087446),(1119,9335065928322052685958),(1131,2150098844208105591415721020260358),(1143,1117012568181407864),(1145,486444289120182308),(1147,633901773896676373164203933900),(1149,77380587588826834210037908),(1150,16175079644),(1151,76473745654667421699965096),(1153,4026966036),(1154,1085491218543353992),(1156,936845489248256133),(1158,1116972980930379896),(1160,1080990366486618164),(1199,1116994974048518160),(1205,1139548160517644476),(1206,382835107532316694),(1207,139102516822221),(1208,846777897163497605),(1209,51682885672982),(1210,6308913214),(1211,9445872508951535780027),(1212,46733271146521),(1213,9002857884217955786900),(1214,134152566751385),(1215,56629546762262),(1216,47830903496724),(1217,51682885484566),(1218,1121523314164293729),(1219,9445872506202152935572),(1220,4161183766),(1221,50583374045204),(1222,846776246419480716),(1223,84122774044758),(1224,1098995421160833157),(1225,117112082702469),(1226,1067452075250319412),(1227,1067469667436363860),(1228,17249017952),(1229,1053947327709200543),(1230,60480052568134),(1231,92919001432200),(1232,101715094208552),(1233,1153060609539883240),(1234,1153058410315186389),(1235,108312969494662),(1236,140754199969961),(1237,1049422284114919448),(1238,76473561187228334476247236),(1239,9003074083391570215081),(1240,9076843046387410722982),(1241,127008023134358),(1242,101712878960664),(1243,463926290513469476),(1244,9076811512392851906713),(1245,60479448473622),(1246,1121531563521417369),(1247,101716972601368),(1248,1098999269653364941),(1249,47834460618772),(1250,6863004042621361627236),(1251,125908847075476),(1252,140754200436920),(1253,9113790554088039424148),(1254,14462634676551925514246),(1255,1053944579265732770),(1256,101715430023208),(1257,3557064724),(1258,120960574922900),(1259,1153054008375943337),(1260,76473782561661419192287373),(1261,140753663434972),(1262,5132068673494926788620288161873952),(1263,16712114228),(1264,9445872508951536042172),(1265,1153060608666992819),(1266,139104663568468),(1267,101715093651496),(1268,139104663273524),(1269,8855126288044705611828),(1270,262470492037476332793191841836),(1271,1153058410180829368),(1272,1098981675520925843),(1273,9002970478057333629075),(1274,968383332164452484),(1275,6936804533563641110676),(1276,1139548159779504309),(1277,1153060609606779061),(1278,1108020212937572502),(1279,815235655193903188),(1280,7859141737249454235781),(1281,109407715909714),(1282,5192923329947815094563755007525026),(1283,9335178535359059173437),(1284,62129319952446),(1285,1139531666433941652),(1286,139102516822164),(1287,14295867540),(1288,127557107761288),(1289,1053947328648847525),(1290,1153060609002676412),(1291,1108003719927292039),(1292,62129655570512),(1293,1044936279962443912),(1294,1153060607592603709),(1295,1013428126947205270),(1296,6510305342),(1297,6308741171),(1298,46733808001044),(1299,1040432680804884615),(1300,1031445275242569881),(1301,77380144857964063808397509),(1302,9445786931761113522373),(1303,12147957896),(1304,118207768879236),(1305,1085468676608802952),(1306,140754468405424),(1307,41543425797410182436457300083856261254),(1308,84122707067025),(1309,70124929098225129814695956),(1310,101165338525829),(1311,67707742001203571594543246),(1312,1044961022799683748),(1313,53332153090118),(1314,45633759518740),(1315,53332488609824),(1316,477438192128532521),(1317,5111771407403575510474127448834244),(1318,310770916827136005),(1319,4026966052),(1320,262473514794756239832709087236),(1321,62129320009769),(1322,139102919516319),(1323,9224371956933029675167),(1324,76473561146694288360972484),(1325,56628137549862),(1326,4161183782),(1327,463926291520200745),(1328,486444291267928132),(1329,77380587593332632860598448),(1330,16845889630),(1331,454892702644117542),(1332,7584178224),(1333,1153058410180960485),(1334,486444289657053225),(1335,140750240481341),(1336,51682885673030),(1337,5192920853161189796119410466488524),(1338,51682885550105),(1339,53332152991769),(1340,47834460635161),(1341,9445786909218977366175),(1342,97318054715526),(1343,508960090515308561),(1344,1153024871049322663),(1345,414377898519330836),(1346,91811972677640),(1347,140750106255527),(1348,999903583431549078),(1349,184665178586136593),(1350,117658348167263),(1351,81919790981188),(1352,70730683680981960566825122),(1353,990895284665180300),(1354,46732801245209),(1355,414377898519330841),(1356,1098999269652856979),(1357,9261364506677514371220),(1358,7181475876),(1359,9076798001593970114583),(1360,8634058124478226407589),(1361,382835108740366361),(1362,8707709976289488437393),(1363,990895282047819909),(1364,9002857884215941685285),(1365,9335097462319832473764),(1366,47834259308569),(1367,1080994217999302833),(1368,1121531563521933493),(1369,22542136057863),(1370,3557081110),(1371,8560320698775009263749),(1372,238708374114467845),(1373,454892702174330888),(1374,990895282786042003),(1375,936845491127328910),(1376,9003078578194030895300),(1377,1031445275242299525),(1378,963862685744357416),(1379,936832844864536709),(1380,828746454008922135),(1381,1121531562716471480),(1382,139102516822169),(1383,990912327162519700),(1384,855771350442336398),(1385,999886538451083406),(1386,9187586561773334241433),(1387,1108007568553975958),(1388,113260906021007),(1389,101166412406932),(1390,1121531562716233909),(1391,128655545450658),(1392,1013430876867526815),(1393,73753035317191154129739940),(1394,130299712094256),(1395,1044949475913932933),(1396,1098996520874180756),(1397,508929300297359377),(1398,454896551270432809),(1399,9445818464106941358256),(1400,74357129206533206764601396),(1401,495452589698629654),(1402,436895898266763281),(1403,77380587629359778128920757),(1404,633901771609009859601386586180),(1405,70730609916528611399319711),(1406,7674638264415529607304),(1407,67077793439838),(1408,1153058410315030712),(1409,1121523316177813670),(1410,9076811512392852299974),(1411,1108009218089869510),(1412,103915996954786),(1413,60480052568102),(1414,14942340134597927993410),(1415,9003002017000365129797),(1416,131957435981998),(1417,463918595072901142),(1418,136905574113464),(1419,60480052314153),(1420,62129319755817),(1421,62129320009766),(1422,12147957910),(1423,9002839869819446304901),(1424,9003074085041039229141),(1425,62129655570480),(1426,67627347927110),(1427,140754468741325),(1428,9445872513900344737901),(1429,77380144839925474432139423),(1430,1153045214095081631),(1431,1153054010859249871),(1432,140752589553869),(1433,140752589668571),(1434,140752589643991),(1435,12349284485),(1436,101165338640517),(1437,1121531562716602552),(1438,136904701681848),(1439,1153058409979633848),(1440,846777897163456665),(1441,1085496165540438178),(1442,77379886378340659139698833),(1443,16040017982),(1444,9445872513900345041084),(1445,9224227824150620029087),(1446,846777897163235461),(1447,990895284665180308),(1448,105014636109975),(1449,9445872513900143747260),(1450,1080990368634101844),(1451,139104999973045),(1452,9076843046387410083975),(1453,959382182505652377),(1454,1022420481855627428),(1455,8781690634858913120422),(1456,1013430327111630998),(1457,936845490187804807),(1458,1044962121102721159),(1459,117658348609669),(1460,990895283188695173),(1461,56631627399206),(1462,120960709206197),(1463,76473561092628545058742366),(1464,8855121781692070961176),(1465,8781650092015765151889),(1466,14610298741271156064322),(1467,60480052568105),(1468,792725353370058887),(1469,8855464055267173736489),(1470,77379886360321863254818975),(1471,1139534415078768788),(1472,140752589652063),(1473,9076870068535266418886),(1474,7584178256),(1475,9076838540037124833391),(1476,9002970490149545255045),(1477,9261364533069014925476),(1478,77380587570812985120686244),(1479,125355601207437),(1480,1153058409375523029),(1481,53332421550148),(1482,9002857885867424759941),(1483,633901773306308474421980233890),(1484,1747442840008957956),(1485,118210788769887),(1486,68916889132204192324452500),(1487,262468981064678267941168398340),(1488,1153058410315284721),(1489,56826302738913760392159300),(1490,1080994217999302821),(1491,633901773785977887723682726069),(1492,9076766467046702309459),(1493,382843355748802580),(1494,633901773084911518939671339176),(1495,1053944579265675409),(1496,1098981675520925859),(1497,140750106263615),(1498,968387732626989206),(1499,103366442483775),(1500,609136625549340423124380074134),(1501,1044961021927227590),(1502,7382769755),(1503,5570543638),(1504,9076870067985174945958),(1505,1080983771162443888),(1506,123314603042287727034376258),(1507,7859209291242790887558),(1508,118211795656837),(1509,1010193228270035548701096288322),(1510,4501496501875354517541),(1511,42041784868921391234281075904443744401),(1512,118210788319255),(1513,508967237811044429),(1514,1130538760830238870),(1515,114361021636741),(1516,9224227824150620053663),(1517,125906632220841),(1518,7932901679850289528979),(1519,127008492937366),(1520,118209647992979),(1521,1108003719927685279),(1522,53332421550112),(1523,1044949476047986823),(1524,25389877416324768745963524),(1525,90716957876292),(1526,75319768064036),(1527,32946918338680239438708780),(1528,8560316187477793636484),(1529,74357498236005667501834374),(1530,9335151479123860553876),(1531,127008023158934),(1532,9150553421901131186296),(1533,8560316187477793742984),(1534,1004416529646256264),(1535,70126147096801536703266948),(1536,8560316187478465282246),(1537,4160929811),(1538,4160954387),(1539,8187682863),(1540,118203875909655),(1541,9150589481488032718968),(1542,62129320009798),(1543,1098999269653364917),(1544,139102516822197),(1545,9002970490152766840979),(1546,56628070391844),(1547,1026918033095172228),(1548,67076719501374),(1549,32039965719555534293139522),(1550,32040039520042628013457474),(1551,118211392823431),(1552,6912761897),(1553,7933032305682778628231),(1554,626471412470813042770552012880),(1555,401455),(1556,18777495616068704296262747039990136876),(1557,936857587298787463),(1558,27490542338055),(1559,932341889620869256),(1560,8634058123376835305605),(1561,112713230590085),(1562,792728651904958600),(1563,6308634671),(1564,9187550532977523703905),(1565,76473450488747290592059524),(1566,262472608284894998395076755462),(1567,9445872513900344090685),(1568,508966138433806377),(1569,184668476852469765),(1570,8523395679379461947524),(1571,1026940575633997924),(1572,61029271093286),(1573,33853944744784538091667500),(1574,1026907584043212841),(1575,225202523840102409),(1576,968382777911558182),(1577,125908376780947),(1578,8892267488468435869836),(1579,9298118379386046660742),(1580,33853833920188962826453008),(1581,486444287844851717),(1582,3288719382),(1583,12685058222),(1584,6493970066010503446663),(1585,27491079413798),(1586,139102651064468),(1587,127008492937426),(1588,125908847075538),(1589,25390246427773483916345350),(1590,56631425687559),(1591,1085495068646211720),(1592,382828510462550021),(1593,59380540940324),(1594,262473817100029646078455365636),(1595,463924644199129120),(1596,633901773785923822537653264552),(1597,131957436063918),(1598,1459212464192790532),(1599,59380540940356),(1600,55531578957860),(1601,17614157431096058850378155918396276740),(1602,9003056070092773687460),(1603,1468220762757849127),(1604,1643868844672458756),(1605,7933050320628762165380),(1606,56628204453895),(1607,144296838723706289299171865974100656799748),(1608,454914145603756037),(1609,981886983952621719),(1610,8117526753722108256404),(1611,16712081592),(1612,140752589668559),(1613,140752589545631),(1614,67102983763327300746215558),(1615,1035950524204638342),(1616,55617266180316484999348264),(1617,828761847507255429),(1618,101167217713285),(1619,9335065910729866682516),(1620,76473782561672966145056988),(1621,1139534415078654100),(1622,1013430876397756575),(1623,42540427933790804778730351012907417797),(1624,77380144830940816776732848),(1625,8634058124478226169896),(1626,74357461319984126634999870),(1627,1008923975550230568),(1628,7010550965365929853073),(1629,139104933036216),(1630,508966138030718993),(1631,7785255666367503343748),(1632,136905708314808),(1633,6678527591384127406120),(1634,828749752879349895),(1635,101165338624135),(1636,30225949706249592599789572),(1637,76473782561666368001245357),(1638,153825244025977693868251871259364050698274),(1639,9003002020299101733012),(1640,7859159753297432559764),(1641,73753367372096930460377261),(1642,9445854496202495418552),(1643,756688860038086696),(1644,1153060607123661005),(1645,9003074085041173471396),(1646,1108003720128938134),(1647,815243901531111464),(1648,51682885648409),(1649,62128715882575),(1650,77379886378341760127746193),(1651,1044962121573073092),(1652,1098999269787607236),(1653,70729171056982813226320017),(1654,1099004217925476562),(1655,114906549305392),(1656,9445872506202488479932),(1657,9445818463007429894320),(1658,140753663434974),(1659,52232909922324),(1660,120958427021465),(1661,125908376821907),(1662,15053034108739421585474),(1663,1116968032187777040),(1664,9076870068535266394247),(1665,136904298971356),(1666,1098999269653364869),(1667,1121517267790217349),(1668,73751743860435318383739014),(1669,1153060609606975708),(1670,11342651540),(1671,1153054010859307228),(1672,14765695109),(1673,9335137994716412084412),(1674,1008928926910234782),(1675,9076870068535266394319),(1676,6510272579),(1677,1071984270166999255),(1678,1031445275242807444),(1679,936857587298803845),(1680,84122707066889),(1681,5839020054),(1682,1135039063399170237),(1683,140754468831452),(1684,74357498236005668642685062),(1685,1153060609002504361),(1686,84122707067013),(1687,9224385468831423414426),(1688,1040449725517054102),(1689,1139534415078768836),(1690,92919001432212),(1691,125908377288852),(1692,1153058410180968663),(1693,1067452079008948356),(1694,626470506219350395132292153520),(1695,55528894308372),(1696,1121499673456427156),(1697,140754200461543),(1698,8560081976655523029127),(1699,136904768757913),(1700,67076786634805),(1701,1108007568553951367),(1702,101165338640519),(1703,139104933036185),(1704,139104932782233),(1705,1121518367436087431),(1706,9187586568371612090537),(1707,9187532518028922773672),(1708,74357129229057803179778183),(1709,9187577559523157352663),(1710,76473561187228334476247204),(1711,8855513643248164126856),(1712,139102651064525),(1713,140754200354951),(1714,508960090515251217),(1715,8254898198),(1716,11207688214),(1717,7859141737249454194841),(1718,84122706968597),(1719,6308945987),(1720,123314344747336099095494722),(1721,70729097251986621515186335),(1722,1085495067438252168),(1723,9076843046387410346119),(1724,1085480221950484616),(1725,77380144848956864620781744),(1726,9445818463007429746864),(1727,1139544860439232708),(1728,1008928925903593630),(1729,9335178535360133562461),(1730,101166412406934),(1731,810740302977540228),(1732,75564874335441879278280851),(1733,959381083127947397),(1734,51682885287958),(1735,981901280825409620),(1736,140754468642997),(1737,954847243642388564),(1738,131957436039345),(1739,73753035317191154398240964),(1740,47834460635158),(1741,8855504633851362640020),(1742,77380587588826833874288788),(1743,262470492037476332793527369762),(1744,887308094182588581),(1745,56631627259945),(1746,123615801299355078483943430),(1747,981897982155882520),(1748,1053966022494265479),(1749,51682885484569),(1750,76473413523137769741950997),(1751,418881499220639797),(1752,1153060609606975724),(1753,1099002018432434381),(1754,1182075622925584638697737373518146427347419140),(1755,47834259144711),(1756,1468229559052197894),(1757,15053092659383337893938),(1758,139104395993308),(1759,454892702778163205),(1760,56628204609558),(1761,184665178586120209),(1762,70126220951342272520454278),(1763,5192923331761572848961157552636076),(1764,51682885672985),(1765,42540427933790804778689814218281549996),(1766,9335097462319832539309),(1767,140750240579633),(1768,140754468692149),(1769,131957302001805),(1770,125908511531156),(1771,1139547611097530583),(1772,9445872497405053149372),(1773,140752589652113),(1774,4094124070),(1775,8486511172589284270176),(1776,47830433693704),(1777,423386199231766547),(1778,16175079637),(1779,1080994217999343788),(1780,5838782483),(1781,968375087102369939),(1782,51682885287961),(1783,12148088985),(1784,981897982155816976),(1785,3210030734989714432004),(1786,9335178535360133865660),(1787,1153054010859307213),(1788,53332421533776),(1789,62127776063527),(1790,3984951630216428855321),(1791,279807698028289527123580387394),(1792,14757823148216879308818),(1793,7382720599),(1794,7382482966),(1795,1837524728295251974),(1796,8302034746641488691220),(1797,262472003526792244406432153644),(1798,53332622811168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693038,get4 s2693038 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693038 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147a635c0ff18d5 0x3fc647451f81fe 0x333607f8ccc991f 0x367a12bc0ff04ad) (w 0x3fc6d24d9f81fe 0x3fe07f8db49b4b 0x36d6331866712a5 0x383e08b81231219)) (q (w 0x38463a987950411 0x219643287cf0fe1 0x1e7a3ddc5ff0f75 0x75c4614e138ea6) (w 0x19f434f4e15924e 0xa2413f869e9c2f 0x386e3a387589c33 0x15cc3974e1d80f6))) (q (q (w 0x34009882c9c3f 0x1082710c93b002e 0x153c6d34e238eaa 0xbec40f4e258ac6) (w 0xe8a713c317169a 0x1abc2f24e2995be 0x2972716c32d1c57 0x38c61028e2f8706)) (q (w 0xc2a6ecc4511bb1 0xbc11e4e3383ae 0xa340d24e358486 0x7245484e37851e) (w 0xa34141839e9523 0x38ee07181109c73 0x38f62b585670fa5 0x139a71fc2990cd9)))) (q (q (q (w 0x1022720c3cb0256 0x390e1e584e7005a 0xd6636386cf06b1 0xbbc722c1430655) (w 0x346c4c5892c9c8f 0x18cc318860d1c93 0x39360eb8a829c97 0x672725ce4b119a)) (q (w 0x1edc04b80f70156 0x2cdc663817b02ee 0x97c080810d10ba 0x1c644b14e4f8852) (w 0x12c434d4e518a6e 0x1c52729c62f0c62 0x395631786350dba 0x3922728c62f1ca1))) (q (q (w 0x394472589470bfe 0xe3431986311c9e 0x2c82724c38b0722 0x18cc31786e30bfe) (w 0x20ec174895a9643 0x18d436f87149c97 0x15f41c44e578c5e 0xbbc19581390a1e)) (q (w 0x1ad41bf826904ca 0x395c4b14e598d76 0xe441c58e49123a 0x2d6e3688b5a9c93) (w 0x4b466383191a12 0x8cc1154d098dce 0x3402115c6330c62 0x13ac4d3822b0b96))))) (q (q (q (q (w 0xc6436286d105f6 0x18cc318825f062a 0x18c468045cb8dce 0x4cc2e54d018c66) (w 0x3924472838d0716 0x396e5568da68b97 0x19c49681790976 0x10a41eb83f300ba)) (q (w 0x397648e8433085e 0x73c06589fd062d 0x369c19782230286 0x16c5a888cd02f2) (w 0x39742fc81fb045e 0x10bc21486310572 0x34041bf86330866 0x5e442e49fd91ca))) (q (q (w 0x24b46cc81390286 0x2d461eb83ff07d2 0x2d442fc822f0425 0x2d4631982650c62) (w 0x24b425d8a2f1cb5 0x84c1eb822d1a36 0x18c45a885f10bde 0x24741c6863304ca)) (q (w 0x10cc72488e50b96 0x172c4fe842f0852 0x8b6724838d0716 0x172e3e987c907c1) (w 0x1ad44fec71512c5 0xe443178635045a 0x1af44fe422d8716 0x18bc1c886350716)))) (q (q (q (w 0x1b145ca422d845a 0x5441c44b518d6a 0x328e5a68ca2972b 0x18bc31a86e10e29) (w 0x392610083289b33 0xc540bd823103ed 0xe2c651825f024a 0x3e43db4231871a)) (q (w 0x49466381770632 0xe2c65182310dca 0xbbc72440f9871a 0x2622651c37f0463) (w 0x20c0bc8e498272 0xe341bf8ca3119a 0x3e4472822d12a2 0x4e408b81769947))) (q (q (w 0xe341bf82ef0656 0x328c3db80f911ca 0x5e4078817a9947 0x397636a87149cb7) (w 0xdfc6518e491671 0x3e607c88e5071a 0x2ce60da84970b3d 0x395429b8e4d188d)) (q (w 0x10cc21784290e32 0x16f45914ca38c5e 0x233417284e112b6 0x23940868ca31506) (w 0x366429b891d188e 0x1c6438a86df1caa 0x18bc31a82b912c6 0x3e46d3838b0722)))))) (q (q (q (q (q (w 0x2544214842f0866 0x18d472e40f9845a 0x804113422d8c5e 0xe460eb8a948717) (w 0x369c72881b50b3d 0x100c7108a2f06da 0x1a6c6d084891ca6 0x18c412f85cd0b9e)) (q (w 0xba46f886330c5e 0x18442148433085e 0x173c0e78c149507 0x18bc15c8a830d32) (w 0x1732541c8cd0c66 0x4340b54c158c22 0x394636e89629c93 0x39444a34a839506))) (q (q (w 0x5e40a987b69ca3 0x197c3b14e5d9cb6 0x12fc2f285e70eaa 0x369c03884df0d5a) (w 0x10a44e180cb1cba 0x1b44808433085e 0x393c18a88e48ec7 0xf3448e87630202)) (q (w 0xedc4ad88cd0792 0x89c0e7801f0baa 0x2334319862f0446 0x1d8c10088cc8ec7) (w 0x251c54182b91ca2 0x33023b1c397072a 0xdd472a4a838dd6 0x1d8e3b1894712c6)))) (q (q (q (w 0x50c660c2011569 0x394630a86f89c9f 0x21f272ec2011bd9 0xf5c6064e5f82a2) (w 0x4346514e61881e 0x33c46cc891d11ca 0x8045334ca38c5e 0x33c2731c8e519e3)) (q (w 0x399646687630572 0x89a733c6c512f9 0x39ae1008e6980ee 0x1eda736c725065d) (w 0x5e472d88a1029e 0x21741c5887d00da 0x256c1748df11cd6 0x10bc21482b914a6))) (q (q (w 0x398c46687630866 0x398e46687630572 0x39ac1008b1b1c95 0x399447283331b4e) (w 0xae446687631cc6 0x1d8e219842f0852 0x39844a38e5512c5 0x8dc32e868d0912)) (q (w 0xae41cb82390726 0x8de3b182e512b6 0x258c31786351b61 0x18ec24789ec8473) (w 0x1c0437f829b0c72 0x1c9c3978b230d1a 0x10a436e8c471616 0x24043128433085e))))) (q (q (q (q (w 0x14dc59c4b1b8cba 0xe5439d871b1c42 0x18d415c8b1b0472 0x10bc1718df10c5e) (w 0x256c4b184290866 0x1a3258dc76305ca 0x1cec7108db1892e 0xb8c6f882b91c97)) (q (w 0x19742148433085e 0x39563b182e512b6 0x1f1c6cf8e4707bd 0x14c31c863b0f3a) (w 0x30345858b2308ce 0x311c48e810d19ee 0x1b8436e86df11ca 0xae458d8e550472))) (q (q (w 0x10cc21789010c4a 0x256c4b1865d0852 0x16b211cc76305ca 0x125c49d839d0e1e) (w 0x240a387c68d0912 0x317c4728adb0202 0xae4387871506b6 0x3e431782650c6a)) (q (w 0x10cc21782e31be2 0x258c32e82370852 0x21743b182e512b6 0x37c415c8e4b0472) (w 0x10a4219842f05c6 0x1d8c172895b0cba 0x33bc2d5423792c6 0x1ac42b2832b0e4a)))) (q (q (q (w 0x8e60a18aad09fe 0x84c17180bf02b5 0x1c3e07c842f04ca 0x1843b1c0650365) (w 0x36342b2887d0e1e 0x8e41eb858b03f6 0x346c49682b90286 0x3e411b89510c66)) (q (w 0x369c729895b0c62 0x8e6214842f0866 0x7ec58dc3d70b15 0x15b40a18d8d09fe) (w 0x346c49682391c42 0x10bc2198da70c66 0x18c411b89510852 0x33be2b68dec8473))) (q (q (w 0xbaa725c38101fd 0x2392729c60d0c0a 0x15945338ded0046 0x1842ff81b3188e) (w 0x2334109887d00ca 0x99415c81fb045e 0x3e4219842f0852 0x381a72ac23712a2)) (q (w 0x154c4b14e078eaa 0x398e2be887c9cc3 0x50c4b98e611239 0x16b42b28e63125a) (w 0x97c72984b30b56 0x8e411b895104ca 0x10a421784331b4e 0x2f063768bc09ca7))))))) (q (q (q (q (q (q (w 0x8dc4a886330c62 0x1f1c165874a9cc3 0x17fc1f088cd188e 0x130c02984690c1a) (w 0x13ec27f8d8d1376 0x398449681430ada 0xae47298e211caa 0x369c11b89511202)) (q (w 0x8e4214842f0866 0x394e37089628473 0x388429b898b0045 0x10a431a873b0e36) (w 0x39563178433085e 0x2472729ce5312c6 0xc540808e530266 0x311c0e781d711ca))) (q (q (w 0x398621784290866 0x18bc31a896b12c5 0x135c556892c9cc7 0x17e45d183d707d2) (w 0x7dc5ce8b510a6e 0x23947298101062a 0x7ec731891d152a 0x17fc6238e610446)) (q (w 0xe5431986310572 0x369c11b8951072e 0x2334214842f0866 0x2544306823904be) (w 0x1cec4b144d7846e 0x50c27f856d1276 0x24b411c858b07ae 0x18c431984d71a36)))) (q (q (q (w 0x10cc6d3823712a2 0x23925a8c429085e 0x7dc18b822303ae 0x10cc12f82b9188e) (w 0xe5c1ca8429085e 0x1b1435a81fb0472 0x2d441328213000e 0x172418c4e53919a)) (q (w 0x173448e81f5076e 0x1c7298b210b9e 0x97c35a86c50426 0xe5c1ca862f04ca) (w 0x135c68d892d0472 0x8dc4a886310c66 0x3404109423996a2 0x9945a88239072b))) (q (q (w 0x8e611b895109ae 0x172619686b11559 0x7ec1eb8b518286 0x346c49685f10bde) (w 0x1c3a680c6310c66 0x7ec1078d8d0aca 0x369c11c887d0286 0x24b4214842f0866)) (q (w 0x18c431984d71a36 0x56a387c23712a2 0xfb427f80bf0aca 0x21f4387858b07ae) (w 0x8e40a182e304ca 0x135c68d892d01f2 0x8dc4a886310c66 0x10a421784331b4e))))) (q (q (q (q (w 0x173435a822a82b7 0x8ae319862f0ba2 0x137c11cc10102f5 0xce404d822b076e) (w 0x25440ad8b21123a 0x317c6cc422b846e 0x173a26bc96304ca 0x75c2f889470d6a)) (q (w 0x89c11481fb039e 0x1c3e319862f0c62 0x36662e78da10b99 0x3686319862f04be) (w 0x251c2e786b50729 0x7ec11181cf03ae 0x24b425d891c872b 0x18c468d8b210456))) (q (q (w 0x8ae11b89510c66 0x9040fc803915b5 0x26c19c830104be 0x3cc09187b69ca7) (w 0x4e443e81ab02e6 0x394c0fd82ef065a 0x8ac04d85f3017e 0x3e413282e30672)) (q (w 0x10bc11b895102b6 0x9941ca422b8602 0xe5631988cd0c5e 0x27f22f9c06d02f5) (w 0xc1c1ad85f3072e 0xbbc69f81d70202 0x17c435a8da1188e 0x8ac466870f072a)))) (q (q (q (w 0x10a431886350572 0x18cc3178433085e 0xc040ad823712a2 0xe56083891c8457) (w 0x258c3ad8e570e96 0x34fc114801d00f2 0x17ce466890103ae 0x17cc387c5ff128d)) (q (w 0x17ce466895103fe 0x7440ea83831c95 0x88c53383291bd2 0x233448086250be6) (w 0x2f0406545f385de 0x19fc17580c10be6 0x994318825f0572 0x18cc219842f0852))) (q (q (w 0x256a060c15f12a2 0xe5c1c980c10c0a 0x8ac0ad823712a2 0x97e533870e8183) (w 0x8e44e942eb92a2 0x304175806d043a 0xae411b815b0456 0x1c8c35940c1919a)) (q (w 0x8a40eb870e8473 0x8dc4a882b90182 0x97a060c22b119a 0xae446680c103f6) (w 0x306115823712a2 0x167a12fc14509f5 0x183406042eb8a6e 0x30611b89510456)))))) (q (q (q (q (q (w 0x18e03380630365 0x464115c14b02ed 0xccc4578ca50762 0x304472439382b6) (w 0x21f21c9c87d0726 0x3e4538856500c6 0xe4c1f9892d07ae 0x5ca031c23712a2)) (q (w 0x3044728333025a 0xe4c033805d02b6 0x399a031c063123a 0x49447240f98d6a) (w 0x16c0b9815b0182 0x17bc117821300ca 0x239419980f90bf2 0x18cc13286310182))) (q (q (w 0x18c11b895102b6 0x16445cf84da80c7 0x30648086250ade 0xee01d80f30761) (w 0x18bc31a86df0e25 0x251c4e285ce81f3 0x18cc317826904ca 0x8be511832882b7)) (q (w 0x8de0a18bbf1559 0x56a1c9c53709b5 0xcba0adc9470dca 0x103a214cb6b09ee) (w 0x1d345ba45f3812e 0xf7c3aa87cc8e1f 0x27163a589cc915f 0x2c4a03cce1b00f1)))) (q (q (q (w 0x39724e6c3db028e 0x35b2214c2010852 0x12ec4b984dd0272 0x1ad4362831693fb) (w 0x2c4e05080d894cf 0x8b64b183750459 0x258a5dfc1d718e5 0x2b32116c22d0e6a)) (q (w 0xdb41d14acd8d86 0x368609381769adb 0x386e31d863913d9 0x392e0848103191d) (w 0x15942b6850d1259 0x6d40b6859d0272 0x12d4466883b00ee 0x122434e861f07f6))) (q (q (w 0x18c31786310d42 0x1e6a729c95b1276 0xe40fa4e578a3e 0x1a842588e529cc3) (w 0x256c031862f0c62 0x1d542624e5390ba 0x38405787b6898b 0x15bc33387269cc7)) (q (w 0x399e2b68e5c9ccb 0x394c735c73912c5 0x15545704e5392b6 0x201e3a888069cdf) (w 0x1c406e8e630ea9 0x18c480806d00ea 0x75c086830c9cc7 0x39ce082816a9ce3))))) (q (q (q (q (w 0x39d60ec83bd0b85 0x1d3273bc5730841 0x2a8c3e9816901d6 0x18946388be5021a) (w 0x147c0b44e799202 0x2eae0868baa9cf7 0x39f62308ce309f1 0x18d4370837b1be9)) (q (w 0x1bb43dd4df58c5e 0x1cec1ba8ca29cff 0x3a060ff87549947 0x270c741c1670451) (w 0x173c49683b7039e 0x18c42ff8d1b0b9a 0x2474742c6330c5e 0x328c4b14e879642))) (q (q (w 0x328e42e88cd1276 0x1a32744c0770931 0x1692745c4630cc6 0x37d44724e8d8966) (w 0x1b8438e88e49beb 0x14dc29c871b13da 0x18d433286810b32 0x2174480862f0c4a)) (q (w 0x3a3e72986390c76 0x136c26e85bd1d05 0x1a3439385970d52 0x3a0c3318e8e9d07) (w 0x3a3e42e83751ca6 0x1994472871d13d9 0x15bc2b6868d0046 0x18e474785950ad2)))) (q (q (q (w 0x240431285b70c76 0x2942747ce5310ba 0x1bfc26d84dd0216 0x122c34087270d52) (w 0x240431285990922 0x2542748c85d1ca6 0x1a34743ce870cba 0x1c6c29b8e910b2a)) (q (w 0xdd474789470dba 0x394c42e862f0c6a 0x398c14d82269d1f 0x1c045eb887d13da) (w 0x2f1441d87270e5e 0x29fc244848b0d02 0x18c48086250b3a 0x18e431d885d17ca))) (q (q (w 0x39c44724e939ca6 0x16dc749856d0046 0xdd438d4e7190ba 0x18d42cd85371d2b) (w 0xdd44ee4e978c5e 0x11c1114e998c6a 0x294413c80c10452 0x15bc74c849117de)) (q (w 0x39c44a386dd1d2e 0x18947478be518e2 0x258c729885d1202 0x1a0412b8c288183) (w 0x24043128e830cca 0x2174060827d1ca6 0x23940868e4c84af 0x95c2c9856d0046)))))))) (q (q (q (q (q (q (q (w 0x39e212bc5b710ba 0x4340eb816f00e2 0x15bc2b6802311ca 0x16dc31c82571d26) (w 0x277212bce5310ba 0x2fbc248868d1d0e 0x14dc74885690ade 0x95c4a386dd0e36)) (q (w 0x18d4060835b04fa 0x394c42e89010c5e 0x1b841a040c192c6 0xdfc29b83990e36) (w 0x189431a8c290b32 0x394c03189010c5e 0x95e6518375045a 0x105447283450e39))) (q (q (w 0x15bc2b689ed0046 0x18e448086250ad2 0x1c76729885d0b6e 0x30a63cd81ff0e99) (w 0x1aa43948381065a 0x584082810b0d62 0x18942c984e109b6 0x110c2cf4e719202)) (q (w 0x1c746ff84411ce2 0x1a1c12b85690ade 0x30415e82c30d06 0x233442e8ca31202) (w 0x25aa060c9631ca6 0x18bc31a825786ea 0xc4238ec9630d0f 0x1c7448e4e718a6e)))) (q (q (q (w 0x5844b940c18182 0x135c01186e11caa 0xdd42db8dfd11ca 0x1b74742471d92c6) (w 0x39564b1871d128e 0x2f5c731851f02d9 0x31c45e287d310fa 0x24043128e5517ca)) (q (w 0x198c591895100c6 0x20ec24884890d16 0x394c42e868f092e 0x8c6fe88e49cab) (w 0x1bb43dd89471bfb 0x254472a856d125a 0x394c42e86311646 0x1bfc38089ec8f77))) (q (q (w 0x124424586850e4e 0x1c6a72ac9010c4a 0x14dc4a383750dba 0x39542ce85990e3a) (w 0x258c42e862f0c6a 0x394c3dd82c3057a 0x37f62db8dfc8e3b 0x1a2432e8e7f12a1)) (q (w 0x105272ace530c62 0x1a144f68e638702 0x37f44a38e550922 0x15a42b7856d125a) (w 0x1eec15e82c30e3a 0x394c42e89010c4a 0x1a1e343891c8e3b 0x328c06089630e3a))))) (q (q (q (q (w 0x5043aa40c1919a 0x154c07c471d827a 0x1eee537897881f3 0x135c07c88e5123a) (w 0x2174031837f0e76 0xd6c38c4ca392c6 0x288c26e83090a6e 0x239448e810d12ea)) (q (w 0x328c39d84d701f2 0x258c49d885d0c5e 0x37f602782089947 0x2bfc4a8860d0b15) (w 0x7ec0608e530c62 0x13fc27d83d70d52 0x395642e81431b1a 0x1a22680c60d1a01))) (q (q (w 0x3a0e3468e7984e6 0x304680c6ed1a01 0x1d743cd4e8590ba 0x25e40b5827500f6) (w 0x23940868dbf13a6 0x6d41ba83990662 0x30410c80630c4a 0x42c6414e8790ba)) (q (w 0x166c706816918ee 0x2392747c9010c4a 0x173c0ad81cf152a 0x3a1c4a386dd0c32) (w 0x217406086330c5e 0x178c19380531d1e 0x1aac35386ff0bca 0xe0c1c0865d15fe)))) (q (q (q (w 0x2544729885d06fe 0x328c72a892d1d0a 0x56e4b1868712c6 0x2542343ce551259) (w 0x21740608a091a02 0x56e0ad86871ca6 0x14fa343c10d1be9 0x15c43e7c7cf0fe2)) (q (w 0x56c48086250ae6 0x15cc3e74ca3887e 0x270c651898a9a03 0x258c49d885d0d0e) (w 0x247439d80f88d0f 0x3e649d89630d0e 0xdd41cf8e590e29 0x18d439d84d711ca))) (q (q (w 0x3e449680630c5e 0x1d3207cc93b12c6 0x5b4082810b0092 0x38f40a18981155a) (w 0x56c48086250976 0x15b40ad468790ba 0x35c0cc81ac9317 0x1edc057807f02ae)) (q (w 0xcc45f0871b12e2 0x18c31786350dc2 0xdd40ad85650182 0x367c28f832a8183) (w 0x2174480862516ea 0x17520ccc15b0ade 0x6b6319862f0dba 0x6b44a383b90331)))))) (q (q (q (q (q (w 0x73c13a83b70052 0x274c1778cf709c2 0x304472810d12f2 0x21f441d898b125a) (w 0x21740ad81b50b26 0x20ea0d6c96301f2 0x167c43e84970182 0x1b8462f871b0a6e)) (q (w 0x258c31782650c6a 0x7c0cc40c19ca6 0xbbc67b816f04ea 0x2394086897913a6) (w 0x924343892d0182 0x3e442e815b035a 0x11c2e440c19ca6 0x247207cc1430092))) (q (q (w 0x18bc31a80c104ae 0xd2c0c140c192c6 0x1d5460282f701de 0x1e3a0adc4210efa) (w 0x6ca0ccc2090f2e 0x397c06041ad95b2 0x17261b683988697 0x494060468786fe)) (q (w 0x30419981769077 0x2f044a8483b9076 0x262e05581a490bb 0x270e39d855b1a4d) (w 0x4c45614ad98c5e 0x24ec56c89629587 0x2b6601b81a49277 0x7fc52181a91b71)))) (q (q (q (w 0x282451084910916 0xdfc2cc822f12ea 0xdbc38d83990a6e 0x18bc31286350dc2) (w 0xccc2b680631202 0x35b25e0c0c11276 0x163c11680630e8a 0x2f0406083331276)) (q (w 0x1ce426b4bc18cfe 0x23345e0895b12c6 0x179226bc0c11bde 0x197457f89638d4e) (w 0x3fc59083949783 0x940eb81d1128e 0x24043128903060e 0x1eb41ae439585de))) (q (q (w 0xc9c4b94b218ea2 0x25ac48e82c30446 0xd6c317863503a2 0xd6c1cf87451642) (w 0x15b42c780630c4a 0x135c472822d1276 0x19fc1c1838106fe 0x3fc1008de88c6b)) (q (w 0x940eb81d112a2 0x18944818307072a 0xe0c1c082ef1202 0x18d4735895a872b) (w 0xdfc031835b073e 0xe5626b88e5072a 0x256c4a381d70565 0x240431286050bfe))))) (q (q (q (q (w 0x25441eb84690b16 0x7f452186a70e02 0x2884395823103f6 0xe5452e89750e5e) (w 0x239449d856d0c62 0x1d121cac8cd09ae 0x18c1cc83a106ea 0xce4116893b0b1e)) (q (w 0x1834121422d8182 0x297450481fb12a2 0x18c33f822d06fe 0x8b6060809b0672) (w 0x12d41bf81390359 0x7ec34f8a5d065a 0x8b44ad8a330c3e 0x18bc21786310136))) (q (q (w 0xbbc060833900c6 0x10cc217858f0b0a 0x239449d856d09e2 0x6b643e839509ae) (w 0x8b62cc85370341 0x27321cac6b50e29 0xa8c2f24433840e 0x143b944d78536)) (q (w 0x38c012862f8292 0x262452e8307009e 0x172231ac2ef1206 0x1726060833300c6) (w 0x2fc3db8ad110f9 0x28e40ba80850122 0xdfc060842f04ca 0x240c1a58101085f)))) (q (q (q (w 0x24b41bf85c911ca 0x2e5441d469f835a 0x6b4496826904ca 0x18d2132c5c90182) (w 0x1a7c0d6815f1202 0x9a6060826511ca 0x18c40fd820110b9 0xe0c3a845c98c66)) (q (w 0x1894318c35d0f5a 0x18ce24484088c4b 0x29746ee862504d1 0x7440d6892d0b92) (w 0x239417781010616 0x2972312c26904ca 0x6b449685c9085e 0x10be13288e50c4a))) (q (q (w 0x23322e4c27d0d1d 0x6b4496834b085e 0xd2e19c8d84835b 0xcaa217c1ad0182) (w 0x9a41ad8063176e 0xbbc09c81ad0672 0x99447280c1085e 0x30636e85ce80c7)) (q (w 0x5aa0d6c4690d19 0x89a132c0710282 0x9a61f0804900a6 0x13e4217c0511c75) (w 0x189607d84bb12e6 0x1f341348db90359 0x25cc27c80510eaa 0x3ec4b981450976))))))) (q (q (q (q (q (q (w 0xee423784da835b 0x18d628e86b288df 0x343c50a857f1965 0x18c39b837b1ba2) (w 0x33dc3fa853e8d3f 0xe9c27e84f90e3a 0x12ec26e84df087e 0x1ede20d853e8ee7)) (q (w 0x136a3afc75f00f5 0x18a4711483b8772 0x21761008b771bd2 0x1f1c10e8a9d0f39) (w 0x217470383e11bd2 0x33dc21f83bd01f2 0x3ec26e84df1bc2 0x25cc25d8aad08ce))) (q (q (w 0x119c703487d8286 0x381a466c1050216 0x119c3cc48e581f6 0x33dc29f87730fda) (w 0x12ec26e84df087e 0x5a438e8d708ee7 0x12ec26e85930ad6 0x2476038816a9203)) (q (w 0x13f4496c0530449 0x10a249dc14100e2 0x10a60a189730e5a 0x74c14a846f1c15) (w 0xcbc35782f5044e 0x7fc6db80711276 0x2ab443e8429119a 0x1c60a189730976)))) (q (q (q (w 0xbb418e86e112c1 0x2a7435981cf06da 0x404038862d0c56 0x10a625d80fb10fa) (w 0x1cb61b7873b1759 0x10fc1de80f902b5 0x137426f8de119ee 0x25cc25d8aad08ce)) (q (w 0x343c6ce415b8286 0x32dc466c73b0ab6 0xdb4469856509e2 0x50c4b9815b0202) (w 0x16dc21488bd1196 0x251e09e8cc88853 0x254638d86fd0e4d 0x4f44adc3a71991))) (q (q (w 0x2b462ee86b2955b 0x18445cac68912b1 0x12cc3ef840b0932 0x251449c88390f7a) (w 0x29441e086270c52 0x1b403a80770b26 0x5ac0b483d708ce 0xe9c21f814309fa)) (q (w 0x137426f8cf7076e 0x12666e484290976 0x8041c581e10449 0x1f7e3a98e070f1a) (w 0x2532651c56d1b91 0x24ea659c935119a 0x38aa49dcdb71552 0x804197832d0e4a))))) (q (q (q (q (w 0x32cc372893b1c0e 0x13f4233856506da 0x41408084bb1a46 0x784113493b8216) (w 0x15b449d41e1844a 0x10a46e484990286 0x12660108cc8844f 0x5ac233802114a1)) (q (w 0x840b7493b89fa 0x137c26e89010b26 0x50c49d49018976 0x22f42148dc919ee) (w 0x137426f843f1196 0x6aa554c2270976 0x33dc49d41ab830e 0x137426f843f12e6))) (q (q (w 0x32de0a18cb38976 0x156c34f8a19119d 0x294234fce0711a6 0x119c46588bd0ae2) (w 0x25cc25d84fd0216 0x89c55484290286 0x6140f988009433 0x36dc1768869063a)) (q (w 0x14bc21087550082 0x286426d85370a32 0x41408588cb117a 0x25cc25d84fd08ce) (w 0x2aa4080836d0286 0x89c21488c70dca 0x119c45e869e8a5f 0x234a34fc869118a)))) (q (q (q (w 0x17fc5f986bf16ae 0x1041ed88c90b6a 0x10e4220869f07ae 0x12ec27e81050216) (w 0x10a4463814312e6 0x14bc1138aa9118a 0x7cc25980aa8d3f 0x1cec1918e370b52)) (q (w 0x14dc0d288d31386 0x14bc21b869f09b6 0x10a446384bb118a 0x50c4b985650202) (w 0x2b141138aa906da 0x13c4113814312e6 0xc8e1388b20844f 0xe7a214c017109d))) (q (q (w 0x2ab449d452f86ea 0x1a7e1d3826511c6 0x18b431582f30d65 0xbce0b58cb30932) (w 0xbcc1d38265128d 0xe9c67b82650d3e 0x12ec26e84df087e 0x9966e4822710fa)) (q (w 0x39da179c3751199 0x2354038469f8ae2 0x2aa038c10d11c6 0x1c0c24e84b3001a) (w 0x16a40d2828f0c9e 0x270c1ba86dd0e2e 0x21f6031873b0ab6 0x10a600680130851)))))) (q (q (q (q (q (w 0x1c446f887d11d5 0x994080810d11ba 0x1c66e48565044e 0x1c408580751bc1) (w 0xef43b940719946 0x22f425d810d09be 0x1c411388bb1196 0x232c45e8cb71b92)) (q (w 0x89c03888bb021a 0x9944808dc884cb 0x22ec45e88cb021a 0x101a113c22700e2) (w 0x1e7a132c6050962 0x74c334877385ea 0x16c46398b770d66 0x369c324885e919b))) (q (q (w 0x36e422f84690d12 0x1d4c3e388cd1c0e 0x1c0c31b81450e96 0xdbc4fc87190dfa) (w 0x212c42a88630e76 0x2022466c05101f6 0x5dc0bc8119010a 0x2406199872d1142)) (q (w 0x176449dc65d1bbd 0x106c1c08ccc928f 0x381c61b82c30f3e 0x251c0a281ad0ea6) (w 0xdbc5d68739127a 0x3ec19989011282 0x12ec27c80510272 0x24061de85b712e6)))) (q (q (q (w 0xef4346865d0359 0x12242598829058e 0x36f439d88e70b5a 0x233448088dd11d6) (w 0x12ec27c8973044e 0xdb45ce41ad877a 0x6b2259c333024a 0x137c26e843f0a6e)) (q (w 0x217470348cd8976 0x107c31586b301d6 0xef4466862d083a 0x137426f843f01f6) (w 0x25cc25d84f900a2 0xf842ed86b2883f 0x176e20d851d1c06 0x217632186110d49))) (q (q (w 0x216432d8a870bf1 0x217c1358aff0e4e 0x1c1438c89e10ca2 0x1cec35f86c70dfa) (w 0x13e41eb836f13f2 0x233603188470976 0xf8435987cb0b65 0x332228ec41b0a3a)) (q (w 0x240624c8201149a 0x14742e584691c3d 0xa41128327064a 0x51448084991992) (w 0x12ec27c843f00a2 0x1cec1d1451d92e6 0x3ec28e494786de 0x107c25d84dd09be))))) (q (q (q (q (w 0xe743828a12883f 0x88420f451d862e 0x1e7c0e98224883f 0x387c1c18381064e) (w 0x1d543a98d7108d2 0x12ec27c8051028a 0x74c1114a1992e6 0xe0c1c083270f36)) (q (w 0x11a42ce8e1f018a 0x1d543a68d7108c2 0x3ec50c814500f2 0x25cc25d84f900a2) (w 0xd2435940c5877a 0x31611380c49433 0x11a411283271c3d 0x126466485cb0052))) (q (q (w 0x10fc02881451202 0x25cc25d84f90a72 0x892062c0c501f6 0xc940e78a9d0932) (w 0xdec17680eb063a 0x258435986e1024a 0x18b4315885b11c6 0x10fc028841f018a)) (q (w 0x25cc26e84df09f2 0x31611380fb0976 0x107e38b8a650739 0x1c643b7863717d5) (w 0x1dbe00e8c428933 0x240600e80250451 0x2936316862b0d65 0x299639d83331469)))) (q (q (q (w 0x233439d849910ad 0x24da24cc36f10aa 0x1b14367872f170e 0xccc57c83190e76) (w 0xdbc19382010932 0x12ec27c83d70dc2 0x71c57d449983f6 0x220c18a84b30732)) (q (w 0x1264431833306da 0x9448082250572 0x4041138625003a 0x25cc06284d90a6e) (w 0x1a2224cc0630602 0x1e6a466c46108d2 0x21441642bb8576 0x21d46b9817303da))) (q (q (w 0xbec18a8bb114ca 0x1b841b783330632 0x9c2174aa980c6 0x12ec4b984db09f2) (w 0xc04062822701f6 0x1bfc210442f8932 0x1266397872b08d2 0x5144e981d71991)) (q (w 0x10fc4b984f900a2 0x2ab625d84dd09be 0x7544e94af981f6 0x10a257ccaf915f7) (w 0x6b45938c9b0a8e 0x21ac39d88e30772 0x1f7a0d6c06311ba 0xf0420989fd00da))))))))) (q (q (q (q (q (q (q (q (w 0x9c3aa87c3035a 0x13e402880fb09b2 0x212c4b980e30976 0x6b6113842f018a) (w 0x266c0c28011109d 0xdd41cf8e370342 0x6c48082b91386 0x6b426d85370c4a)) (q (w 0x2374080873b10d6 0x10bc11384bb018a 0x75455641ad80c6 0x1994397442993a6) (w 0x8a406780788fbf 0x33e07d827104f6 0x33c1ae83810191 0x36e4703846908d6))) (q (q (w 0x32607d874d0f5e 0xbbc0eb89b7060e 0x744067830688d7 0xe0c1c0879b015a) (w 0x104c21c8e070462 0x1da46d287c30782 0x3ec083810f0e9a 0x1da625d82ef149a)) (q (w 0x175a4dbc3810889 0x3224fec2ef03a2 0xd7413882230402 0x26dc4fe83070193) (w 0xbbc0dc8a4d08d6 0x1d343e687810f5e 0x2be408781071b4a 0x13e4028822701f6)))) (q (q (q (w 0x6b60d689730976 0x27f2235c6510ba9 0x10bc47549fd83ae 0x2bc035442f835a) (w 0xc1c0dc80c8955b 0x1e043d789b713fa 0x43c6d2874d0f9a 0x258417781450852)) (q (w 0x13e402881ad085e 0x89c07d84bb12e6 0xb0c40b8e3e8193 0x11a438087a10fa2) (w 0x14ec397872b0932 0x2e4c61b83270402 0x94480822509b6 0x314312801d004e))) (q (q (w 0x13e44b9822701f6 0x31606482210976 0x32638083450e55 0xc9c1ae82710445) (w 0x1cbc2348e06835b 0x27f418381ad0462 0x43c3a687af136e 0x31417781450852)) (q (w 0x13e4028822101f6 0xf02062c9730976 0x10fc29f87f10f7e 0x10a63e885b2835b) (w 0x2522217c5b30d65 0x1e6a312c9351b7a 0xaea3dfc2c3057a 0x104c3db42bb8582))))) (q (q (q (q (w 0x1ede0878afa8583 0x1fc6194834d0d65 0x215446e8aa91281 0x2be61af834e9553) (w 0x276a57dc3330629 0x1244964b9d8ab6 0x13c0228224925b 0x33d2496c92d09fa)) (q (w 0x190c3d84bad8e6e 0x310e220868e97d7 0x32ce2ea80351b0d 0x310e5e28c430841) (w 0x137c67b856d0359 0x6b625d87b709ba 0x175c1c08701069d 0x175e17781d1060a))) (q (q (w 0x80411887250bd1 0x91c05680ce9993 0x1f9c359834906ba 0x175c18380ad9992) (w 0x15cc0c084210872 0x29340dc87690ae2 0x1dfc6d284bb05de 0x143bc87470f5a)) (q (w 0x3ec083874b0ece 0x8043918dba819f 0x2b2123c32d0656 0x175c183824709ee) (w 0xb0421d81b90302 0x33c26d85190a7e 0x1dfc6d287f5149a 0x143bc87470f5a)))) (q (q (q (w 0x6b4083874b0ece 0xbbc6db87b7018a 0x2b611380fb0976 0x2b2067c2c7036d) (w 0x14fa056c0c50ada 0x1a7a0d6cc810a32 0x29340d684db0772 0x1fd40eb84bb05de)) (q (w 0x20ea0d6c0fb1b4a 0x6b42b58e3d1ae2 0x274c0838da50e9a 0x29346db80ad03ae) (w 0x3ec25d82ef0f6e 0x15b406240ad818a 0x237439b88e6835b 0x1c7c32e842e8373))) (q (q (w 0xf043e0878c885f 0x13f4022804f03c2 0x4528800108ce 0x9c07d8a508ad7) (w 0x1a7e36385cc8baf 0x10fc67b88e31a01 0x3ec25d84dd09be 0x1da62fd85cc8ecf)) (q (w 0x8e43bcc1451805 0xc9427e47c185ee 0xa4010822507c2 0x16cc3e086b30eaa) (w 0x89241dc5730976 0x37a43aa80290042 0x217c532893c94a3 0xb0c4fdc9fb0e72)))))) (q (q (q (q (q (w 0xa401082290572 0x1bf438087551c16 0x8042d9883b0f82 0x10843e38a5103fa) (w 0x12ec2b587d10f3a 0x14722b5c57301f6 0xdbc4fc8a650666 0x293449c82ed0e76)) (q (w 0x1d9c370856b10b6 0x137c21f853719ee 0x147603184bb09ba 0x10fc28e89611a01) (w 0x12ec26e84df19ee 0x9c703451d81f6 0x1d9e02481e08ad7 0x1d9c27e483b83fe))) (q (q (w 0x1e243a5814703fe 0x1e2632881f48ecf 0x239c36e85b50ed1 0x1da646f88e1132a) (w 0x28b2135c06304d5 0x18c4cd499580c6 0x28b60318a7a9337 0x292a1b4c06306d1)) (q (w 0x18c56f4a4b80c6 0x29ce0318a7294a3 0x284a53dc0631655 0x18c5a24a1380c6) (w 0x2cae0318b7c95bf 0x2e5a006c0630019 0x18c5024b4580c6 0x2df60318bae940b)))) (q (q (q (w 0x5a009c0630025 0x18c1b3401780c6 0x2e5e0318c3086cf 0x3b25a1c0631685) (w 0x18c67540ed80c6 0x3f603180fc975f 0x33921b1c06306c5 0x18c6ab4c0380c6)) (q (w 0x273e03189ce9863 0xa2a664c0631b51 0x18c6b9428b80c6 0x2a860318aa0999b) (w 0x2a42672c0631c51 0x329c49c406380c6 0x3162548c8ad10b6 0x1e2c62e82bb04de))) (q (q (w 0x24b441d826905ea 0x1d9c3e3856b1b6e 0xf8215dc0270976 0x1f042d98ca78f96) (w 0x2a4415d8ceb8006 0x40407d84bb0ed2 0xaee27b8573076e 0x9a417a878b0f7d)) (q (w 0x1da63e38db71076 0x9c25d87670ad6 0x270c3df8ae48ad7 0x1f0439283810fca) (w 0x2374471856b0ef2 0x1a2a572c5730976 0x1e6c3df87d10c7a 0x1c941c085b30fca))))) (q (q (q (q (w 0x37a43bc87c103fa 0xaec5728a910ad6 0x15c408080fb0976 0x237215dc51d0ae6) (w 0x16ce29b856b86ae 0x3a43da8af90f41 0x10bc359877b0fce 0x1f0634482c30e3e)) (q (w 0x344c18c833310bd 0x1f044fd86250d96 0x7f419383251552 0x9448082250572) (w 0xdec221843b003a 0x1b8454887cf1be6 0x3ec27e81390b66 0x2b428e81010aca))) (q (q (w 0x3142b9857100e2 0x12ec10c84db0a6e 0x1c0417a86b2864b 0x1f1c3e5879f075a) (w 0x24041f08c5d0586 0x1da4703443b8002 0x381221dc43b0ece 0x1bf433686b30642)) (q (w 0x1f2c4fd83ad102e 0x89415c8c5d0f8e 0x74012890107c2 0x9bc3cd40018002) (w 0x9a417a878b18ba 0x1f1c6db892d1076 0x10ec00087671c0e 0x136c29b857301f6)))) (q (q (q (w 0x2a4419284f70976 0x314056851d0202 0x15cc675821900e2 0x86406283250976) (w 0x12ec26d85370ad6 0x86406280ad0aca 0xaec6f984fc8003 0x3ec25d8001004e)) (q (w 0x31403880ad0a3a 0x1dbc08840018432 0x41008de9139a 0x3ec05680c50a3a) (w 0x1fc2000c21900e2 0x15b4000411185ea 0x2862000c219018a 0xc84359426985ea))) (q (q (w 0x6b610c81ac8577 0x5dc192c14b1011 0x218c19988a1198e 0x1c4056888311d6) (w 0x608080010432 0x29ea21dc6e512f9 0x213a2b5c74306da 0x15b428e45b3801a)) (q (w 0x2b406280710002 0x12cc46e40018432 0x15c42e5451d90aa 0x37a427e820108ce) (w 0x3ec25d8003028a 0x1b845d88b448b97 0xe0c705462586de 0x24b417a832f03a6))))))) (q (q (q (q (q (q (w 0x1d340a38db703fe 0x172c2b885730fa6 0x12ec26d83bd0772 0x410c80fb018a) (w 0x23741ab88ea8b97 0x1da61ba8d9c8ecf 0x14dc2db84b310c5 0x86403880010b96)) (q (w 0x1c4056851c8f83 0x42e585370b6e 0x369a28ec219035a 0x1c64381844d093a) (w 0x1cec4fc83330b52 0x1f041b7851d0e5a 0x14dc00085b70aca 0x86403880c50b96))) (q (q (w 0x14dc2b280ad0ece 0x86406281ad0b96 0x116c71b86548003 0x25c0bc41ad8e36) (w 0x172e00b88088a3b 0x129c24e8cc9001a 0x6b60d681a48e5b 0x3400b80131039)) (q (w 0x13740808a908ecf 0x1f0429b83568f83 0x238c4b0856d1272 0x31405685650002) (w 0x625d821900e2 0x1c600082271091 0x1372056c36d13ad 0xbbc6db40c5821a)))) (q (q (q (w 0x2caa3e0cda5044f 0xdae3a182e506d6 0x16ce00b80130b65 0x1f9608082f311b9) (w 0x1f9e4cd89cf0731 0x1fc600680171001 0x28145ed87051b95 0x275c1668379139e)) (q (w 0x205e370836f128e 0x1f0241dc6b51395 0x28401f47c18976 0x272e3008c84925b) (w 0x172e00680130b95 0x23724e6c5df0411 0x24124ebc855021a 0x71c18d49058136))) (q (q (w 0x29432a431b8396 0x27ee0d2871b0146 0x33ca04ac09502f5 0x1bc0b64a198c3e) (w 0xb3c16d826a9523 0x32da554c61f047e 0x61c135415b82b6 0x6940d080a315cb)) (q (w 0x9bc0664af986d2 0x2734359427784ee 0x2d1621f84de939b 0xc5436581e913f5) (w 0x3176370837b0632 0x5bc2ce806d0c65 0x321635e8b4a8c67 0x6da65bc61f0819))))) (q (q (q (q (w 0x2ec0354ceb892e 0x6141454cf38416 0x3406226840a8517 0x344e08e812f103d) (w 0x103420486191bcd 0x29c01f4d238136 0x1fc600987f09aaf 0x2d3e1b48b4f04d5)) (q (w 0x331c400814b10d1 0x1c40808177194a 0x330a6b6c0011176 0x5cc4be8091010a) (w 0x234c09c86e1024a 0x4038856d12e6 0x6940f780aa9987 0x4941b684b3062a))) (q (q (w 0x14dc7048e8d094e 0x1c465284bb09ba 0x25cc09c8ca09ae7 0x23146528d730aca) (w 0x22ec0388d6d1986 0xa6c1044ca18002 0x3282661cde90ef2 0x3286000807113ce)) (q (w 0x383438e84610841 0x584085859d17ca 0x1f9a38ec3a90ada 0xc6418a82f903c6) (w 0x210c43186e106de 0x1c74423884b137e 0x25cc65080010202 0x1c7625d8a430ada)))) (q (q (q (w 0x78c05586cb13b1 0xc540d2831918ba 0x2f024ecc9710dc2 0x183442c8a09064e) (w 0x27646898087081a 0x1b8420f873910be 0x212c43189bf06da 0x13741db85371b92)) (q (w 0x290c1eb871d09be 0x425d856d12e6 0x61c3f3441f9942 0x2aa3f3c1a10e3b) (w 0x6741cc845905c6 0x1c7638e899b0fce 0x1c7443a82f31105 0x71c0f181e70aca))) (q (q (w 0x4041b68355062a 0x1f9e39d881686ab 0x205e42a884710c6 0xd5440b80fb02b5) (w 0x1f921aacca1083e 0x56c46e810110fa 0x23540adc84b11d6 0xd562b2841f06aa)) (q (w 0xcb439183831399 0xcc40ad47e58656 0x32842b2835501f6 0x372440b415b883e) (w 0x3284198815b083e 0xd546e4884a86ab 0x1d0c056415b82b6 0x18644e78244815b)))))) (q (q (q (q (q (w 0x2b6a1aac1e917b6 0x56c4f38ca1024a 0x53c0b9441f8002 0x52c14548178106) (w 0x44f38ada8517 0x266a4e6c15b1942 0x22a41d189d985ae 0xd944e78b2a9153)) (q (w 0x1cec595c8a906e6 0x213c0418cc497b7 0x21ac4e68123022e 0x44f38ca1083e) (w 0x2ec43f3415b82b6 0x329c3ca441f8dc2 0x42c3aa49cd8412 0x19943944c5d820a))) (q (q (w 0xa2e00a828a9943 0x16ca237c5b108dd 0x16a2653c5790afe 0x1a7a689c7370946) (w 0x140430986430dba 0x15e42bf8da69adb 0x38d40fc823c9ae7 0x34ae39c8d2a9b0f)) (q (w 0x102a6d2c49f0cf9 0x9d40ef4da98c32 0x1acc2ef83e09b6f 0xcac3ca87230f96) (w 0x15cc27b87e5065a 0x1f2e0808d3487c3 0xc2c21f80291c45 0x5143e587e589be)))) (q (q (q (w 0xf8427e8dbb8272 0xbbc00085710ae6 0x56c07d84bb044e 0x1f2e3e584de9b7b) (w 0x1d343cd83830931 0x32401482750eaa 0x10fc6d7830b1b97 0x5143e58daf89b2)) (q (w 0x36f453889730272 0x3ec25d822705de 0x21f417947cb82b6 0x1f9443ec10105e7) (w 0x29e427e814510c6 0x15942b8857307c2 0x12ec11382ef0002 0x35ca3f2c15b01f6))) (q (q (w 0x218c3e7887d086e 0x1f343fa85db0582 0x89c17784df0f82 0x29c42c780fb0976) (w 0x25cc0a28daf1086 0x1f2c3f28dc914e2 0x3ec25d822705de 0x36ec42a42c182b6)) (q (w 0x15cc1f08a7909fa 0xbbc000856d0ae2 0x56c07d84bb044e 0x10fc6e545db8582) (w 0xbbc26f830b0612 0x9c406647cb81f6 0x9dc183427b84f6 0x16743cd81b704f6))))) (q (q (q (q (w 0x118423883830702 0xbbc29d8d710932 0x6de3c08a7101f6 0x1f40db8d3513ad) (w 0x1f043a687470eb2 0x5143e58101021e 0x372453889730272 0xc0400082c10bb6)) (q (w 0x56c07d84bb044e 0x6de217868880fb 0x34d442a887d10c5 0x15b41f084fd0272) (w 0x31417780010aca 0x1f426e82270202 0x369a13bc15b0976 0x15fc2bc81a508b6))) (q (q (w 0x21f42ad89c306ea 0x34d442a884310c6 0x16c43fd427b8202 0x10e46dc83c10842) (w 0x9ec160c59908c2 0x9dc53889730272 0x43c3e087c30f9a 0x1f406284db09ba)) (q (w 0x3ec25d822705de 0xd5c469407d82b6 0x15b446285650a6e 0x233a062c07d0002) (w 0x10e42208bad036e 0x1d4c21088d30772 0x1374083810f0f82 0x15cc46280c509b6)))) (q (q (q (w 0x42b2856d0ae2 0x3ec25d822705de 0x2002062c07d02b6 0x6840c2882b0056) (w 0x1f2c08088d306ea 0x29c425d82270a6e 0x3144b981450272 0x1c4000815b10d2)) (q (w 0x38dc4c541b780fa 0x1cec2ad8b270056 0x9de1ba8a391386 0x234c13b82c11189) (w 0x43c3e087c30f9a 0x6dc26d84dd0202 0x31453889730272 0xbbc000807d00e2))) (q (q (w 0x56c07d84bb044e 0x1f65a1839e80e3 0x24e419887e712c1 0x18b445687270ada) (w 0x403888cb0c52 0x3522000c07111c6 0x18b4000862b0976 0xb34528400180e2)) (q (w 0x3161778a4c80e3 0x33520adcb110be1 0x27dc38e41b78c16 0x17c213bc36d12e2) (w 0x1524477427b8ce2 0xf86039874c8583 0x344a238c57f11dd 0x37441f44998afe)))))))) (q (q (q (q (q (q (w 0x13f632e8b248977 0x9aa2edc37b1681 0x11342d6471d8ca2 0x162a3c0c8f70e26) (w 0x1ba46aa47c18556 0x1f96137868a8f97 0xc5417c81e304d5 0x2b723f3cb090632)) (q (w 0x8142f247fb8c42 0x156400b46618cc2 0xa7c394482b8a92 0x262e0238e1090fb) (w 0x169a39ec73d19e9 0x156416049f78ab6 0x19141e285d08583 0x29e60f48a6694e3))) (q (q (w 0x2b762a385570b65 0xc92181c3030b85 0x162a192c883029e 0x1b345254b258cb6) (w 0x1ad436085d29683 0x335615c868c975b 0x2cea689c4810811 0x16ec26f4b3b8c2e)) (q (w 0x12b625685ac9a93 0x369a6aac4a90d49 0x182c37c4d738ab2 0x67e0c4819e9b5f) (w 0x26a219fc33f1351 0x185c37c4db98676 0x36f61bf839c9b77 0x37261ed83d91c45)))) (q (q (q (w 0x2c926e5c2071c25 0x9d43184b2587ae 0x377e1668a048c63 0x193c1e2869f0e25) (w 0xdfc537469f8dba 0x379e13a8b2094df 0x27641ce4df3868a 0x14ec26e49d9945a)) (q (w 0x27f60ea89fc9beb 0x672154c2a91409 0x75c2e04e07806a 0x382e19a8cba9c13) (w 0xdbc7058af718f1 0xde44cd4af7866a 0x2a2a1bcc947073a 0x6d46e14947836a))) (q (q (w 0x31e61008d8c9517 0x268a6e1c7a1048d 0x2ddc46f49a38e6a 0x340a705c8e11222) (w 0x2c9c6538c9b15ba 0x28744474d038e6a 0x18543784e13861a 0x38a6250840a9c47)) (q (w 0x102a715c66f0b15 0xc2a71ac05b07aa 0x2d2c1354e3793fa 0xe6c325899a9c77) (w 0xa140fa4e3d8e2a 0x394e33786a29c7f 0x39561cf8b4b1685 0x2d2205dc0bb04d5))))) (q (q (q (q (w 0x2140b94b4986ea 0x17343c485d29cb3 0x7cc2e947898dba 0x1942fa4e5f879a) (w 0xf146be8aa09cd7 0x173c2e687031686 0x357636e8d5c9543 0x2d4c4bb86c71541)) (q (w 0x286a550c6430dba 0x286e42383390136 0xd020adc15b0be9 0x391a6bec2190602) (w 0x3c5f94e7786fe 0x1f0654387c09d0b 0x2a825ecc38517b1 0x12c442e4aa18c22))) (q (q (w 0x3a1e4cd807c90bb 0x25e26efcddf073d 0xda26dbca951b6e 0x2d0a747c69d0ce2) (w 0xf94715497792ee 0x29661e28a589c57 0x1a92729c49f1ca5 0x153c38b46498c92)) (q (w 0x3a4e325826a9d23 0x345a16ac2d515f9 0x9fc3524afd8cde 0x366414285ce9a2f) (w 0x1b7435f86c116a6 0xa1630787310c86 0x1cc66cc8d170b9d 0x345e381854f0e35)))) (q (q (q (w 0x336a592c1fb1649 0x128406c4cdb8bf6 0x3a66246859c9d2f 0x1c4a38ec7050e39) (w 0x366274dc64f0ac6 0xc1a74ec7130d8e 0x2c9c6534e9f93fa 0x329e64d8add0b4e)) (q (w 0x1c62750c35b1b39 0x1c761b487170e3a 0x158c25580a508b9 0x2a9a751c64f078a) (w 0xe42e94aa78246 0x3a9604883cd02ea 0x29c26c9c1271b25 0x18147154a718c22))) (q (q (w 0x29ae36b8a6a9c57 0x2e72531c73714c5 0x1b5c7114b9d8e6e 0x397e3728e5e9c47) (w 0x2bf242ec73710b9 0x1b7474d4afd8c0a 0x2e7e1d58b9e9d37 0x1e25dcc6ed1771)) (q (w 0xcc41aa407981f6 0x107e198841e86ab 0x2caa18dc31b0fcd 0x1b7438e4b2b8672) (w 0x24164828d228e3b 0x9da1b5c33106d5 0x189c70d42778662 0xea61d48dc89a47)))))) (q (q (q (q (q (w 0x296a69ec85d1a79 0xc6614a5b840a 0x37262318e7c9987 0xaca621c3a71885) (w 0xdec4f842b3953a 0x1db418c4a9d8dc2 0xdec09986e10ac2 0xa344e486548edb)) (q (w 0x114c37c85c70e2e 0x154c38986c309ca 0x1ccc36a8b010d7e 0x107e1b7841e851b) (w 0xa2a399c33917b5 0xce4454428b822e 0x2f6e5348c429153 0x1c5c38c87051d25))) (q (q (w 0x19cc3514c4386d2 0x151c3c04e1b893e 0x2abc1d14e7d8e06 0x15e42384aaf8e2a) (w 0x3a4e363871a88e3 0x103c2c5847b0cf5 0xfb4107806b19e6 0x11ee30889ac80d7)) (q (w 0x26b6331865d11c9 0x32753c27d0d15 0x6ba754c4a7093a 0x7541854eab8312) (w 0x38ac53e8e529d5b 0x22242044a7d8c0a 0x29f4006488982f6 0xdec5e74eaf800e)))) (q (q (q (w 0x3a5e05b8e96979f 0x290c1178b250e5d 0x15e42d34eb18ada 0x12746564eb38a8e) (w 0x3ad61f683b0995b 0x4c00b800d0769 0x1b1c35c87169d6f 0x384e0eb8e129d73)) (q (w 0x26b275dc13d02d1 0x3af627d89bb0986 0x1c4a75fc70311ed 0x15743f84ec18e06) (w 0x132c5064ec38a96 0x15846934ec5823e 0x1e2401c8b689a4f 0x15842ff83c91482))) (q (q (w 0x11c42d34ec78b6a 0x24fc39d8881164e 0xe7c1688a049d93 0x24fc2a98ec8940b) (w 0x13043aa8bc49d93 0x122c4728a430756 0x3b2e2b682210b3a 0x2c00885611009)) (q (w 0xb4c1cf4ecd802a 0x3b461ba8c431d9f 0x3b4e473888f1291 0x2392455c8ab0b39) (w 0x26b44dd48e588d2 0x13ec261856d09fe 0x1a044a84ed58ada 0xa8c3a84ed78c6e))))) (q (q (q (q (w 0xd7451189510f5a 0xc2c31b863b0192 0xc360eb888f061a 0x223e05081310349) (w 0x288e2a385571b1d 0x3b662da85ff1481 0x2dc0d9847701b9 0x193c1e785d49db7)) (q (w 0x3b6449a4edd8dbe 0xe7415483a29dbf 0x152c2ae88ee8553 0xcec39a81b69dc3) (w 0x16d40f58ab6836f 0x3b9601085c29dc7 0x381432d8b1b046d 0x2c6e0a18d690286))) (q (q (w 0x1e5a6b4c4c31c21 0x38443c784c3149a 0x3e413a83450412 0x3784481829b003e) (w 0xbbc4e98e47065a 0x329a773c14301f6 0x2c944dd4ca78e76 0x3ba653b8d8d164b)) (q (w 0x21ac65388dd0ada 0x1b246854eeb8286 0x18347754d0b98d2 0x3bb62ec82191dce) (w 0xbbc4e98c4f1dcd 0x3b5446e4c4f8286 0x181443588e7194e 0x313c0a180f91dd6)))) (q (q (w 0x22ec03a85d91bc2 0x17647768de1189e 0x3e608f8abc80eb 0x363427d83831ad1) (w 0x313e0a180fb1b56 0x329e2b681431dd1 0x18245654d698c1a 0x13ec2618e369dab)) (w 0x7fc07d856d0702 0x15b411082ef065a 0x1c6f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(17,8412530502476195242009),(21,990895282383405189),(24,127557309087877),(29,7342691439533838475398),(49,1040433780048076967),(53,594281345077677138255792898183),(56,103915728478370),(58,9335092931772840878100),(60,885524789128048197636),(62,9445818437715709345954),(74,828755250437587089),(86,132506252124329),(88,959367887847751827),(92,50583642480708),(93,6862963503626974257287),(96,9335115478367811158180),(98,7181320245),(100,6308732987),(101,981902380337037398),(103,10625833520155381211160),(104,122060220391559),(114,74961075454362627395952760),(116,155037179535383),(118,8043748802220791185540),(122,102266997989525),(124,990909028627636371),(125,67),(126,9445579743636453810324),(127,144296340689158281091032394228289358675972),(136,53881573171238),(138,1139547059999326328),(164,10256777048638680662034),(173,74357793388417197140197542),(174,7896021713497137275014),(178,74961333834901890245099640),(197,1126021967399051411),(201,16980517069),(202,123709487833223),(204,262474118076930293647676858374),(205,8154397711225463095432),(207,990912325216272524),(212,12064648055249806393410),(213,855786744209129614),(214,626473226745220430662297157780),(219,1139547611298848937),(220,9482765963555997745204),(222,139105066983577),(223,140749837828157),(224,127008022667411),(225,77380144848956866029813934),(226,140752589652175),(239,10773348923201055662084),(240,88255274414892394825711620),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(260,10847144907794660253702),(265,95668787273862),(266,126455112851590),(267,126455515504774),(271,124801348304932),(272,876638),(275,47834259169287),(277,828749752879448211),(278,6936669407427777249360),(279,6308741158),(280,56629010014249),(283,47833453936665),(284,441404995788070962),(291,123314123377393965663068182),(292,508960089911697440),(295,7382786142),(298,53332488675408),(299,139105000063189),(303,51682885648403),(306,1085494518890414276),(307,73752887558569537844977832),(308,53881573187643),(309,102266259734690),(315,815244452159545492),(317,74357830281905344559308966),(322,76473745681695617137934504),(325,999920074226868371),(326,1139547610023633080),(334,3355828239),(339,1153025970560950439),(340,77380587606836832189743266),(345,2292162378722577750530310229311524),(349,549493036112404519),(352,1117016417478754424),(357,454889953395154949),(362,8892267488468435869832),(368,77380587593332631719485585),(373,121502545084448),(377,139103322226836),(383,102266662445202),(385,3726683693039764267029),(390,344406301240456777373263033860188912558100),(392,125908847091925),(394,846777897163456660),(397,9002839869819178000532),(399,9445872477612232949908),(401,477415099498635310),(402,138548733993092),(415,140754199847065),(421,11342651542),(424,127008694296791),(425,123709958095053),(426,1031423831812882568),(427,139103322226908),(428,1022421581635739802),(433,1153022670549541009),(435,633901773896662832675353378978),(436,139100905914530),(437,8892344052961307279519),(444,633901772974086937110113435807),(453,56628070391816),(456,454910295165706265),(457,121501739794500),(458,9445872513900546457788),(466,80273342496835),(468,262474421489161483201370275844),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,382851053470777349),(479,1459212463857246212),(480,1459221259950268420),(490,1026937276964839556),(494,1468229559387799623),(495,1468220762757849094),(496,119988322679569562680238086),(504,74357129229057803783684231),(506,1035945575865442438),(522,7382483003),(527,139103321890985),(528,15053020595190753755202),(530,923326993851793540),(532,262474119626695511910847709250),(533,932334193106534532),(535,122105677245192745599516722),(536,986377388634980484),(537,6912925703),(538,119860593524899),(541,125906229543065),(546,6308741179),(562,56631426162767),(565,76473561133181838197891236),(567,463926292661289037),(568,9150598493085333971064),(573,9335151512112632447172),(588,9335137992517053178015),(589,76473450268042321884119185),(598,1153054010859290829),(601,1026941673467609241),(605,74961075454353280875823120),(610,222855202075917003446466691076),(619,56631426015279),(627,120960574849172),(631,1130537661654278292),(638,67627549253702),(640,9445872513900143747292),(641,2150158273189152981948456065581074),(646,122060220711062),(649,123709488226454),(654,101165338640529),(655,1787965337627713540),(660,74357940935342691024781490),(663,140754468454576),(664,1108007568822427798),(665,9445818463007429755049),(693,8892344054611380027551),(707,123160269340830),(709,1071984270166769830),(729,981897982156111924),(740,508950742452011053),(741,138553096519884),(744,1062977070777794724),(747,32040223973969267557703701),(749,1139511872942538905),(757,56631627382820),(761,1044949476048052369),(763,55531042119757),(769,1153058410181042407),(782,16712081577),(786,9445872501801690243240),(791,212945636320730506980732485636),(792,477416199211663397),(793,59849059631501881341321236),(794,441403896880578610),(799,1639371844329504812),(800,1639370194458083372),(804,77380587593332631719747760),(810,1080994217999302828),(811,1135039063399170220),(812,1135037413527748780),(816,62129319985199),(822,13503521126143398363182),(827,131957436235982),(828,131957436235950),(829,131957436039342),(830,131407076245678),(835,101167217901631),(847,9445872504003733717197),(892,140754200363192),(893,12950091770787864870978),(899,74357940935341590908985522),(900,138555311210682),(903,262472608284849956897687650308),(908,1153060608667254972),(910,9445872502353861918882),(918,138553566380241),(920,42540245369819033059736523455644205224),(921,9335065904132796965017),(926,136905372737758),(931,1751936540138848260),(932,1098979476296319124),(933,1769950938648330244),(934,1787965337157812228),(935,9187541525778134745284),(936,1751958533056086060),(937,1823994134176776196),(938,1842008532686258180),(939,1153054008510218385),(942,3252489),(943,15089616805076205092868),(944,127008492937429),(945,8191210144476133703815),(946,3318029),(947,1035947774888738918),(948,9445872508401713119380),(950,139102516609205),(951,22542538678277),(953,1819512526996881452),(954,3350807),(956,5838979091),(957,3318043),(958,3350811),(960,633901773896676373164203974876),(961,3318049),(962,3350817),(964,626467786025566774630070681732),(965,3252517),(968,3252519),(969,3285287),(971,1769972931565568044),(972,14352044320389790793794),(973,1783483730447679532),(974,14499618272979467206722),(975,1819512527466643500),(976,1842030525603495980),(979,16443154516),(981,3350833),(984,139104396083420),(986,3350845),(987,46732801286149),(989,9445588746431218753561),(990,3252549),(991,14610330271413866733609),(992,77379812785026846604796079),(994,3187015),(996,3252551),(997,1121530463137497257),(999,32040076413534073967444034),(1000,14942340130748496445506),(1001,14610298737421724516418),(1002,14942268070955837972498),(1003,14647120165776485146642),(1004,14757800630218742456338),(1005,277330608654923736974124138512),(1007,62128715710511),(1008,56631627014151),(1009,122060219670551),(1010,508967238280519717),(1011,73751264213558706180472980),(1012,138554573168781),(1013,1085494518219407496),(1016,981897982156013608),(1017,3318109),(1020,3318111),(1021,1121531559494983849),(1023,80273342496875),(1024,756685010740740136),(1025,1026900988382969956),(1026,954843394345042004),(1027,1643872141999194156),(1028,138548264091780),(1029,33539064479766),(1032,9003002018100078477460),(1034,1080944183911415920),(1035,6789163014883583885447),(1036,67076719501344),(1037,963850593599782998),(1038,1035908187637710950),(1039,684627416702812184),(1042,1117025213370474616),(1045,123709890871443),(1046,1008886589873487968),(1053,1112492474403037332),(1058,2679109),(1062,1139547607070425236),(1063,810728206269186100),(1070,1139543212245655728),(1074,262471399174598938578800705602),(1078,87421443276935),(1079,86871217586308),(1086,67074370428967),(1090,1098996520873787525),(1092,68916926115772029073563784),(1094,9445872513900344942780),(1095,990909028627521669),(1097,454900949786730537),(1098,200118431785009),(1100,1121517267924459668),(1102,9261364524271848161428),(1104,12147957893),(1106,104466222612529),(1108,9445579735388841566361),(1109,436900846740561952),(1111,25994783133581884581265412),(1112,114905475432480),(1115,1121518367436087446),(1119,9335065928322052685958),(1126,62129655373895),(1131,2150098844208105591415721020260358),(1138,4095636590559383044100),(1143,1117012568181407864),(1145,486444289120182308),(1147,633901773896676373164203933900),(1149,77380587588826834210037908),(1150,16175079644),(1151,76473745654667421699965096),(1152,26391030702085),(1153,4026966036),(1154,71637156738820437802557593),(1156,936845489248256133),(1158,1116972980930379896),(1160,1080990366486618164),(1166,184661330094096391),(1174,7231862348606625349765),(1181,69521499525853066142982240),(1187,436871705521209361),(1192,76473561164703736517214302),(1197,3689691126247949647876),(1199,1116994974048518160),(1201,67627347927078),(1205,1139548160517644476),(1206,382835107532316694),(1207,139102516822221),(1208,846777897163497605),(1209,51682885672982),(1210,6308913214),(1211,77380587593330981109899426),(1212,46733271146521),(1213,9002857884217955786900),(1214,134152566751385),(1215,56629546762262),(1216,47830903496724),(1217,51682885484566),(1218,1121523314164293729),(1219,9445872506202152935572),(1220,4161183766),(1221,252559716987521837668862337028),(1222,846776246419480716),(1223,84122774044758),(1224,1098995421160833157),(1225,117112082702469),(1226,1153045213625245893),(1227,1067469667436363860),(1228,17249017952),(1229,105014904504479),(1230,60480052568134),(1231,92919001432200),(1232,101715094208552),(1233,139104933036264),(1234,1153058410315186389),(1235,108312969494662),(1236,140754199969961),(1237,1049422284114919448),(1238,4169464099250867585028),(1239,9003074083391570215081),(1240,9076843046387410722982),(1241,127008023134358),(1242,101712878960664),(1243,770107),(1244,9076811512392851906713),(1245,60479448473622),(1246,1121531563521417369),(1247,101716972601368),(1248,1098999269653364941),(1249,16980476129),(1250,25994340200031293565616132),(1251,125908847075476),(1252,140754200436920),(1253,9003051565391419875492),(1254,30830486412029407640477702),(1255,102266461036706),(1256,101715430023208),(1257,3557064724),(1258,120960574922900),(1259,8264952076524132671509),(1260,9445579743635648561311),(1261,140753663434972),(1262,5132068673494926788620288161873952),(1263,16712114228),(1264,9445872508951536042172),(1265,1153060608666992819),(1266,139104663568468),(1267,101715093651496),(1268,139104663273524),(1269,8855126288044705611828),(1270,262470492037476332793191841836),(1271,1153058410180829368),(1272,1098981675520925843),(1273,9002970478057333629075),(1274,968383332164452484),(1275,140754468741342),(1276,1139548159779504309),(1277,5132068673496845767985538316533905),(1278,262463237744585285533027155974),(1279,815235655193903188),(1280,7859141737249454235781),(1281,109407715909714),(1282,633901773675207330398156898449),(1283,9335178535359059173437),(1284,62129319952446),(1285,1139531666433941652),(1286,139102516822164),(1287,14295867540),(1288,127557107761288),(1289,105015844151461),(1290,1153060609002676412),(1291,1108003719927292039),(1292,9445818463006959730857),(1293,127554691555352),(1294,1153060607592603709),(1295,1013428126947205270),(1296,6510305342),(1297,9335065932723455115348),(1298,46733808001044),(1299,1040432680804884615),(1300,1031445275242569881),(1301,77380144857964063808397509),(1302,1153022671489089695),(1303,12147957896),(1304,118207768879236),(1305,1085468676608802952),(1306,140754468405424),(1307,41543425797410182436457300083856261254),(1308,84122707067025),(1309,70124929098225129814695956),(1310,101165338525829),(1311,67707742001203571594543246),(1312,1044961022799683748),(1313,53332153090118),(1314,45633759518740),(1315,53332488609824),(1316,477438192128532521),(1317,623995533130310267332200071364),(1318,7181320242),(1319,4026966052),(1320,12685000866),(1321,62129320009769),(1322,139102919516319),(1323,9224371956933029675167),(1324,9335151507164830122189),(1325,6912614447),(1326,4161183782),(1327,463926291520200745),(1328,486444291267928132),(1329,9335137996365679403184),(1330,1139534412931006617),(1331,1112492474403037348),(1332,7584178224),(1333,140754200355045),(1334,486444289657053225),(1335,140749300031549),(1336,132506520756388),(1337,633901471333153050184327495884),(1338,51682885550105),(1339,53332152991769),(1340,9113723000093628866729),(1341,9445818436615929086111),(1342,9445818460256972636294),(1343,508960090515308561),(1344,1153024871049322663),(1345,136904567349432),(1346,91811972677640),(1347,140750106255527),(1348,999903583431549078),(1349,436871705521192977),(1350,117658348167263),(1351,81919790981188),(1352,144128933447737351),(1353,990895284665180300),(1354,46732801245209),(1355,414377898519330841),(1356,1098999269652856979),(1357,9261364506677514371220),(1358,139100570427539),(1359,9076798001593970114583),(1360,9445872508951535780002),(1361,382835108740366361),(1362,8707709976289488437393),(1363,990895282383364229),(1364,72844643581776435227148424),(1365,9335097462319832473764),(1366,59847953106111429574983815),(1367,5192923331761572848961157552636088),(1368,1121531563521933493),(1369,22542136057863),(1370,3557081110),(1371,8560320698775009263749),(1372,238708374114467845),(1373,454892702174330888),(1374,990895282786042003),(1375,936845491127328910),(1376,9003078578194030895300),(1377,125908847075461),(1378,963862685744357416),(1379,936832844864536709),(1380,828746454008922135),(1381,1121531562716471480),(1382,139104798548121),(1383,990912327162519700),(1384,4501505510174120886311),(1385,999886538451083406),(1386,9187586561773334241433),(1387,1108007568553975958),(1388,990900232534524037),(1389,101166412406932),(1390,9335065932723052249140),(1391,9445579743635178774673),(1392,1013430876867526815),(1393,73753035317191154129739940),(1394,783720904035393691),(1395,1044949475913932933),(1396,1098996520874180756),(1397,508929300297359377),(1398,454896551270432809),(1399,9445818464106941358256),(1400,74357129206533206764601396),(1401,495452589698629654),(1402,436895898266763281),(1403,1153060609539350696),(1404,76472675441733133778714769),(1405,846776246755074196),(1406,1108018014988288207),(1407,67077793439838),(1408,1153058410315030712),(1409,1121523316177813670),(1410,9076811512392852299974),(1411,1108009218089869510),(1412,103915996954786),(1413,60480052568102),(1414,14942340134597927993410),(1415,9003002017000365129797),(1416,131957435981998),(1417,936828446616649861),(1418,136905574113464),(1419,60480052314153),(1420,62129319755817),(1421,1044962112981942297),(1422,12147957910),(1423,9002839869819446304901),(1424,477415099498610732),(1425,62129655570480),(1426,70126220356796744439488534),(1427,140754468741325),(1428,9445872513900344737901),(1429,9445872469364620648601),(1430,1153045214095081631),(1431,1153054010859249871),(1432,140752589553869),(1433,140752589668571),(1434,140752589643991),(1435,12349284485),(1436,508960090381033489),(1437,1121531562514907305),(1438,136904701681848),(1439,1153058409979633848),(1440,623995533130310267331193438404),(1441,132503634845858),(1442,418881500093194260),(1443,16040017982),(1444,1153060609606975713),(1445,9224227824150620029087),(1446,846777897163235461),(1447,76472675441738631538270356),(1448,47833453740057),(1449,9445872513900143747260),(1450,1080990368634101844),(1451,139104999973045),(1452,9076843046387410083975),(1453,959374484917608601),(1454,1022420481855627428),(1455,8781690634858913120422),(1456,1013430327111630998),(1457,936845490187804807),(1458,1044962121102721159),(1459,117658348609669),(1460,990895283188695173),(1461,56631627399206),(1462,120960709206197),(1463,76473561092628545058742366),(1464,8855121781692070961176),(1465,8781650092015765151889),(1466,14610298741271156064322),(1467,60480052568105),(1468,792725353370058887),(1469,8855464055267173736489),(1470,102266460979345),(1471,1139534415078768788),(1472,140752589652063),(1473,9076870068535266418886),(1474,7584178256),(1475,9076838540037124833391),(1476,9002970490149545255045),(1477,9261364533069014925476),(1478,77380587570812985120686244),(1479,125355601207437),(1480,1153058409375523029),(1481,53332421550148),(1482,1080924390957080656),(1483,981896880765149317),(1484,1747442840008957956),(1485,118210788769887),(1486,16980517089),(1487,32039670540121858879045636),(1488,1153058410315284721),(1489,56826302738913760392159300),(1490,1080994217999302821),(1491,633901773785977887723682726069),(1492,9076766467046702309459),(1493,382843355748802585),(1494,1112516666678870180),(1495,7010609527006506008721),(1496,1098981675520925859),(1497,140750106263615),(1498,968387732626989206),(1499,103366442483775),(1500,70126220933327874010955926),(1501,1044961021927227590),(1502,7382769755),(1503,486445391383273513),(1504,62129319952422),(1505,1080983771162443888),(1506,123314603042287727034376258),(1507,7859209291242790887558),(1508,118211795656837),(1509,1010193228270035548701096288322),(1510,4501496501875354517541),(1511,5132053817007005765899602485215377),(1512,118210788319255),(1513,508967237811044429),(1514,1130538760830238870),(1515,114361021636741),(1516,1126003273486475423),(1517,123314603001751481291939888),(1518,7932901679850289528979),(1519,127008492937366),(1520,118209647992979),(1521,1108003719927685279),(1522,53332421550112),(1523,1044949476047986823),(1524,25389877416324768745963524),(1525,139104396026076),(1526,75319768064036),(1527,32946918338680239438708780),(1528,8560316187477793636484),(1529,74357498236005667501834374),(1530,9335151479123860553876),(1531,127008023158934),(1532,9150553421901131186296),(1533,8560316187477793742984),(1534,1004416529646256264),(1535,70126147096801536703266948),(1536,8560316187478465282246),(1537,9445579744736166822033),(1538,4160954387),(1539,8187682863),(1540,118203875909655),(1541,9150589481488032718968),(1542,62129320009798),(1543,1098999269653364917),(1544,139102516822197),(1545,9002970490152766840979),(1546,9003096605238199337156),(1547,1026918033095172228),(1548,67076719501374),(1549,32039965719555534293139522),(1550,32040039520042628013457474),(1551,118211392823431),(1552,6912761897),(1553,7933032305682778628231),(1554,626471412470813042770552012880),(1555,401455),(1556,2150098843603384418182525842767876),(1557,936857587298787463),(1558,27490542338055),(1559,932341889620869256),(1560,1121523315976626344),(1561,112713230590085),(1562,792728651904958600),(1563,6308634671),(1564,9187550532977523703905),(1565,76473450488747290592059524),(1566,262472608284894998395076755462),(1567,9445872513900344090685),(1568,508966138433806377),(1569,77380587606848379209236642),(1570,8523395679379461947524),(1571,1026940575633997924),(1572,61029271093286),(1573,33853944744784538091667500),(1574,1026907584043212841),(1575,30831076779894060842270724),(1576,968382777911558182),(1577,125908376780947),(1578,8892267488468435869836),(1579,9298118379386046660742),(1580,33853833920188962826453008),(1581,486444287844851717),(1582,15089819494548301324294),(1583,12685058222),(1584,6493970066010503446663),(1585,27491079413798),(1586,139102651064468),(1587,127008492937426),(1588,125908847075538),(1589,3099395315889445421062),(1590,56631425687559),(1591,1085495068646211720),(1592,382828510462550021),(1593,59380540940324),(1594,262473817100029646078455365636),(1595,463924644199129120),(1596,463922444504473622),(1597,131957436063918),(1598,1459212464192790532),(1599,59380540940356),(1600,55531578957860),(1601,17614157431096058850378155918396276740),(1602,9224475523229704216735),(1603,1468220762757849127),(1604,1643868844672458756),(1605,7933050320628762165380),(1606,56628204453895),(1607,17614360195764927892965315670062546948),(1608,454914145603756037),(1609,981886983952621719),(1610,8117526753722108256404),(1611,16712081592),(1612,140752589668559),(1613,140752589545631),(1614,67102983763327300746215558),(1615,1035950524204638342),(1616,67077793103919),(1617,53332153114649),(1618,101167217713285),(1619,1044962113653235737),(1620,76473782561672966145056988),(1621,1139534415078654100),(1622,123709823770783),(1623,42540427933790804778730351012907417797),(1624,77380144830940816776732848),(1625,604186074244249544311061151885),(1626,74357461319984126634999870),(1627,1085476375002161288),(1628,7010550965365929853073),(1629,139104933036216),(1630,508966138030718993),(1631,7785255666367503343748),(1632,56628405936150),(1633,1324114371378741267),(1634,828749752879349895),(1635,101165338624135),(1636,123709689569415),(1637,76473782561666368001245357),(1638,6936804530814794875039),(1639,9003002020299101733012),(1640,7859159753297432559764),(1641,73753367372096930460377261),(1642,97314363261008),(1643,756688860038086696),(1644,1153060607123661005),(1645,9003096605238333579428),(1646,1108003720128938134),(1647,815243901531111464),(1648,51682885648409),(1649,62128715882575),(1650,1153022671489188002),(1651,1044962121573073092),(1652,1098999269787607236),(1653,10625833546546344632344),(1654,1099004217925476562),(1655,53332152729625),(1656,463926290513526825),(1657,59848285192545700758487175),(1658,140753663434974),(1659,52232909922324),(1660,120958427021465),(1661,125908376821907),(1662,15053034108739421585474),(1663,1116968032187777040),(1664,8744801638765108428936),(1665,9335174021311387394100),(1666,1098999269653364869),(1667,1121517267790217349),(1668,959370087072440473),(1669,9445872510600803483861),(1670,11342651540),(1671,1153054010859307228),(1672,14765695109),(1673,936862535101046920),(1674,1008928926910234782),(1675,1139544861982810300),(1676,6510272579),(1677,1071984270166999255),(1678,1031445275242807444),(1679,936857587298803845),(1680,84122707066889),(1681,279807395833728110513388732462),(1682,1135039063399170237),(1683,140754468831445),(1684,74357498236005668642685062),(1685,139104395657385),(1686,84122707067013),(1687,9224385468831423414426),(1688,1040449725517054102),(1689,1139534415078768836),(1690,92919001432212),(1691,125908377288852),(1692,1153058410180968663),(1693,1067452079008948356),(1694,76473450466227646140825776),(1695,55528894308372),(1696,1121499673456427156),(1697,140754200461543),(1698,8560081976655523029127),(1699,136904768757913),(1700,3726688205987186515988),(1701,1108007568553951367),(1702,101165338640519),(1703,139104933036185),(1704,139104932782233),(1705,1121518367436087431),(1706,9445818463007429730480),(1707,7564047865917767483525),(1708,74357129229057803179778183),(1709,9187577559523157352663),(1710,9335137996365948010660),(1711,8855513643248164126856),(1712,139102651064525),(1713,140754200354951),(1714,508960090515251217),(1715,8254898198),(1716,1040424429165404185),(1717,7859141737249454194841),(1718,77380587593330983257538729),(1719,6308945987),(1720,123314344747336099095494722),(1721,8302030248547540205592),(1722,1085495067438252168),(1723,9076843046387410346119),(1724,1085480221950484616),(1725,77380144848956864620781744),(1726,1116994422614433833),(1727,1139544860439232708),(1728,1008928925903593630),(1729,9335178535360133562461),(1730,101166412406934),(1731,574473093789347045242760929446),(1732,75564874335441879278280851),(1733,959381083127947397),(1734,51682885287958),(1735,981901280825409620),(1736,140754468642997),(1737,84122639843412),(1738,131957436039345),(1739,73753035317191154398240964),(1740,604186074354943536044875022504),(1741,8855504633851362640020),(1742,77380587588826833874288788),(1743,32039854985043497655459884),(1744,117110337642646),(1745,56631627259945),(1746,1085498917272559790),(1747,981897982155882520),(1748,8449545643346273575048),(1749,51682885484569),(1750,76473413523137769741950997),(1751,1153058409308160169),(1752,508967237542346769),(1753,1099002018432434381),(1754,131956831281231),(1755,88255274563517779733061636),(1756,17181909161),(1757,1153058409173942441),(1758,140750106329151),(1759,454892702778163205),(1760,56628204609558),(1761,17614299420343893066589708226155323414),(1762,70126220951342272520454278),(1763,5192923331761572848961157552636076),(1764,62128246104143),(1765,2150190453584585906418744278794244),(1766,9335097462319832539309),(1767,140750240579633),(1768,140754468692149),(1769,131957302001805),(1770,125908511531156),(1771,1139547611097530583),(1772,1153060606586691772),(1773,140752589652113),(1774,4094124070),(1775,633901773675207330398156955810),(1776,47830433693704),(1777,423386199231766547),(1778,16175079637),(1779,477415099498610725),(1780,5838782483),(1781,968375087102369939),(1782,51682885287961),(1783,12148088985),(1784,981897982155816976),(1785,477416199211565093),(1786,436895898602676244),(1787,1153054010859307213),(1788,53332421533776),(1789,62127776063527),(1790,10847144907794660253719),(1791,279807698028289527123580387394),(1792,14757823148216879308818),(1793,7382720599),(1794,7382482966),(1795,846767449990922373),(1796,486444291670319145),(1797,8855473108651285577769),(1798,53332622811168),(1799,1116976830227726456),(1800,252559716987521837668862312452),(1801,77380587498685011130130452),(1802,8412679160296561352741),(1803,596758434119235748101247860910),(1804,8892402627796626940069),(1805,9445818460806728515759),(1806,19948751844240868136501252),(1807,60478978646078),(1808,1008926177124515936),(1809,140754200477925),(1810,1139532215585275928),(1811,4949373464363045048728027246149656),(1812,8560221604188903317640),(1813,132506654990502),(1814,60480052051990),(1815,3557154854),(1816,6912647215),(1817,454892702778335252),(1818,4706083592785844875714312574918788),(1819,29319661142879499282726932),(1820,140753394712749),(1821,619027450555899340452879679647),(1822,42540427933790804815403135837597352095),(1823,851279296895164548),(1824,120960574496901),(1825,990909029970133125),(1826,47832916967449),(1827,47832916992025),(1828,382835107062530056),(1829,17614360195764928003663795611616092181),(1830,3726656680787848798228),(1831,463918593932075033),(1832,140754200338616),(1833,9445818460808339382448),(1834,633900866870027045895014727839),(1835,262463237744553761984097738756),(1836,828746454143238279),(1837,101165338615944),(1838,463922444504473625),(1839,1044961022799421573),(1840,810742502202318997),(1841,901179),(1842,67077122302031),(1843,463924093771915289),(1844,216195324652494865),(1845,74357498236005667501695111),(1846,61029270994966),(1847,1013428127954239647),(1848,125908511531101),(1849,382819713698390024),(1850,454917444138770437),(1851,105009199357977),(1852,508967236401504301),(1853,14647012049694654365700),(1854,77380587606847829990711515),(1855,130857387729111),(1856,15089733912412425437188),(1857,62129789599789),(1858,74357498236005667501834387),(1859,77380144632758791256162463),(1860,831924723608170158328480210953),(1861,62128782958640),(1862,123709958094993),(1863,5192923329041194570895913798467746),(1864,9445872513900344991932),(1865,9335151509363719110844),(1866,1139548161054703836),(1867,932332543772033160),(1868,436900846203306001),(1869,1153060609606852813),(1870,42540427918933106160482617329886527656),(1871,2150098844208290090384954042236934),(1872,77380587588826833873961021),(1873,139103590523025),(1874,73753035317191150639693957),(1875,508967235126427693),(1876,123709689569413),(1877,999919526551478422),(1878,238718270792957957),(1879,77380144826431169566670981),(1880,8560329635047307624510),(1881,1153060607929049247),(1882,1040440926202380420),(1883,124809201172684),(1884,1153060608063275196),(1885,391830761445163027),(1886,34155622783851333301616644),(1887,633901773675297423283573186764),(1888,9445872510601273245915),(1889,9335047913926496157736),(1890,16980287635),(1891,76473081517828774387155112),(1892,1139547059461750880),(1893,279805280065956296231785381892),(1894,139103053307988),(1895,1153054008510218415),(1896,77380587606848379209367714),(1897,72543961702884874863845396),(1898,1121531562649362616),(1899,626471412470813042770484904017),(1900,127008962683044),(1901,62568921720526025079791752),(1902,9335083949870810767524),(1903,8523404685479338868832),(1904,9335169515514951745656),(1905,8560329707623531487365),(1906,454917440850173957),(1907,3763527633344072458260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693038 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36aa774c7351a85 0x3b6442b4e379c6e 0x215c6df8e109dd7 0x1ca4328804f053e) (w 0x266c52e832b0ef2 0x1bf410c8ddf06fe 0xaa438b87190682 0x3ec481884306b6)) (q (w 0x214436f82ef108e 0x369a6efc84b0002 0x326c7598eed964e 0x377a777c73b1086) (w 0x21442ec873b0aa6 0x369a6efc0750002 0x17c41f280630ca6 0x1c0c393865b0bde))) (q (q (w 0x3ae435f86fd0e0a 0x158430687170e32 0x15b400088510dbe 0x25d47584ef190aa) (w 0x14c27f4eb18ada 0x3bd60a3832d1de7 0x1e6c3a987911985 0x183475883830f3e)) (q (w 0x36fc77a8d3f1092 0x15b40648ed910ae 0x274c0e7890304ea 0x3ec2ec8ddf10aa) (w 0xbbc000885110b6 0x369a661c0751096 0x3acc0e285ad19b2 0x13926efc5531086)))) (q (q (q (w 0x1b7c7744ef78996 0x330c00088511df3 0x1b24634407580ea 0x2dfa77dc5531987) (w 0x75c4794efd8d92 0x4c00b83ae91e7 0xf3e1e983cf086a 0x3bee38b8efb1b39)) (q (w 0x3b2a77ecefd0e2d 0x40c084814102c2 0x3e41e5882c8283 0xdd42b086df09da) (w 0x1594179891510ea 0x14c25c8a7709fe 0x8647088041044e 0x50c19680fb0002))) (q (q (w 0x89e723838305de 0x3fe0eb81d101fd 0x20ca179c73b0739 0x8a40c38077175e) (w 0x27f42b082b90342 0x227c43a839903fe 0x3ec46289151272 0x3bd447242f385e6)) (q (w 0xbcc2b68a771376 0xe04113834106ea 0x4723832d06fe 0x42417781430202) (w 0x1cec77d42f38206 0xaa2765c56106ea 0x2be277dc3750e76 0xbca77fc39905a2))))) (q (q (q (q (w 0x313a179c0750bb2 0x313e0a18d8d1de6 0x27a446c81011d95 0x35a446e4ecb8002) (w 0xdd477e4d699d96 0x329c46e85530e72 0x23640808d690c0e 0x3bea6b4c00113d2)) (q (w 0x3bfa765c88b0aa6 0x20a41bf83750ac2 0x4042b689471b56 0x222c00088d90286) (w 0x3b2c46e4ef390d6 0x35a41a088bb1de6 0x417988d913d2 0x156c77d42f380ea))) (q (q (w 0x3b2e36a8ee89ad3 0xe1c50242f385e6 0x3ec17780fe9dd3 0x62e0c5801681ff) (w 0x3bce2a5855d0b65 0x3bee3928d230d15 0x15c477ec4c109f5 0xf0c65680129dff)) (q (w 0x22fc2748cab0992 0x1b7c42380750202 0xbcc42888550aa6 0x1dac08948bf8002) (w 0x3b42089c0fb0e8e 0x22fc421476b870e 0x75c77548bf85e6 0x130c12f4eeb839e)))) (q (q (q (w 0x2d3c09c8cf284bf 0x8fc32d82871376 0x273c10780870b16 0x6840c381a50c1a) (w 0x2542679c3ed06ea 0x215c6cd8c5b0d06 0x33cc4248ec71202 0x3e4089801b103e)) (q (w 0x1d4080856106ea 0x442886df108e 0x3bd412f82f310be 0x212c45f856d05de) (w 0x1d6179884305e6 0x1a8c2c583fd1551 0xc1c0318671039e 0xd6c1b9836506d2))) (q (q (w 0x181442382e51de2 0xd6c1ce40638e72 0x21241a08eeb060e 0x3ac41bf873900c6) (w 0x163c03a82ef0c0a 0x212c0008851117e 0x44288ef905e6 0x7f452e406385e6)) (q (w 0x49c03140758706 0x254651f8aac917f 0x28fe08d812b1059 0x1aa06cc0af01b1) (w 0x7141e7406b8c1a 0x32ac2a9873b11f6 0x22fe45f8b7f0992 0x112622484790025)))))) (q (q (q (q (q (w 0x97c123829b0f41 0x130c0a28de90ef2 0x9d41778d3f13fa 0x30b2123c9d31206) (w 0xbbc1238147828e 0x13d43a9842e848f 0x324195877903fe 0x91c1c08ddd082a)) (q (w 0xbbc4e98d3f03aa 0x1cac27a842e9553 0xe0438084150656 0xbbc0a389fd0ea6) (w 0x224762882c89eb 0xc1411482c71066 0x231449c80fb1552 0x2260ba806d1a6a))) (q (q (w 0xc1c57681cf1dbd 0xbbc69a88c50112 0x3902044c93d024e 0x2240a5882d0ac2) (w 0xce440b408990ea 0x49c4368088902f 0x18c45f88dd10ea 0x1cdc2a989da8113)) (q (w 0x23ca45fc08910db 0x140438989350c6e 0x2ab60808b0e91e7 0x224e36f8e131126) (w 0x1c64382864b1d0d 0xd6c587c5610e2e 0x30b643a889f0dbe 0x73c49a864319b5)))) (q (q (q (w 0x2314616830715da 0xbbc43a87391656 0x22fc44f86df00c6 0x21b446e48bf8112) (w 0x363a044c089117e 0x40475048bf8312 0x6240e28d8e985b 0x1c6461681a10c9e)) (q (w 0x230455481010ab6 0x3ec1ad88711656 0x1cec46c88971236 0x21c2616c001123e) (w 0x1cce00088970e66 0x1de412f83811b85 0x74427a84c3028a 0x240c5768307004a))) (q (q (w 0x247c61682ef00ea 0x1ccc460891b01f6 0x446c8063122a 0x64c45f81a0828b) (w 0xd6c080855b0932 0x22fe36e8cda89eb 0x265e0e78997122e 0x30b633f89d31a7e)) (q (w 0x13d45768997060d 0x19fc1778871185a 0x18c39988c1028a 0x404488d9122a) (w 0x13d61778aec828b 0x1392399c637177d 0x265e36f854b0992 0x28ca616c11b1029))))) (q (q (q (q (w 0xe6a62dc3390136 0x2c3a66dc2e50672 0x2ab45364b0f8dbe 0x33ce1ba8b0e955b) (w 0x370e17283310735 0xc5a743c143128d 0x266c365833103c6 0xb941988dc31c7a)) (q (w 0x4b418f4dc386de 0x2b346a7431f8666 0x1b7c1ba888c959b 0x38f63638b52911b) (w 0xbbc5df8c3f15d9 0x35b438183ce987f 0x1c0c5e145018a02 0x224c36488f29adb))) (q (q (w 0xedc53648938dbe 0x1c64364863709da 0x404449835b0e2e 0x1392449c6df1c26) (w 0x398427648f38d92 0x4b44bd4e618baa 0xdd4587887492f7 0x15747104b0f913e)) (q (w 0x21aa280c5010a96 0x1b7c2a98c430ed6 0x14be1bf852e8ed7 0xcc418b4ea19c8e) (w 0x3b1e0e381cb06de 0x29e23c8c7911025 0x2d42409c36f0662 0xebc2724a798402)))) (q (q (q (w 0x46c66c84350026 0x16b473e86c90256 0x154c36f878111f6 0x2d466b688f68f03) (w 0x252470981010ed1 0x1da46c888e68ed3 0x342a3b4c553119e 0x36f266cc5530dbe)) (q (w 0x168a685ce470682 0x7143c04d6d893a 0x10d41d947818aa6 0x1b2474d80131b7b) (w 0xf3c6998ec51586 0x15fc2d54d338aa6 0xb4c1b444a38946 0x44c19189009cfb))) (q (q (w 0x1d4064825f0647 0x3a6e17781470ada 0x3b7e4518cf310ed 0x224e46285611125) (w 0x33ca775cd9110d5 0x364446e4ef19116 0x5d42658cbe9df3 0x33cc4344f0189d2)) (q (w 0x57c6854f03910e 0x34fc576835b1d36 0x884377800105de 0x3c02685c3010ada) (w 0x52c1d74f019c82 0x390478084e7029e 0x3bac6c88ef09e0b 0x342e76f8f031a16))))))) (q (q (q (q (q (q (w 0x3be468588931269 0x158478248939a16 0x18147294d0b824e 0x97c1c08e9e9ca7) (w 0x3a7274fc2ef028e 0x1b7c1b783730c22 0x27f24f0c9e10c86 0x3a7c1838147088a)) (q (w 0x111611082ef04be 0x224e449856113c1 0x384a4f0c2b901b9 0x1392556c6df155a) (w 0xdfc71c86551bb2 0x1b2438c856d0e56 0xdd436f87170dfa 0x10226ecc5611126))) (q (q (w 0x25bc04b84b91406 0x8046f481129407 0x1dbc17781471c9e 0x44a71cc2011206) (w 0x23cc38b411384be 0x1b7c2cd853711e7 0x25ea74ec56d0792 0x1b246764b5b96b6)) (q (w 0x393c4a94e9f8e2e 0xdd474e4edf85e6 0x3a6c5544e9d9bb2 0x15b41108d19088a) (w 0x346636f8e9e9553 0x11140648e9b048d 0x256448380010ada 0xc7c4734445919e)))) (q (q (q (w 0x1116459815f088a 0x20f42b08ee90e39 0x111442f81b510fe 0x23ca222c6df1166) (w 0x12e4521471d8dbe 0x10240cd83d71a6e 0x209c0cdc097016e 0x3b0c2cc8489092e)) (q (w 0x21a41e4871d0a6e 0x57c0008aa90ada 0x20a41e4819a91e7 0x152c18f886b0b66) (w 0x166424b84890aba 0x222a0cdc56d0a6e 0x34640cd81cb12f6 0x20da0cdc6df11e6))) (q (q (w 0x229c1bf81b5140a 0x1bf457f872b10b2 0x1b7c03185610e2e 0x8045e0431f8ada) (w 0x66c6c8831e91e7 0xdd46ec8893088a 0x2ec4445419b9d3a 0x217c76f88e6863f)) (q (w 0x2aa61008e2c888b 0x200420483e70fe1 0x390404b8a03132e 0x14dc24483c919f6) (w 0x3982501c59b0b3a 0x1c4c36386c90792 0x1c4e36f8b230c6e 0x2eca5d8c3e70819))))) (q (q (q (q (w 0x197438987290572 0x194437e8089126e 0x24f436f87190e2e 0x2261ba88930336) (w 0x24d2389c65d1551 0x23743648aad0112 0x349c6c8888d0c6e 0x2260cd88c50ac2)) (q (w 0x25aa0cdc5711df5 0x15840938d9b037a 0x50c4dd41bd86ea 0x2a6c4b548938cba) (w 0x4cc0d28d9b171e 0x224c46480631537 0x15841ba81bd1092 0x13c439c8ac5119e))) (q (q (w 0x2aa62c780890dbe 0x2ab65eb8b631001 0x33825d9cc811835 0x1ce40444d198982) (w 0x3422730c58f1bb3 0x366c4b54d098666 0x3a7673081bc9d37 0x267274dc5611d35)) (q (w 0x197e32f899d87b2 0x1f6a5e7c133179d 0x306c2cd8599036a 0x1b7c5e747db9ade) (w 0x36d44ce4bcf8ac2 0x20f45e7806312a6 0x267642f88ab036a 0x75c52f844118e5)))) (q (q (q (w 0x2f3c03188e712a6 0x2aa470681b5107a 0x2f3e7308e9d10be 0x26745e78d190fb5) (w 0x88474e800110be 0x1b7c54d47db9cc2 0x31024cec3750ac2 0x18c42c865d16de)) (q (w 0x1b7c2b08375133a 0x29b40848c7c9537 0x3b5c62088e1061a 0x4031856106ea) (w 0x1ee44ce82210dbe 0x460d87990b32 0x1f6c54d82211ade 0x1ee65548e611d3a))) (q (q (w 0xb0c38087510fd9 0x1a343938541057a 0x1ee424586630b32 0x1f6c1108aa90002) (w 0xdd40a0830c8a83 0x1b7c03189110ac2 0x130427d8e030442 0x2a6c4ce86ff15fe)) (q (w 0x2aa47308e9d0fb6 0x14409e89ac8283 0x16fc3568a4309f6 0x1a245d9843f03b2) (w 0x104c24886390b32 0x1f6c54d81410a82 0x2aa474e80010442 0x250a09ece611ade)))))) (q (q (q (q (q (w 0x18c46f81419c9e 0x3a7409e8857133a 0x4f62b68aa91cc2 0xf245148e410f11) (w 0x13046708848861b 0x167441388651406 0x44558a7f0b36 0x2b1446588bd027a)) (q (w 0x22439c88cf09e2 0x13c45628e0d0b1e 0x1ee619389ba8a83 0x25d439382a30cd9) (w 0x49c780466d8d52 0x1f6c0a1885e8fb7 0x1fb609c86df1166 0xf24501c12709cd))) (q (q (w 0x73c5f6840a94db 0x2a6e1e48ed90bfe 0x29b454d814310b1 0xf5c3f68aff0d0a) (w 0x1bfc70184f909f6 0x88445588650982 0x166c2ce85370912 0x150473080011ade)) (q (w 0x383227cc56d027a 0x233a27cc4f90ada 0x12843f845418e72 0x158453646858956) (w 0x1752432c13d0fdb 0x15b44794a6d8d9a 0x4c09c8eda9537 0x13241c382d109f6)))) (q (q (q (w 0x1b7c2768af90972 0x4cc2224aa98ac2 0x3a8c40a80811552 0x21fc41e888f01f2) (w 0x15b40da856106ea 0x1ce442f85411166 0x11161e4858f0112 0x7ec1bf813912a1)) (q (w 0x19745e08a091376 0x2aa409980631192 0x223c4008081015e 0x21a441380f91d46) (w 0x221c42481b506ea 0x25461e4858f09e2 0xfb410886c30be9 0x4cc40f8b4f09da))) (q (q (w 0x17fc03181f303de 0x216407c85b51db2 0xf2436f88471086 0x4040a18e3696df) (w 0x3e440e80811552 0x21e44708ea3111e 0xf2403188a7106e 0x223e1ba8b6f036a)) (q (w 0x4cc27684b919c1 0xdd454d8b6f111e 0x11141e486df12a2 0x158427c8865027a) (w 0x72462d413d8ada 0x4f419c8d2a888b 0x4ac61644ed837a 0x219636f8d0a89f3))))) (q (q (q (q (w 0x1042299c7390a65 0x223e1e4809b0c32 0x2e52276c7ed09d9 0x29624a8c6270c52) (w 0x40c3aa4aa98d9a 0x1ce46e14b6f8212 0x212c4df876c972b 0x2f3e39c8cf29767)) (q (w 0x1ee45044bed908e 0x2fb442f8bc10cba 0x210c180806310b2 0x8645d984ed0ada) (w 0x822276c4ed027a 0x11a42f0866d0f22 0x13ec09e82191376 0x11a60a184ff00a6))) (q (q (w 0x2732336c13304ed 0x1aa42348ce315fe 0x13fc27d829b00a6 0x4f410c8dab1b1a) (w 0x4f62b684ed0286 0x11a630c83c90815 0x13b635684f30bc5 0x1e4655c81dd1dc9)) (q (w 0x1ee633980bd056d 0x29024e6c3310ed9 0x842e24bb38c32 0x3ad42064bed803e) (w 0x3b8c04d8cfb0792 0x4240818226985b 0x71c61642278202 0x2aa44b74c2d9db2)))) (q (q (q (w 0x103423a83f50026 0x1b7c04d888f132e 0x341d943f58792 0x71c0e68bb29553) (w 0x30b40f480629883 0x292446e4c2d9db2 0x24e449b88c5126a 0x338639b8d9098fb)) (q (w 0x364409e886d18f9 0x32a263ecdd90e6e 0x190c6ec85531986 0x1c4a63ec6df18fa) (w 0xd40fa4ca98286 0x221c43288689987 0x233c5c0889299e7 0x4f4462873b0aa6))) (q (q (w 0x2e0663e8cf31092 0x31f409e893b1279 0x21543f6813d126a 0x3a2411447ed827a) (w 0x2fbc3ce82790fba 0x2c8c346843d1b92 0x24f23eec65d1c06 0x31f43f6813d1952)) (q (w 0x1cec3c047ed9702 0x1cec3c08dde9277 0x2e023c0cc7d0fda 0x31f43f6876914a6) (w 0x1f746ed8b7a9953 0x1da465488f9128a 0x1e042a98b81027a 0x1fb439d8c7d0fda)))))))) (q (q (q (q (q (q (q (w 0x1e0639d8cd88ed3 0x23ca38ec3750e39 0x38fc38d47dd8aca 0xf9c009864f1dba) (w 0x213c0428cc90812 0x265c36f8e411452 0x132c36686c90792 0x1da247cc55318d2)) (q (w 0x23823b4c7ed0f02 0x23ec0808e131b22 0x250c2a988c90e76 0x4f43b4893718fa) (w 0x1b2439d888c8fdb 0x24dc2a987ed18d2 0x2c3a3b4c13d0ed2 0x23ee09e87ed8e72))) (q (q (w 0x5ec51f8cc510e9 0x215404d813d0672 0x28fe3b48a29827a 0x12543444b0f90da) (w 0x2c3c49d8a3e96f7 0x3a8249dca3f1dde 0x2b43b54a3f85ca 0x2b4763888a815b)) (q (w 0x24ec36f8769147e 0xaea056c73911f6 0x13cc15dce050e46 0x224c6068b0b09ee) (w 0x24d449e85b10cba 0x13de056893b027a 0x7145a885651125 0x154c36f8b270b4e)))) (q (q (q (w 0x2b449d84f70e76 0x13de1378b22815b 0x1dae24f84a90019 0xfd2261c4c31bc5) (w 0xc9c2f443f58c32 0xfd442a48fb95e6 0x2b43b4813d09e2 0x2b427883f49277)) (q (w 0x32b46d343f58ed2 0x31a44cb86cd14b2 0x154c36f83c90c32 0x1da449d83f51086) (w 0x35ec28043f5815a 0x190c39c82e50a66 0x13cc11c45018c26 0x197447d89bb0bbe))) (q (q (w 0x50c72382ef065a 0x13ce09e8501127a 0xdbc1988b5d1765 0x4f427988dd03d2) (w 0x2bcc39284fe89e7 0x14ce0a18501846e 0x2b41fa878109e5 0x219443c40ad8ed2)) (q (w 0xfd60568859114e 0x89e10c82271dcd 0x1da4113841f11c1 0xfd4056813d126e) (w 0x4f40de8854815b 0xbca0dec0890e72 0x1ce40de815f133a 0x28a40dec0ad0112))))) (q (q (q (q (w 0x57c4e682f2844f 0x6f605681bd044e 0x89e09e81450159 0x1b34361860d1aed) (w 0x1c6c5d2831c87eb 0x89c67081bc883f 0x1da6229871a89e7 0x1b24368837b083e)) (q (w 0x154c36f8b7f1956 0x4cc0de84f3044e 0xf4c2ea41bd844e 0x1c3404443d383e6) (w 0xf242e688f9061a 0x17fc61685b50dbe 0x89c18081bd015a 0x38841f68e28861b))) (q (q (w 0x132c26483b316b2 0x4cc68e44f38d86 0x1c34575883309e6 0x224462893d10aa) (w 0x30b40e781c7027a 0xf242e6864314b2 0x7cc2da85ff0dbe 0x6f40568ed9044e)) (q (w 0xfb42034089861a 0x265c09083b31992 0x2242a98c9518d2 0x30b4328822703e6) (w 0xf242ff81c70b9a 0x2b40de85b51db2 0x1d443d140898dbe 0x25ac229841e815b)))) (q (q (q (w 0x304427386c90da2 0x1b7c2b0813306f6 0x6f67048944827b 0x89e31586290bc9) (w 0x16a2186c66f1705 0x1aec285441f8e86 0x1c3652284dc89e7 0x38623c0c6090bdd)) (q (w 0x96421184a90cfa 0x23e60fe8c288f47 0x23ee17780ff060d 0x24ee2bc85450b49) (w 0x23e44b5c51f0659 0x267617781030212 0x84a4e6c6b71909 0x17c62f885ef00d2))) (q (q (w 0x28a635f86c51695 0x169a153c2ad054d 0xdcc38c45478a8e 0x236a522c64b147f) (w 0x2792579c8d90002 0x2012587c9310002 0x2dfe0448b518002 0x142a5c0c001112d)) (q (w 0xdcc6614b8387c6 0x193c22e8719171a 0x2e3639d84a7078a 0x21ca5d2c57b1ad9) (w 0x3cc0c84c118afe 0x15ec5c14c298346 0x68401980aa9707 0x155c5c640338346)))))) (q (q (q (q (q (w 0x2e362bd8c988aaf 0x992616c57d10dd 0x2f0c3b383af01da 0x31f60098017001a) (w 0x2e92642c73b164d 0x46c74c958ab6 0xb1c3464c998196 0xb3451a4ca98cba)) (q (w 0x15dc2a34cab8e76 0x13ce35a84f28a8f 0x330e04d82cd0475 0x3466cca3102f1) (w 0x311c0eb85b299c3 0x1bb45f985ff0c4a 0xb1c1c582290ece 0x338403680971be2))) (q (q (w 0x3b41538cc30fe2 0x4c00b8435076a 0x2e342a38b27001a 0x2d7c3b340978e76) (w 0x84c670806d0716 0x5c1da80ed0fe2 0xe8c15c800d0026 0x2e34593843506d2)) (q (w 0x270a153c73b0a8e 0xe8c15382d7120a 0xebc076867b06d2 0x340098017086a) (w 0x1cec5c68547164e 0xdbc509839c854f 0x25c65581f514ca 0x34153825904c6)))) (q (q (q (w 0x2c9c5c685471786 0x26e443740978e76 0x80462888f2854f 0xbbc15386ed103a) (w 0xce419987f10b66 0xecc0768bc3012e 0x340098017086a 0x1cec5c68547164e)) (q (w 0x15f44fb4097973a 0x562312c73b10de 0x1bb44d9850b0afa 0x189464a8012920b) (w 0x2f524dcc73b0a8e 0x2c9c4dc4a658d7e 0x5c00689b98e76 0x16225eac73b0a8e))) (q (q (w 0x14b628685110a5a 0x16262b786630e5d 0x760b6801d02d1 0x31d2628ca6912b1) (w 0x32440b4816f008a 0xdce1b9899a9957 0xd9638283651b11 0x13740228021173d)) (q (w 0x860b4816f09c2 0x5b402380490bcd 0x1b4428545e78fc2 0xecc28547e18d8a) (w 0x160c0d74cc38762 0x1e84407864099c3 0x2f4e2488bd2901f 0x2452679c5fd0ba5))))) (q (q (q (q (w 0x1f9a685c0010112 0x7342fa47e78662 0x226c37683e90392 0x236c0448af29a33) (w 0x174c69d874e9a57 0x1e6a3a7c60f0dae 0x233413783df0f92 0x1e5a69dcc731646)) (q (w 0xf7c5cf87c70222 0x35be4dc88b89adb 0x74c63982730445 0x12407588ae9aef) (w 0x135c1c5832f0652 0x2d7a024c20114b6 0x22fa075c1cd0392 0x155427248af8c86))) (q (q (w 0x1bee37d8574917f 0x1752075c3e901d5 0x7340e383c50c9e 0x190c2ea4b5f8dba) (w 0x35ee0e681c70dba 0x18ba1a9c55906a5 0x18be1778107021e 0x13726c4ca711029)) (q (w 0x14326dac107097e 0xdfc2c181b30902 0x10d42c08eaa9b87 0x27b26e1c37f1b86) (w 0x224435684bd09ae 0x1ed41ae4dc9915a 0x372426e8d711bb3 0x240c185834504ea)))) (q (q (q (w 0x372617788ad1122 0x29241638d891145 0x64400806d0716 0x40451c8d3502ea) (w 0x71c6e184371b92 0x5440d8867115a 0x211c005898f0022 0x28e40cb8e8c9b13)) (q (w 0x6bc2868481017e 0x984008857d0366 0x2fc6c4889e817f 0x5440d886706fe) (w 0x211c005898f0022 0x263c1a58886817f 0x2fc118800b108e 0x65e1ff8510817f))) (q (q (w 0xffe2c085830869 0x29026c4cda1108d 0x370e0e681c70c22 0xf5c58b865d102a) (w 0x3726008800b002a 0xffc1e78ac10ba9 0x372428685810b06 0x1b8c6c483391002)) (q (w 0x211c26381cd038e 0xf3e00880150016 0x221c560c3391b41 0x211c1e788031b46) (w 0x201400880150016 0x5440d898f017e 0x219c42380110016 0x221c5608846817f))))))) (q (q (q (q (q (q (w 0x446c943cf9b46 0x75452d80fe9583 0x8941c58de91bba 0x200469082011c72) (w 0xf3c4518ac11882 0x22b4008800b002a 0x221a1c5c4d3108e 0xcb4560820115b6)) (q (w 0xe2c09c84d305de 0x20021e7c847017e 0x541e783391b82 0x4e417780110016) (w 0x2e0442380bf0716 0xcf464b40bf817e 0x225c000898e8717 0xccc0e581c71ad6))) (q (q (w 0x211a1e7c00b108e 0x2fc44583cf163a 0xdbc370831e817f 0x263c286431f9116) (w 0x1794233824e879f 0x93e3338201162e 0x22cc401865f131d 0x286c2228d850c32)) (q (w 0x211c05f824f110e 0x111600880150016 0xce4400824f017d 0x540058847088a) (w 0x2b416440bf8022 0x1824374815a815b 0x7340e480bf114e 0x120c3b0415b84c2)))) (q (q (q (w 0xffc437424f81d6 0xffe008800b002a 0x200c2b486391905 0x742ce859f0d12) (w 0x125c0da8c4102d2 0x1c4c00c8207110e 0x4e40ac8b731c5a 0x19740af83ff0a1a)) (q (w 0x93c40e8679017e 0x98433f845f07c6 0x206c6b088ad1122 0x4400a800b16fe) (w 0x317c481884e803b 0x40432a871b06b6 0x152c3818a0b0622 0x358436f801d086a))) (q (q (w 0x206c130825b0cfe 0x54005890d16fe 0x2954433401d8022 0x540058b7f1036) (w 0x224461e424f8022 0x294c164425b915a 0x31dc3d2868d036a 0x18ec69187970916)) (q (w 0x2fc45688911a76 0x282426b87010dfe 0x1c9c35385e300a6 0x37d21ffcbc10cba) (w 0x1f243e687d318ba 0x2d7c21a845f07be 0x178c02983ff1146 0x2f0435386a90dfe))))) (q (q (q (q (w 0x2dfc45688910e4e 0x2fc00580150022 0x37fa1ffc24f0cba 0x6424b81b50492) (w 0x2d7c21a83e316e6 0x4400580151146 0x14c12d44459122 0x11146068bd31616)) (q (w 0x15942b4856f10ce 0x19e432e824f07fe 0x2dfc40d82610cfe 0x176400880150016) (w 0x2fd4445424f817e 0x71c0e58101021a 0x6a60d483de8397 0x96e2f28c870bc5))) (q (q (w 0x4340e586e11115 0x8c69f884e8397 0x200c30688010396 0x229c5bf8d190bfe) (w 0x440058015049e 0x19ec24183ce87ff 0xfa407583ff108e 0x7444b824f114e)) (q (w 0x98433f8b7f1036 0x4400a800b121a 0x34e440d401d9172 0x3ae52088970002) (w 0x93e1808335063d 0x201218fc7351b71 0x2c00a8a951a4e 0x18c68c43cf8022)))) (q (q (q (w 0x75c1e743ff8c12 0x5407543cf8e66 0x7340e380110016 0xf3c45186150daa) (w 0xffc40e831f1002 0x541278735109e 0x22e40af80110016 0x740ad801d01d7)) (q (w 0x1d046dc401d8cfe 0x19fc075815a879f 0x56e2aa84e681d7 0xcec6dd43ff8202) (w 0x197e2a285a6888b 0x2db2399c3e91209 0x2dfc45c48478aaa 0x5400580eb121a))) (q (q (w 0x131c15340eb8022 0x746b7889e854f 0x5400580eb1036 0x17e440e401d8022) (w 0xcbc32d865d03f6 0xed428a81391c0a 0x3ae00e83b30762 0x22c2433c151143d)) (q (w 0x224628584090aca 0x381244fc5651985 0x228e32e8a0917a2 0x22b619581390a19) (w 0x2074479834b1001 0xecc1d885110dda 0x14342b28a31003a 0xd2e00e83b11462)))))) (q (q (q (q (q (w 0x110412d86ad09b5 0x41408587529163 0x43413b884e9437 0x30342338d22943f) (w 0x186424488030d12 0xebc1d2840d0812 0x28c632e801d0762 0x4042758a1f1009)) (q (w 0x2004518806d02d6 0x741d983af0e26 0xec4286813910de 0x202250fc565003a) (w 0x28c671086258c4a 0x10c42158a1f0ad2 0xe0435a801d084a 0x20741a5881f0706))) (q (q (w 0x1e941644a1f8dda 0x31dc3cb868d036a 0x200c691863b0916 0x1ffc1da8637135e) (w 0x200400e83af074a 0x233424881a89583 0x178c7108ac10d12 0x202435386ff1372)) (q (w 0x2f044798aff040e 0x207c27883a50ffe 0xe0c1c086b50696 0x287c376881d0cba) (w 0x74212842b0862 0x17bc158867a8353 0x26743df45ef8bea 0x75c69f82230586)))) (q (q (q (w 0x24147108023109e 0x1ffc10688010702 0xecc2128431074a 0x200c1a5881f09e2) (w 0x10ac0d485ef0bfe 0x19fc1da801d0762 0x183410947bf83f6 0xec421581a90bde)) (q (w 0x1efc33f83b5003a 0x6a430685ee8f7f 0xed400e83b10856 0xd6c1cc49058cfe) (w 0x20041a08aed133b 0x17e46ca837f120a 0x17fc40183010f7e 0xec421581a90bde))) (q (q (w 0xbbc33f83b5003a 0xec42f786090696 0x7421583b50352 0x183440047bf8cfe) (w 0x1efc42784f10046 0xed41d885ef0bfe 0xd2c40f81a90cfe 0x38823dfc01d0856)) (q (w 0x10ac1d987bf0e66 0xd2c00e84250862 0x15bc1398d9e8e67 0x1a2434685190886) (w 0x6d432e8b3914fe 0xdb44ec4443892e 0x1efe00e833110de 0x1c4c09c87dd0a29))))) (q (q (q (q (w 0x6a41d983b1120b 0x20743df8801003a 0x2a7c38947bf8e66 0xcc457f88010aca) (w 0x641b78705175e 0x19fc37784430e8a 0xecc1d883a50ffe 0x6a41a5881f06fe)) (q (w 0x18947108733103a 0x7421884250856 0x99a4dcc6fd0f7e 0x1bdc1cc82331506) (w 0xd8418b8361066a 0x23bc19a87350e12 0xecc1da86d31372 0x109421581a906fe))) (q (q (w 0x8ce3df801d0862 0xd863df87351011 0x2ebc19889051001 0x1d14221836f0032) (w 0x1efc11982f906c2 0xec41d287ff0cfe 0xd2c40f837f0766 0x3884399881d0352)) (q (w 0x10c4212842b0c4a 0x1b844044233803a 0x1f2412d42338466 0x2bfc7328b7506c3) (w 0x197427883a50ffe 0x34ea369c733103a 0xd3418584df0b7a 0x14c36986ab0d52)))) (q (q (q (w 0x30345e9810d09ae 0x200c40285b11616 0x1ffc40486dd0dbe 0x19741a5881f09e2) (w 0x8cc4278733103a 0x135e1b087d28467 0x10c421582331461 0x330a119c01d084a)) (q (w 0x311a0d4c01d0352 0x1a2469d84891b52 0x6440080991582 0x14c22183270e26) (w 0x1a9c1a686ff0bc6 0x15945e08aff0536 0x1ffc3128e210352 0xec41d78431074a))) (q (q (w 0x13c400e84250856 0x207432e834b103e 0x32ea0d4c2330e66 0x1bf42fc86d5146e) (w 0x1cac40e865b1012 0xec41da8a090e5e 0x1bac0d4801d0766 0xe7450983a28467)) (q (w 0x1bac44f82328697 0x15940754233803a 0x6a435f86fd0e56 0x3aa1a6c80916ae) (w 0x159432e881d0dda 0x110e0d4872b0e52 0x200c0e78d2318e5 0x2004198881314ce))))))))) (q (q (q (q (q (q (q (q (w 0xca440e82050402 0xe942b280eb0dda 0x28842c4880906da 0x110c38086ab0352) (w 0x10ac212834d1c42 0x8ba075c01d0862 0x196c37685f903f6 0x3ac504872f103a)) (q (w 0x740d483b1076a 0x1ca435588ac81d7 0x197450485650762 0x6a4376881d003a) (w 0x1cbc5c3881c845f 0x4e428a85651412 0xbbc52e832b03f6 0xec41da80eb109e))) (q (q (w 0x8bc0d4801d0766 0x5b4036889081d7 0x2fca117c5110272 0x1b6445f434d8c12) (w 0x110e163868e874b 0x3ac64c4625892e 0x7421884250856 0x13942b088088da7)) (q (w 0xecc1d786d30db2 0x2dfc40446d3803a 0x109421580eb0196 0x1b4c486801d0862) (w 0xd36374834c81d7 0x352a2bdc57b1a95 0x1b9c66746d38aee 0x1cce6cb8a4a8e13)))) (q (q (q (w 0x11340fa802f0815 0x1efe52585cd0512 0x1da23efc7df0f3d 0x1da635c86c708a2) (w 0x33423ffc12b09d5 0x20406c4813825a 0x18241f28c0081b3 0x114c65786f09123)) (q (w 0x139c4c386c30d92 0x3b5244fc6df09d2 0xfbc18648ad8dd2 0x24160c38358917f) (w 0x27624c3c5810a61 0x2b2a038ca2d00e2 0x2ff428649b98c42 0x28c67358bf2943f))) (q (q (w 0x28de2af854d0019 0xfbe37683ef1609 0x12b254fc6e71825 0x3dc0ce44ad8aa2) (w 0x14ac0c84ac181e2 0x14ae2658a9e8323 0x2a7e1f680810815 0x33ca298c5770a61)) (q (w 0x8f256dc6d70b6a 0x992582c33105ca 0xf2c3ff426587d2 0x2c762a684e88fff) (w 0x16920adc12702b5 0xdbc6924b578aaa 0x2db630d8dd696bf 0x2eea326c64d1aa9))))) (q (q (q (q (w 0x11dc25b4b818c2a 0x3b41f1800c970f 0x108c23c889081db 0x16ca448c7810bde) (w 0x2eee29384770896 0x34b25e8c15110d5 0x15f44354bf58246 0x54c0a6884e97fb)) (q (w 0x12846898ac69827 0x153c2d94ac78122 0x2dd437f8afe987b 0x31063e387c90f3a) (w 0x135e1248c7709ad 0x22ea1b0c3610f35 0xcec30a86091c16 0x277c39a8cbb0de2))) (q (q (w 0x134c5798b6d0dd6 0x3b42884af391d6 0x131c6b08ad70b02 0x8cc7798d0698bf) (w 0x317c50b8be302aa 0x131c5b688e710d6 0x2364475888b0dd6 0x15b463c423395e6)) (q (w 0x350c4708d0311ba 0x23ac45d89df0e6a 0x212c11988db0286 0x239a62fc86b067a) (w 0x8cc4e488db1536 0xa3446e88bb0e6a 0x317c45688e111d6 0x23ac18f8af311b2)))) (q (q (q (w 0x2bbc25285b28467 0x12bc62a428d8d46 0xa3433985b3014a 0xc7e2578648851b) (w 0x31140ab81551985 0x19260aa886a895f 0xe4a46dc33b1b5d 0x177c15d4393876e)) (q (w 0x1a6c169867c8577 0x19f65d285b28bbf 0x18ec591826f18e5 0xfa460688e08d37) (w 0x29441cf49c987ae 0x2bbe17a88f89537 0x350a579c6d91741 0xb1c7344ba18db2))) (q (q (w 0x14941dc8d9e98bf 0x1dec358817f09b6 0xe0c47c879f065a 0x1cfc30786f091f3) (w 0x177e2ef86a498ef 0x23a263cc6b91861 0x1ae437b4c878466 0x2bc2657c6e91872)) (q (w 0x2cfa578c5650ada 0x9646c34b3f8e7e 0x333e620825a9987 0x2d4668c1890361) (w 0xba43ab8a51051a 0x6d4414428d9116 0x2942146c28d19e7 0x340e5168a7b05a6)))))) (q (q (q (q (q (w 0x25da658c4a91961 0x22fa4bbc2d306d2 0x6d40b748bf8dda 0x34b62c1886a9a27) (w 0x142a201c40309cd 0x2f442864d39898e 0xbac5e8c1b51096 0x127425088dd1052)) (q (w 0x11d46958bbb0912 0x34ee2ad88dc9777 0x23ac2258bbb1879 0x1bac69c4bbb990e) (w 0x18fc3358806987b 0x1994691463f9896 0x170c13c863f0b12 0x31b4646463f8b7e))) (q (q (w 0x1ce41b48aa08cd7 0x16042c185b2900f 0x23740dc854698db 0x321e11988e91a56) (w 0x25da427c155109d 0x323644589778e72 0x3b0269cca550b65 0x1a9470d85b31776)) (q (w 0x323439c88071962 0x1b7444586430c22 0x2eec3818e94900f 0x14e44888dfe991b) (w 0x23745e8859f0a76 0x128424e8e7f1052 0x3b422f847708f2 0x16dc44588d50b66)))) (q (q (q (w 0x2364244880711ce 0x23a46958bbb0622 0x1b1c74a4cb18466 0x32346588d4b94b2) (w 0x24425ddcbbb0dba 0x21aa646c65b1cfe 0x8cc4748d2b14aa 0x2eec2268cb11aab)) (q (w 0x151c34f867c9777 0x8cc4748d2b0e76 0x9245f28dfe8cfb 0x125c4358c6d17a2) (w 0x323447385b711aa 0x8cc4748d2b100e 0x5540ab89a68d3f 0x1b2428a85cd0b9e))) (q (q (w 0x1b7438d86bf0d8e 0x4e4036816c9963 0x266c15c81b301ba 0x32c431b86510d16) (w 0x222c63680b706ea 0x21ac11988e91a56 0x20a42f9884b191a 0x201c473845f0d3e)) (q (w 0xc4446c867d11ba 0x2eec11988e91a56 0x5540ab81a88be7 0xae40d9872f1212) (w 0x1a24345899b0b2a 0x2dc65886370ca2 0x17cc1ba886b18da 0x117c646869f1052))))) (q (q (q (q (w 0x2eec44585b301da 0x19f446e880711ce 0x23a4695831111b2 0x193c6a541a98466) (w 0x35540d445f38dba 0x17ce2a781a98be6 0x35841e480ed080d 0x20432480ea8cfb)) (q (w 0x34ac20780310a1a 0x1a7c414823311d2 0x158c2d980ed08be 0x222c695867d11b2) (w 0x8cc474880711ce 0x136c2eb84dc8c93 0x122c35486ff0baf 0x15942cc87270922))) (q (q (w 0x16dc4718c8d0c92 0x236440388e70a6e 0x23a44458d2b0cfa 0x6a45dd85f30466) (w 0x16ca0d4c1a91a76 0x1cec2ab8547171a 0x186411988e91a56 0x2e6c5e045578352)) (q (w 0x34ac1008e2d0272 0x22ec2f9c23311d2 0x6a42ff88e10c32 0x201c64683e311ce) (w 0x192611988e91a56 0x23a46958ef30621 0x16442eb467d8466 0x92426b8dff0d5a)))) (q (q (q (w 0x1a7e0a88a388baf 0x16546ff84371a71 0x15a42b7886b0bae 0x192433e88d911e6) (w 0x16dc27888e311aa 0x17fc47086191176 0x239c2ab88dd0352 0x23a46958807191a)) (q (w 0xac42fa41a98466 0x1bb41f485b50bfe 0x10222abc6770cf6 0x272469545d7810a) (w 0x8cc47481a911be 0x19de0488cbe8c93 0x1434204844d18d9 0xdd438d89c910d6))) (q (q (w 0x137426f8537076e 0x222c33b81750202 0x1aec36481a911be 0x131c46c84cf0972) (w 0x19f611988e91a56 0x12ac61980d90765 0x27242868c6d014a 0x212c0da886b1052)) (q (w 0x6a446f888b0cfa 0x8cc4748d2b099e 0x4dc5be8bd68cfb 0x12ac0d189fb030e) (w 0x3a5a403c0a50ac6 0x3ac2d9808d0142 0xdd44358157100e 0x1b2433f81a91116))))))) (q (q (q (q (q (q (w 0x131c26684cf0d76 0x141c2828bd11052 0x8cc4748d2b0cfa 0x2b1c1c98aa69393) (w 0x304c61985b306ea 0x14145e888291392 0x133425c867d0a0e 0x23a469584c711b2)) (q (w 0xe5c6e343938466 0xf545cb8b3705ba 0x14161ba84a10812 0x1b240d482eb0359) (w 0x304c50f42eb8d76 0x125c175812307aa 0x16cc07685051052 0x1aec364867f0352))) (q (q (w 0x19dc1c984c7099a 0x8cc4748d2b099e 0x1022175c3751116 0x114c22681231916) (w 0xbac2b1871b1b36 0x1b2433f81a906ea 0x34ac26786770d76 0xbae445823311d2)) (q (w 0x1040368b1301d5 0x147c3a680b702da 0x238c46a8b7510d6 0x4144fd85630b66) (w 0x1374648859b0202 0x122424b84911052 0x12e4364867f0b3e 0xdd442584cd099e)))) (q (q (q (w 0x237c35d839305d6 0x34ac26388d90352 0xd3a282c23311d2 0xa6438f879f05ea) (w 0x16444ee86890302 0x1b2429b871b0c6e 0x26dc3ef42998d76 0x1ed4602835f0532)) (q (w 0x35c43e88d9f0efa 0x16cc32a845f04da 0x133433f88e311aa 0x236429c81a90492) (w 0x1b2438d8d2b098e 0xe4c282853706ea 0x212c11988e90d76 0x201c435429985d6))) (q (q (w 0x19fc4458a7f1052 0x6a41ba84cf0d92 0xe4c1758d2b098e 0xa6435d823311d2) (w 0xe6430683408a0f 0x196c488899b1a36 0x2774344886b0572 0xa6432985070b22)) (q (w 0x34ac366867f1116 0x141429b871b0c6e 0xe4c17583750d92 0xa6635d823311d2) (w 0xa6446e873b1691 0x16ca14cc6c90d76 0x151c2ad8ba5164e 0x8cc4748d2b0e76))))) (q (q (q (q (w 0xe4e5f284d685d7 0x135e0a88c6d0a19 0xf1c6198cf3045d 0x22ec4f38d84845f) (w 0x26cc47089110be6 0xa6433f8d2b02a2 0x1924435823311d2 0xdd42b18c24878f)) (q (w 0x10dc2d88ccf0916 0x31b435a88e11222 0x143428889b30aca 0x34ac27888e311aa) (w 0x192443582990cfe 0x6a446f82eb11ba 0x3ba282c23311d2 0x338c3bd8a1b0306))) (q (q (w 0x1e7c647841b0ade 0x19840298321199e 0x38b44518bd31cc6 0x24442d88c0d0d36) (w 0x13c447188d511c2 0xbac46e86490cfe 0x212c09c81a911be 0x554075801b078e)) (q (w 0x34ac435850502ae 0x31b200dc23311d2 0x6c376850b045e 0x14140ab815501d6) (w 0x192443582991a56 0xbac46e83c71096 0x341200dc23311d2 0x333c075845f1de6)))) (q (q (q (w 0x24440aa85b117a6 0x1d8428680d111c2 0x23644f48d6118da 0x235443586490036) (w 0x237c69584f111c6 0x237414c867f0352 0x6e11988e905d6 0x3b2077c4231b01)) (q (w 0x239c4458a550326 0x8cc4748d2b0036 0x12c456e85a28307 0x6c47388dd0372) (w 0x60e0c1886a845f 0x23742118bfd045d 0x8be11988e91a56 0x321c1178c950b65))) (q (q (w 0x34ac46e801b0372 0x213a0dcc23311d2 0x1594435850d01a2 0x6c0c988e6845f) (w 0x8cc4748d2b1a72 0x804736429990d6 0x187c47088bb16ee 0x143401886ed0272)) (q (w 0x34ac2b2822f15e2 0xa6424f818311be 0x6a40dc801b11ce 0x38ea117c23311d2) (w 0x192c35b86bd1336 0xda439c87b11886 0x6c473888b05d7 0x2f440dc859b0a6e)))))) (q (q (q (q (q (w 0x2dcc2438829017a 0x239c14c849f0306 0x8cc4748d2b0036 0xa3470640bd8372) (w 0x1ce43e3861f0f3a 0x1bfc5bb825b1176 0x1c9c470837f0d4e 0x2f432d866f0e5e)) (q (w 0x237c27888e311aa 0x239c14c845f0352 0x8cc4748d2b0036 0x135c42540bd8372) (w 0x8cc4748d2b017a 0x8bc14c84230306 0x23a46958d2d10d6 0x31fa05ec2990466))) (q (q (w 0x35dc2378b931896 0x187c1db88bb0402 0x235433b8c010812 0x60c0d488df1116) (w 0x12e424f845f0846 0x1b3457e88e1099e 0x1b0c14c801b11ce 0x34ac05e84c711b2)) (q (w 0x8be11988e90372 0x147c00188f90e55 0x35b437f8539161a 0x1244f6879f0f36) (w 0x39d46bb811116d6 0x238c46a88bb0402 0x12e423785b109e2 0x239c3668afd11c2)))) (q (q (q (w 0x131c46c86c30036 0x8cc4748d2b017a 0xa6422f822f1096 0xe0d488df0372) (w 0x6a4001861f1801 0x131c24f84230306 0xa6400d88e71a56 0xe11988e9017a)) (q (w 0x136a00dc5fb117d 0x140a024c10b173e 0x34c205ec52101ce 0xf9c23440e787e6) (w 0xf2477b4111810e 0x4ac5c441838dc6 0x22dc07883b08353 0x2f720dccc3d1aa6))) (q (q (w 0x9d42e2418d831a 0x8ce3a184ac845f 0x14d2146c54d14ad 0x67a01dc4e50076) (w 0x2944549419f8a9a 0x139214cc2d116fa 0x6e444c43698db2 0x5e20dcc4c71a0e)) (q (w 0x15b445543c782a2 0x42400f89d288d3 0x12ac06c446f9572 0x2df41c281aa81b3) (w 0x12b6659845c8357 0x137c26e843f12b5 0x150c20b853c89af 0x243c04488ec8a07))))) (q (q (q (q (w 0x141e26885288a0b 0x21c2290c4d10e0d 0x448a453d8002 0x746e188b28a87) (w 0x16ce3728cd28b47 0x17ce2e98ab7075d 0x7cc324c0eb1029 0x22ca2f9c6e50be6)) (q (w 0x157438d4655803a 0x47409786488cfb 0x214400088528e0f 0x1d3600088c28e3f) (w 0x7bc23547df9182 0x4498446b8dca 0x153427248079242 0x4ac21548158992))) (q (q (w 0x181420648298236 0x212e1d883af0c92 0x363a254c4a90821 0x156c1bd8499142a) (w 0x404488711d66 0xdee0af80630e6e 0x3abc71583e51c69 0x126653e86051542)) (q (w 0xde61b7873b06f1 0x3aa329c653147d 0x1b940f9831905f6 0x1844060484f862a) (w 0x22cc0e681c70c86 0x124270401d803a 0x15142a888ee8093 0x18415782128183)))) (q (q (q (w 0x6c2030c58b090e 0x35ec32a41cd830e 0x121e36a8b0e855f 0x288a0dbc6d5036d) (w 0x1b9c4f9486b8aa6 0x63617e818c9117 0x2962127c24f1099 0x1b9c4bd484d8dba)) (q (w 0xf4e37283d29147 0xd923c0c6e90f01 0x17ec1864365870a 0xe1626686d2861b) (w 0xa32369c6d718ed 0x1b7c33e428d8992 0x22ae39c8aa08cfb 0x2d6a459c7391885))) (q (q (w 0x189c40748b78dce 0x12be37684ae901f 0x1aa45dc43518f9 0x1ce4768406b810e) (w 0x22463748890917f 0x33d2317c0fb0c5d 0x149c4ed48d58e86 0x16a246cc74311aa)) (q (w 0x29ca46ec5490af2 0x3432448df9456 0x238e0c4818511c3 0x10a652684290d65) (w 0x6c1a883c51175 0x6e33f85d904ca 0xcde37583370ff5 0x2cb42be8ea9095d)))))))) (q (q (q (q (q (q (w 0x448b47fb86a2 0x5b409f8c5c91cf 0x9bc2e048e982de 0xe9420085ac84df) (w 0x88a1d2c7410aaa 0xf342e9440198c6 0xd1c40548f98bfe 0x16d42ff89b0868f)) (q (w 0x4a457d480b8dda 0x36605280d89223 0x29444adc0a30345 0x2a624bdc3871336) (w 0x183c6ad49b1823e 0x404489188c1f 0x234c04488c09393 0x197e2bc865e93bb))) (q (q (w 0x3a324f3c5590b95 0x15e459949e98aaa 0x15fc4f349f38e5a 0x27cc2d685ab0af2) (w 0x279e2c789991106 0x27ce20384511801 0x31ba4fdca951245 0x15546884a15932a)) (q (w 0x287e1a980ec9437 0x31a2511c1891a5d 0x1402515c4c90a8a 0x1406499814307ae) (w 0xe0451fcd230d11 0x28fa526c90f0cba 0xcac19782f50bc2 0x198428b890f149a)))) (q (q (q (w 0x220a28bc5b112ce 0x12c428b4a3f8af2 0x25340a184890e5a 0x16921ecc53307b2) (w 0x44918545147e 0x1554491451787b2 0x28fe1ec85a50002 0xea400f80251bc1)) (q (w 0x16c42e185bf0c72 0x1b41ff8de08753 0x25841d483b70812 0xf6429980011246) (w 0x50c27d84c104be 0xea64a68a3f0aca 0xf0c46f84830b95 0x259c3a1861f080e))) (q (q (w 0x159472e88d30752 0x248c1ec8517147e 0x1c4c4b343a98002 0x101c30c861111a6) (w 0xea41e48a2b0e5a 0x50c00089230a02 0x6d442043a99266 0xffe2f089ba87b3)) (q (w 0x33bc0a185330ada 0x4a408c88088983 0x33e067868c8253 0x264a280c56d1781) (w 0x2c7a28bca010da2 0x14522e1c1a90da2 0x133437685811462 0xf1468085cc8bc3))))) (q (q (q (q (w 0x54c0a688088e5b 0x5ec2e183249403 0xccc373812d02ee 0x28c60a98d4c864b) (w 0xc9449180011266 0xbc4044a3f8666 0x220c0a88be102e6 0x4499836d15f6)) (q (w 0x28fc09483251246 0x184444441298666 0x367c3ba8148864b 0x1ac425e84bf0842) (w 0xa3c22d86588eeb 0xe00188ea8cb3 0x2f9a3ccc7991731 0x1824673488987da))) (q (q (w 0x396c033864891d7 0x139a51fc179166e 0x1b5c30743d187a2 0x293622685d08c1f) (w 0x1b345ff802f1481 0x9fc01c81f894af 0x2fec4c282430482 0x1b74665427f8c42)) (q (w 0x1f639c807c930b 0x296617484b516c5 0x2b421e0c0270781 0x7ec40547758eea) (w 0x2a4e02d821694fb 0x2b254cc7431a1d 0x2b6344868d04e6 0x2a860a18e6d1bd9)))) (q (q (q (w 0x263a21ac43501d9 0x1476199851d1142 0x228617d81191a81 0x1b844bb82671685) (w 0x28d455cc2e506de 0xccc44d8739146b 0x10060fe8400958f 0x2b465938eb30195)) (q (w 0x217644d897710b9 0x294256ec38710e5 0x1a42064af19136 0x1f9c4458c5680d3) (w 0xcc445c86e71612 0xcc41b6888a961f 0xcc41668a270c92 0x19c6af858a944f))) (q (q (w 0x2c3c043806b00ca 0x255c28b860d144e 0x15b44a0836b0752 0x218c45c84f11106) (w 0x19e19880890252 0x22e437381330fcd 0x1a1c4c1406b8112 0x4a443181430662)) (q (w 0x22403582cd00ce 0x1ae5508e2c80cf 0xdae09986e70e91 0x8c0f7899b1105) (w 0x211c0998941062a 0x218c45c84f106da 0x7bc18a43a98252 0x145e1c3899b1612)))))) (q (q (q (q (q (w 0x218c1d48e451265 0xdac176837f0252 0x15ec009436b91a6 0x2bac4204385870a) (w 0xe645a18b7d12ce 0x73c09488631172 0x4cc18c831505f2 0x234c373836b06da)) (q (w 0xea6013879886d7 0x15ee2da85fb0b65 0x1a1e2788dd50045 0x1c0417a8381069d) (w 0x1e6604488e68e93 0x311a3f3cef50225 0x2b3a473c5830b02 0x266c0e649838a9a))) (q (q (w 0x2bfa513cb7d05ba 0x54c07344fd89fa 0x170e37385c29613 0x13d2577c2f715dd) (w 0x254c67882b9037e 0xcfc3048949119e 0xe2c19e86f91ca2 0xcfe39a8966837f)) (q (w 0x5ea0dfc38b037e 0x9fe19e88ad04fe 0x1922587c0851989 0x2c7e5878b138296) (w 0xe741338a1314cd 0xa37ac6f50746 0x4946634b3386da 0xe2c59988a10c92)))) (q (q (q (w 0x6fc19e8003194a 0x2d2608b8648837f 0x24cc5adc0011245 0x2dae19a8c9696c7) (w 0xcdc5418023119d 0xcd4651892f066f 0x1d0472886f49713 0x1b6c5c4893d079e)) (q (w 0x217c001836d066a 0xcde27883368deb 0x21fc72e866d119d 0xcdc497856d0caa) (w 0xcde19a88ad12a6 0x2c0437c86c30749 0x247c19b893d0e82 0xcd45b5885f0dea))) (q (q (w 0x2fca19bc1bf0006 0x358c6a183e90d72 0x1d041e783a58c12 0x1dc62c466d8dd6) (w 0x9f411280750deb 0x2efc27a8cf11bba 0x233c0eb89590402 0x2c041d289529603)) (q (w 0x1bac71189491b72 0xbbc6e088ce874b 0xbcc4b34b018286 0x24bc1808b0112a6) (w 0xe966dc885f074a 0x2c06098811f0c91 0xe924c8c1311321 0xcfe19b81bf067e))))) (q (q (q (q (w 0x226c4558e151529 0x18745b183750002 0x329c1008918874b 0x244c2b681431b1a) (w 0x2e266e0891896d7 0x186c1d28b6b1181 0x196462a43a58c3a 0x12d43ab86a514a2)) (q (w 0x3a1c41b4b6b85d2 0x229c2db888d16d6 0x290401c874e96d7 0xe630d83c91a6e) (w 0x1b0c01c8ba10281 0xc0439f8af30d82 0x1d3e72783368283 0x391c1bf8b6b10f1))) (q (q (w 0x2bcc35f81410e9e 0x18741d2873f1742 0x50619b833f0c36 0xd6c1cf8a291685) (w 0x1ea3a7c887149e 0x40c75d816b036a 0x7743a88c8f0eb2 0xe04434874f03b6)) (q (w 0x232c723837f0706 0x29d23a7c14305de 0x231c464874f07b6 0x2e8407d856d0282) (w 0x2bcc36086c30072 0xcfc30e83a50e7e 0x13d20a0c3370602 0x33c452e82b914de)))) (q (w 0x249c46189290402 0x1b0436180390282 0xc041d28ba115e6 0xcdc19f861d0e7e) (w 0x283 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,1474612),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1085494519159070935),(14,16980418723),(16,262471096758649569834780794900),(17,8412530502476195242009),(21,990895282383405189),(24,127557309087877),(25,8117486230121823289488),(28,616566985794377874694382977192),(29,340322912878049595222002457726033773895814),(36,262471096758649569837196713990),(48,589329584920774334878307631272),(49,1139537711398584407),(51,959366237774618711),(52,1044942876897771655),(53,463918592925310998),(56,1153022671019327647),(58,3557154857),(60,885524789128048197636),(62,9335137973273452036258),(68,139102516093015),(74,828755250437587089),(75,139103322169497),(86,279807698249605407915045617680),(88,959367887847751827),(92,50583642480708),(93,6862963503626974257287),(94,2150170652589545835751205056823317),(95,10939588632),(96,9150598491986426708088),(98,7181320245),(100,6308732987),(101,981902380337037398),(103,87046828471853901165109272),(104,122060220391559),(108,112710613344391),(114,74961075454362627395952760),(115,1040449725516660871),(116,155037179535383),(117,80273342496881),(118,981902929958592674),(119,123160269267102),(122,102266997989525),(124,990909028627636371),(125,67),(126,9445579743636453810324),(127,2150150837085292667578302660231172),(136,8449568166842706763911),(137,28412966872728175315566596),(138,1139547059999326328),(148,16912916633),(158,1139542662422634677),(160,1121513962476412953),(162,1139537711398125655),(163,47832111587335),(164,10256777048638680662034),(173,123709353918617),(174,7896021713497137275014),(178,74961333834901890245099640),(193,125908847075475),(197,9224371956932157210771),(198,968376734893375635),(200,995397782834733202),(201,16980517069),(202,123709487833223),(203,9076847541189870796937),(204,262474118076930293647676858374),(205,18777394199066810002267311526828703790),(207,986405427054018700),(212,9002970490149880799365),(213,6530877072654057218190),(214,626473226745220430662297157780),(219,139104932913321),(220,9187478468785342161058),(222,8412201745201760739369),(223,16711360624),(224,127008022667411),(225,77380144848956866029813934),(226,140752589652175),(229,1139500321626857493),(230,999903583431549070),(239,10773348923201055662084),(240,88255274414892394825711620),(250,810742502202318980),(251,1026915284316102788),(252,1026919682631049348),(260,10847144907794660253702),(265,95668787273862),(266,126455112851590),(267,126455515504774),(271,124801348304932),(272,876638),(275,7181492262),(277,828749752879448211),(278,6936669407427777249360),(279,486444289657118765),(280,56629010014249),(281,132506252386509),(283,47833453936665),(284,441404995788070962),(291,32039744250525963392458772),(292,508960089911697440),(295,139104932503700),(298,53332488675408),(299,139105000063189),(301,12027772588649064611918),(303,6308945939),(306,1085494518890553540),(307,73752887558569537844977832),(308,53881573187643),(309,102266259734690),(311,486444291670286381),(315,815244452159545492),(317,74357830281905344559308966),(319,616563963442728160198086688865),(322,76473745681695617137934504),(325,999920074226868371),(326,1126021967331893407),(332,8117364618637360636044),(334,3355828239),(339,609134509338819720679621968004),(340,77380587606836832189743266),(343,139103590449315),(345,2292162378722577750530310229311524),(349,33249260496568535814037526),(352,1117016417478754424),(357,454889953395154949),(362,8892267488468435869832),(368,77380587593332631719485585),(373,9335137989765186732191),(377,9335092931777203462169),(383,102266662445202),(385,3726683693039764267029),(390,9076883578784258318534),(392,125908847091925),(394,846777897163456660),(397,9002839869819178000532),(399,77380587593332631518183569),(401,17613974817603057970776976340098891782),(402,596757527018943582816919822472),(411,16711024692),(415,16712073328),(419,4094124054),(421,1153024871183614117),(422,9187519004479382159494),(424,127008694296791),(425,15101313229),(426,1031423831812882568),(427,139103322226908),(428,1022421581635739802),(432,2231327530823468051520077376634924),(433,1153022670549541009),(434,1139513522008613011),(435,633901773896662832675353378978),(436,1121517267790217412),(437,1135024216435237032),(441,1139515721770090655),(444,9335065912380409266335),(445,76473450461724040405639193),(450,9076811512392852275335),(453,16712081561),(456,454910295165706265),(457,18777576767992760172867338799596191776),(458,9445872513900546457788),(468,262470492258846274375257702421),(470,216060880781411),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,382851053470777349),(479,1459212463857246212),(480,1459221259950268437),(483,968375085625974920),(487,16711950505),(488,990909029768396933),(489,8707894651364685815941),(490,1026937276964839556),(492,1134986277444395033),(494,1468229559387799623),(495,1468220762757849094),(496,119988322679569562680238086),(503,1040455223410835663),(504,74357129229057803783684231),(506,127007754363015),(511,3800452665382661316630),(512,27490945146916),(513,990909030036832393),(522,7382483003),(527,1085491220154384592),(528,15053020595190753755202),(530,923326993851793540),(532,2474706541639984282934696663859250),(533,932334193106534532),(535,122105677245192745599516722),(536,986377388634980484),(537,6912925703),(538,981902930092851399),(541,125906229543065),(545,508966136889810961),(546,140754200338601),(548,1076480171736342663),(562,56631426162767),(564,53332153065504),(565,9335083949869669720237),(567,29139205824517),(568,9150598493085333971064),(573,9335151512112632447172),(579,139104664338552),(588,2854839791214922901286568952740097879308566690),(589,76473450268042321884119185),(593,1153054010859184287),(596,1085495067304034440),(598,40546241087151246336802813209816236200),(599,8523395679379462021252),(601,1026941673467609241),(605,74961075454353280875823120),(608,56631359103001),(609,51682885181459),(610,222855202075917003446466691076),(619,30226281806164425760096260),(627,120960574849172),(630,495452590235639891),(631,1130537661654278292),(633,134705074331846),(634,55529364168745),(635,508966138433347621),(636,8855396506223854534768),(638,62129319952454),(640,508963389251969062),(641,191321466445908),(642,66526292639811),(643,74357940935342691024519315),(646,122060220711062),(649,123709488226454),(651,69218050657935525412069524),(654,99516071157846),(655,1787965337627713540),(656,74357940935341589365407891),(660,74357940935342691024781490),(661,117111143178387),(662,74357203016031898994720918),(663,140754468339775),(664,1108009218089869462),(665,56630687875097),(670,14228373591),(672,1157564203730337832),(673,123159530176599),(675,1153060607929049303),(683,1080995317578129614),(693,8892344054611380027551),(701,1085494519158710445),(707,123160269340830),(708,62128917176382),(709,1071984270166769830),(721,15369674915),(729,8892375604550803300525),(737,7859141737247776252037),(740,508950742452011053),(741,138553096519884),(744,1062977070777794724),(747,936857587298803847),(749,1139511872942538905),(751,77380144848956866030076110),(752,574474002033413920233933308063),(755,3800484196624749502471),(757,56631627382820),(759,74357793388417197140459718),(760,74357719601440902301991080),(761,4868352778273971378819967776604294),(763,55531042119757),(769,1153058410181042407),(775,1121528813736173783),(782,16712081577),(786,508966138030661649),(791,25995041347459373445849094),(792,477416199211663397),(793,59849059631501881341321236),(794,441403896880578610),(799,151102985232606863449344830394791119798330),(800,1639370194458083372),(804,131951194325124),(806,9445818460806594298029),(809,1153060607593390253),(810,1966243),(811,1135039063399170220),(812,138554371768461),(815,1153045214363558047),(816,62129319985199),(821,56631425908743),(822,136904701649111),(827,950348592085876873),(828,131957436235950),(829,131957436039342),(830,9335178530960543686844),(834,981899629007347752),(835,64987621932494621333856281),(845,62129320009773),(847,968361341327933585),(873,136905708413157),(890,2271892336428547960621492194189321),(892,140754200363192),(893,262472306053458114634320543810),(899,131953543258246),(900,8117553797861740028052),(902,414377898989232148),(903,262472608284849956897687650308),(905,62129319518230),(908,1153060608667254972),(910,1153060607593455812),(911,117661972496408),(918,73753035317191154129748104),(920,42540245369819033059736523455644205224),(921,623995533130310267332200112324),(926,136905372737758),(931,1751936540138848260),(932,4027015194),(933,1769950938648330244),(934,117659019157544),(936,1751958533056086060),(937,1823994134176776196),(938,1842008532686258180),(939,1153054008510218385),(942,3252489),(943,15089616805076205092868),(944,127008492937429),(945,8191210144476133703815),(946,3318029),(947,1035947774888738918),(948,1139535514053419196),(949,132505782591621),(950,139102516609205),(951,22542538678277),(953,1819512526996881452),(954,11145187820303492330308790679740116031646269235224),(956,5838979091),(957,3318043),(958,3350811),(960,1121527164602958022),(961,3318049),(962,3350817),(964,626467786025566774630070681732),(965,3252517),(968,3726683684792017559557),(969,3285287),(971,1769972931565568044),(972,1139536058171293783),(973,1783483730447679532),(974,14499618272979467206722),(975,1819512527466643500),(976,1842030525603495980),(977,8892375605099149762725),(979,16443154516),(981,3350833),(984,139104396083420),(986,3350845),(987,46732801286149),(988,72845418439608621499465887),(989,9445588746431218753561),(990,3252549),(991,343045172178530189379176481680781819052197),(992,77379812785026846604796079),(994,3187015),(996,3252551),(997,1121530463137497257),(999,32040076413534073967444034),(1000,14942340130748496445506),(1001,14610298737421724516418),(1002,14942268070955837972498),(1003,14647120165776485146642),(1004,14757800630218742456338),(1005,9003002016997143945366),(1006,122603130642473),(1007,117661972627496),(1008,122060220711091),(1009,122060219670551),(1010,508967238280519717),(1011,28412966872742469168177156),(1012,138554573168781),(1013,1085494518219407496),(1014,1139543211910013024),(1016,981897982156013608),(1017,3318109),(1020,3318111),(1021,9445773420962700869791),(1023,1098995421160874117),(1024,756685010740740136),(1025,1026900988382969956),(1026,954843394345042004),(1027,136353804877944),(1028,138548264091780),(1029,127008962699430),(1031,4021840609816753848364),(1032,9003002018100078477460),(1033,7859159753297432559769),(1034,134155117174980),(1035,761195758468890759),(1036,67076719501344),(1037,963850593599782998),(1038,1035908187637710950),(1039,684627416702812184),(1042,1117025213370474616),(1044,7859245309593845407878),(1045,123709890871443),(1046,1008886589873487968),(1053,1112492474403037332),(1058,2679109),(1059,123709488275637),(1061,8523125425466923597956),(1062,1139538264443338957),(1063,69217939977471082215030897),(1070,9335137994716412035158),(1074,1139527814586032281),(1075,1013428126947205273),(1077,1139534415615606868),(1078,139104395993301),(1079,86871217586308),(1086,67074370428967),(1090,1098996520873787525),(1092,1044962121102794887),(1093,959370087072440467),(1094,140754468946133),(1095,1031441426616230041),(1096,616566683673625961724894675142),(1097,508963389050642457),(1098,200118431785009),(1100,1121517267924459668),(1102,9261364524271848161428),(1103,77380587629365827590594708),(1104,1121499673456222355),(1105,959370086871089305),(1106,104466222612529),(1108,9445579735388841566361),(1109,1139543212245352610),(1110,136904701550776),(1111,1139543212379906212),(1112,6612337910546116370023561327919181),(1113,9335151512112028041378),(1115,959374485387387033),(1117,68010121102126211715170406),(1119,9335151512112028172450),(1126,62129655373895),(1130,16175079646),(1131,2150098844208105591415721020260358),(1132,16175079643),(1133,140754200354985),(1134,1153045214363517087),(1135,633901471333153050184327495877),(1136,8855419053362740609158),(1137,8855365009064680710278),(1138,4095636590559383044100),(1139,8412719718539650654308),(1140,15089819494548771119112),(1141,1121523315238371524),(1143,1117012568181407864),(1145,62129319952425),(1147,633901773896676373164203933900),(1148,9003051565393433100421),(1149,2150150837689940076354300782198788),(1150,16175079644),(1151,76473745654667421699965096),(1152,26391030702085),(1153,4026966036),(1154,1022421581635739807),(1156,936845489248256133),(1158,1116972980930379896),(1160,846776246755074181),(1166,184661330094096391),(1174,7231862348606625349765),(1181,1013430326977495199),(1187,436871705521209361),(1192,16107003984),(1197,990895283725615249),(1199,1116994974048518160),(1201,67627347927078),(1205,14647012059591131471876),(1206,382835107532316694),(1207,139102516822221),(1208,846777897163497605),(1209,51682885672982),(1210,6308913214),(1211,1139543212245262498),(1212,46733271146521),(1213,8117427669032143896721),(1214,134152566751385),(1215,56629546762262),(1216,47830903496724),(1217,986405429000265876),(1218,9335178527112722612397),(1219,1108005919286091926),(1220,4161183766),(1221,252559716987521837668862337028),(1222,846776246419480716),(1223,84122774044758),(1224,134154714497157),(1225,117112082702469),(1226,1153045213625245893),(1227,139102919499972),(1228,17249017952),(1229,105014904504479),(1230,104465954111549),(1231,92919001432200),(1232,101715094208552),(1233,139104933036264),(1234,1153058410315186389),(1235,108312969494662),(1236,140754199969961),(1237,1049422284114919448),(1238,4169464099250867585028),(1239,9003074083391570215081),(1240,134155184283795),(1241,127008023134358),(1242,101712878960664),(1243,770107),(1244,1121531561441165481),(1245,60479448473622),(1246,1121531563521417369),(1247,101716972601368),(1248,1098999269653364941),(1249,16980476129),(1250,25994340200031293565616132),(1251,125908847075476),(1252,1139537157682937943),(1253,9003051565391419875492),(1254,1103486374928408735),(1255,102266461036706),(1256,101715430023208),(1257,3557064724),(1258,120960574922900),(1259,8264952076524132671509),(1260,9445579743635648561311),(1261,140753663434972),(1262,756671263690883112),(1263,16712114228),(1264,936828446616649777),(1265,1153060608666992819),(1266,139104663568468),(1267,16913473761),(1268,123709958037649),(1269,8855126288044705611828),(1270,262470492037476332793191841836),(1271,1153058410180829368),(1272,1098981675520925843),(1273,8560316192426536075462),(1274,968383332164452484),(1275,140754468741342),(1276,1139548159779504309),(1277,1135023657886973977),(1278,262463237744585285533027155974),(1279,815235655193903188),(1280,1135025313866244228),(1281,120960574849177),(1282,633901773675207330398156898449),(1283,9335178535359059173437),(1284,62129319952446),(1285,1139531666433941652),(1286,139102516822164),(1287,14295867540),(1288,127557107761288),(1289,105015844151461),(1290,77380144830938617753428104),(1291,1108003719927292039),(1292,9445818463006959730857),(1293,15101239429),(1294,1153060607592603709),(1295,8302034752147771941026),(1296,6510305342),(1297,9224385468831423414431),(1298,46733808001044),(1299,8191151594932198842510),(1300,1112493574183149727),(1301,125909182669013),(1302,1153022671489089695),(1303,12147957896),(1304,118209849270407),(1305,1085468676608802952),(1306,9445872508948515823778),(1307,121510330744965),(1308,84122707067025),(1309,70124929098225129814695956),(1310,101165338525829),(1311,1080973324325167240),(1312,1044961022799683748),(1313,53332153090118),(1314,1153060609002799277),(1315,53332488609824),(1316,477438192128532521),(1317,623995533130310267332200071364),(1318,8560320689428623818916),(1319,4026966052),(1320,12685000866),(1321,62129320009769),(1322,139102919516319),(1323,574473397090852727759310225545),(1324,132501822644359),(1325,6912614447),(1326,4161183782),(1327,463926291520200745),(1328,486444291267928132),(1329,9335137996365679403184),(1330,138003139313814),(1331,1112492474403037348),(1332,7584178224),(1333,140754200355045),(1334,9003074083390563582116),(1335,140749300031549),(1336,132506520756388),(1337,633901471333153050184327495884),(1339,53332152991769),(1340,463918595072925721),(1341,9445818436615929086111),(1342,127008962699303),(1343,508960090515308561),(1344,1153024871049322663),(1345,136904567349432),(1346,91811972677640),(1347,140750106255527),(1348,999903583431549078),(1349,436871705521192977),(1350,117658348167263),(1351,81919790981188),(1352,144128933447737351),(1353,126455515504777),(1354,46732801245209),(1355,414377898519330841),(1356,132506252460252),(1357,1153025970024071330),(1358,139100570427539),(1359,8560329696077518348423),(1360,61028734124057),(1361,382835108740366361),(1362,8707709976289488437393),(1363,990895282383364229),(1364,65894242622850079749456006),(1365,9335097462319832473764),(1366,62870636630566821218623528),(1367,5192923331761572848961157552636088),(1368,1121531563521933493),(1369,22542136057863),(1370,3557081110),(1371,8560320698775009263749),(1372,9335137969974447317154),(1373,454892702174330888),(1374,990895282786042003),(1375,936845491127328910),(1376,103364227653772),(1377,125908847075461),(1378,963862685744357416),(1379,9335137986467121537110),(1380,828746454008922135),(1381,1121531562716471480),(1382,139104932765849),(1383,990912327162519700),(1384,77380587521265141942575190),(1385,999886538451083406),(1386,9187586561773334241433),(1387,1108007568553975958),(1388,990900232534524037),(1389,1121523316177797284),(1390,117660563398742),(1391,9445579743635178774673),(1392,1013430876867526815),(1393,73753035317191154129739940),(1394,783720904035393691),(1395,1044949475913932933),(1396,1098996520874180756),(1397,508929300297359377),(1398,454896551270432809),(1399,32038969419713175794016260),(1400,117660429172822),(1401,1153058410315260117),(1402,436895898266763281),(1403,1153060609539350696),(1404,76472675441733133778714769),(1405,846776246755074196),(1406,1108018014988288207),(1407,67077793439838),(1408,131955690741894),(1409,1121523316177813670),(1410,8892375578158698905764),(1411,1108009218089869510),(1412,1040449725516685447),(1413,60480052568102),(1414,14942340134597927993410),(1415,101165741318279),(1416,131957435981998),(1417,8855153311844110745732),(1418,136905574113464),(1419,60480052314153),(1420,62129319755817),(1421,1044962112981942297),(1422,1098998719897550996),(1423,8855265905133464248452),(1424,477415099498610732),(1425,62129655570480),(1426,70126220356796744439488534),(1427,140754468741325),(1428,9445872513900344737901),(1429,9445872469364620648601),(1430,1153045214095081631),(1431,1153054010859249871),(1432,140752589553869),(1433,1548340),(1434,140752589643991),(1435,12349284485),(1436,508960090381033489),(1437,1121531562514907305),(1438,136904701681848),(1439,136905372786872),(1440,623995533130310267331193438404),(1441,132503634845858),(1442,418881500093194260),(1443,16040017982),(1444,1080948033208762500),(1445,9224227824150620029087),(1446,846777897163235461),(1447,76472675441738631538270356),(1448,954843394345042007),(1449,9445872513900143747260),(1450,1080990368634101844),(1451,123709958037712),(1452,9076843046387410083975),(1453,16913170519),(1454,1022420481855627428),(1455,1080994216388567221),(1456,1013430327111630998),(1457,16913187028),(1458,1044962121102721159),(1459,117658348609669),(1460,990895283188695173),(1462,139104932995287),(1463,15089733919008555704326),(1464,8855121781692070961176),(1465,8781650092015765151889),(1466,14610298741271156064322),(1467,60480052568105),(1468,792725353370058887),(1469,508967238280781841),(1470,102266460979345),(1471,9334710100518767632471),(1472,1121522215592526022),(1473,1108009217821393103),(1474,7584178256),(1475,8855446084306689687696),(1476,8486457083210240434198),(1477,9261364533069014925476),(1478,140752589611215),(1479,125355601207437),(1480,1153058409375523029),(1481,53332421550148),(1482,76473561187200292902682783),(1483,981896880765149317),(1486,16980517089),(1487,32039670540121858879045636),(1488,140754200355029),(1489,56826302738913760392159300),(1491,633901773785977887723682726069),(1492,9076766467046702309459),(1493,382843355748802585),(1494,1112516666678870180),(1495,7010609527006506008721),(1496,1044948926157881479),(1497,1031448573777354916),(1498,968387732626989206),(1499,103366442483775),(1500,70126220933327874010955926),(1502,7382769755),(1503,486445391383273513),(1504,62129319952422),(1505,1080983771162443888),(1506,123314603042287727034376258),(1507,7859209291242790887558),(1508,118211795656837),(1509,1010193228270035548701096288322),(1510,4501496501875354517541),(1511,1139543211171397791),(1513,508967237811183693),(1514,1139534415212953804),(1515,114361021636741),(1516,1126003273486475423),(1517,123314603001751481291939888),(1518,7932901679850289528979),(1519,127008492937366),(1520,118209647992979),(1521,1108003719927685279),(1522,53332421550112),(1524,25389877416324768745963524),(1525,139104396026076),(1526,59380405968901),(1527,32946918338680239438708780),(1528,8560316187477793636484),(1529,74357498236005667501834374),(1530,10268885125),(1531,127008023158934),(1532,9150553421901131186296),(1535,70126147096801536703266948),(1536,8560316187478465282246),(1537,9445579744736166822033),(1538,4160954387),(1539,8187682863),(1540,118203875909655),(1541,9150589481488032718968),(1542,62129320009798),(1543,1098999269653364917),(1544,1013432526067851350),(1546,9003096605238199337156),(1547,1026918033095172228),(1548,67076719501374),(1549,32039965719555534293139522),(1550,32040039520042628013457474),(1551,118211392823431),(1552,6912761897),(1553,7933032305682778628231),(1555,401455),(1556,66498963705999737104801932),(1557,936857587298787463),(1558,8302039254093500825732),(1559,932341889620869256),(1560,1121523315976626344),(1562,792728651904958600),(1563,6308634671),(1564,9187550532977523703905),(1565,76473450488747290592059524),(1567,633901773896676297839133237289),(1568,809646941758216480777805856834),(1569,77380587606848379209236642),(1570,8523395679379461947524),(1571,1026940575633997924),(1572,61029271093286),(1574,1026907584043212841),(1575,3763559177233161723908),(1576,16107003952),(1577,125908376780947),(1581,132502493905049),(1582,15089819494548301324294),(1583,508929300431577105),(1584,6493970066010503446663),(1586,139102651064468),(1587,127008492937426),(1588,125908847075538),(1589,3099395315889445421062),(1591,1085495068646211720),(1592,382828510462550021),(1593,59380540940324),(1594,262473817100029646078455365636),(1596,1121531012893565096),(1597,131957436063918),(1599,59380540940356),(1600,55531578957860),(1601,17614157431096058850378155918396276740),(1602,16980385997),(1604,1643868844672458756),(1607,17614360195764927892965315670062546948),(1608,454914145603756037),(1609,981886983952621719),(1611,16712081592),(1612,981902380739707084),(1613,140752589545631),(1614,67102983763327300746215558),(1615,1035950524204638342),(1616,67077793103919),(1618,101167217713285),(1619,1044962113653235737),(1620,508963388110741521),(1621,262473817100029646079260827668),(1622,123709823770783),(1623,9187550532977523359841),(1626,74357461319984126634999870),(1627,1085476375002161288),(1628,7010550965365929853073),(1629,139104933036216),(1630,508966138030718993),(1632,56628405936150),(1633,574473093789347045242962256038),(1635,101165338624135),(1636,123709689569415),(1638,6936804530814794875039),(1639,18777576767992760172867338799126511682),(1640,999919526551478414),(1642,97314363261008),(1643,756688860038086696),(1644,968375085223182468),(1645,9445818437715709206681),(1646,1108003720128938134),(1647,815243901531111464),(1648,7933032301282249097366),(1649,62128715882575),(1650,1153022671489188002),(1652,1098999269787607236),(1653,10625833546546344632344),(1654,1099004217925476562),(1656,463926290513526825),(1659,52232909922324),(1660,120958427021465),(1661,125908376821907),(1662,15053034108739421585474),(1663,1116968032187777040),(1665,1153054008107352223),(1666,1098999269653364869),(1667,1121517267790217349),(1668,117110606307481),(1669,1139533859148005463),(1670,11342651540),(1672,14765695109),(1673,436862909092601864),(1674,1008928926910234782),(1675,1139544861982810300),(1676,127558852304982),(1677,1071984270166999255),(1678,1031445275242807444),(1679,936857587298803845),(1680,84122707066889),(1681,279807395833728110513388732462),(1682,1135039063399170237),(1683,140754468831445),(1684,74357498236005668642685062),(1689,77380587539285588571758798),(1690,92919001432212),(1691,125908377288852),(1694,76473450466227646140825776),(1695,55528894308372),(1696,1121499673456427156),(1697,140754200461543),(1698,8560081976655523029127),(1699,136904768757913),(1700,3726688205987186515988),(1703,139104933036185),(1704,139104932782233),(1707,7564047865917767483525),(1708,74357129229057803179778183),(1710,9335137996365948010660),(1712,139102651064525),(1713,140754200354951),(1714,508960090515251217),(1715,8254898198),(1716,1139544861244326050),(1720,123314344747336099095494722),(1721,8302030248547540205592),(1722,1085495067438252168),(1724,1085480221950484616),(1726,1116994422614433833),(1727,1139544860439232708),(1729,9335178535360133562461),(1733,959381083127947397),(1734,51682885287958),(1735,981901280825409620),(1736,140754468642997),(1737,84122639843412),(1738,131957436039345),(1740,604186074354943536044875022504),(1741,8855504633851362640020),(1742,77380587588826833874288788),(1743,32039854985043497655459884),(1744,117110337642646),(1745,56631627259945),(1746,1085498917272559790),(1747,981897982155882520),(1749,51682885484569),(1750,76473413523137769741950997),(1752,508967237542346769),(1753,1099002018432434381),(1754,50583239565331),(1755,88255274563517779733061636),(1758,65894242622850078675615876),(1759,454892702778163205),(1762,70126220951342272520454278),(1765,2150190453584585906418744278794244),(1766,9335097462319832539309),(1767,140750240579633),(1768,140754468692149),(1769,131957302001805),(1770,125908511531156),(1772,224854221996076),(1774,4094124070),(1776,47830433693704),(1778,16175079637),(1779,477415099498610725),(1781,968375087102369939),(1782,51682885287961),(1783,12148088985),(1785,477416199211565093),(1787,1153054010859307213),(1788,53332421533776),(1789,62127776063527),(1790,10847144907794660253719),(1791,279807698028289527123580387394),(1792,14757823148216879308818),(1794,7382482966),(1795,846767449990922373),(1798,53332622811168),(1799,1116976830227726456),(1800,252559716987521837668862312452),(1801,77380587498685011130130452),(1803,596758434119235748101247860910),(1806,19948751844240868136501252),(1807,60478978646078),(1808,1008926177124515936),(1809,140754200477925),(1810,1139532215585275928),(1811,4949373464363045048728027246149656),(1813,132506654990502),(1814,60480052051990),(1815,3557154854),(1816,6912647215),(1817,454892702778335252),(1822,9445872508951536099516),(1823,851279296895164548),(1824,120960574496901),(1825,990909029970133125),(1827,47832916992025),(1828,382835107062530056),(1829,17614360195764928003663795611616092181),(1830,3726656680787848798228),(1831,463918593932075033),(1832,140754200338616),(1833,1153054011261837488),(1834,633900866870027045895014727839),(1835,262463237744553761984097738756),(1836,828746454143238279),(1839,1044961022799421573),(1841,901179),(1842,67077122302031),(1843,463924093771915289),(1847,1013428127954239647),(1848,125908511531101),(1849,382819713698390024),(1851,105009199357977),(1852,508967236401504301),(1853,14647012049694654365700),(1854,1139543209560907938),(1855,130857387729111),(1856,15089733912412425437188),(1857,62129789599789),(1858,74357498236005667501834387),(1861,62128782958640),(1863,5192923329041194570895913798467746),(1864,9445872513900344991932),(1865,9335151509363719110844),(1866,1139548161054703836),(1868,436900846203306001),(1869,76473782543651419266187412),(1873,139103590523025),(1874,73753035317191150639693957),(1875,508967235126427693),(1876,123709689569413),(1878,238718270792957957),(1880,1044962113653235774),(1881,1153060607929049247),(1883,124809201172684),(1884,1153060608063275196),(1886,34155622783851333301616644),(1887,633901773675297423283573186764),(1889,9335047913926496157736),(1890,16980287635),(1892,1139547059461750880),(1893,16980582631),(1894,139103053307988),(1895,1153054008510218415),(1897,72543961702884874863845396),(1900,127008962683044),(1904,9335169515514951745656),(1907,3763527633344072458260),(1910,77380587521267340965773336),(1918,51683154124822),(1919,6107619350),(1922,73752592523240603603116180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693038 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9cc03a8ddd0de9 0x33c427a82250c4e 0xe9610081d7177e 0xf6e35e86b71ca9) (w 0x369237ac3a51299 0xe3434e86a5056a 0x1b4c5b686f4856b 0xe444a1469d8dd6)) (q (w 0x1b4c5c8869d1232 0x1cfc37886b91862 0x234c30e86eb0c36 0xcdc30e814116da) (w 0x191c0e14141867e 0xe461c6899b070e 0xae41ad82b5073d 0x2efc67884f50c6e))) (q (q (w 0x212439f8ba110b2 0x191e30d8c970c3a 0x1b4c375828516c5 0xcdc42b84d30602) (w 0xcfc0df81410c3a 0x1b043618038850b 0x215c14288510da6 0x50430e83370602)) (q (w 0x2142142c33f037e 0x1bac38f469d8c8e 0x1b5443146a589a6 0x186c39f86a50de2) (w 0x6fc0a082850d3a 0x35ca0a0c33f066e 0x149c2db89f308fa 0x210a142c4b10b5a)))) (q (q (q (w 0x1cc43228da71936 0x215c36b8e230d82 0x149c30d8301050a 0xa1639e84b10b5a) (w 0x1b04361803910ad 0x1cfc1808af30c8e 0xe439f82848073 0x31ba01cc855079e)) (q (w 0x12c44ca8c9f00ba 0x311c1d28766850b 0x2e0446f84830fe2 0x2e842a98285080e) (w 0x12c42d685270c36 0x326c43842858e7a 0x149c2b289731b1e 0x1cf439f84b10b5a))) (q (q (w 0x187439f82850286 0x1cfc25885ad0ab2 0x191e2588b30850b 0x326c439469d8e7e) (w 0x149c142869d0196 0x1cf439f84b10b5a 0x177c22b8434850b 0x183c3368b9113e6)) (q (w 0x16b42938285171a 0x186c39f84b10e7a 0xe946188936850b 0x1b4c37889350d72) (w 0x231430d873f0dd6 0x50c66088c4874b 0x24d40868e328bbf 0x24dc5d08a6b122a))))) (q (q (q (q (w 0x1cfc1d289250bbe 0x187414288c505de 0xcdc19f81410072 0xab410b4039837e) (w 0xbcc0a18b888283 0xc04460891305de 0x274c0b18224837f 0xe0409d813f13fa)) (q (w 0x85e1008a5d1982 0x254c4838959119e 0xab60ca8648850b 0x2f7219bc5791445) (w 0x47c0c28ad70d8a 0x2f8c51b433f82aa 0x19244c88d110d6a 0xcfe26380d1067e))) (q (q (w 0x31fa1d2c4bf0d65 0x31d43aa84d519fa 0x1cec4fb44bf9b7e 0x20f4689893c89ab) (w 0x8fc04c84d500da 0x1acc25f89490c32 0x7ec10385dd08da 0x398c4e78565180a)) (q (w 0xd0c06483451bba 0x256432a8e311642 0x73c08682ef120e 0x81e4bc8a9504ea) (w 0x19a41028a5b0549 0x24ba102c383053a 0x36b448f8a0b0112 0x274c54a84bf8202)))) (q (q (q (w 0x25e425f830889ab 0xcfc49744bf85de 0x81c2b28e4716aa 0xd2406483451cc6) (w 0x81443f89591bce 0x12fc26a82ef12a6 0xa92103c28512ca 0x448f4285984e)) (q (w 0x81c4b345dd8112 0x197c43f42078072 0x16b40e284a71786 0x1fec43f45df8aaa) (w 0x177c48f8001125e 0x1cec4b345df8caa 0xa6c6f345df8bbe 0x183e196832b068e))) (q (q (w 0x1ebc5ba89b706b9 0x10fc014860f0a3e 0xc1417784df09ba 0x18c44ba443f84ea) (w 0x12e428a8565136e 0x4e45fb891f087e 0x24bc37683e90c1e 0x256417984d5097e)) (q (w 0x57c1778301120e 0x81c2ef893d12ce 0x233a103c03912ca 0x80c717443f9a6a) (w 0xfa42eb86488407 0x3a4c25644bf8382 0x254c52489490dba 0x29c68688cf097e)))))) (q (q (q (q (q (w 0x69422a845b089e 0x256408083750ac6 0x39943ba444f8602 0x379c1a48ddd1cc6) (w 0x25641a4c275040a 0x116e21b85dd120e 0x233c31b864f1da5 0x299435d83f50e36)) (q (w 0x7041f489b30c92 0x4e45fa845b12a6 0x24bc4ac85630c1e 0x116e1ad885f0bba) (w 0x2624196829b1b95 0x116c48144d585de 0xbbc180844f13a6 0x113e42f85dd125e))) (q (q (w 0x233c28786191759 0xee411885651292 0xd1406484b9076e 0x14ec6f384dd09c2) (w 0x24bc4838349040a 0x183c09c8305039e 0x379a1a4c95905de 0xfd406488cf00ea)) (q (w 0x26cc62286490aca 0x2fd41a489530382 0x256432a860f0272 0xd2642f892f05de) (w 0x2fd40ba80850c91 0x116e0a8887e87eb 0x29540c28ce11785 0x254c118837f10fe)))) (q (q (q (w 0x34d41fa88cf0382 0x274c1a489028a1f 0x24bc22d850f0202 0xd26227885f0bba) (w 0x53427c88850c91 0x297c21f444f82a6 0x37545748949076e 0x10fe2278bf712a6)) (q (w 0x252463f8a071205 0x1b7c1db83c909c6 0x2f0a22dc10112a6 0x116c4cb840908ee) (w 0x2141f5850d14ca 0x113c5fb843f09f2 0xd2448f86df1ac2 0x259c42f85dd125e))) (q (q (w 0xd26103803912ca 0x4e40ba8bf51691 0xce4467820112fe 0xff44a983d7147e) (w 0xfa42bb85490b4a 0x15f443f443f87d6 0x195421f80ed06a6 0x24ec5e1443f927a)) (q (w 0x56c5078cad07ee 0x247c43f81270aaa 0x24f421f892f0002 0x3dc0a7864882b7) (w 0x100c35b81750a6a 0x132432a81271e0a 0x15142d2887f1c82 0xfdc2bc887e87ef))))) (q (q (q (q (w 0x24bc433887e87ef 0xfdc48f843f8002 0x56c21f43f790be 0x32b221fc93d10be) (w 0x116e43f844f8aaa 0x1024273808509f1 0x2f0c25385510786 0xfdc21f891f08b6)) (q (w 0x217c1a4893d02b6 0x15444ea415b840e 0x37ac5188648840f 0x331c3244349994a) (w 0x27ac6f780b107ef 0xd244978001123e 0x2c60018333194a 0x259421fc5dd12cd))) (q (q (w 0x2f8443f445b8072 0x269c017840889c7 0x13cc3f0849d063a 0x192432a80ed1786) (w 0x13e42a48ace89f3 0x15f41b6870706a6 0x116c497887f09c6 0x21fa1a9c15b0006)) (q (w 0x113c5e1445b832a 0x113e43f8001123e 0x36cc2278545181d 0x138e000891f0dce) (w 0x113c2b285510b49 0x12e426484fb1992 0x50c000891f09c6 0xc1a9845b125e)))) (q (q (q (w 0x2c60ad80b110be 0x2c4a1a9c3e7080d 0x2bec0f38d35102e 0x259421f892e889f) (w 0xccc1a4443f8072 0x116e09986868693 0x18ca271c65504ed 0x1c6c41e8453036a)) (q (w 0x2f0c370856301b2 0x15942c185810e8a 0xfac068815714ca 0x217c32a870713b2) (w 0x138c080893d0692 0xc21f836d119e 0x138e01c80b102b6 0x7cc3688a170c91))) (q (q (w 0x1b9441d83150632 0x160406c801289f3 0x2a2c068883d0b06 0x2f8427c81010e0e) (w 0x13c41b684e30046 0xc21f834910be 0x138e058893d02b6 0x261c0cb8d571785)) (q (w 0x254c100832d0272 0x1b4472f88f917c6 0xc7436282ed0d9e 0x65e37283cd03e6) (w 0x2f942ce848d1905 0x6d4545876f0b36 0x3644a9883d0402 0x155c0098e7f086e))))))) (q (q (q (q (q (q (w 0x3442b285830b02 0x233c48389590082 0x1c1c0cb8648891b 0x8c1b68be1091a) (w 0x217c2718331119e 0x24f40ad80030692 0x65e21f84f10162 0x233c0cb845b123d)) (q (w 0xd2442f84e30662 0x24f421f815b0006 0x291c65540b18162 0x4c2c081b282b7) (w 0x37405184a11336 0x2bc06c81ab01ae 0x24b206bc1570102 0x19241e681f3011a))) (q (q (w 0x65e5f0865501ae 0x1932058c0b110fd 0x149c2d6443f85be 0x181468c445b8b56) (w 0xd9e1b38002891b 0x24cc5b1806706d5 0xdae094886280cf 0x32a271c1ed1221)) (q (w 0x21ca27cce2b17ee 0x2d1c350450f8a7a 0x15467068c1a8a8b 0x24922ebc9c91251) (w 0x1e6449345dd9a16 0x186e2208c6a8bbf 0x2afa30ec73f0cf5 0x96463d867b090a)))) (q (q (q (w 0x148629080168c63 0x2502319c6571b31 0x4492464d93ce 0x34444d880ea8cd3) (w 0x19ee63c8b148cdb 0x2262073c15701cd 0xfa444846878ac2 0x1a7658a86b90c12)) (q (w 0x2852011c0230005 0x158c6c746a18962 0x1a4c63d46a58a9e 0xd34158805b081e) (w 0x16121a6c5b51606 0xc722c2c4830b42 0xcb22d0c2fb0242 0x159c77e46938436))) (q (q (w 0x180e39f86028acf 0x33a2369c33b0f95 0x28dc1e846f18db2 0x112420743d1801a) (w 0x214237ac40d0b16 0x4c40754731915a 0x26d2343c6871d8a 0x1cc239ec2190dde)) (q (w 0x1b5c4de473195aa 0x26c13f474f8dd2 0x182c6a389150e9e 0x3514402427f90a2) (w 0x27c44b8820d059a 0x1b6c092836d0636 0x214439e860b04fe 0x182c374873d0e62))))) (q (q (q (q (w 0x134c0db8b6284ff 0x13c31741b784fe 0xc6e177832b0652 0x4e4305c1fb1771) (w 0x36542f68cc28c5f 0x2cf434e45ed9622 0x26d413f84d3167e 0x6de0db82190dde)) (q (w 0x192213fc5ed0bdd 0xcf433d45ed82a6 0x19a448a41b7836e 0x17c4588834c8cf7) (w 0x29ac2fe85b50dd2 0x17b62f68c44869b 0x311234ec1011c65 0x2ed22f6c5ed029a))) (q (q (w 0x6a4500473182a2 0x131c6d0812702f6 0x353c4568b628353 0x6de0db833d0dd2) (w 0x218a39ecd0310e5 0x2c720dbc1b71d96 0x2b8c56d474f8992 0x1dd65ac8b648eb3)) (q (w 0x1672092c1250005 0x3aa40184799983a 0x12746648aa88f5f 0x2d6420647cb894e) (w 0x346de47fb87da 0x16403286f4902f 0x1ba43048ab080cb 0x238236dc0030db6)))) (q (q (q (w 0x20ac2a486f58026 0x5c37a45498ab2 0x17f42da87588deb 0x1d6600988168bfb) (w 0x31c440bcc5d1cf5 0x2812415c0fb1566 0x20ee2b186531336 0x20f62a785630de9)) (q (w 0x15762a5855d0de9 0x17f42268ae703e9 0x9643198d99078a 0x1b6c18086d3069a) (w 0x16d436b86091d96 0xd3617e852084b3 0x96636b860304b1 0x9641ea811f0e9d))) (q (q (w 0x141a290c0170012 0x1bdc1b484eb01ea 0x3d626886090dd2 0x30c4268cecb16c5) (w 0xd3429080f50da6 0x193207ac6e9002e 0x14a4683434d9d96 0x98c17f8b630992)) (q (w 0xec41a68c390c3a 0x1bd42f78c3107da 0xc0430186d30caa 0x18243748ecb0db6) (w 0x2fca07ac0f51a86 0x1b4c23c82ff8eea 0x1ba407a83e50f02 0x358c5f940f58c12)))))) (q (q (q (q (q (w 0x17d4158861d11b6 0x11e43c086090dd2 0x3d436c87811802 0x2d8a1a6c60904b2) (w 0x3d436c834d07d2 0x160444140f59d96 0x142c60084770b96 0x3b2c37484d107d2)) (q (w 0x3d436682590c12 0x162c0fd832c869b 0x182436d82ef0906 0xfa428589b30272) (w 0x38cc43444d18dd2 0x226408088770da6 0x134475b85810a4e 0xbbc37483e90a16))) (q (q (w 0x134635c86cd0db6 0x341429a80f3075d 0x329c0db450789ca 0x24cc765864d0c12) (w 0x3b2c07a834d09a2 0x27ec36d40f584b2 0x23aa1a6cecb036e 0x13461e186f10896)) (q (w 0x210406c855f0cd9 0x24cc0a189471106 0x75c1a686d909a2 0x19340db86db11a6) (w 0x32ba0dbc0391d96 0x1b4c19d86b904fe 0x253401c867f036e 0x1b6c18086e90c9a)))) (q (q (q (w 0x108c12c86091d96 0x129c37a40f581ea 0x96617183a2836f 0x9fe634896f11ed) (w 0x2d8a1a6c67f0071 0xcec2228a830e6a 0xc24307830a888b 0x2844049864889a3)) (q (w 0x14442c086f502aa 0x1aec2798be3142e 0x2d8c44186eb0dee 0x26a439a8c970c42) (w 0xe460683d70676 0x26a439a80f512ae 0x1cd4222894d0676 0x3442222c33b1352))) (q (q (w 0xaac33c450b8ac2 0x15dc3f842ab9212 0x2e342d685a7094e 0x1b7c01d84e88a43) (w 0x21a201dc7030a96 0xcd4001452782a2 0x8cc25187f0866b 0x169a251c8690cbe)) (q (w 0x1d0464d834d0a92 0x1fc42538b308a53 0x1d0464d85290af2 0x14d62138ebe8a53) (w 0x2f62294c52910d1 0x10dc076454986da 0x35942b28b750a1a 0x4ec4c3851f1c3a))))) (q (q (q (q (w 0x25b40b78139027e 0xaac1d945a7821a 0x2f8c5b980b7099e 0x221c3f880ed0b06) (w 0x295406b883b0d0a 0x169c0da882706ea 0x22f408688691b7e 0x231446788871196)) (q (w 0x2bdc00182ef0a52 0x1b543758d511092 0x231c1a688d30e6a 0x152c29a42ab81ea) (w 0x1fc45f188688b4f 0x23042638d610b4e 0x1b54375834d0556 0x1bac71188d30e6a))) (q (q (w 0x14d2155c8d30e6a 0x172e36a89970792 0x172c3f883c30e39 0x1f7c39a834d0aba) (w 0x2bfa2e5c8d30556 0x1b5471188f70dfa 0x233c07a88c90ada 0x33b447b45fd91a6)) (q (w 0x1b542fe86bf0d86 0x23141a6856111a6 0x230c3ef87350a52 0x172c21188d30556) (w 0x14a60a881768557 0x22722e5c4891559 0x128c46045fd8d6e 0x128e3a188c30002)))) (q (q (q (w 0x1d0c2588b2d10d1 0x63413544a38946 0x2ab455f867315a6 0x209c17480b716e6) (w 0x128c4628887036a 0x21a20c6c3e3093e 0x446183e30e62 0x18261f187308c07)) (q (w 0x21a430489dd1185 0x180e15588d10c06 0x234430ec00113b9 0x55440046338556) (w 0x19ce5e480d10a1a 0x179c2fb81050e1d 0x6342cf859b1956 0x231c4648c910b62))) (q (q (w 0x19cc45588c10932 0x221c46588bd06de 0xf8c24f842d0846 0x212431988c30b06) (w 0x128c462845f0c06 0x19fc469854110d2 0x6361a08d02820b 0x221c4698541020a)) (q (w 0x21a433f86030556 0x234c2a0818c820b 0x19fc30182ab110e 0xb4c3dc418d90d2) (w 0x15041758a87070e 0x14dc0c6836d11a6 0x19fc4438869020a 0x63652a87f0820b)))))))) (q (q (q (q (q (q (q (w 0xbae1d08e7d0739 0xa0c6c1930319 0x6344694341937e 0x6363a68869020a) (w 0x260c0cf83710155 0x344283419f884e 0x282c3f887030b02 0x1b7c46184c71ac2)) (q (w 0x221c46989dd1d86 0x21a40c6836d9182 0x41615588d1020a 0x38b2213c19510d1) (w 0x2bfc29984ed0576 0x21a215dc1430cba 0xaac46884d306da 0x230c60f886886db))) (q (q (w 0x134c15588d113ba 0x414467836d0cda 0x234c2b088d30dbe 0xdb61f18c228557) (w 0x1abc3568d491545 0x1f942e04499821a 0xaac46044a38c76 0x166429c8d9e89db)) (q (w 0x1cac39386630d02 0x18ec31c88cb117a 0x1bfc390863e8a0f 0x29c40045338e02) (w 0x10443488e3030a 0x27b43cf845f0ea6 0x684299868d186e 0x7740808107034a)))) (q (q (q (w 0x22f418383090b7a 0x18ec31c867f1196 0xdd438086ff0d56 0x166429b88d30a0e) (w 0x199461b868c814f 0x18ec46580a71642 0x2122053c5070e02 0x21a4080810d0d3e)) (q (w 0x209c3da835d0612 0x1c040538497178a 0x22f428386ab0dfe 0x134c3ef863b1196) (w 0x29c4e188c4814f 0x29e276863711a6 0x55455681890d09 0x221c0d98a270362))) (q (q (w 0x295475187f08313 0x10dc24b8dfe89db 0x295427687f1104e 0x2b1443483e311a6) (w 0x13f446385690ade 0x4144678c0d0cba 0x13b61eb88bd1192 0x13b415583e90fbd)) (q (w 0x2f1424b875e89db 0x14ce43388688a0f 0xa099c1330005 0x3b45da4541908e) (w 0x16f644389870fe2 0x2e2a17dc2fb0005 0x301c34645e78d6e 0x22448d46038cca))))) (q (q (q (q (w 0xcc41bc463392c2 0x177444b814510e2 0x29120a2c08909e2 0x1a442f843798e72) (w 0x28a45a587150d9e 0x273466d82d30e0a 0xdfc428839f00fa 0x18144388eb1194e)) (q (w 0x1ce40008089112e 0x1dbc08945f186ea 0x18740018201048e 0x26dc42888a90666) (w 0x21c468184c10866 0x15b444b891b11da 0x44e000873906ea 0x13c408985f10bad))) (q (q (w 0x44c2ad85dc8227 0x804035411389e2 0x13045ce85dc80d7 0x1c8c15d424789e2) (w 0x247c5aa8e051376 0x448c8143048e 0x26b40ec82b2848f 0xaee35782f503b3)) (q (w 0x1de470285730ae2 0x7f40a18dab0656 0x15cc0cd443383fe 0xae41658ebd0337) (w 0x10cc1bf8381073e 0xb2e0ff81fd0286 0xe040cdcdcf0335 0xb2c11b84ff06fe)))) (q (q (q (w 0x66a165c14303fa 0x363417a837f0706 0x1cec165832d065e 0xe0c0ec419b8286) (w 0x26dc02986ad19c6 0x36ac6c6825f1376 0xb2e2b384ff09f6 0x245c0cd867b0ada)) (q (w 0x40a188ed09e2 0x1a2c3828b288337 0x1843e0865b04d6 0xae424e857f07ca) (w 0x1cec759839f1b1e 0x21346e6837f0bba 0x17fc2da8b1b194e 0x21c444b88c10336))) (q (q (w 0x13c4000836f0f4e 0x1860af824700c6 0x43068ca70289 0x17c41bd85dc828b) (w 0x91c0a28061123e 0x276a030c00109e2 0x1ce427885dd0226 0x51619980028227)) (q (w 0x21c448b8a7b1b46 0xdd42f888ab1232 0x214444b87390226 0x44e00088c100c2) (w 0x44c39c8b2b10e1 0x40308851112e 0x66e04480608227 0xb7455f81a712f5)))))) (q (q (q (q (q (w 0x342400142479336 0xcce0a98bf685bb 0xdbe11f83130485 0xa1bbc3770005) (w 0x78c00141ed83da 0xdee4be800283c7 0xa18bc3170005 0x4b400143198632)) (q (w 0xc7618e8002825b 0xa18ac3150005 0xc0409b43e5931a 0x4be0978002826f) (w 0xa08ec11d0005 0x48400141198232 0x4d609a80028243 0xa189c3130005))) (q (q (w 0x1b9c00144338dc2 0x159e37280028983 0xa198c3310005 0xc3c00141e783ce) (w 0xbe617c8002861f 0xa0f4c1e90005 0x7cc00141ef83de 0x7d618081f483e7)) (q (w 0xa0fcc30103f1 0x2d340014571945e 0x18765ae80028be3 0xa31fcbe10005) (w 0x2e9c001426784ce 0x19e65d180028ce7 0xa0aec15d0005 0x264c001467b8f4e)))) (q (q (q (w 0x1a7e65280028d23 0xa369ccdf0005 0x3f400146d79a82 0x1b6e4fc800281fb) (w 0xa127c24f0005 0xc0447f46e193fe 0x1b9e67c80028dcb 0xa374c30117fd)) (q (w 0x3744001470f9792 0x1d7e6f580028e63 0xa3bccd910005 0x389c0014781978e) (w 0x1ee653380028f4f 0x275a259c4b30005 0x10ec00147c18602 0xd561aa80028877))) (q (q (w 0xa13bc2770005 0x1db400145db8bb6 0x1e2618087888edb 0xa3f2cdcd0005) (w 0x397c001483b953a 0x219e4518002908f 0xbca442caf70005 0x2e5400142f38602)) (q (w 0x227645b80029123 0xa1e9c3d30005 0xc04031456b8ad6 0x4f609e800280c7) (w 0xa451cafb0005 0xc043df48139026 0x22a65af80028f7f 0xa456c3011c7d))))) (q (q (q (q (w 0x14ac00148b7960a 0x222e44580028a57 0xa384c7090005 0x16cc00145f38be6) (w 0x12b618084ac8b67 0xa383c7070005 0x11ac001484f909e 0x4a6094800288d7)) (q (w 0xa180c30114ad 0x113c00148db9222 0xd261a48002889f 0xa1b5c36b0005) (w 0x2b1c00148df946a 0x147628e800291c3 0xa033c0670005 0x145c0014197832e))) (q (q (w 0x16862d080028a2f 0xa271c4e30005 0x2ae400145c38b86 0x2286450800291c7) (w 0xa2bdc57b0005 0x152400148eb981e 0xe1b780028a93 0xdbe1de8a251b7d)) (q (w 0xef626f86b11545 0x1ac649080f51231 0x1d0c4ed8325081d 0x4fc48e43258962) (w 0x23e62da88f891ef 0x272c2da85ff0f12 0x127460885a88f13 0x16a456888728b53)))) (q (q (q (w 0x16a65b1873b0ab6 0x15fc2bc86470195 0x23563a1887311aa 0xe841d18add15e1) (w 0x15342af86f48743 0xcb403a8e5691ff 0x2bac418490785de 0x4ec09f89fd140a)) (q (w 0x2974196837f0702 0xbbc478889b1256 0x2232484c92f06ea 0x434489856109de) (w 0x121c39a83350202 0x1b9448449118dde 0x249c37784870e6a 0xcd417789111c66))) (q (q (w 0x24a419d88c30402 0x158448946e581ea 0x1b963728335152a 0x1b94484c38113f9) (w 0x2974196813b027e 0xcd417788f11256 0x24a419d88c30402 0x3ab2372c93301ea)) (q (w 0xe0448348f18212 0x241e0ea81d114ba 0x226c497873f0e79 0x3944493473d8dca) (w 0x18542b18aae9223 0x1cd41ba86f90e2e 0x1afc35a86e51266 0x35a239ec73d0cfe))))))) (q (q (q (q (q (q (w 0x1bbc243889b0dca 0x226c0388872923b 0x1ac4000892880e3 0x2046c5890c925b) (w 0x6de24e81b69277 0x17ca156c63f0559 0x16d42ff840707da 0x1b3469b49498a56)) (q (w 0x104402e87810be6 0x29b22f9c52b080e 0x4d401f84eb0fd2 0x1e06295890d03e6) (w 0x12ee24484970975 0x12fe1f48d1f097d 0x1b3409588ad0ba9 0x1092095c4e509ce))) (q (q (w 0x6da3f4cd11023e 0x1bd2456ce43160e 0x2a6245dc8bb0cfe 0xcfc43c49538aee) (w 0x254e1a8857712a6 0x3c440e819510f1 0xf8c72186b509d2 0x144c24e83ef1706)) (q (w 0x2b8443c43ef898e 0x254c45d449d894e 0x127624e83ef87de 0x3c420480590c91) (w 0x9945fb83e9115a 0x81c6d986b5093a 0x131c1f784a70786 0xfac6158cdc80b3)))) (q (q (q (w 0x344408f8c2c81e3 0x36cc35a80f1040e 0x99625383c3098e 0x390408d80bf0849) (w 0x56456b411b82be 0x46c737811f04ca 0x131c6d986b501e2 0x16410384a70786)) (q (w 0x14c421a851081e3 0x46e5c1838502b2 0xfac2898b610025 0x9d443d8b2082b3) (w 0x240c10289d3068e 0x56409c810105de 0x1642a0819501e2 0x12c4737886e80b3))) (q (q (w 0x47c68880590c92 0x62c2bb801680b3 0x39bc153811a82b3 0x1adc5c181590962) (w 0x131c27486b5070a 0x16427383cb01e2 0x139c1e581590c92 0x1ad41c28b830d6e)) (q (w 0x3c4263805909d2 0x1d0c1728a1880b3 0x1662aa805881e3 0x46e25887431659) (w 0x13fa0acc605194d 0x248a0c5cd8d164a 0x2d8a132c91300c2 0x6dc2d68ae10e76))))) (q (q (q (q (w 0x1cec64d42a791fa 0x15e41ab43479246 0x248c1a3886b054e 0x9be139826e854f) (w 0x10cc44b889110e1 0x245408d8870868f 0x22ac08982650046 0x237a089c375112e)) (q (w 0x23040898851028a 0x44e44b8739068e 0x2c3c58f86e102ed 0x9960a288710d3e) (w 0x39fa1a3c3751155 0x257c61a43578aae 0x30521c2c25d107e 0x5d21f7c3c50c8a))) (q (q (w 0x214a21ac08502a6 0x174224ec6e5067a 0x1042253c61903d2 0x29ea289c6110ed6) (w 0xbae39c82eb06e6 0x24cc39a8b2b10e5 0x93a1b9c9311136 0xe82127c931024a)) (q (w 0x24421d0c931093a 0x24a4461849d19e2 0xae41b9893101ea 0x1cd449943738742) (w 0x24ca1b9c93106e6 0x2972127c373049e 0x195a14fc29f0546 0x263c0b942a38e22)))) (q (q (q (w 0x228c0f9881b010a 0x4941bd8b3305f6 0x40c30d43738ace 0x2a8c2e089d30bd6) (w 0x34da1d0c2ef0b62 0xa3c01f4541824e 0x255201fc1f10baa 0xadc57241f19632)) (q (w 0x266c0bd81b1072e 0xa3e263817516ce 0x16ac4948a43126d 0x131c25c8ab50402) (w 0x15dc09c81748aef 0x85414783d70556 0xec437186cd007e 0x11f424083e71052))) (q (q (w 0x10442ff840908fe 0xf2467d8677111e 0xa8c18e42158b46 0xfc10a81f307a6) (w 0xf9c41483b1138e 0x1b3436886e30846 0x19dc20886110812 0xfe1e48cfb0b46)) (q (w 0x132401f855f0eb1 0xfe1e48a0319f6 0x250210ac4750019 0x14dc244893304aa) (w 0x33ec26485a30f96 0xf2450184c7007e 0x113423a875884ab 0x1b8c30c89af081a)))))) (q (q (q (q (q (w 0x19dc26486cd0792 0xa3e01f8cfb0b46 0x1034374884d0429 0x4ac33e42158d9a) (w 0x1b8c3ac855d089a 0x1c6a151c4c90d92 0x1b242b086e30256 0x24bc22188308257)) (q (w 0x20fa1e9c0891186 0xf4c46889650886 0xa8c250812b0c6e 0x95410a86150c22) (w 0x122433b84c70792 0x33ec26485a3007e 0x1504368843b051e 0xb41808d36807f))) (q (q (w 0x4a095c3c90126 0xecc1f780871aea 0x26c436684c90dd2 0x1b8c2d184e51586) (w 0x44210ac6110792 0x1d6437483b3093e 0x18441e485a30996 0x4c24f83528223)) (q (w 0x640da8a3a84ab 0x207c4168407096a 0x34dc080811f0762 0x14dc01f85a30222) (w 0x157c2a682550aaa 0x4461e48611042a 0x1534088812b0a25 0x44630883c9042a)))) (q (q (q (w 0x1d6412a88470855 0x283c69b874f0d9a 0x184437185a30266 0x4461e481110a56) (w 0x20c2095c3d910c5 0x4ac0448853036a 0x132c2648758842b 0x29dc1ff8c4e84ab)) (q (w 0x4242b681431bda 0x1ae0a1806a851f 0x6640f8d130031 0x25a2151c38f0569) (w 0x47c62942b59d92 0x11f449d8408823f 0x128405b80e5144e 0x19b406c82548603))) (q (q (w 0x47c18088ff09ca 0x25941e486e30b46 0x22040da883f0222 0x36601f8861056a) (w 0x1922180ce6712a9 0x4440468081023e 0xfc0b78860811b 0x47e036810101b2)) (q (w 0x15942bf8a7f127d 0x20fc06c811112ca 0x25942b68a7e86a7 0x24c441f80d90222) (w 0xd4c5ab893f1baa 0x23608f8881011a 0x139c69b85611681 0x108c08f808d080a))))) (q (q (q (q (w 0x23608883c90dc6 0x44404688ff138d 0x21343df8a40823f 0xd4e08883c90dc6) (w 0x1014256864f12d1 0x1741e486e306a6 0x60c098890d010e 0x4cc088808d11fe)) (q (w 0x205437a405d823e 0x2341e486e300ba 0x1b34634405d8222 0x44404688ff00ba) (w 0x347422b88a880bb 0x444265888b0242 0x1cb43b68a4a811b 0x1734046890d07da))) (q (q (w 0x1b8c2da85ff108e 0xc04088805d0792 0x1742d1835511a2 0x3752046c03f10c2) (w 0x486498811f8266 0xf9c3c0408d811a 0x102437185530182 0xf240888a2b036e)) (q (w 0xf5c0f840c180ba 0x28ac0db84091292 0xd54468808d127e 0x4444b283c90b46) (w 0x4cc273408d80ba 0x1a448641f18792 0xc742d08003026a 0x115c32b8d250506)))) (q (q (q (w 0x4d45d8890c8007 0x1c44770831d0b42 0x2ecc367800300d3 0x1b8c30c81e9094e) (w 0xe02e81110792 0x1a469281330639 0x17408883c90dc6 0x158432b406988ae)) (q (w 0x115c088806903de 0x1b3c1878a4080d3 0xc061eb8a78826b 0xc0420584890b3d) (w 0x3754498893f0a6e 0x17442da831312aa 0x1b8c09a80690b9a 0x36401f88610792))) (q (q (w 0x2344060808d00ba 0x399c43040698006 0x2344060893f007e 0x1a42ff89550006) (w 0x20fa001c1f10242 0x12844aa88d11952 0x10242ff86190912 0xc4477083e3081a)) (q (w 0x17408889650792 0x19744dd405d92d2 0x15b44dd40698ada 0x30625086f4811b) (w 0x259406cc56d1125 0xbcc4aa8111056a 0xfc43089690006 0xc7202ec05d1262))))))))) (q (q (q (q (q (q (q (q (w 0xc0a090c37703da 0xd6c4bc41358d5e 0x1cec36d88490e2e 0x7b615588c1012e) (w 0x23342488c4107bd 0x3a520f8c65d0d12 0x7b446281f10c6e 0x2bfc27e86fd00a6)) (q (w 0x230c45e88cb1782 0x230400088d30dba 0x63446741ed8556 0x7b615588c103da) (w 0x6920f8c1510b79 0x1f7a15ac0a1025e 0x6dc17f42f38556 0x17fc2da83510036))) (q (q (w 0x3a1200dc3e90dda 0x293425b42ff8dda 0x1a1423c876b005e 0xc061e68031081a) (w 0x20043fd84490ee9 0x17fc2da82ff0602 0x6c1f48e7f0dda 0x7b446482f30037)) (q (w 0xc062f0886885ff 0x17fc17983e905fe 0x7b60f688c90b6a 0xfa42ff85b50601) (w 0x73c1de401b8036 0x4342e685cf076e 0xbfe086831a85e7 0x19743018dfb12c5)))) (q (q (q (w 0xc0e08288ce8603 0xa4e603829312c5 0x203c3e38cfd1161 0x2312187c7970f42) (w 0xb24244849715c2 0xc3c3d28b230d12 0x21a445e8e630f2e 0x13c415588c10cba)) (q (w 0x398c407430f9196 0xc3c20984630d12 0x39e4745430f8cba 0x2b84434431188c6) (w 0x136c1e084dc8627 0x2dd466787bd0d5a 0x231218dc65d0b22 0x1a34244831b0626))) (q (q (w 0x22f4465863d04e6 0x230432e831109e2 0x124418d42738556 0x1a242448313118a) (w 0x22f4465831104e6 0x197415588c109e2 0x148c1c1872884e7 0x118c591843d17de)) (q (w 0x9cc18783010526 0x16dc18188bd0cba 0x6e00d88c903da 0x3b20f6c9a70b9d) (w 0x1d32139c3fb08ba 0x6e15588c10036 0xa4e52e804f1311 0x8627084390041))))) (q (q (q (q (w 0x65a181ca8f0639 0x209c44380d70da6 0x21a40c688cf1672 0xaac460801b0a6e) (w 0x39943e2825a832f 0x77c46487870cba 0x1aa435683b70f12 0x1c340e782750052)) (q (w 0x43454b84dd09c2 0x6c29b85b7032e 0xaac460818d119e 0x20f20cbc6dd1186) (w 0x2124187c8690c12 0x23040c6801b032e 0x446988c30556 0x234a0c6c2ab1182))) (q (q (w 0x231400d81978ab6 0xff4189401b831a 0x335c29381750a66 0x3a520c6c427032e) (w 0x137c1db84bf089a 0xfd435d84b90202 0x5440f889b314ca 0x7041f486ed10d2)) (q (w 0xc4646982ab1182 0x7c44d986771421 0xc44302886902a2 0x221c37683e90382) (w 0x2334053834883e3 0x30345e98ccf0ade 0x232c08288cf0cba 0x231c2d884f1117a)))) (q (q (q (w 0x231400d81f11192 0xc3c469418d831a 0x1e720c6c105031a 0x1d6c2ce868908da) (w 0x2fb429c807b0a0e 0x5a40b7815b008a 0x19741c9415b8492 0x367a187c5b103e3)) (q (w 0x167439783118916 0x9245f288bd1196 0x230400d88c70946 0x367c70243138556) (w 0x22f44658c910a3e 0xaac460801b118e 0x1644613868c8637 0x2dd473189ed0636))) (q (q (w 0x232c25183130ade 0x2f9400d88c7117a 0x212415588c10492 0xc4e08288cf031a) (w 0xbd41948dfd0655 0x20f406a829885eb 0x209c5b985cb0312 0x234c65e868f0c7e)) (q (w 0x9b413781db1336 0xbd44f682b31a46 0x221c2b2872510d2 0x231c278830f09da) (w 0x1e3c332865b0036 0x232c18986630f3a 0x22f408288cf0492 0x35615588c117ca)))))) (q (q (q (q (q (w 0x1a042df84d902b5 0x35453f859b0b3a 0x231c45e88cb0626 0x230408288cf0036) (w 0x3560c688490556 0x1a040ad810b12d5 0x1f4c3578a7f0b3a 0x9245f286a71032)) (q (w 0x1bb432d85f903f6 0x232406a85af09da 0x233c0c68849061e 0x6c46384f1020a) (w 0x232c45e82ab1182 0x196c2fc81fb1892 0xc3c46486ed09da 0x22f42788105119e))) (q (q (w 0x3542d786af1196 0xaac460801b118e 0x122455688268217 0x1a2c34482b9058a) (w 0x18fc6cf83831a46 0x42c39488691cc6 0x35435384991032 0x22f44658be50492)) (q (w 0x414467801b118e 0x63442482ab1182 0x309c31d82c881ab 0x16543d4868d0d12) (w 0x6d445e88cb161a 0x231c08288cf17a6 0x63442480d50036 0x29c31f8aac8217)))) (q (q (q (w 0x1a1434686890572 0x41446788d314aa 0x209c434801b118e 0x42c39386a7036a) (w 0xc440c6884901aa 0x1cbc35386ff0946 0x232c5e9810b0e4e 0x233c00d88c7117a)) (q (w 0x1c142a4410b820a 0x18fc2e58b7d02b7 0x3246f34189910e 0x6240868a970e1a) (w 0x209c465859711a6 0xaac4608869036a 0x19940c6884901aa 0x32608288cf0216))) (q (q (w 0x170434781db0591 0x6c4638499014e 0x200200dc2ab1182 0xdd400d863f056a) (w 0x14dc6b888d30f56 0x22f446580c90b32 0x21a40da882701ae 0x35415588c1110e)) (q (w 0x1994331818d1092 0x6e08288cf0216 0x68c14c80f31559 0x1a143f880a5034a) (w 0x234c1ba8a55107a 0x196c00d856516e6 0x209c43484ed0216 0x212444380d5036a))))) (q (q (q (q (w 0x234a00dc105031a 0x23140cb85210e76 0x43c1b7401b8036 0x32613e822e814f) (w 0xaac460801b0e99 0x35600085a88037 0x169c37a40d789a6 0x154c01f81c510da)) (q (w 0x143a079c73b164e 0x276c2d681b71d66 0x143a082c0f30e76 0x3cc082886b1936) (w 0x143a079c0d70e76 0x35c07986df054e 0x326c59386f481af 0xe433f88431d66))) (q (q (w 0x214c38f808910c2 0x3bb206bc73b01ae 0x35c04b8547171a 0x2e345ea40d78e76) (w 0x16a2079c73b190a 0x41607980d700c2 0xf3c0af8001037d 0x35c0798105100e)) (q (w 0x41440380d7123a 0x201c1e7888501e6 0x35e079873b020a 0x35c2a9873b0389) (w 0x4165158d3281e7 0x1cec2d381b70b59 0x4146f286df0aa6 0x35e06b873b01e6)))) (q (q (q (w 0x17a2079c3390035 0x241c54a41058fc6 0x62629185748217 0x63645a8bcf1101) (w 0x65e5a98c3b0e29 0x6fe19881e70629 0x29720e2c2931c21 0x2142117c38310fa)) (q (w 0x2dc46d8426f8002 0x346a153c85f1042 0x4fc3a342ab8cb6 0x441842b38276) (w 0x43454542c5905e 0x1bca17ac9130046 0x93c42986150e7a 0x127436a87350dde))) (q (q (w 0x300c3828aae861f 0x158c18782f51062 0x1bbc12788530ac2 0xdd439a801b069a) (w 0x226c36a8d69124a 0x226c1ba82a9093a 0x1c424e87350daa 0x263a038c49d0e6a)) (q (w 0x4b40bb817b0b86 0x125c28e8830825b 0x9dc25985370b32 0x5141b9889b024a) (w 0x21cc49988e1125e 0x18ec1af874885eb 0x20c41638cbd1a46 0xee4586851d0f66))))))) (q (q (q (q (q (q (w 0x14dc0ce867902fa 0x12cc5c781cf0802 0x176c48982ed0036 0x1db4092837b04ee) (w 0xbd42b4856f151a 0x10cc1ba88e1125e 0x226c49580fb1266 0x5f60a28373124e)) (q (w 0x5f4492812d0b51 0x91400d412d828a 0x916599831482fb 0x9de21983750631) (w 0x1022176c3d506d9 0xc6217ac453089a 0x6a187c6b90d9e 0xb4c1d141e983d2))) (q (q (w 0x2fc45342d38e86 0x5143af886e817f 0xc4409285288623 0x4b40a28091010a) (w 0x49459988a2825b 0xc4e1bb84e28623 0xc6e425848d0c91 0x237a096c12d0ae1)) (q (w 0xbec13b43298e72 0x236a08cc1450232 0xbe4509433983e6 0xc4421d83a3073a) (w 0x54c4864311828a 0x3bc176414d829a 0x2e1c20442ed8a5a 0x39621a4c50901de)))) (q (q (q (w 0xd4e5a8814f829e 0xc4c09682fb05ba 0x228c0e38145199a 0x4b460b835310ce) (w 0x333216ec8a3028a 0x5140f1844f05ca 0x17321a9c8a3038e 0x33341ce86990d2e)) (q (w 0x7bc28b8649075e 0xc3c16e814f0ace 0x228c0e38353028a 0x53c08c8128829f) (w 0x1d144e68b428233 0x53e0a2839d0866 0x99c5a1800104c9 0x514096889d029e))) (q (q (w 0xce401e899b199a 0xd4c0a281190626 0xc6201ec8a3038e 0x12ca08cc6b70d96) (w 0x6a0a7c19d0322 0x96405541919676 0x67401a8b8f08b2 0xd2c07e825d0dce)) (q (w 0x3f645181450622 0x22840a281bf07ed 0x228c5c7814e833b 0x53c19c83f6829f) (w 0x1b5c45082f9033a 0x3f607e81450e8a 0x3f4000876d10e1 0x2aa07ec12d028a))))) (q (q (q (q (w 0x3dc56086e70ab2 0x331c0bb80950c92 0x6fc45181e3028a 0x3de29e812c812b) (w 0x2e3a04ac09501f9 0x19240ae8ac10876 0x15c46638177005e 0x4b42788145012a)) (q (w 0x204c07b40959146 0x8ac32440f7828a 0x2560a28095198e 0x51404a85f102f5) (w 0x1a440898806812b 0xe245408c5b032e 0x9dc1cd86d105f2 0x4219873911c6))) (q (q (w 0x13c41c5803d0252 0x71c0a28119025a 0x3da01ec0951146 0x1d0c2b5834b05f2) (w 0x228c0e38095007a 0xf60928b33028a 0x6a041c0830035 0x2a0c222894d1a7e)) (q (w 0x1bbc000824f09a6 0xf444185290202 0x41278d51067a 0xcf40d440958dde) (w 0x354404a89230db2 0xdfc15c899c81ef 0x6c1188cf109ea 0x2c7c4cf40fd807a)))) (q (q (q (w 0x26c36187ff1106 0xfc4a680fd1372 0x1b6407a89570e7e 0x44e07b8b63067a) (w 0xfc4d480fd1299 0x44c19e80f512ae 0x2b3407ec0f716c6 0x6c35f8c3e8227)) (q (w 0x39442228d4f122e 0x3dc243833d007a 0x3f437786b10e6a 0x6a04ac0950226) (w 0x28cc00d40f78482 0x13c40e0831a81fb 0xebc1d88cb68227 0xd1420a41198c92))) (q (q (w 0x160c2c08e20824b 0x358401d80ec8253 0x383a01dc3eb098e 0x3282096c0951462) (w 0x4740d041458706 0x179c38d414f830a 0x5de2b086a482bb 0x37120cbc09b0231)) (q (w 0xd6c1ca419d8c0a 0x4e4527851114ca 0x8045df8ab50c6e 0xed4324819d0ece) (w 0xecc1d88b7f1036 0x75c21284310856 0x1a720cec01b1006 0x67401e41a985de)))))) (q (q (q (q (q (w 0x1ce43248b6d121a 0x1b7423d419d8c92 0x11040868c6a837f 0x297c4e9813b027e) (w 0x8c0eb8bbf1982 0x90606b882c8457 0x207c278881d0456 0x34a2115c01b1006)) (q (w 0xed411586050dda 0x7b40df422b8c92 0x8ac36e86430c22 0x8a0f6c3b50c92) (w 0x7b4404422b94be 0x192424680bf02be 0x3c212cc3af09e2 0x192402c83d508a6))) (q (q (w 0x7440440f184b2 0x1922078c3af01e2 0x3c440d8b511bca 0x966075803881e3) (w 0x97600d81c9116d 0x2eac09b835b0349 0x8ac00d861f04ba 0x123405f881d02be)) (q (w 0xebc4d383b70c92 0xf5422a84511006 0x2d4440280f1105a 0x996172864884bb) (w 0x1924132861f0385 0x207463f863704c2 0x1ce440183b7075e 0x6c1d788b90c92)))) (q (q (q (w 0x200c1db881d0456 0x192424680f1105a 0x123405f40f1875e 0xebc32480f1017f) (w 0x2434044880881e3 0x97407880eb0072 0x3ac00e88b881d7 0x26400c40eb875e)) (q (w 0x3ac766871c81e3 0x202444b86490e72 0x19240af80be8457 0x72c69f8022817f) (w 0x8fc03680f084bb 0x97400d82e50c3e 0x405f881f0396 0x7240e386490456))) (q (q (w 0x20b407582af1006 0x35fa05fc80901ae 0x1b7c05f83b301d6 0x65c0ce40f19012) (w 0x109421880f11932 0x20240df80bf0856 0x65e32483b501d6 0x26425880191059)) (q (w 0xec408c840700da 0x207c402810d01d6 0x3c464c81ed0c3e 0x2fc21584250862) (w 0x6632481971012 0x141208cc61f0035 0x4319419d8002 0x6de25881b6838f))))) (q (q (q (q (w 0xd9205fc015017d 0x175c49641c985fa 0x4a62be81288397 0xf4200ec01d1155) (w 0x130447541318262 0x8ae1be849a83db 0x34f212ec6550bd9 0xeac05e426180b2)) (q (w 0x9961d383a8817b 0x3fa133c3f904e5 0x3ec4e240ff83aa 0x9de16b801a84e7) (w 0x6a157c2d90035 0x78c00d42d785b6 0xb36166801a83c7 0x6a16cc2e30035))) (q (q (w 0x185c00d42db85ca 0xb8e310801a85bb 0x6a172c6130035 0x186400d42fd8c02) (w 0xc46303801a861f 0x6a189c60d0035 0xcc400d431b8676 0xb9e173801a8663)) (q (w 0x6a167c2cf0035 0x26c00d40998132 0x23e047801a8137 0x6a045c08b0035) (w 0x21c00d407f80fe 0x79e0f3801a810f 0x6a105c20b0035 0x83c00d420d841a)))) (q (q (q (w 0x7960f2801a841f 0x6a0f5c1eb0035 0x8d400d40938126 0x8f611e801a846b) (w 0x6a11dc23b0035 0x8fc00d42438486 0x84e10c82128037 0x7d20fbc21903ed)) (q (w 0x86431141f58432 0x8fe1a485868433 0x1ce419882db1459 0x8c05f864910de) (w 0x202407888050002 0x90400c8197103e 0x3ac1da81bf1012 0xf6a00cc8090c92))) (q (q (w 0xa240fa40bf9336 0x1032075c5d30b9a 0x96448640f18136 0x6fe18d86f6832f) (w 0x2d8a033c33100cd 0x24cc4a084f11bca 0x5ac00f830a8483 0x4bc09042598212)) (q (w 0x3a42090c6cb0d6e 0xe6a19cc70306ea 0x544286433b8662 0x3d404a8858867b) (w 0xb5c167826a868b 0x244c2be8870859f 0x37c02b80da8693 0xa1c01a81f480af)))))))) (q (q (q (q (q (q (w 0x91201ac5d508ba 0x22442840db8266 0x2240e5424590c6 0x77a143c4f100c6) (w 0xc400c41df804a 0x16d42ab84790eea 0xfa43768e7f0bfe 0xfb4107858a8063)) (q (w 0x16d40f58ab68697 0xb8c0df41eb85fa 0x5e604d8178837f 0x1e8c0fa42fd81e6) (w 0xf1430884a886a7 0xd960e0803086ab 0x3aa1b7c9df037d 0xb5c0be43738d9a))) (q (q (w 0x61c05d819685af 0x2ee0d781b3030a 0x65e27885dd1281 0x274a1bbc095127e) (w 0x2b2a013c029004e 0x1fc630402985c6 0xdcc1b4437b8146 0xda636c86150792)) (q (w 0x16c13581e302f9 0x3a3c00e405b8416 0xdce4bb85fb0c86 0x9ee188820d04f5) (w 0x621c4ce3d1ab9 0x3600680170026 0x32009c05b0479 0x3200bc65f0afe)))) (q (q (q (w 0x16e5978b350c8e 0x29cc00b84830b19 0x5e11985ab08b6 0x79405182af0521) (w 0x19440f285ce8467 0x23c00c41e58dba 0xa240be42918106 0xddc49242838506)) (q (w 0xe2e13885c88513 0x1bd21c7c51b0c69 0x15c06e80a50166 0x2ce05b800c80af) (w 0xb5a119c6510465 0xfac6ac42d783c6 0xc5c18a86d10e0e 0xedc36783028727))) (q (q (w 0xc0e2b385d10b9e 0x5400580110031 0x2f5c02b80188017 0x12ac060401185b2) (w 0xb641cc40118022 0x3cc3508324802b 0x44a060c1190136 0xc4c04d80f1079a)) (q (w 0x3c6405820f07d2 0x44e0bd814b0521 0x52e05182af01bd 0x83c55a8d931591) (w 0x8744e942af83f6 0xe5641e871a864b 0xe6e2da85ff1099 0x2fbc3208c891725))))) (q (q (q (q (w 0x1a34345848b04fa 0x19244fa8d5884fb 0x4bc5b4831c8747 0xe8e00583a2874f) (w 0x2a921d4c707109d 0x7be1ba81ef0ca2 0xe921d4cb330751 0xedc25f43a585ee)) (q (w 0x58c3c381e08757 0xcb20f0c76f0566 0x9ca071c2f701c6 0x215a0b1c04502c6) (w 0x55c1f84273807a 0xcb63cc859e85ef 0x100a1d7c51f1569 0x101c032844b0fd2))) (q (q (w 0xf0c1f48bf7081a 0x379c48140658016 0x2cc06e43b193a6 0xdd43ab40b39af2) (w 0xb9c05943b38e72 0x2c07982ea876b 0xf06252800c877b 0x2ce1738d790166)) (q (w 0x1cba173c8a50d19 0xb9a1e1c383053e 0x1d2a173c37f0e4a 0xbfc3b884e1004e) (w 0xbbc07d82930292 0x8ac4cd41499b6a 0xbac1d980b3046a 0x2ce00582d914aa)))) (q (q (q (w 0x10a2092c1251641 0x37cc185422b973e 0x1aec38d42358612 0x33fc1da883e8617) (w 0x36fc28f43b3904a 0xed608682ef12da 0x22021e7c0ed02c9 0xb7437943d182a2)) (q (w 0x17ec32182f285bb 0x1bac71142f38b6a 0x8ce1be823287a7 0xdf604d8b3719b1) (w 0x133429886bf066d 0x15f40a885a5036e 0xde44cd88be87af 0x384c4a143d98016))) (q (q (w 0x171c01c853715fe 0x223418d8b910dfa 0x40465d87351a4e 0x6e437888990aca) (w 0x2c37580f50a6e 0xf4e39a83d28373 0x13d216ec31b05b9 0x245c1f1cbbf143a)) (q (w 0x34fc41a43e78d62 0x34329899b140a 0x1b2431b8be30c4a 0x4341ba87170e32) (w 0x2c37587350daa 0x374c6148d9c87db 0x14d401c83ed0e32 0xdd436a87170e0a)))))) (q (q (q (q (q (w 0x1cd429b83e70e6a 0xfb618d89ee87cf 0x1cd436a83d307ce 0x2c8a1f3c34d0372) (w 0xb741188d9f0586 0x3ec327800d08be 0xce442d80f510b2 0xdd438c86370daa)) (q (w 0x2efc42c42dd8e6a 0xfb41f8c85701ea 0xdd438c863705ba 0x214442f85390a76) (w 0x1b54375853707ce 0xb761a681b90e6a 0x1f041e98d3f1269 0xdd415443d3922a))) (q (q (w 0xb741e9831b0016 0x14dc36a81b90e6a 0xbbc719894c8373 0x14dc44c81011ce2) (w 0x1bac36c81bf0372 0x25840868234837f 0xbbc11883831246 0x502154c0f512ae)) (q (w 0x5411e817d00fe 0x25e454a835b039e 0x4ac53f407f85b2 0x248c171807f1082) (w 0x259c431831b01ea 0x6441da894c8283 0x248c4b0853b16ea 0xc6c07d81410b26)))) (q (q (q (w 0x50637588630552 0x19320c8c2bf0d19 0xd340dc81bf0282 0x6e617186f88283) (w 0x22020dfc387073d 0x1b7c263866d142e 0x6344b2888d0d7e 0x302c05d418d8a6e)) (q (w 0x204215fc99b0553 0xb76580801915b2 0xb740038d61079d 0x1b7c29b8a5501f2) (w 0x1ce4440800b06ea 0x724135418d831a 0x5040c642dd816a 0x36dc00f816e831b))) (q (q (w 0x7e3c6810d152a 0x14ec485895d161a 0x1f4400f43cf8b6e 0x242c4ae859d0916) (w 0xf3a00fc5b712ca 0x55415443cf8b26 0x447518b971336 0x20fc67f823305b2)) (q (w 0x29541e7801f036a 0x14ec29c88611102 0x50449f818d1242 0xed45ba401f8016) (w 0x14ec485895d0b26 0x52c16e42339296 0x33fc16c80e50976 0x2c2448497107e))))) (q (q (q (q (w 0x29405182be81cb 0x240aa81850346 0x6d441f8cff0022 0x295411980e50b3a) (w 0x25941ba85371102 0x7c490800b127e 0x260a0818d10c2 0x15bc5ba882b1ae1)) (q (w 0x4da00fc53b0b26 0x72414c8af90142 0xdd45d7839904c6 0xb41c240a58016) (w 0x68c0c281a7026e 0xe1c4cd8af90146 0x7c6b2883f014a 0x257429b8d7d1102))) (q (q (w 0x24841ba88611216 0x6344b280090016 0xf62004c141127e 0x2c1bc8375017e) (w 0xb639c8881003f 0x260a085370012 0x25a205fc37112b5 0x25a2004c1410012)) (q (w 0x506004813781ae 0x1d040a5c31b0371 0x16b459a81b6831b 0x2429b81410e82) (w 0x14a40418e0e8013 0x2684041c881078e 0xfc4a541418012 0x13a408082ef1c66)))) (q (q (q (w 0x14dc49089e5098e 0xd20d1c9690012 0x1b1c53280eb07f6 0x23bc1e2864f0e36) (w 0xdd429b802b0c12 0x295400481510dba 0xd6440814112d2 0x75c69f84d90bd5)) (q (w 0xbd4532830a81d7 0x7041f489b30cee 0x544015825d1816 0x2c00483750a6e) (w 0x5c4176825c8057 0x1bb409681231c1e 0x1c14649412d87d2 0x366c1fa871b1a2e))) (q (q (w 0x7041ba812d0342 0x69401b823e825b 0x5347078aa70122 0x1aec27985111612) (w 0x1bb401583e9025a 0xd44a580eb12aa 0x5040d184d306ea 0xb44b480090a6e)) (w 0x15c53712d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(1,1117018615964434484),(2,1805979735667294212),(4,968357490822193205),(5,163),(6,14631420108),(8,8855419020373432270888),(9,4705979597358883394684320961953832),(10,855787295642624040),(11,5192920853160968408165078957465808),(12,9798992004),(13,8560081975006121230376),(14,139104396026044),(15,1153060609002799263),(16,262471096758663081733174534164),(17,8412152194057900466201),(19,4630945797),(20,1121531561441165352),(21,9150593985082022404149),(24,1080990919531618450),(25,8117486230121823289488),(28,2039920),(29,9335052418626105172130),(30,1253428),(31,15369674905),(36,262471096758649569837196713990),(43,72543592894139377095082119),(44,15101255893),(45,140753663434967),(46,136354811519096),(48,1139527262078165017),(49,1139537709519003701),(50,8560329701576352112845),(51,1135024761962135592),(52,508963389251969046),(53,56630687637529),(56,139104932773974),(58,3557154857),(60,885524789128048197636),(62,9335137973273452036258),(63,574473698252099176534624239641),(65,9150553435645160652840),(67,9195020328),(68,139102516093015),(69,79723788017704),(70,60479649800214),(71,84121834528808),(73,9195003944),(74,2039961),(75,139103322169497),(76,9731907624),(77,10268778536),(82,5131994387421237215652718891376693),(83,55531041890309),(86,279807698249605407915045617680),(88,1966192),(89,9335137987015400890408),(92,50583642480708),(93,549702807765550168857971294328),(94,262472003489934794403223273493),(95,120957890150545),(96,1153054010858741800),(98,7181320245),(100,55529901105197),(101,981902380337037398),(103,87046828471853901165109272),(104,122060220391559),(106,123709421158485),(107,2072801),(108,508963389251969049),(109,117110337732660),(113,2550308883),(114,626472619145823635631627706408),(115,1040449725516734599),(116,155037179535383),(118,981902929958592674),(119,123160269267102),(120,1040457422433624104),(121,12416393256),(122,2040039),(123,8560118003803140194344),(124,990909028627636371),(125,67),(126,1085468676407230504),(127,262469584605138265085242023954),(130,8191322703126977626135),(133,32039670463546918969851929),(136,16175112405),(137,6789117975588641079336),(138,1139547059999326328),(140,16175145000),(141,132506252402847),(142,10000425012),(143,125908511531060),(144,138000320208948),(146,495454237221044268),(148,1004420928095117408),(149,1134990678645547041),(151,10000310324),(152,119861063303301),(153,14295408692),(154,454900949316952085),(155,16644841592),(158,1139542662422634548),(162,8188207151),(163,47832111587335),(164,3394588265863916724248),(165,17181909032),(167,990895282786033716),(172,1085494510299570201),(173,139100771573812),(174,626471413061293559543624073380),(177,3172943575015552524292),(178,74961333834901890245099640),(187,139103053660244),(188,101165338640424),(190,8560118009300698333224),(193,125908847075475),(196,12913274847133786882126),(197,1044962113451909142),(198,16711950376),(200,508967236401487889),(201,16980517069),(202,123709487833223),(203,123153423269975),(204,262474118076930293647676858374),(205,139096341798937),(206,8120885315),(207,8080633258426521223300),(212,81920394698793),(213,6530877072654057218190),(214,626473226745220430662297157780),(219,15101280465),(222,8412201745201760739369),(223,1153024870512451743),(224,127008022667411),(225,77380144848956866029813934),(226,2068969206397961819525047444979716),(227,8121049175),(228,139100771573907),(229,1139537163924963430),(230,999903583431549070),(236,10323093142498381414015388257716680938910694653958),(239,10773348923201055662101),(240,247607957051745748504121892885),(241,95118829191208),(242,9335097462319832473640),(243,90718635196456),(244,125905154768936),(245,1040457422299242536),(246,120960574963764),(247,9335083922380335226932),(248,2292174759634423112335914890182688),(249,125905155432500),(250,774709854475821097),(251,1026915284114505769),(252,1026915284114505781),(257,3557154823),(258,6912622639),(259,123709353992340),(260,10847144907794660253702),(261,96218475716648),(262,127005338427432),(263,127004801294376),(265,95668719894569),(266,64685390346984377434251297),(267,3911173650675484925977),(268,9150666052579048063017),(271,124801348304932),(272,876638),(275,7181492262),(277,1360489753783627899615129455100681574703742980),(278,6936669407427777249360),(279,8187715631),(280,56629010014249),(282,3910993499543363239956),(283,47833453936665),(284,441404995788070962),(285,6789194543930004275240),(286,8560118009300832780328),(288,138554640089184),(289,8560118009300832550952),(290,684613669652955160),(291,8117504246168929165457),(292,508960089911697440),(295,117658012811350),(298,117112150016204),(299,139105000063189),(300,238718269719232517),(301,12027772588649064611918),(303,6308945939),(304,76473450466227646342152368),(306,32039855012066195602448405),(307,584378126589241337263638724748),(308,53881573187643),(309,102266259734690),(311,116558433804312),(313,125351036878872),(315,11879686184),(317,9076883578784056729640),(318,18777576753135665833003421051694481412),(319,633901773896676373163667005650),(321,8744801627218558124072),(322,495430047025643534),(323,9334737114967692730421),(324,123159664861280),(325,999920074226868371),(326,1126021967331893407),(327,3579060192606976942101),(328,84122438541352),(329,4161183751),(334,3355828239),(335,7449518127),(337,8892393620598848741561),(339,72541157635654984176836632),(341,1044962122311327855),(342,8855450583504914513972),(343,571983914899449606079838068776),(345,1751936540608749572),(346,990895281846394932),(349,1260143205871222160963544363496460673119043590),(352,1117016417478754424),(354,117661972430864),(357,2292162378420493910111638117359638),(358,11879702568),(359,1085469776657268776),(361,1085491217872388271),(362,8892267488468435869832),(363,72846340749789057327202344),(364,11879456808),(365,16174686248),(368,77380587593332631719485585),(369,16712015912),(370,132506789388328),(371,6936804496175010545727),(373,1139543209225240735),(377,626471413245770012420326465561),(378,130305886830728),(379,74357129229057803783757959),(380,12550823988),(381,12013690932),(382,10268885032),(383,387356301359226901),(384,62129319837743),(385,584377824689692690899568074804),(390,9076883578784258318534),(391,15638241320),(392,132506789404712),(393,15638257704),(394,846777896022474804),(395,9002857885867223318580),(396,9002857885867223187508),(397,16711622696),(398,9002857882567748780084),(399,77380587593332631518183569),(401,17613974817603057970776976340098891782),(402,238713322856415241),(404,1139543209225240628),(406,262472607879039608275549569056),(408,12415565864),(409,1040449725718012039),(410,16711622708),(411,1126023616599310495),(412,140754468896987),(413,9445588753034395418664),(414,999917328065093785),(415,1080985970789752991),(416,101708315557912),(418,16710942744),(419,139104396026018),(420,1013432525932642388),(421,1071984270166253608),(422,2040049),(424,127008694296791),(425,596757225119516543542083625001),(426,132506520756360),(427,1080990919531618510),(428,1022421581635739802),(432,2231327530823468051520077376634924),(433,1153022670549541009),(434,1080990919531618457),(435,633901773896662832674883518516),(436,75264081870705449968771113),(437,16911859736),(438,968387732492722311),(439,136905706864680),(441,9445872508951670333602),(443,123155570753623),(444,139104395952301),(445,6494033124102203564072),(446,118209849270312),(450,9150364261369926058000),(452,77380587593332633128894628),(453,62127776178221),(455,53882311630898),(456,5192893615759947253174726678560927),(457,40878710372607776272293383694839963700),(458,76473782561672416389087420),(461,139103724937421),(464,3800484171886006312966),(465,609139043068906731107169484932),(466,67076786659347),(467,9003002003254322176052),(468,8855468580859315888180),(469,8855477605105967243333),(470,216060880781411),(471,14647012061240398913540),(472,477413449895624724),(473,74962293128622674830229520),(477,382851053470777349),(478,1139543207547445288),(479,1459212463857246212),(480,1085487370991141009),(481,6308667439),(488,1117010915356762232),(490,1026937276964839556),(491,1013430876867125401),(492,1139544862318362783),(493,77380292445404361280209055),(494,1468229559387799623),(495,1468220762757849094),(496,119988322679569562680238086),(497,77380587498686113863082025),(498,846764150986211380),(503,1099010815599329485),(504,75264044670914798226317336),(506,1080948033275986066),(527,1085491220154384592),(528,15053020595190753755202),(533,932334193106534532),(535,122105677245192745599516722),(537,16980549684),(538,118207768854663),(543,1153054011328929965),(562,56631426162767),(564,53332153065504),(565,9335083949869669654580),(567,29139205824517),(568,9150598493085333971064),(599,8523395679379462021252),(608,16443416628),(609,51682885181459),(610,222855202075917003446466691076),(616,477410700915032084),(618,2150190453584585937943940529537028),(619,30226281806164425760096260),(631,1130537661654278292),(633,134705074331846),(634,55529364168745),(635,508966138433347621),(636,596756922445375832355538911318),(640,508963389251969062),(641,191321466445908),(645,16980287621),(646,122060220711062),(647,14363033758),(655,1787965337627713540),(662,74357203016031898994720918),(663,140754468339775),(673,123159530176599),(674,77380144848943668265959486),(675,1153060607929049303),(676,137451504132148),(680,2150175606767886689423385835356192),(691,16443547700),(701,1085494519158644788),(706,9482702936808030421206),(708,62128917176382),(724,123709421158486),(729,8892375604550803234868),(747,1139537163924217958),(750,1139533865389334624),(751,1139536064412590180),(759,74357793388417197140459718),(761,594281345004088347285681094708),(763,55531042119757),(766,1130524467044843668),(772,118211392823449),(773,70126220933327874010824743),(775,477415098961666070),(782,1022420481855488052),(786,508966138030661649),(791,70126220933327874009915415),(792,1080995314021015697),(799,118208171499572),(806,16913473632),(812,138554371768461),(816,62129319985199),(820,123159664394325),(821,56631425908743),(825,633901773785977887723682725940),(827,950348592085876873),(829,16442359860),(835,9335174015816043642993),(841,225206922155171862),(845,62129320009773),(856,116556286443604),(893,262472306053458114634320543810),(899,131951395651636),(900,8117553797861739757620),(903,118211795263540),(905,62129319518230),(920,140754468692020),(921,623995533130310267332200112324),(932,4027015194),(933,1769950938648330244),(936,1751958533056086060),(937,1823994134176776196),(938,1842008532686258180),(939,1153054008510218385),(942,3252489),(944,127008492937429),(945,8191210144476133703815),(946,3318029),(948,1139535514053419196),(950,139102516609076),(951,22542538678277),(953,1819512526996881452),(956,140754468642868),(957,3318043),(958,3350811),(961,3318049),(962,3350817),(965,3252517),(968,3726683684792017559557),(969,3285287),(971,1769972931565568044),(973,1783483730447679532),(975,1819512527466643500),(976,1842030525603495980),(979,4949373464362417805378079053742104),(981,3350833),(983,1044958823239434373),(984,139104396083420),(986,3350845),(987,46732801286149),(988,1112492474402897972),(989,9445588746431218753561),(996,3252551),(999,32040076413534073967444034),(1000,14942340130748496445506),(1001,14610298737421724516418),(1002,14942268070955837972498),(1003,14647120165776485146642),(1004,14757800630218742456338),(1005,9003002016997143945366),(1006,122603130642473),(1008,122060220711091),(1009,122060219670551),(1010,9335097462319832473652),(1011,28412966872742469168177156),(1013,1085494518219407496),(1014,1139543211910013024),(1017,3318109),(1020,3318111),(1027,136353804877944),(1029,127008962699430),(1035,1012754941159281564512967245828),(1042,1117025213370474616),(1045,15091224628078475214873),(1053,139100570148916),(1054,139104328851662),(1058,2679109),(1059,1044961022799028276),(1062,1139538264443338957),(1070,9335137994716412035158),(1074,1139527814586032281),(1092,1044962121102794887),(1093,959370087072161844),(1098,200118431785009),(1103,77380587629365827590594708),(1111,1139543212379906212),(1113,9335151512112028041378),(1130,132506252394582),(1131,2150098844208105591415721020260358),(1132,16175079643),(1134,1153045214363517087),(1138,4095636590559383044100),(1139,8412719718539650654308),(1140,15089819494548771119112),(1143,1117012568181407864),(1144,238718270792998917),(1145,62129319952425),(1147,22541666254855),(1148,1099005318040682629),(1149,2150150837689940076354300782198788),(1151,131956228137166),(1152,26391030702085),(1153,4026966036),(1154,1022421581635739807),(1155,32038969428718725579972633),(1156,262463237929052726270122672134),(1158,1116972980930379896),(1187,436871705521209361),(1192,16107003984),(1209,51682885672982),(1211,1139543212245262498),(1212,46733271146521),(1216,47830903496724),(1217,986405429000265876),(1218,9335178527112722612397),(1219,1108005919286091926),(1220,4161183766),(1221,252559716987521837668862337028),(1223,84122774044758),(1228,17249017952),(1229,105014904504479),(1233,139104933036264),(1234,1153058410315186389),(1237,1049422284114919448),(1241,127008023134358),(1242,101712878960664),(1243,770107),(1245,60479448473622),(1248,1098999269653364941),(1256,101715430023208),(1257,3557064724),(1264,936828446616649777),(1265,1153060608666992819),(1267,16913473761),(1268,123709958037649),(1270,262470492037476332793191841836),(1274,968383332164452484),(1278,262463237744585285533027155974),(1284,62129319952446),(1285,1139531666433941652),(1286,139102516822164),(1287,14295867540),(1291,1108003719927292039),(1293,15101239429),(1295,8302034752147771941026),(1296,6510305342),(1299,8191151594932198842510),(1300,1112493574183149727),(1302,1153022671489089695),(1308,84122707067025),(1310,101165338525829),(1319,4026966052),(1320,12685000866),(1321,62129320009769),(1322,139102919516319),(1324,132501822644359),(1326,4161183782),(1328,486444291267928132),(1329,9335137996365679403184),(1330,138003139313814),(1332,7584178224),(1335,140749300031549),(1336,132506520756388),(1337,633901471333153050184327495884),(1339,53332152991769),(1342,127008962699303),(1345,136904567349432),(1346,91811972677640),(1348,999903583431549078),(1349,436871705521192977),(1352,144128933447737351),(1353,126455515504777),(1354,46732801245209),(1357,1153025970024071330),(1359,8560329696077518348423),(1360,61028734124057),(1365,9335097462319832473764),(1369,22542136057863),(1370,3557081110),(1373,454892702174330888),(1374,990895282786042003),(1375,936845491127328910),(1391,9445579743635178774673),(1392,1013430876867526815),(1394,783720904035393691),(1397,508929300297359377),(1398,454896551270432809),(1399,32038969419713175794016260),(1402,436895898266763281),(1404,76472675441733133778714769),(1406,1108018014988288207),(1408,131955690741894),(1413,60480052568102),(1414,14942340134597927993410),(1419,60480052314153),(1423,8855265905133464248452),(1424,477415099498610732),(1432,140752589553869),(1433,1548340),(1436,508960090381033489),(1441,132503634845858),(1442,418881500093194260),(1447,76472675441738631538270356),(1450,1080990368634101844),(1451,123709958037712),(1453,16913170519),(1457,16913187028),(1463,15089733919008555704326),(1465,8781650092015765151889),(1466,14610298741271156064322),(1467,60480052568105),(1468,792725353370058887),(1469,508967238280781841),(1470,102266460979345),(1473,1108009217821393103),(1474,7584178256),(1481,53332421550148),(1492,9076766467046702309459),(1495,7010609527006506008721),(1499,103366442483775),(1502,7382769755),(1506,123314603042287727034376258),(1509,1010193228270035548701096288322),(1510,4501496501875354517541),(1511,1139543211171397791),(1513,508967237811183693),(1515,114361021636741),(1517,123314603001751481291939888),(1518,7932901679850289528979),(1519,127008492937366),(1521,1108003719927685279),(1522,53332421550112),(1524,25389877416324768745963524),(1525,139104396026076),(1527,32946918338680239438708780),(1528,8560316187477793636484),(1530,10268885125),(1531,127008023158934),(1532,9150553421901131186296),(1536,8560316187478465282246),(1538,4160954387),(1540,118203875909655),(1541,9150589481488032718968),(1542,62129320009798),(1548,67076719501374),(1551,118211392823431),(1552,6912761897),(1555,401455),(1559,932341889620869256),(1569,77380587606848379209236642),(1570,8523395679379461947524),(1574,1026907584043212841),(1576,16107003952),(1582,15089819494548301324294),(1583,508929300431577105),(1586,139102651064468),(1587,127008492937426),(1592,382828510462550021),(1593,59380540940324),(1594,262473817100029646078455365636),(1599,59380540940356),(1600,55531578957860),(1601,17614157431096058850378155918396276740),(1607,17614360195764927892965315670062546948),(1608,454914145603756037),(1612,981902380739707084),(1613,140752589545631),(1614,67102983763327300746215558),(1616,67077793103919),(1622,123709823770783),(1626,74357461319984126634999870),(1628,7010550965365929853073),(1629,139104933036216),(1632,56628405936150),(1638,6936804530814794875039),(1640,999919526551478414),(1642,97314363261008),(1646,1108003720128938134),(1650,1153022671489188002),(1653,10625833546546344632344),(1659,52232909922324),(1663,1116968032187777040),(1665,1153054008107352223),(1674,1008928926910234782),(1675,1139544861982810300),(1678,1031445275242807444),(1680,84122707066889),(1681,279807395833728110513388732462),(1695,55528894308372),(1710,9335137996365948010660),(1712,139102651064525),(1714,508960090515251217),(1715,8254898198),(1720,123314344747336099095494722),(1726,1116994422614433833),(1729,9335178535360133562461),(1743,32039854985043497655459884),(1744,117110337642646),(1745,56631627259945),(1747,981897982155882520),(1749,51682885484569),(1759,454892702778163205),(1770,125908511531156),(1772,224854221996076),(1774,4094124070),(1776,47830433693704),(1778,16175079637),(1779,477415099498610725),(1787,1153054010859307213),(1788,53332421533776),(1789,62127776063527),(1791,279807698028289527123580387394),(1792,14757823148216879308818),(1794,7382482966),(1795,846767449990922373),(1800,252559716987521837668862312452),(1803,596758434119235748101247860910),(1806,19948751844240868136501252),(1807,60478978646078),(1809,140754200477925),(1810,1139532215585275928),(1814,60480052051990),(1824,120960574496901),(1827,47832916992025),(1828,382835107062530056),(1829,17614360195764928003663795611616092181),(1830,3726656680787848798228),(1831,463918593932075033),(1833,1153054011261837488),(1841,901179),(1843,463924093771915289),(1849,382819713698390024),(1851,105009199357977),(1855,130857387729111),(1856,15089733912412425437188),(1857,62129789599789),(1861,62128782958640),(1868,436900846203306001),(1869,76473782543651419266187412),(1874,73753035317191150639693957),(1875,508967235126427693),(1880,1044962113653235774),(1884,1153060608063275196),(1895,1153054008510218415),(1900,127008962683044),(1907,3763527633344072458260),(1919,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693038 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2202016c74300b5 0x24015853707ae 0xa12004c009012a 0xae1c1829d1bf6) (w 0x30ba01ac66106c1 0x6cc5fc80a10116 0x32e202dc2d9016e 0x72405f826b1336)) (q (w 0x33fc0088155030a 0x3942cf81b5107e 0x2594004888114aa 0x46430893f0016) (w 0x16c4cd80990709 0x167c0da883f016e 0x2444080e50b06 0x454430893f12ca))) (q (q (w 0x464b4800b0022 0x192c08c8e530385 0x6fc1cf88ef1336 0x1ce41ba82db14aa) (w 0x220400580110326 0x157c2a6800c8023 0x2c572803280b7 0x4600889688067)) (q (w 0x40402e8d3f1295 0x444b484c7141a 0x289c55f8ccc80bb 0x302c6be80b70942) (w 0x2c52a837511de 0x91c6be80a48117 0x20fc04585630956 0x43454588810016)))) (q (q (q (w 0x4402e893f1242 0x35f41b1408b90c2 0x22c3a288810016 0x24840868a8b107e) (w 0x2184008805d127e 0x22e4c3800c80bb 0x25a40058d7d05d5 0x4dc440805d0022)) (q (w 0x176005826a8023 0x28b2050c00b1335 0x2c52840b78016 0x3960058ade817f) (w 0x10aa075c00b16f9 0x2c1b3412d8016 0x5060058b42826f 0x2eba076c00b01d9))) (q (q (w 0x2c622414d8016 0x68e0058ce482e3 0x2d3a0d3c00b1885 0x2c45941b98016) (w 0x8ce0058af88393 0x2f3a11fc00b10c9 0x2c3ed42478016 0x98e00584ae84bb)) (q (w 0x19da0d5c00b0355 0x2c4bb426b8016 0x1f6005807c850b 0xca214cc00b143d) (w 0x2c1c8429d8016 0xafe0058d028553 0xbaa16ec00b07b5 0x2c1a342eb8016))))) (q (q (q (q (w 0xc2e00585f285db 0x27d2133c00b04cd 0x2c01d43298016 0x2ee00580ba8077) (w 0xb3a1a3c00b1535 0x2c00942cf8016 0x2e00583728027 0x151c53180ed04c1)) (q (w 0xf4400840ed8e6e 0x159419e888084c3 0xd8624483aa867b 0xd54538809106a5) (w 0x9ac3f543538c22 0x5444c389b3104a 0xe721aac1c10dda 0x20c00843638142))) (q (q (w 0x20e008815f136a 0x159419e828b0651 0x2fd44b4811511e6 0x20c440860904c2) (w 0x4564aa89650022 0x34fc0b283531295 0x2fd408081170652 0x20c08a888102a2)) (q (w 0x2aec4a541658022 0x1af43678c0b07de 0x1b40c28bdd193a 0x28e421a8175121a) (w 0x5443048bf502ca 0x20c10081151102 0xe52041c9550022 0x9ac17a896906ea)))) (q (q (q (w 0x26cc53288ef0d76 0x1bb40a88609130e 0x4404183e90382 0x127c60041159102) (w 0x5963028423061a 0x20c08a83551101 0x9dc1b140118022 0x8040854083816e)) (q (w 0x45660f812c8217 0x4b6375831b1975 0x248c59c807f1081 0x3d4431831b0052) (w 0x250409682e30dd6 0x21da014c18d025a 0x285c343407f91ce 0xa2096c4c70dd6))) (q (q (w 0xa605880110012 0x31320c6c0f510f1 0x2c4096818d0c2a 0x250a096c6eb1346) (w 0x63607a89191c9a 0x3ec4a2810b122d 0x2c40c6865d16ee 0x8040b18224831b)) (q (w 0x245c48c81d71982 0x634081810d0212 0x13c44d18615025a 0x3752096c6eb01ea) (w 0x19745bb894d1602 0x255c44184c7142e 0x248a0b1c6eb01ea 0x255c4b081630216)))))) (q (q (q (q (q (w 0x3ec05880f5025a 0x13d431d8b20825b 0x26ac1c0838307e2 0x1cd44d182311c46) (w 0x4b442d885910c6 0x4437580f50012 0x24d2004c0290162 0x22014c93714a6)) (q (w 0x5f2004c011012a 0x22096c23d1526 0x24fa004c011069a 0x24c44b480d701b2) (w 0x18c4aa88610012 0x2594004893112d2 0x58e35b84ee8023 0x26020c6cd7d057d))) (q (q (w 0x4421683b3036a 0x8f6004893110c2 0x37c16a86591c2d 0x6d441f8cff096a) (w 0x24c4147823d1302 0xb6c08c88610012 0x330400882470222 0x21840a180011242)) (q (w 0x37e4aa80091262 0x1d0c2588111002d 0xb6c3a187ba802f 0x4408c80171242) (w 0x39dc06b88610012 0x63400488611262 0x4406f893f0e86 0x37e0da8a90802f)))) (q (q (q (w 0x24c443081590021 0x10fc05041598012 0x394c33888ef068e 0xafc6be82db0d46) (w 0x24fc258874311ba 0x4400b860502b2 0x8fc44040119102 0x244b488070022)) (q (w 0x20c16680be8023 0x9dc02e4017816e 0x163c3a28016816f 0x5661488172817f) (w 0x63632786510155 0x3b3a11ec38b1641 0x7261bc81c90142 0x3a6a05dc0a10175))) (q (q (w 0x6940f580370bfa 0x7ae2b08232806f 0x2a22060c7430181 0x9fa130c141071a) (w 0x1b544d286bf0d86 0x14041938a0884ff 0x254431406980d2 0xa4604a88508517)) (q (w 0x24ca127c24f10a5 0x1cd413f407180e2 0xb5607a89570ac2 0x266439a80d90515) (w 0x1c417182d50296 0x21c206cc0090022 0x248c39a831b002e 0x44038800101b2))))) (q (q (q (q (w 0x6a44a140d98012 0x158439a8615113e 0x4407a895705aa 0x399c1f189348297) (w 0x158439a850b06d2 0x399c32641a98022 0x1c406c814b0352 0x26aa0d4c0090022)) (q (w 0x158439a827f07c6 0x2540a581a90516 0x72a04ac01101b2 0xa440a5c0f51cce) (w 0x36404a8923122a 0x2400880710002 0x128400640098162 0x3660898178812b))) (q (q (w 0x279a089c5510b35 0x26004801101ae 0x24e04980870031 0x208a0d4c1cd00b9) (w 0xd34004427f85b2 0x91c43c40098022 0xa2e09380d88023 0x377216ac28f1dcd)) (q (w 0xd743c782510412 0xacc09d87ad0e96 0xace13a80fb0c1e 0x3ec3cd8199075d) (w 0xbbc14f802a8333 0x60428f87768057 0xe041a785691312 0x9407d8701136e)))) (q (q (q (w 0xbbc1848103149e 0x9e613c84f68303 0xc240128103191e 0xa7e07d82ef149e) (w 0x1f3216cc2711d4d 0x29217ac2c90f56 0xbda052c233070e 0x175c4ab42338b06)) (q (w 0xc6e06b8960861b 0x24ca194c0d71245 0x49446b433d81ae 0x2de16680b6868f) (w 0x1a24345848913c1 0xd5606b8862869f 0xb82122c0010489 0x724050854b0782))) (q (q (w 0xdd439c86df0eae 0xc4416d8739063e 0x69c75c827a8393 0x21cc376856106ea) (w 0x69e36f87390392 0x6f20e4c6dd05e5 0xafa0dec6270c56 0x1314134427b8e86)) (q (w 0xe22170cc051442 0xbbc72542f385ca 0xbbc0a184d0863f 0x804113821686c7) (w 0x240c13a89d2842f 0xafe15f884284eb 0x77e52781df1205 0x20c441b8e7f1069))))))) (q (q (q (q (q (q (w 0x1e2c59081de86cf 0x1f5413443698f36 0x1e542c983ad09c2 0x11bc01381090f1e) (w 0x29741498e110412 0xe040c08569180a 0x58402a4027936e 0x9c1b4426982ce)) (q (w 0x15d425e8e0086e3 0x1e4c1d687f90d66 0xa4c104878f0f2a 0x398c2368c0514ba) (w 0x1c0417889b70702 0x2fba104c37106d2 0x1bfc2b7868b0922 0x8bc1e18c270056))) (q (q (w 0x1bea178c2090cca 0xac3458e8b087a 0x1bfc3978665184e 0xbc4015c1450706) (w 0xaca0a2c2090cca 0x240c6df82350526 0x2972104c2ef13a6 0x2f1434741c5838a)) (q (w 0x2f3434742f19a46 0x1ab429243699bf2 0xda434085970b7e 0xb241788417077e) (w 0x198c39287211aca 0x1e5c3d287a10f86 0x2b45868bca8593 0x5b416480df17a6)))) (q (q (q (w 0x293c0bf8ab5008e 0x664590877b0a3e 0xe043d0879f0f36 0x4340848103038a) (w 0x37e0a282ef0412 0x1acc06185bb088d 0x348c3ea84950d1e 0x332061c79f13da)) (q (w 0x1ab42df86810d06 0x105c292809f077e 0x198c39287210186 0x1e7c3b287a10f86) (w 0x27b46918b7a813f 0x1a24063868a8187 0x1c9c05e86b2818f 0x11ca05ec0c30dfe))) (q (q (w 0x106c24787d50472 0x31c31c85b9017a 0x5b40dd809f00a6 0x5fc55a804d008e) (w 0x1e0c28f8a4f0a06 0x66459087f50ef6 0xe043d0879f0f36 0x4340848103038a)) (q (w 0x5ba026c2ef0412 0x1f62022c169008a 0x2f34183409f89c2 0x30e19e8924817b) (w 0x132063c3291229 0x642026c14501be 0xd7418440cd892e 0x28843e886ab0f66))))) (q (q (q (q (w 0x37e12885891942 0x1abc39385950f21 0x1ea0b4cdbf0d56 0x16543ae816f008a) (w 0x37645e2404596ea 0x1c9c35586ff0612 0xa543468169008a 0x3345e9825101be)) (q (w 0x12c15240458cca 0x10c152404b809e 0x2254025816d008e 0xa5c02a4043865a) (w 0x5842ca8dfb0d1a 0x1f241ee804302ce 0x1f4c2df880d16de 0x99435387d10842))) (q (q (w 0x16246508a210e5e 0x10e086866517a6 0x2f439182690225 0x1f5c09a835d07ba) (w 0x9943d98b6f0f92 0x4343e884210fa6 0x1a342458bbd0206 0xa6c15082950d16)) (q (w 0x9445e980450086 0x134332802b0cca 0x11bc70e402b828a 0x3244159404382de) (w 0x7409f85371286 0x2a541ad860f003e 0x21e4008891912f2 0x2c44ab873905de)))) (q (q (q (w 0x82401383b08023 0x249c0598834804f 0x11bc0ee81b510ee 0x22bc01382030566) (w 0xbbc4e98903039e 0x282c0d38214808b 0x2ad4023816d0ac2 0xe043cd81990a3e)) (q (w 0x4240808009038a 0x2c400880450206 0xa3443940478056 0x7ec21b876109f2) (w 0x29745b781390842 0x1bfc6b385650ade 0xf0c1c182030dfa 0x2c40228047045e))) (q (q (w 0x7a023c02b0022 0x1ce4729887102ee 0x44058804705b6 0x283c006401f8056) (w 0x404023c5830b02 0x15941e180271106 0x7c49989230ec2 0x297200fc02b0022)) (q (w 0xfa409c85650c16 0x24cc30783c30706 0x1144bc8a95004e 0x7c086831105de) (w 0x4601580b10022 0x7e49b811b10f1 0x21d43b08d610251 0x24d2013c01f00b2)))))) (q (q (q (q (q (w 0x4fc15980a701ae 0x25e454a81c90c1e 0x7c1778027018e 0x250408d8882803f) (w 0x2c400880c3003e 0x9644c540118056 0x4e41d28ab51c92 0x15943b085151236)) (q (w 0x1bb435984b90e4e 0x253c49582ef07d2 0x18b412986290c56 0x202c03f40118022) (w 0x3200fcab503f6 0x64c52a80279ca6 0xae43882db0e72 0x160c2c080650019))) (q (q (w 0x3ec00840458ec2 0x286c0cf81b68023 0x4042b289e916ae 0x3b9c0a1818b1106) (w 0xc4c16a819716c6 0x12e00484f1061a 0x460048011050e 0x4040868c651231)) (q (w 0x255c027c275009b 0x121424181a880ab 0x202c73f85ef041a 0xfa418986ed0b6a) (w 0xb642d782aa80cb 0x18ec0ed8a4f0b82 0x284032891700f7 0x319401588710162)))) (q (q (q (w 0x9b413a8101021a 0xae00880550626 0x43449180451105 0x154015831304ea) (w 0xe6c006402b8022 0x6c1a581f90cea 0xb3410680930032 0x6e44c1803701f2)) (q (w 0x9b4439824706ea 0x43448985610626 0x18c00882750202 0x46004802b061a) (w 0xac008804b1265 0x2f6c2c9809e8023 0x28842c489b7085e 0xd1c3a98755000a))) (q (q (w 0x4ec19380b11642 0x5bc0b5801d126e 0x87410d835b01ae 0x1d448388f70612) (w 0x34fc4e9894303aa 0xbbc278894f009a 0x2c84576400581f6 0x159400f8221136e)) (q (w 0x2fdc3b08d610272 0xe8a00fc07505de 0x31443d800f0972 0xac424189070426) (w 0x23e42ff85ef03f6 0x1b744058e7f115e 0xfa437680fb0b6a 0x2ea426b402b839e))))) (q (q (q (q (w 0x2c8409c813b136e 0xac4a289170c1e 0x34fc4e988f70612 0x23c403a83e90dda) (w 0x293a022c01f05de 0x39fc015865b024a 0x114086891b00ea 0x2dcc41e402b803e)) (q (w 0x26dc32d80a50aca 0x2bac5908125105e 0xac48b81d715da 0x21c448d82eb0162) (w 0xbbc0228101021a 0x1d41f486ef1afa 0x44002801f0012 0x53448285f8800b))) (q (q (w 0x88c417865b03f6 0xbac0588aeb05b2 0xfa463288710142 0x434527835b04e2) (w 0x1bbc6be82750202 0x1bb40e8826d0012 0x160028011009e 0x6ca00fc4ab0129)) (q (w 0x39fc1ab84850b06 0x160409880188057 0x1d840738be302aa 0x11637684c717ee) (w 0x34fc4838a7d1299 0x114491810d152a 0x255c4b0890f1106 0x3b62002c011000a)))) (q (q (q (w 0x34fc4e98927039e 0xb1c24b80d2808b 0x532025c077036a 0x12c41881eb070e) (w 0x684058809d030e 0xdd42b08247034a 0x1bbc6be80450202 0x282022c0630012)) (q (w 0x16d42ff814d1556 0x73c49388310686 0x34fc545835b1bce 0x244c0868979152a) (w 0x35f40618873008a 0x24ac00886ef00ea 0x24002830d00c6 0x23c4472808c808b))) (q (q (w 0xbbc0a3814314ee 0x24cc008856d0986 0x3782026c045000a 0x13e0a18ab5064a) (w 0xd6c65689830019 0x40c10388fb0aaa 0x23c41c0804f0202 0xbbc72380751106)) (q (w 0x24499819712c2 0x14026801116c6 0xb640924005808a 0x81432e8e63053e) (w 0x125c17a401185de 0x18ac4a88c5104b6 0x107412682530c52 0xb82022c67f0022)))))))) (q (q (q (q (q (q (q (w 0xbbc48183b1046a 0xc140c0404d81f6 0x76c0ee804d063e 0x3ec2d8866b0742) (w 0x21da026c2ef040a 0x13e269804d048e 0x7741df884504b5 0x18ac4a28c7318fe)) (q (w 0x189c20e84190c52 0x1140588111009e 0x10a022c00509a6 0x19ac08684970b2a) (w 0x88448d8951074a 0x19fc008862d0c56 0x282021c2ef01f6 0x6fc1cf81c30c96))) (q (q (w 0xb6c1ba801d10ee 0x31d200ec1190e72 0x26dc60c8b750a76 0x8d4307851f0e02) (w 0x25e454a80a70762 0x16c4026866b021a 0x2c407d85d9003a 0xbbc10280450086)) (q (w 0xb6c537401d800a 0x246c39489790e72 0x2c400e862d0c52 0x7602280050086) (w 0x4608880110161 0x76004819b0039 0x9f2022cc21042d 0x49415e83010922)))) (q (q (q (w 0x11400e404f8cba 0x71c495401d800a 0x5542858018808b 0x4a401d80d10a1a) (w 0xee02c88751ac2 0xbcc3a580a71269 0x1ce408c80ed0fee 0x2c41678cf70aea)) (q (w 0x19743338343136e 0x4946f3813f0276 0x8141ad81cf0c1e 0xbbc4bc8a9504ea) (w 0xec063810d09e2 0x15618d89388077 0x224194403b8076 0x18e2ee80c30002))) (q (q (w 0x2403180fb0075 0x1400e80fb042e 0x464b08010803b 0x2584008804d1299) (w 0x7449184f1000a 0x744b083628023 0x740088933051e 0x1365eb80188077)) (q (w 0x444998e4f0075 0x12008c005003a 0xee00884d30086 0x1b404c812b02dd) (w 0x73c52e81fb0036 0xbbc54a8205046a 0x25840088005021a 0xec4b3811905b6))))) (q (q (q (q (w 0x2584085401b803a 0x14008801b121e 0xb6414f4011803a 0xd8c7318205063e) (w 0x3794058865d05de 0x1644998961121e 0x4400289231282 0x1974058401b803a)) (q (w 0x81444181250236 0x2584177897904ea 0x25042698b63021a 0x7400280110036) (w 0xba452c804c800b 0x6404080568023 0x7c075801b97ae 0xee023833e803b))) (q (q (w 0x98a008c4b50021 0xcdc00640438f5e 0x81c656816304aa 0x7c00d40478aaa) (w 0x28432582a28037 0x5c006839f1ca6 0x214c0c9837514aa 0x218c39c82db0232)) (q (w 0x14421800510be 0xd441f48042803f 0xd52021c57d0626 0x1ad44e0404d800a) (w 0x160450b88ff001a 0xec19f8b010b06 0x284032403b898e 0x15e18985b503ca)))) (q (q (q (w 0x11340aa80930815 0x1b343b4871b0a2a 0x342f786c70d72 0x1bb41898a551c4a) (w 0x2f4c586406587d2 0x33ac2cd407f8e4a 0x1dfc6b8807f0b32 0xe0c3a8879f0f42)) (q (w 0x262203fc0fb0702 0x117c03f8a5d0c5e 0x1ec1ba885b00ca 0x218c1f4805710ae) (w 0x13442a803b10a2 0xc4c429801f0cfe 0x4040d64065800a 0x17bc1d886c70d72))) (q (q (w 0x160c4db83c31c4a 0xdd402b80650aca 0x216c18986ed07d2 0x214c00f867f10c6) (w 0xc9c26a4057800a 0x216c07d869b1616 0x77a032c65d000a 0x398c09287510f0e)) (q (w 0xb6413c830680f7 0x41c17f806500f6 0x81473183b1021e 0xbbc02b88590cba) (w 0x19fc01d885110b6 0x210c0028853003e 0x240028245000a 0xc42678b82803f)))))) (q (q (q (q (q (w 0x2c5a018c6ed06ae 0xee4798cc11812 0x215202bc8590cba 0xafa026c005009a) (w 0x1bbc4318d7d0e72 0x24002885f003e 0x214c632886280cb 0x7fc03c407b800a)) (q (w 0x1e624b82230452 0xe041cc823d0572 0x1bbc6be82ff06fe 0x13d41ad81d700ea) (w 0x29c69f8107009a 0x7c004806510b6 0x40403d8851000a 0x136002801f1a7e))) (q (q (w 0x29740ab837f0055 0x210c33a81fb0426 0x215c73f880b06ae 0x194429867f009a) (w 0x214c02b8005003e 0x91400f8065000a 0xdf2002c009000a 0x5ea00fc00501e6)) (q (w 0x3cc015c1270136 0x1414480050b52 0x304002404d803e 0x2c4026800506ee) (w 0x3cc58f82fc80af 0x14079828a80cb 0x1ec4e8802a80f7 0x28f4032402b800a)))) (q (q (q (w 0xac43880f30136 0x1400080570cfe 0x57c3f3404d809a 0xc241838025000a) (w 0x2edc758402585de 0xd6c3a2831105b6 0x163c3778025002e 0x134c44180f30ada)) (q (w 0x140048089009a 0x23c4c78da0804b 0x15e00280f3004a 0x134c02b82af0485) (w 0xb6c188800501e6 0x263c0c2815880af 0xdc0d0800510e6 0x94499856106ea))) (q (q (w 0x7c002812701e6 0x48c4c7402580ae 0xde002817901b2 0x4e40b981010469) (w 0x15b4758818b0706 0x26c18980f305de 0x24022804d000a 0x1340798036809b)) (q (w 0xde00280250a1e 0xc4c1f48a3d17e1 0x3cc01b80f10136 0x22a012c025000a) (w 0x247a01bc1510c12 0x15b428783bd00d2 0x2d8c1868001018e 0xac0128009000a))))) (q (q (q (q (w 0xb1424b8e82809b 0xdfc09c801509aa 0x41c08782ff02e6 0x3ec1d883750202) (w 0x3cc061892b1226 0x398c04d82ef040a 0x143c1de892f0cba 0x944948b63000a)) (q (w 0x5600f802b009a 0x390420484771a29 0x7e1f487610796 0x9604881c10031) (w 0x1432015c2ed1105 0x141f581530fba 0xac43c80b1002a 0x34543d888828057))) (q (q (w 0xf54204836d0d2a 0x1c21a812717e2 0x54c28680ef010a 0x136015800507d6) (w 0x337468a86b504b9 0x8642078bf108ee 0xfac286802b009a 0x1bbc0038153010a)) (q (w 0xae0048015000a 0x19ac2d78d5d1105 0x89c11281cf1212 0x3ec17782010462) (w 0x45c690404d802a 0x2fd400c80e1009a 0x1400a8cc10272 0x368c43b404d8c22)))) (q (q (q (w 0x52026c04d002a 0x2c401dc65d0076 0xae0158879009a 0x120c1b68e7f07a9) (w 0xccc0b8852d01de 0xfa4376800702a6 0x17d40eb821e800f 0x4e455a81fb10ee)) (q (w 0x103429683b7079a 0x1bb400a860502ca 0x70400c801f07d2 0x1360028007004a) (w 0x2c8411e83610191 0x13d469f82ff0702 0x1d4278887710e2 0x141b281bd0162))) (q (q (w 0x6400f804d002a 0x1400380250382 0x1b3465a40078056 0x4e45ef89b30aca) (w 0x1bb452e898903f6 0x25c441401f87d2 0x2532003c007000a 0x9600a89571b46)) (q (w 0x3440d7818f0031 0x1ad436085811d4a 0x18441bf8037001a 0x255c012823106a6) (w 0x1c3048151002a 0x64c006402b800a 0x14003860914aa 0x2a4133402b8056))))))) (q (q (q (q (q (q (w 0x1b1c53281f5109a 0x193c1e2871b02ba 0x2fd452a883d001a 0x18240a8801506ea) (w 0xde36e8005000e 0x34fc0808abd07e9 0xdd441e80371286 0x1c3048151002a)) (q (w 0x2c401d8957000a 0x8d400f402b8056 0x88400a82ef00ea 0x5d40808bdf0aca) (w 0x7040a889b304d6 0x1e0158005000e 0x2443980891105 0x368c2ef401f800e))) (q (q (w 0x2400a8025061a 0xc8c4e94025800e 0x26dc12f80ff149e 0x140af81470ada) (w 0xbbc0048007008a 0x12015c01500ea 0x134c0158933047e 0x11a01bc007003e)) (q (w 0xa2400f8005024e 0x7e01b8007000a 0x2c186852f0461 0x2400a8739050a) (w 0x2bf2005c00716c6 0x61c51480cb06b2 0x1ce416e807d0672 0xd6c17f837f0326)))) (q (q (q (w 0x942ef84f51a7e 0x54489892f0016 0x1c5b1850f0012 0x4015400b803e) (w 0x14144800b004b 0x2cc464c402b800e 0x1c46c84b11936 0x448f88710e86)) (q (w 0x2e00f802b0016 0x2c8411e827100f1 0x54002815f1bce 0x2f14116402b8016) (w 0xedc00c8b93030a 0x174c47c87a10082 0x293c0e781d113fa 0x41c2da85ff0056))) (q (q (w 0x23cc1d881cb0202 0xa2400580fb136e 0x1d448987b71256 0x1b742878005002a) (w 0x7c0038b6306ea 0xec4083802a806f 0x1edc49580050512 0x1c00f80751226)) (q (w 0x14ec115403b802a 0x1c0402782930292 0x3ec01d824b0702 0x24ac00582ef02be) (w 0x15bc00a89130f6e 0x2d8c2ef80370ad2 0x1c1448009003e 0x33c124403b800a))))) (q (q (q (q (w 0x1e846cf8783178a 0x7441c087250f3e 0xec4818a4f05fe 0x3ec01b856f0ad2) (w 0x14144800b02be 0x5403a89131256 0x7c0038b630bbe 0xe0401540098012)) (q (w 0x13d469f810705fe 0x24ac00282890012 0x7c03a89130f6e 0xa240128015000e) (w 0x16a4002c007000a 0xca2003c007003e 0x7c00280070002 0x1408f8932800b))) (q (q (w 0x17fc399830a800f 0x142da85670792 0x2e19880da8013 0x44403580090619) (w 0x218c00384f100ce 0x172003c005007e 0xe9c0c64009859a 0x69412b801b0da2)) (q (w 0x1c242fe83971a3a 0x1db409987790306 0xdd41e485670ac2 0x1c00ac111000a) (w 0x1439c8778800f 0x140038002803f 0x1b3409984ea8007 0xf2430a830b0e66)))) (q (q (q (w 0xd3400280030ace 0x173a001c0150006 0x7f43b940078c3a 0x2a00ac32f0656) (w 0x367c00a400b800a 0x16a012c0fb0fa2 0x131c0f6863f022a 0x360c181402b800a)) (q (w 0x1b1c1ba80050ace 0xf201bc6431aba 0x141b5403b800a 0x214a022c2ed007f) (w 0x210a01ec005007a 0x1362c78745002e 0x6402e820b01ed 0xbe40f288470126))) (q (q (w 0xdd418b861d05f6 0x7a42b3830f009a 0xec0228341000a 0x16446ff404d800a) (w 0x13e32e88f30ade 0x210c05087630425 0x1f942418675090a 0x17fc40583571cfe)) (q (w 0x13c02bc8590b6a 0x3ec2db85390a76 0x1442f800310a2 0x1dbc071874a80b7) (w 0x1ab41ef84dd0f8e 0x2c5c2f2856f00a2 0x197410088f30e26 0xfc02d805700a3)))))) (q (q (q (q (q (w 0xf4022885f01f6 0x134002800310a2 0xa0c003404d8076 0x7a40be85670502) (w 0xec1374007800a 0xda026c04d0006 0xde00282e503d2 0x15e00182ed1245)) (q (w 0xe6430e85b30141 0x220c19882db1666 0xdc00282e503d2 0x2dd474c403780ae) (w 0x251c545851f1906 0x44420405b9566 0x14e4638805b00cb 0x1a644189610a76))) (q (q (w 0x1a4008c0110255 0x57c5b188830c7e 0x14dc5f580050006 0xdc02680fb00ae) (w 0x1084249806480d3 0x2acc2b7802118ba 0x445f2859b0b3e 0x57c5b188830c7e)) (q (w 0xdc034805712c2 0x1407d804d0006 0x2fc438401185da 0xe62010c0050662) (w 0xbe4050805d059a 0xcc42b381e9062e 0xc3c0f24037800a 0x841ba861d006e)))) (q (q (q (w 0xc43881e90662 0x24045f44021800a 0x141638a8b128e 0x15e0018922806f) (w 0x29540ab81ab0035 0x3bfc0894065815e 0x244c0a1856d08d2 0x20bc15a801900ca)) (q (w 0x247c48d8ab3006e 0x141ba8871029e 0xad40328018806f 0x1960028375029e) (w 0x20bc032819b1225 0x844388037036a 0x4429b800300ae 0x56a010c0fb009a))) (q (q (w 0x18fc00d4037800a 0xdc075800514aa 0x20bc030891300cb 0x21c402b80211672) (w 0x1340088003123e 0xcc400b88828043 0x442c78745000a 0x16e638805a80af)) (q (w 0x14e40af88410256 0x17e2034c9610a76 0x28431880a316f2 0x55c1f981ab073e) (w 0x1a415a8019015e 0x13c4ab85b50dda 0x259c5b188830c7e 0x16dc29b85390a76))))) (q (q (q (q (w 0x1a60028b330006 0x18c40288e7f12ad 0x2ccc000839f0142 0x2ce4420800316c6) (w 0x1d6002806912ce 0xd5c24182f70425 0x1444ab8e7f1016 0xc5b1896701f6)) (q (w 0xe3451485490d92 0x39403a82d101d6 0x44b38b391082 0x1d1403488831666) (w 0x4401080570b1e 0x15e00280fb009a 0x140f4830f0025 0x4e02e82cd0e0e))) (q (q (w 0xc5c36582f9130a 0x14dc1ba8331062a 0x1a600281e90ace 0x13841db846b0025) (w 0xc5c30e810105f2 0x1a41ba8331062a 0x4e00281e90ace 0x14ec29c81b500b5)) (q (w 0x35c441587d280b7 0x14ec29c835708be 0x117c6ff406990f6 0x16dc73f83570cb6) (w 0x143c43c80690b2e 0x14e429d804f0006 0x1f9401940698b6e 0xd5c1cd85ff0cea)))) (q (q (q (w 0x16dc41b83670b6a 0x53c01b801d000a 0xd3a019c00514aa 0x18dc10882b70cb6) (w 0x20468b805d0142 0x6400d81ef015e 0x20c40e582b501d6 0x42b3805b0066)) (q (w 0x16dc29c853b009e 0xc034814f006e 0xca02dc0050a6e 0x16c313892b0c4a) (w 0x16dc058804f00d2 0xdd429d85390002 0x3c00d404f8a6e 0x10b434682130572))) (q (q (w 0xd5c405865b0cea 0x124402888791cfe 0x2ce4411850f0002 0x15c009804f0162) (w 0x3ec00880210006 0xedc024400f809a 0x117c1098041153e 0x202c2ff84790cea)) (q (w 0x14443c8e7f06ae 0x2ce4411850f0002 0xc02b8013009e 0x13407d80110042) (w 0x3e00880b1001e 0x17fc33a87e500b9 0x7441b83670b6a 0xcc41e80050b6e))))))))) (q (q (q (q (q (q (q (w 0xdd40008051006e 0x4c02780b11672 0x13401080fb0022 0x3c02b8a550c7e) (w 0x61400e4033800a 0xada020ccd10362 0x153c2c281cf150a 0x1b417d814f063a)) (q (w 0x222406e87070032 0x1042b285990912 0x72c2da85ff108e 0x4001856700a2) (w 0x2d41ba80a1073e 0xdc07581ef00ba 0x3c0198831000a 0x13c0588b390002))) (q (q (w 0x4401080570026 0x6a007c04d01f6 0x20e431f8a550572 0x3c4958a6910f6) (w 0x13c00080b11672 0x4401080570026 0x3e00280fb009a 0xbe40be80070011)) (q (w 0x2ccc1d48317010e 0xcc418781e90ace 0x444b24007800a 0x19fc0034011801e) (w 0x20fa009c011000f 0x19fc44080651516 0x69404e804a8037 0x19441f8b390a6e)))) (q (q (q (w 0xdd400d81011102 0x248400089691262 0x4c008867f0006 0xa42007c00f009a) (w 0xe400740118006 0x46008800e8027 0x1bbc5418001049d 0x3c0088005066a)) (q (w 0x6e00080708023 0x1ac45418e671225 0x1c19a86ef0006 0x145994021800a) (w 0x6c19a8a828067 0x4c00780050042 0x1418b400f8022 0x4e00283188023))) (q (q (w 0xc7200dc0050669 0x1418a4021800a 0x12600283e48083 0xd7a025c0050265) (w 0x14219404d800a 0x14600284c0809f 0xbe202bc0050acd 0x140f9405b800a)) (q (w 0x1b6002863e80d3 0x19ea03ac0050ce5 0x1409b4079800a 0x8e002802280f7) (w 0x1cc2040c0050e1d 0x143d34085800a 0x22e00287b88113 0x211a046c0051075))))) (q (q (q (q (w 0x1409e408f800a 0x256002888a8123 0x15ea04bc0050539 0x143b64099800a) (w 0x276002811c8137 0x1c1a04fc0050a91 0x1409740a3800a 0x29e00282ac814b)) (q (w 0x79a054c0050661 0x140f140af800a 0x19e00280668167 0xe4a05ac0050675) (w 0x1416b40bd800a 0x306002836e817f 0x9ca061c0050241 0x140f040c5800a))) (q (q (w 0x32601d8854800b 0x116022803b10bd 0x2502065cb4509b9 0x336007893d05da) (w 0x2172052c0a50031 0x220a030c00300c2 0xb406640cf81ae 0x1845ad85a881a3)) (q (w 0x17c00c40618006 0x11c402480bb039a 0x1b1c04783ef0156 0x1d5c0a082df013e) (w 0x1d0c02b8033073e 0x9ec15480498c22 0x18430880391102 0x33406885d90e86)))) (q (q (q (w 0x284024408f808a 0xe44aa80991102 0x334068808f00c2 0x4a022c0b1008a) (w 0x3c06440498066 0x1e003804480c3 0x21d4047c0651065 0x24da04cc67f18be)) (q (w 0x27e0fd82011016 0x119c35680cb0df5 0x23cc58b85e519ee 0x26402240ab8cba) (w 0x2504003809f00c2 0x140554061801e 0xe62002c2010e26 0x19a204fc2b90066))) (q (q (w 0x3c001891500c2 0x1d2c62e83ba80c3 0x1bec2ba87f70ffa 0x1aa437f85e308ce) (w 0x3014504813f0d4e 0x2ae32e8e050e52 0x2ee06b864d12d1 0x32616182bd0f3d)) (q (w 0x38b2065c13b1ce5 0xd241008b170fc6 0x336278891916aa 0x19742be81051c59) (w 0x34642c88430402 0x1610082270009 0x1b443f083370531 0x28c03480210d96)))))) (q (q (q (q (q (w 0x15f402b8033014e 0x3440028879032a 0x3ec00185b7019a 0xec278867f001e) (w 0xc40228061000e 0x16022867f00c2 0x354001832900c1 0xe00280610006)) (q (w 0x21d4002c0810055 0x3e2b78e98800f 0xae01980a10731 0x16c02e82cd1086) (w 0x2c01980b30026 0x144054803b0096 0xc605480fc8027 0x2a413b80b30475))) (q (q (w 0xb6c39c80b4808b 0x2bc020405786ea 0x82c01840418032 0x4c4284061810e) (w 0x26c44140138076 0xb6c01540698152 0x2c04180b30e8a 0x4b2040c0330152)) (q (w 0x29e1c380a10166 0x1a4054809b0101 0x73c04580bc80d3 0x125c2b2832d1902) (w 0x6d459c8d65001e 0x245c03c801d105e 0xdc1ba88ed1236 0x247c4918a5500da)))) (q (q (q (w 0x28c02040798006 0x20c39c80788117 0x248c43883750152 0x102009c01300d2) (w 0x2a404d4041812a 0x144025804880f3 0x1e404088748093 0x210a009c013122a)) (q (w 0xc011803b000a 0x4c01d802310a2 0x1c48a40058006 0x2fc0154005800a) (w 0x24c3a282db0232 0x1e054806d002e 0x4e043820f0061 0xae40fd80450055))) (q (q (w 0x197424b868d1616 0x24c00e885f1042 0x1b452a8037012e 0xc06280a90076) (w 0x15c08c80a68063 0x2b2028c0a905b6 0x216203cc03508ca 0xc601d88430062)) (q (w 0x2840598089017d 0x2a401d80570026 0x4e1898375009e 0x83c32d8cd50485) (w 0x22c041c3130696 0x1940498821092e 0x217c1ba80a900da 0x210c018803b0026))))) (q (q (q (q (w 0xec42180070076 0xc605480968027 0x1a6c73181b500f1 0x1e632e81f10cc2) (w 0x3ec2d8803110fe 0xc6001887b10ee 0x1ce40c98085004d 0x125c13f402785b6)) (q (w 0x2a410780830486 0x9c43f808b0626 0x24c019803110f2 0xc644180a9011a) (w 0x2f94124800f1bfd 0x250c0da84970cba 0x1e2041c003106a 0xf8203cc0fb0b62))) (q (q (w 0x108460288e900de 0x92400782e716ea 0x6d46b2849717ca 0x3ec0548079106e) (w 0x2e1424b883880f3 0x3ec032808300f2 0x14602880b106ea 0x83c02280090485)) (q (w 0xdc01380930116 0xc4c1ba80a900da 0x1bc03988168013 0x3c6b88b7511d2) (w 0x6d459c8d6515ea 0x24028400f81f6 0x140098031000e 0x192c4f180108027)))) (q (q (q (w 0x1ce402b80a10166 0x461ba804f0152 0x21d2013c09d0149 0x3352003c013000e) (w 0xdfc01a839908ca 0x197434d80ab1cc6 0x24d400489370b62 0xec42a893911ea)) (q (w 0x21d4008893d06ea 0x1400380030152 0x8c01f40078026 0x127c2a240098006) (w 0x369c1bf86fd0e16 0x50403e81bf00f6 0xec39c819307b2 0x4601b8375009e))) (q (q (w 0x5402680e90e91 0x10843e8877d0f6a 0x18e403f8a211a46 0x189433286630c76) (w 0x217c00e8821054e 0x31442d80fb0022 0xc01d8843006e 0xec421806d14aa)) (q (w 0x2600180090046 0x461dc863914c1 0x62009c0091281 0x1afc36480c30466) (w 0x1f41c380a100f6 0x3443a806d006e 0x24f439c8193010a 0x86c04c400d86ea))))))) (q (q (q (q (q (q (w 0x17dc31c8c810d1e 0xc01d8855126a 0x66247868c802b 0x20ac73181bb0192) (w 0x1fbc3f986630f0a 0x7629f87cf0fea 0xc842fc85af071d 0x21541f4809903f6)) (q (w 0x294c49b86ed0076 0x1c9c32d8003126a 0x7437f85190e56 0xec42a800d002a) (w 0x3a0200ac8f51272 0x6ec03b8c5f0196 0x10843e987851056 0x23c1638018803b))) (q (q (w 0x1aca00cc67f0cc6 0x2bac0e985bb15de 0x2e403280991066 0x6400e86ff097a) (w 0x21d400a8c910022 0x24e447a800d0cfe 0xc49a803b10aa 0x1400380090026)) (q (w 0x21cc0118080800b 0xc002803d124a 0x249401180a90136 0x1e0018005007a) (w 0xac007837b1061 0xdc497808b016e 0x5c5b18739011a 0x21cc00389130066)))) (q (q (q (w 0x249401180a91256 0x160018005007a 0x2cc02d806100b9 0x2c01980490082) (w 0x302003c0a90096 0x122004c0050dd6 0xe4002400b8d8a 0x140048070801b)) (q (w 0x31452983448013 0x2400280030046 0x3d40068029001a 0x160018009000a) (w 0x255a004c24510c1 0xec004801f00d6 0x34302818a801b 0xec004856d0286))) (q (q (w 0x1e00280b1000e 0x36278819b16c5 0xec00080091242 0x1e01c8007000a) (w 0xc4a585df1299 0x4633f8090801f 0x2e054800b0181 0x1a2009c09112ad)) (q (w 0xb2c007400b8016 0x15b40a180fb09e2 0x2c003803b0012 0x1d465d4009800a) (w 0x19fc01f83750e6a 0x4a00ac0030036 0x3d4005867f1cce 0x140038009002a))))) (q (q (q (q (w 0x381c0fb40098006 0x400688508017 0x52c171400d8076 0x6c39a80751346) (w 0x21441ba800d1242 0x14278800116c6 0x2401d80070cfe 0x1fb44a040018006)) (q (w 0x44000893d0002 0x150c00180011282 0x11a000c001000a 0xb400040058096) (w 0xcc16981a2800f 0x416d80a90e86 0x1c46a80008013 0x1400040078162))) (q (q (w 0x18c12040059102 0x1c00084f10b1e 0x2182002c005001b 0x2202008c00d0076) (w 0x8041974013801a 0x19bc53940158286 0xb0400a89550c0a 0x36ac2b2841f1bee)) (q (w 0x1d0c0088009000e 0x4258800d01ae 0x2c01040158006 0x17c0e6400b8006) (w 0x9c4b9856504c2 0xb7c02d81870016 0x1d0c16e839f0282 0x52005c03304f6)))) (q (q (q (w 0x50c004800b06fe 0x1449080010026 0xd340088007001a 0x118401a40058162) (w 0xc06b894c800f 0x1ca423381888007 0x1974000858f1412 0x1c3464009800a)) (q (w 0x1c054809e800f 0x1e7c3fc800906fe 0x1a6c2d886611cc6 0xc606858f00aa) (w 0x1e002865d0002 0x35c4ab8043019d 0x294c0008007067a 0xe0008003000a))) (q (q (w 0xcf42c78059018d 0x10240178020800f 0x136c08083b70066 0x1f8425c853709ba) (w 0x319c57084f304c6 0x15f41a883e9036e 0x35c4ab8007019e 0xe0018001067a)) (q (w 0xc00286631c3d 0x14c33282ba800f 0x3814197832b000e 0x19c0ce8c05046e) (w 0x1bbc00780051dfe 0x13c4031803f0286 0x1e00180010b1e 0x13ec27f86ad03b1)))))) (q (q (q (w 0x2a8439281ff04be 0x50c77f80050cc6 0x1a4a004c3810006 0x10e42df85c50d5e) (w 0x1a241618573004a 0x3bfc002868b1376 0x674004400b8006 0x3c031803f00ce)) (q (w 0xe0c377800309e2 0x26000858f000e 0x26ec00585731a45 0x1c1c183810012) (w 0xfc03381431dfe 0x674000858f00c6 0xc278800f038e 0x2ea001c0050dde))) (w 0x180010b1e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h80 h91 h96 h100 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2693038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3769,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z945 27),(R u100 Z1856 100),Z2677⟩,⟨⟨(R u100 Z174 100),(R Z3978 u15 15),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1104 85),(R u101 Z1997 101),Z2862⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,Z1288,(R (R Z2196 u59 59) u171 171),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u63 (R u27 Z1566 27) 63),Z2421,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R u100 Z2693 100)⟩,⟨⟨(R u78 Z284 78),Z4001,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1143 21),(R u100 Z2044 100),Z2909⟩,⟨⟨Z495,Z4121,Z495,Z495⟩,(R u27 Z1352 27),(R u37 Z2287 37),(R u63 Z3226 63)⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 (R Z1657 u80 80) 96),Z2464,Z3525⟩⟩,⟨⟨⟨Z88,(R Z3916 u62 62),Z88,Z88⟩,Z1039,(R u37 Z1911 37),(R Z2778 u62 62)⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,Z1194,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z521,(R Z4139 u62 62),Z521,Z521⟩,(R Z1444 u91 91),(R (R Z2354 u14 14) u62 62),(R u96 Z3309 96)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1735 u36 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),(R u37 Z1959 37),Z2813⟩,⟨⟨Z406,Z4043,Z406,Z406⟩,Z1224,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨⟨Z566,(R Z4158 u62 62),Z566,Z566⟩,(R u96 Z1527 96),(R u78 Z2374 78),Z3372⟩,⟨Z908,(R Z1788 u36 36),Z2613,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,Z959,(R (R u100 Z1866 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨Z178,Z3983,Z178,Z178⟩,(R u85 Z1109 85),Z2011,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z473,Z4096,Z473,Z473⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,(R Z3155 u127 127)⟩,⟨(R u78 Z648 78),(R (R Z1605 u91 91) u127 127),(R Z2432 u127 127),Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u78 Z293 78),Z4005,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1157 85),(R u100 Z2049 100),(R u57 Z2924 57)⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z770,(R u37 (R u1 Z1672 1) 37),(R Z2485 u80 80),Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1045 21),(R u101 Z1932 101),Z2793⟩,⟨⟨(R Z374 u136 136),Z4027,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1203 u32 32),(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨(R Z534 u15 15),Z4144,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u21 Z1456 21),(R u78 Z2359 78),Z3318⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1752 100),Z2580,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3963 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z417 1),Z4047,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1228 96),(R Z2166 u108 108),(R u121 Z3027 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z4165 u62 62),(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u78 Z1536 78),(R u63 Z2385 63),Z3385⟩,⟨Z924,(R u100 Z1799 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,(R (R u100 Z1870 100) u108 108),(R u100 Z2685 100)⟩,⟨⟨(R u100 Z182 100),Z3991,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1128,Z2025,Z2889⟩,⟨⟨(R Z480 u14 14),(R Z4100 u62 62),(R Z480 u14 14),(R Z480 u14 14)⟩,Z1317,(R Z2220 u108 108),Z3204⟩,⟨(R Z670 u69 69),(R u96 Z1641 96),Z2437,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3908,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z332,Z4009,Z332,Z332⟩,(R u85 Z1168 85),(R u100 Z2054 100),(R u57 Z2928 57)⟩,⟨⟨(R u78 Z503 78),Z4130,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u96 Z1431 96),(R u101 Z2320 101),Z3301⟩,⟨(R Z774 u80 80),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3602⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R u101 Z1936 101),Z2797⟩,⟨⟨(R Z378 u136 136),Z4031,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1216 96),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z545,Z4149,Z545,Z545⟩,(R u85 Z1475 85),Z2366,Z3323⟩,⟨Z894,Z1756,Z2590,Z3663⟩⟩,⟨⟨⟨Z149,(R Z3970 u15 15),Z149,Z149⟩,(R u21 Z1078 21),(R u37 Z1974 37),Z2839⟩,⟨⟨(R u65 Z434 65),Z4083,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1242 57),Z2170,(R Z3099 u108 108)⟩,⟨Z594,(R u96 (R u78 Z1540 78) 96),(R u63 Z2394 63),Z3424⟩,⟨Z928,Z1809,Z2642,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z989,(R u37 Z1876 37),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z186 100),Z3997,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1133 21),(R Z2033 u36 36),Z2903⟩,⟨⟨Z488,Z4117,Z488,Z488⟩,Z1337,(R u37 Z2278 37),Z3208⟩,⟨(R u78 Z706 78),(R u96 (R Z1653 u80 80) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3912,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1033,(R u37 Z1906 37),Z2765⟩,⟨⟨Z336,(R Z4014 u62 62),Z336,Z336⟩,Z1182,Z2064,(R u121 Z2932 121)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R u96 Z1437 96),Z2330,(R u96 Z3305 96)⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1729,Z2548,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3933,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),(R u101 Z1940 101),Z2804⟩,⟨⟨(R Z401 u80 80),Z4039,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1220,Z2135,(R u121 Z2975 121)⟩,⟨⟨(R Z559 u91 91),Z4154,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1496,(R u78 Z2370 78),Z3351⟩,⟨Z899,Z1782,Z2594,Z3670⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3974 u15 15),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R Z2854 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4087,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3103 u108 108)⟩,⟨(R (R Z616 u80 80) u108 108),Z1544,Z2412,Z3446⟩,⟨Z934,(R u100 Z1847 100),Z2646,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u27 Z953 27),(R u100 Z1857 100),Z2678⟩,⟨⟨Z175,(R (R Z3979 u15 15) u62 62),Z175,Z175⟩,(R u85 Z1106 85),(R u101 Z1998 101),Z2863⟩,⟨⟨Z462,Z4093,Z462,Z462⟩,Z1296,Z2207,(R u121 Z3137 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u63 (R u27 Z1571 27) 63),Z2426,Z3473⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3897 u15 15),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2695⟩,⟨⟨(R u78 Z287 78),Z4002,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1144 21),Z2045,Z2910⟩,⟨⟨(R u78 Z496 78),(R Z4122 u62 62),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u27 Z1353 27),(R u37 Z2290 37),(R u63 Z3227 63)⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 (R Z1658 u80 80) 96),(R Z2482 u108 108),Z3545⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3919 u15 15),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1040,(R u37 Z1913 37),Z2790⟩,⟨⟨Z367,Z4024,Z367,Z367⟩,Z1195,(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R u27 Z522 27),Z4141,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1447,(R (R Z2355 u14 14) u62 62),(R u96 Z3310 96)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1749 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3938 u62 62),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u37 Z1960 37),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u96 Z1225 96),Z2161,(R u121 Z2980 121)⟩,⟨⟨Z567,(R Z4159 u62 62),Z567,Z567⟩,(R u96 (R u78 Z1529 78) 96),(R u78 Z2375 78),Z3375⟩,⟨Z920,(R u100 Z1796 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u100 Z1867 100),Z2682⟩,⟨⟨Z179,Z3984,Z179,Z179⟩,(R u85 Z1110 85),Z2019,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z474,Z4097,Z474,Z474⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u108 108),Z3192⟩,⟨(R u78 Z651 78),(R u96 Z1634 96),(R Z2433 u127 127),Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1016,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4006,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1159 85),(R u100 Z2050 100),(R u57 Z2925 57)⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z771 u80 80),(R u37 (R u1 Z1677 1) 37),(R (R Z2486 u80 80) u108 108),Z3551⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1046 21),(R u101 Z1933 101),Z2794⟩,⟨⟨(R Z375 u136 136),Z4028,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1206 u32 32),(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨Z539,Z4145,Z539,Z539⟩,(R u21 Z1461 21),Z2361,Z3319⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1753 100),Z2583,Z3649⟩⟩,⟨⟨⟨Z139,(R Z3964 u15 15),Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u63 Z2826 63)⟩,⟨⟨(R u1 Z420 1),(R Z4048 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1231,(R Z2167 u108 108),(R u121 Z3028 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 Z1537 96),Z2387,Z3412⟩,⟨Z925,(R u100 Z1800 100),Z2630,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z983 u91 91),(R u37 Z1873 37),Z2686⟩,⟨⟨(R u100 Z183 100),Z3992,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1130 21),Z2026,Z2893⟩,⟨⟨(R Z481 u14 14),Z4114,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1328,(R Z2221 u108 108),Z3205⟩,⟨(R u78 Z702 78),(R u96 Z1643 96),Z2439,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3909,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z4010,Z333,Z333⟩,(R u85 Z1169 85),(R u100 Z2055 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u78 Z504 78),(R Z4131 u62 62),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u96 Z1432 96),(R u101 Z2322 101),Z3302⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1703 65) 101),Z2511,Z3603⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1052 21),(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z379 u136 136),(R Z4032 u62 62),(R Z379 u136 136),(R Z379 u136 136)⟩,(R u96 Z1217 96),Z2117,(R u121 Z2945 121)⟩,⟨⟨Z547,Z4150,Z547,Z547⟩,(R u85 Z1481 85),Z2367,Z3325⟩,⟨Z896,Z1758,Z2591,Z3665⟩⟩,⟨⟨⟨Z152,(R Z3971 u15 15),Z152,Z152⟩,(R u21 Z1080 21),(R Z1983 u167 167),Z2842⟩,⟨⟨(R u65 Z437 65),Z4084,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),Z2181,Z3100⟩,⟨(R Z612 u80 80),(R u96 Z1541 96),(R u63 Z2399 63),Z3427⟩,⟨Z929,Z1811,Z2643,Z3747⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,Z990,(R u37 Z1879 37),(R u100 Z2690 100)⟩,⟨⟨(R u100 Z187 100),Z3998,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1140 21),(R Z2034 u36 36),Z2906⟩,⟨⟨Z489,Z4118,Z489,Z489⟩,Z1338,(R u37 Z2281 37),Z3209⟩,⟨(R u78 Z715 78),(R u96 Z1654 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1036,(R u37 Z1907 37),Z2766⟩,⟨⟨Z343,Z4017,Z343,Z343⟩,Z1188,(R u57 Z2067 57),(R u121 Z2933 121)⟩,⟨⟨(R u27 Z515 27),Z4136,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u96 Z1438 96),Z2340,(R u96 Z3306 96)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1730,Z2551,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3934,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1061 85),(R u101 Z1941 101),Z2806⟩,⟨⟨(R Z403 u80 80),Z4040,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1221,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2976 121)⟩,⟨⟨(R Z562 u91 91),Z4155,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1500,(R u78 Z2371 78),Z3352⟩,⟨Z901,Z1785,Z2606,Z3689⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3975 u15 15),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1084 21),(R u101 Z1988 101),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z449 65),Z4088,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3104 u108 108)⟩,⟨(R (R Z617 u80 80) u108 108),(R u78 Z1545 78),Z2413,Z3447⟩,⟨Z936,(R u100 Z1850 100),Z2674,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3774,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z954 27),(R u100 Z1863 100),(R u100 Z2679 100)⟩,⟨⟨(R u100 Z176 100),Z3981,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1107 85),(R u101 Z2000 101),Z2869⟩,⟨⟨Z463,Z4094,Z463,Z463⟩,Z1305,Z2209,(R u121 Z3138 121)⟩,⟨(R u78 Z645 78),(R u96 Z1582 96),(R Z2429 u127 127),Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3899,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2700⟩,⟨⟨(R u78 Z288 78),Z4003,(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1154 u151 151),Z2047,Z2911⟩,⟨⟨(R u78 Z497 78),Z4124,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u27 Z1355 27),(R Z2299 u173 173),(R u63 Z3231 63)⟩,⟨(R (R u78 Z723 78) u80 80),Z1659,(R (R Z2483 u80 80) u108 108),Z3546⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3920,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1041,(R u37 Z1914 37),Z2791⟩,⟨⟨Z370,Z4025,Z370,Z370⟩,Z1198,Z2086,(R u121 Z2938 121)⟩,⟨⟨(R u27 Z528 27),Z4142,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1449 21),Z2356,(R Z3311 u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1750 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3961 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u37 Z1961 37),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z411 1),Z4045,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1226 96),(R Z2164 u108 108),(R u121 Z2981 121)⟩,⟨⟨Z570,Z4162,Z570,Z570⟩,(R u96 Z1530 96),Z2382,Z3378⟩,⟨Z922,(R u100 Z1797 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R (R u100 Z1868 100) u108 108),(R u100 Z2683 100)⟩,⟨⟨(R u100 Z180 100),Z3989,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1111 85),Z2020,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z475,Z4098,Z475,Z475⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2218 u108 108),Z3198⟩,⟨Z656,(R u96 Z1637 96),(R Z2434 u127 127),Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3905,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1021,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4007,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1166 85),Z2051,(R u57 Z2926 57)⟩,⟨⟨Z501,Z4128,Z501,Z501⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2313 101),(R (R (R u63 Z3235 63) u64 64) u191 191)⟩,⟨(R Z772 u80 80),(R u37 (R u1 Z1678 1) 37),(R (R Z2487 u80 80) u108 108),Z3598⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1048 21),(R u101 Z1934 101),Z2795⟩,⟨⟨(R Z376 u136 136),Z4029,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u96 Z1213 96),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨Z542,(R Z4146 u62 62),Z542,Z542⟩,(R u21 Z1462 21),(R u78 Z2362 78),Z3321⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1754 100),Z2588,Z3651⟩⟩,⟨⟨⟨Z141,(R Z3967 u15 15),Z141,Z141⟩,Z1076,(R u37 Z1972 37),Z2829⟩,⟨⟨(R u1 Z421 1),Z4081,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2168,(R u121 Z3039 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 (R u78 Z1538 78) 96),(R u63 Z2388 63),Z3415⟩,⟨Z926,(R u100 Z1801 100),Z2639,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z986 u91 91),(R u37 Z1874 37),(R u100 Z2687 100)⟩,⟨⟨Z184,Z3995,Z184,Z184⟩,(R u21 Z1131 21),Z2027,Z2897⟩,⟨⟨(R Z484 u14 14),Z4115,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1335,Z2222,Z3206⟩,⟨(R u78 Z703 78),(R u96 Z1647 96),Z2444,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3910,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1029,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,(R u85 Z1170 85),(R u100 Z2056 100),(R u121 Z2930 121)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R u96 Z1433 96),Z2325,(R u96 Z3303 96)⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3604⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3931,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1053 21),(R u101 Z1938 101),Z2802⟩,⟨⟨Z382,Z4036,Z382,Z382⟩,Z1218,Z2122,(R u121 Z2973 121)⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R u85 Z1487 85),(R u78 Z2368 78),Z3327⟩,⟨Z897,Z1763,Z2592,Z3666⟩⟩,⟨⟨⟨Z155,(R Z3972 u15 15),Z155,Z155⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z2851⟩,⟨⟨(R u65 Z440 65),Z4085,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2183,(R Z3101 u108 108)⟩,⟨(R (R Z613 u80 80) u108 108),(R u96 (R u78 Z1542 78) 96),(R Z2404 u15 15),Z3430⟩,⟨Z930,Z1817,Z2644,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,Z992,(R u37 Z1880 37),Z2691⟩,⟨⟨Z247,Z3999,Z247,Z247⟩,(R u21 Z1141 21),(R u100 Z2042 100),Z2907⟩,⟨⟨(R u78 Z491 78),Z4119,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1339,(R u37 Z2284 37),Z3210⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R Z1655 u80 80) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3914,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1037,(R u37 Z1908 37),Z2769⟩,⟨⟨Z346,Z4020,Z346,Z346⟩,Z1189,(R u57 Z2070 57),(R u121 Z2934 121)⟩,⟨⟨Z516,Z4137,Z516,Z516⟩,(R u96 Z1439 96),(R (R Z2352 u14 14) u62 62),Z3307⟩,⟨Z830,Z1732,Z2560,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3935,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z1957,(R u63 Z2811 63)⟩,⟨⟨(R Z404 u80 80),Z4041,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1222 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨⟨(R Z564 u91 91),Z4156,(R Z564 u91 91),(R Z564 u91 91)⟩,(R (R (R Z1524 u14 14) u32 32) u62 62),Z2372,Z3353⟩,⟨Z903,(R Z1786 u36 36),Z2607,Z3690⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z3976 u15 15),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u21 Z1085 21),(R u101 Z1995 101),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z450 65),Z4089,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1280 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨Z618,(R u78 Z1546 78),Z2415,Z3449⟩,⟨(R u27 Z941 27),(R u100 Z1851 100),Z2675,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z956 27),(R (R u100 Z1865 100) u108 108),Z2680⟩,⟨⟨(R u100 Z177 100),Z3982,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1108 85),Z2009,Z2875⟩,⟨⟨Z469,Z4095,Z469,Z469⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2211,(R u121 Z3150 121)⟩,⟨(R u78 Z647 78),(R u96 Z1587 96),(R Z2431 u127 127),Z3488⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3900,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u78 Z291 78),Z4004,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1156 85),(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z498 78),Z4125,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u27 Z1358 27),(R u101 Z2304 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R (R Z2484 u80 80) u108 108),Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3921,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1044 21),(R Z1931 u166 166),Z2792⟩,⟨⟨Z373,Z4026,Z373,Z373⟩,Z1201,(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R u27 Z532 27),Z4143,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u21 Z1452 21),Z2358,Z3317⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1751 100),Z2579,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3962 u15 15),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z415 1),Z4046,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1227,(R Z2165 u108 108),(R u121 Z2982 121)⟩,⟨⟨Z576,(R Z4163 u62 62),Z576,Z576⟩,Z1533,Z2383,Z3384⟩,⟨Z923,(R u100 Z1798 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z972,(R (R u100 Z1869 100) u108 108),Z2684⟩,⟨⟨Z181,Z3990,Z181,Z181⟩,(R u85 Z1112 85),Z2021,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z479,(R Z4099 u62 62),Z479,Z479⟩,Z1316,(R Z2219 u108 108),Z3203⟩,⟨Z657,(R u96 Z1639 96),Z2435,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3907,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1022,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z4008,Z331,Z331⟩,(R u85 Z1167 85),Z2053,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z502 78),Z4129,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z773 u80 80),(R u101 (R u65 Z1692 65) 101),Z2488,Z3601⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3927,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1049 21),(R u101 Z1935 101),Z2796⟩,⟨⟨(R Z377 u136 136),Z4030,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1215,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,(R Z1470 u157 157),(R u78 Z2365 78),Z3322⟩,⟨Z883,Z1755,Z2589,Z3661⟩⟩,⟨⟨⟨Z146,(R Z3968 u15 15),Z146,Z146⟩,(R u21 Z1077 21),(R u37 Z1973 37),Z2838⟩,⟨⟨(R Z429 u137 137),Z4082,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2169 u108 108),Z3052⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1539 96),(R u63 Z2390 63),Z3417⟩,⟨Z927,Z1808,Z2641,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z988 u91 91),(R u37 Z1875 37),Z2688⟩,⟨⟨(R u100 Z185 100),Z3996,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1132 21),Z2031,Z2900⟩,⟨⟨(R u78 Z486 78),Z4116,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1336,Z2276,Z3207⟩,⟨(R u78 Z704 78),(R u96 Z1650 96),Z2450,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1032,Z1905,Z2753⟩,⟨⟨Z335,(R Z4013 u62 62),Z335,Z335⟩,Z1180,Z2061,(R u121 Z2931 121)⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,Z1435,Z2329,Z3304⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1712,Z2541,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3932,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),Z2803⟩,⟨⟨(R Z400 u80 80),Z4037,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1219 96),Z2126,(R u121 Z2974 121)⟩,⟨⟨Z556,(R Z4152 u62 62),Z556,Z556⟩,(R u85 Z1493 85),Z2369,Z3328⟩,⟨Z898,Z1765,Z2593,Z3668⟩⟩,⟨⟨⟨Z158,(R Z3973 u15 15),Z158,Z158⟩,(R u21 Z1082 21),(R u101 Z1986 101),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z443 65),Z4086,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2188,(R Z3102 u108 108)⟩,⟨(R (R Z614 u80 80) u108 108),(R u78 Z1543 78),Z2409,Z3445⟩,⟨Z932,(R u100 Z1845 100),Z2645,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,Z995,(R u37 Z1885 37),(R u100 Z2692 100)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4000,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1142 21),(R u100 Z2043 100),Z2908⟩,⟨⟨(R u78 Z492 78),Z4120,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1340,(R u37 Z2285 37),(R u63 Z3225 63)⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R Z1656 u80 80) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,Z1038,(R u37 Z1910 37),(R Z2777 u62 62)⟩,⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1192,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨(R u27 Z520 27),Z4138,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1440,(R (R Z2353 u14 14) u62 62),(R u96 Z3308 96)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1734 u36 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3936,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1064 85),Z1958,Z2812⟩,⟨⟨(R Z405 u80 80),Z4042,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1223 96),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨Z565,Z4157,Z565,Z565⟩,(R (R (R Z1526 u14 14) u32 32) u62 62),(R u78 Z2373 78),Z3359⟩,⟨Z906,(R Z1787 u36 36),Z2610,Z3691⟩⟩,⟨⟨⟨Z173,(R Z3977 u15 15),Z173,Z173⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2859⟩,⟨⟨Z455,Z4090,Z455,Z455⟩,(R Z1282 u91 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1553,Z2417,Z3469⟩,⟨(R u27 Z944 27),(R u100 Z1854 100),(R u100 Z2676 100),Z3767⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
