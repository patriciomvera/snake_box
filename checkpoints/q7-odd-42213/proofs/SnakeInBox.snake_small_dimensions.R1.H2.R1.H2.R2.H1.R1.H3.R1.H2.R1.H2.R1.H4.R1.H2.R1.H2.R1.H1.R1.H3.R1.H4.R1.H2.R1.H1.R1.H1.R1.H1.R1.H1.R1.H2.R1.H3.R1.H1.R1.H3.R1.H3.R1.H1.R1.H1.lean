import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2690513 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416606375) (lf 53332690051153) (lf 131951059927056)) (node (lf 1543675923) (lf 12953575599) (lf 68727060930661) (lf 1543675923)) (node (lf 99517413531813) (lf 181425459019852) (lf 1728691) (lf 99517413531813)) (node (lf 7449468967) (lf 51682885648454) (lf 3326231) (lf 7449468967))) (node (node (lf 10000375941) (lf 106115288703145) (lf 15504023779) (lf 123156577386536)) (node (lf 3556941829) (lf 141300197744817) (lf 139104127590605) (lf 3556941829)) (node (lf 11745435815) (lf 15906611405) (lf 16980598971) (lf 11745435815)) (node (lf 62125695672361) (lf 6241869907) (lf 3326257) (lf 62125695672361))) (node (node (lf 10134610055) (lf 4362575931) (lf 60480052543526) (lf 1753174)) (node (lf 14429642887) (lf 15369609413) (lf 131957436235982) (lf 14429642887)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 8188182590) (lf 6789194545579406164104)) (node (lf 132503030833321) (lf 8389402717) (lf 3244363) (lf 132503030833321))) (node (node (lf 11342585993) (lf 139101174472891) (lf 16175145191) (lf 131956697071716)) (node (lf 106113677910161) (lf 14027382981) (lf 8892402629997261095088) (lf 106113677910161)) (node (lf 7315267629) (lf 16174948557) (lf 3162371) (lf 7315267629)) (node (lf 12148170899) (lf 6510338079) (lf 3309933) (lf 12148170899)))) (node (node (node (lf 1204357) (lf 12416508055) (lf 6510313552) (lf 105563719991326)) (node (lf 10134659219) (lf 12819226783) (lf 68727060930605) (lf 10134659219)) (node (lf 125906229469349) (lf 14631420108) (lf 140754200363224) (lf 125906229469349)) (node (lf 16040468655) (lf 118211661586583) (lf 3309861) (lf 16040468655))) (node (node (lf 13221798021) (lf 8254890043) (lf 59380406698052) (lf 138549740404776)) (node (lf 2080563219) (lf 106115557105825) (lf 1135037413527748780) (lf 2080563219)) (node (lf 11745419399) (lf 5436465223) (lf 68727664902236) (lf 11745419399)) (node (lf 62126769446953) (lf 4501428942933745877018) (lf 3309887) (lf 62126769446953))) (node (node (lf 1122313) (lf 8389107771) (lf 127008828350631) (lf 1966192)) (node (lf 1476558856) (lf 1630279) (lf 62129856716849) (lf 1476558856)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 141304224751841) (lf 8560118009301034123400)) (node (lf 106114751733905) (lf 139103322218701) (lf 3178833) (lf 106114751733905))) (node (node (lf 113810124972175) (lf 139101174472877) (lf 15638257833) (lf 113810124972175)) (node (lf 105563922088080) (lf 14564253833) (lf 1007715) (lf 105563922088080)) (node (lf 11879686309) (lf 16174948497) (lf 3260675) (lf 11879686309)) (node (lf 33538661834789) (lf 6376054863) (lf 3285391) (lf 33538661834789)))) (node (node (node (lf 2483101701) (lf 104465954029718) (lf 8302034753247350751392) (lf 125354929586206)) (node (lf 14161240211) (lf 4362584124) (lf 13429788193594314162220) (lf 14161240211)) (node (lf 810742502202318980) (lf 5436448781) (lf 1153058409375531192) (lf 810742502202318980)) (node (lf 16040583343) (lf 972895731106496662) (lf 3326247) (lf 16040583343))) (node (node (lf 4764803079) (lf 12685107355) (lf 130307766132901) (lf 123157382692916)) (node (lf 5838659591) (lf 7121298999747529801888) (lf 7584211023) (lf 5838659591)) (node (lf 1384489) (lf 7449731143) (lf 141304224768189) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 14698569883) (lf 3227973) (lf 91882494582086001678942224))) (node (node (lf 2751537157) (lf 4362575917) (lf 1044962122311188646) (lf 125358687682646)) (node (lf 6241296397) (lf 1468229558850871302) (lf 62129789599792) (lf 6241296397)) (node (lf 163831125229612) (lf 12396644407632502292496) (lf 141304224555201) (lf 163831125229612)) (node (lf 8855234388183685070992) (lf 53332690034775) (lf 3342685) (lf 8855234388183685070992))) (node (node (lf 26939175837705) (lf 4362592315) (lf 136904835899561) (lf 26939175837705)) (node (lf 55528357437477) (lf 972891882010476680) (lf 811059) (lf 55528357437477)) (node (lf 15906218149) (lf 5839151123) (lf 3350935) (lf 15906218149)) (node (lf 32988905898004) (lf 123710025195735) (lf 3187075) (lf 32988905898004)))) (node (node (node (lf 4630814725) (lf 16711622837) (lf 9445746396616225063072) (lf 98967321215016)) (node (lf 3556941843) (lf 106115691421857) (lf 132507057823917) (lf 3556941843)) (node (lf 56628003282983) (lf 7315628109) (lf 8389615675) (lf 56628003282983)) (node (lf 35737416622121) (lf 136904298930391) (lf 3309867) (lf 35737416622121))) (node (node (lf 4765048839) (lf 16845856923) (lf 1062975421309026468) (lf 123158187999296)) (node (lf 14429642899) (lf 9445602264933327044768) (lf 13503521126143398363182) (lf 14429642899)) (node (lf 22542538801160) (lf 4058707078566841466894) (lf 1139548160517701820) (lf 22542538801160)) (node (lf 106114751783057) (lf 6510321755) (lf 3293511) (lf 106114751783057))) (node (node (lf 11342520455) (lf 68723570810925) (lf 136904835916005) (lf 125359358771296)) (node (lf 52231030431767) (lf 14430036103) (lf 141303419363537) (lf 52231030431767)) (node (lf 12483674284) (lf 14027448465) (lf 141303419248833) (lf 12483674284)) (node (lf 3557187603) (lf 6510338135) (lf 3162467) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 4228243487) (lf 16175145129) (lf 7674638247921714299016)) (node (lf 55528894341157) (lf 1044953874766004360) (lf 2056403) (lf 55528894341157)) (node (lf 3288719399) (lf 14698569875) (lf 3162391) (lf 3288719399)) (node (lf 846777897163571348) (lf 123710025097375) (lf 98965710602256) (lf 846777897163571348))))) (node (node (node (node (lf 155653) (lf 12416606359) (lf 53332622934096) (lf 138548129792016)) (node (lf 5570207763) (lf 12953575583) (lf 62129722662989) (lf 5570207763)) (node (lf 95119098552453) (lf 1695949) (lf 137454121795762) (lf 95119098552453)) (node (lf 7449600047) (lf 51682885648406) (lf 3178789) (lf 7449600047))) (node (node (lf 11074117765) (lf 136902151184565) (lf 15436906723) (lf 125355600674856)) (node (lf 3556941829) (lf 141300197744801) (lf 139104127590573) (lf 3556941829)) (node (lf 11342766215) (lf 15906480269) (lf 16846119099) (lf 11342766215)) (node (lf 35737416605713) (lf 8255152219) (lf 3227955) (lf 35737416605713))) (node (node (lf 11208417415) (lf 68723839311931) (lf 56631426072614) (lf 1835104)) (node (lf 963857191810515078) (lf 13758931077) (lf 131957436039342) (lf 963857191810515078)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 8188051518) (lf 8560118009301034123428)) (node (lf 106114751766673) (lf 8389369933) (lf 3260747) (lf 106114751766673))) (node (node (lf 9887797121270329483268) (lf 139100906021045) (lf 132506789404841) (lf 138553766936676)) (node (lf 123705863954577) (lf 14564253893) (lf 9445818464107209818288) (lf 123705863954577)) (node (lf 4094009381) (lf 132506252353741) (lf 3187075) (lf 4094009381)) (node (lf 1532083) (lf 6376087639) (lf 3342701) (lf 1532083)))) (node (node (node (lf 1204359) (lf 104465954128038) (lf 123710025212065) (lf 1294366)) (node (lf 14161191059) (lf 864796144299262110) (lf 68726792429645) (lf 14161191059)) (node (lf 125905424130181) (lf 5436448837) (lf 140754200363192) (lf 125905424130181)) (node (lf 12819226791) (lf 122609976533143) (lf 3326245) (lf 12819226791))) (node (node (lf 7231862348606289805445) (lf 4228341811) (lf 59380406698020) (lf 105565196386356)) (node (lf 5838659603) (lf 106115288670369) (lf 1957999) (lf 5838659603)) (node (lf 15503581351) (lf 6376005711) (lf 68727664902204) (lf 15503581351)) (node (lf 62125695639569) (lf 16846135515) (lf 3350935) (lf 62125695639569))) (node (node (lf 1140924423) (lf 35738221977645) (lf 131407143297191) (lf 2031736)) (node (lf 180232) (lf 56630687948871) (lf 62129722499121) (lf 180232)) (node (lf 8560118009301034107016) (lf 62127843434513) (lf 141304224751809) (lf 8560118009301034107016)) (node (lf 132504104607913) (lf 123160135155916) (lf 3293521) (lf 132504104607913))) (node (node (lf 783713206245908614) (lf 139100905971885) (lf 136905372803301) (lf 783713206245908614)) (node (lf 123156108132496) (lf 15637995657) (lf 1007699) (lf 123156108132496)) (node (lf 15906250925) (lf 132506252353681) (lf 3293443) (lf 15906250925)) (node (lf 32988906012708) (lf 6376054815) (lf 3309935) (lf 32988906012708)))) (node (node (node (lf 4630585349) (lf 104465551376534) (lf 9445746397716005191840) (lf 126454441230366)) (node (lf 7748434236364146507923) (lf 4362584112) (lf 13429788191944442740780) (lf 7748434236364146507923)) (node (lf 1026915284316102788) (lf 6241755205) (lf 2056315) (lf 1026915284316102788)) (node (lf 16040452239) (lf 999917878962077846) (lf 3162411) (lf 16040452239))) (node (node (lf 1543626759) (lf 16845873339) (lf 1062977070778040516) (lf 131953475846196)) (node (lf 10256777031044682629126) (lf 9445602264933595545776) (lf 7584210991) (lf 10256777031044682629126)) (node (lf 26940786663461) (lf 5302181903) (lf 1153060609606910172) (lf 26940786663461)) (node (lf 91882494649641645491191824) (lf 9224371956933029675162) (lf 3293509) (lf 91882494649641645491191824))) (node (node (lf 2751602697) (lf 68723839311917) (lf 1071984270166769830) (lf 126458199326806)) (node (lf 50579279872012) (lf 14430101703) (lf 62129655382064) (lf 50579279872012)) (node (lf 1433773) (lf 12396716465226540220432) (lf 141303956250849) (lf 1433773)) (node (lf 8855301943827497320592) (lf 6510338139) (lf 3211615) (lf 8855301943827497320592))) (node (node (lf 44531361882121) (lf 4362592303) (lf 15638241449) (lf 44531361882121)) (node (lf 29139809902597) (lf 1044949476048404616) (lf 679987) (lf 29139809902597)) (node (lf 15906349229) (lf 1522266157846519826) (lf 3227913) (lf 15906349229)) (node (lf 103916265447589) (lf 123710025195679) (lf 3219847) (lf 103916265447589)))) (node (node (node (lf 10000343173) (lf 12953526441) (lf 1859683) (lf 105564391079976)) (node (lf 3556941843) (lf 106115691389105) (lf 139104396091597) (lf 3556941843)) (node (lf 56627600613383) (lf 15906513101) (lf 1007707) (lf 56627600613383)) (node (lf 62125695688745) (lf 16711885015) (lf 3326251) (lf 62125695688745))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 125357211287616)) (node (lf 10671546503) (lf 9445602263833815416992) (lf 132507192058063) (lf 10671546503)) (node (lf 26391030841352) (lf 16040730831) (lf 1153060608667254972) (lf 26391030841352)) (node (lf 132504104607919) (lf 8389369947) (lf 3342663) (lf 132504104607919))) (node (node (lf 92918464454789) (lf 8389107765) (lf 15638257893) (lf 126458870415456)) (node (lf 88521357582479) (lf 15503777927) (lf 141303419363505) (lf 88521357582479)) (node (lf 1417261) (lf 132506252353743) (lf 1157563659344281792) (lf 1417261)) (node (lf 1378133375302656018) (lf 53332690001951) (lf 3342691) (lf 1378133375302656018))) (node (node (lf 7674638256168252850312) (lf 11732417495893935505438) (lf 16712016041) (lf 7674638256168252850312)) (node (lf 55528894275589) (lf 647245) (lf 2056371) (lf 55528894275589)) (node (lf 4228259887) (lf 119861130453138) (lf 3227927) (lf 4228259887)) (node (lf 828761849185206420) (lf 122610245099679) (lf 1179664) (lf 828761849185206420))))) (node (node (node (node (lf 141838207991812) (lf 12819308711) (lf 6510329948) (lf 92369580261406)) (node (lf 1812127763) (lf 106115691307167) (lf 62129722662957) (lf 1812127763)) (node (lf 125905692598437) (lf 1794253) (lf 2039929) (lf 125905692598437)) (node (lf 11879702695) (lf 47834259308566) (lf 3195173) (lf 11879702695))) (node (node (lf 11074183301) (lf 1116998273120764072) (lf 1876069) (lf 126455112319016)) (node (lf 10000416900) (lf 106115557171377) (lf 139104127393965) (lf 10000416900)) (node (lf 15503532199) (lf 8707854109071898083468) (lf 138555311210682) (lf 15503532199)) (node (lf 62126769446957) (lf 6376087635) (lf 3211583) (lf 62126769446957))) (node (node (lf 13355901063) (lf 4094124085) (lf 60480052314150) (lf 1867876)) (node (lf 1476558856) (lf 15369543813) (lf 131407076245678) (lf 1476558856)) (node (lf 8560081976655523119240) (lf 1712209) (lf 7382745150) (lf 8560081976655523119240)) (node (lf 132504104607917) (lf 12839492374438441861196) (lf 3293515) (lf 132504104607917))) (node (node (lf 87420906365063) (lf 106115557138605) (lf 16712016103) (lf 138553901154406)) (node (lf 123708011454623) (lf 15637995717) (lf 9445818464106941382832) (lf 123708011454623)) (node (lf 7315234853) (lf 16175079633) (lf 3227907) (lf 7315234853)) (node (lf 1466515) (lf 52232909938719) (lf 3162479) (lf 1466515)))) (node (node (node (lf 9798992004) (lf 104465954128022) (lf 123709890961569) (lf 117658348077086)) (node (lf 12013723795) (lf 1581121) (lf 68726792429613) (lf 12013723795)) (node (lf 125906229502117) (lf 6241787981) (lf 140754200232120) (lf 125906229502117)) (node (lf 11745419407) (lf 999917878962176198) (lf 3227943) (lf 11745419407))) (node (node (lf 1543577607) (lf 12819341499) (lf 55531914428452) (lf 1474612)) (node (lf 2080563207) (lf 141300197695665) (lf 7584211047) (lf 2080563207)) (node (lf 15503515783) (lf 7449747535) (lf 68727664771132) (lf 15503515783)) (node (lf 62126769446929) (lf 14832853147) (lf 3178821) (lf 62126769446929))) (node (node (lf 2751537159) (lf 4362575925) (lf 1071984270166999238) (lf 2064508)) (node (lf 163848) (lf 56630687883271) (lf 62129789829200) (lf 163848)) (node (lf 385069) (lf 62128917192781) (lf 141304224686305) (lf 385069)) (node (lf 132503030800529) (lf 138553297944780) (lf 3342673) (lf 132503030800529))) (node (node (lf 927828394321764486) (lf 1135011022429913260) (lf 16175145189) (lf 927828394321764486)) (node (lf 1351717) (lf 14564335813) (lf 1007667) (lf 1351717)) (node (lf 12684992677) (lf 1728595) (lf 3318163) (lf 12684992677)) (node (lf 32988906012692) (lf 6375989279) (lf 3342703) (lf 32988906012692)))) (node (node (node (lf 2483200005) (lf 12953526453) (lf 9445746397716005126304) (lf 131951999451166)) (node (lf 1220629) (lf 4362567728) (lf 139104396091621) (lf 1220629)) (node (lf 1026919682631049348) (lf 7315497029) (lf 1024123) (lf 1026919682631049348)) (node (lf 8781505959783715618958) (lf 999917328870719638) (lf 3195179) (lf 8781505959783715618958))) (node (node (lf 2617434119) (lf 16845889723) (lf 1062977070778040484) (lf 1572928)) (node (lf 10671546515) (lf 9445602264933595545760) (lf 7449927759) (lf 10671546515)) (node (lf 26940786647049) (lf 7449862223) (lf 1153060609606910140) (lf 26940786647049)) (node (lf 106114751783081) (lf 1810525) (lf 3342661) (lf 106114751783081))) (node (node (lf 9740061023700435124228) (lf 8389140541) (lf 1071983720075411622) (lf 131955757547606)) (node (lf 414364152811913228) (lf 15503843527) (lf 132507192107241) (lf 414364152811913228)) (node (lf 1532077) (lf 15101206735) (lf 141303956250817) (lf 1532077)) (node (lf 1466419) (lf 53332690034719) (lf 3318163) (lf 1466419))) (node (node (lf 44533509398537) (lf 4362592287) (lf 16712081641) (lf 44533509398537)) (node (lf 55528894308389) (lf 1044953874094915720) (lf 67076786634802) (lf 55528894308389)) (node (lf 15906218125) (lf 14698602707) (lf 3326217) (lf 15906218125)) (node (lf 101716973625493) (lf 123710025162959) (lf 86871082516496) (lf 101716973625493)))) (node (node (node (lf 11074084997) (lf 16711688377) (lf 6913040483) (lf 1376296)) (node (lf 172037) (lf 106115691389089) (lf 139104396091565) (lf 172037)) (node (lf 1324083581899038726) (lf 14832738501) (lf 1007675) (lf 1324083581899038726)) (node (lf 62125695688721) (lf 16711950553) (lf 3178801) (lf 62125695688721))) (node (node (lf 11208302727) (lf 1548349) (lf 1892455) (lf 126456722931776)) (node (lf 118208171532423) (lf 1613893) (lf 132507192058031) (lf 118208171532423)) (node (lf 26391030824968) (lf 16040714439) (lf 7449862207) (lf 26391030824968)) (node (lf 132503030849681) (lf 68725987057741) (lf 3162443) (lf 132503030849681))) (node (node (lf 9731907717) (lf 8389107757) (lf 128108608659625) (lf 138553498501216)) (node (lf 8191210140627843072142) (lf 127008023044231) (lf 9445818464107210014928) (lf 8191210140627843072142)) (node (lf 3288703013) (lf 123709085573265) (lf 1157563658807279808) (lf 3288703013)) (node (lf 1482931) (lf 6510338127) (lf 3178861) (lf 1482931))) (node (node (lf 7674638256168252833928) (lf 12953575611) (lf 9150666052579048063144) (lf 7674638256168252833928)) (node (lf 10773348923201055662084) (lf 745549) (lf 1859795) (lf 10773348923201055662084)) (node (lf 7449485359) (lf 1761367) (lf 3277079) (lf 7449485359)) (node (lf 846776247694688404) (lf 122609976598687) (lf 117657408552976) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 12819308695) (lf 6510329936) (lf 98966650126366)) (node (lf 5570224147) (lf 12819325087) (lf 68727060930637) (lf 5570224147)) (node (lf 99517145063557) (lf 1794255) (lf 141303956054201) (lf 99517145063557)) (node (lf 12819243183) (lf 51682885550102) (lf 3227941) (lf 12819243183))) (node (node (lf 13221666949) (lf 4228358203) (lf 59930162520101) (lf 131952670539816)) (node (lf 1237015) (lf 106115557171361) (lf 1135039063399170220) (lf 1237015)) (node (lf 127004935774343) (lf 1695823) (lf 2072701) (lf 127004935774343)) (node (lf 35737416572945) (lf 6376087579) (lf 3277119) (lf 35737416572945))) (node (node (lf 13356032135) (lf 68723570860085) (lf 128108608413863) (lf 1884262)) (node (lf 180244) (lf 125358017388676) (lf 1974385) (lf 180244)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 141304224751857) (lf 8560118005452542083208)) (node (lf 132503030833297) (lf 139103322218715) (lf 3342667) (lf 132503030833297))) (node (node (lf 96217938927759) (lf 139101174472885) (lf 136904835915945) (lf 138554572243056)) (node (lf 123708011454609) (lf 14564335815) (lf 9445818463007429755056) (lf 123708011454609)) (node (lf 7315365933) (lf 15101206673) (lf 3252619) (lf 7315365933)) (node (lf 1482805) (lf 6376087583) (lf 3211631) (lf 1482805)))) (node (node (node (lf 1089541) (lf 101167016493206) (lf 9445746397716005191888) (lf 123155906297886)) (node (lf 14161207443) (lf 35738289143856) (lf 13429734148748914294828) (lf 14161207443)) (node (lf 125906229436549) (lf 7315529805) (lf 136904768684216) (lf 125906229436549)) (node (lf 16040452263) (lf 999917878962176150) (lf 3309863) (lf 16040452263))) (node (node (lf 2617319431) (lf 12685107379) (lf 59380406452260) (lf 117659824472116)) (node (lf 5838725143) (lf 141300197695649) (lf 62129856897103) (lf 5838725143)) (node (lf 1035923583082487942) (lf 6375989319) (lf 68726725247036) (lf 1035923583082487942)) (node (lf 91880723694654925561987088) (lf 16846151899) (lf 3195205) (lf 91880723694654925561987088))) (node (node (lf 1140924421) (lf 68723839311925) (lf 1071984270166999206) (lf 123159664394326)) (node (lf 102265185853586) (lf 1468220762757849094) (lf 62129789829168) (lf 102265185853586)) (node (lf 483373) (lf 62128917192721) (lf 141304224686273) (lf 483373)) (node (lf 132504104607889) (lf 1826911) (lf 3162451) (lf 132504104607889))) (node (node (lf 927837191354310790) (lf 1564735) (lf 16712016101) (lf 927837191354310790)) (node (lf 29140078370853) (lf 1044953874766020804) (lf 811091) (lf 29140078370853)) (node (lf 11611185293) (lf 6107619411) (lf 3326211) (lf 11611185293)) (node (lf 29140413874196) (lf 105784551419033653416149022) (lf 3252619) (lf 29140413874196)))) (node (node (node (lf 4630683653) (lf 12416622761) (lf 9445746397715736690848) (lf 138549069316126)) (node (lf 172051) (lf 106115691421873) (lf 132507057823949) (lf 172051)) (node (lf 1368103) (lf 5167947789) (lf 8389615707) (lf 1368103)) (node (lf 1450033) (lf 15101272279) (lf 3244331) (lf 1450033))) (node (node (lf 4764917767) (lf 12550824091) (lf 1044961022799544484) (lf 117660629778496)) (node (lf 118208171532435) (lf 9445602264933595480224) (lf 7449927727) (lf 118208171532435)) (node (lf 26391030841380) (lf 7449731087) (lf 1153060609606779068) (lf 26391030841380)) (node (lf 132503030849705) (lf 68725987057755) (lf 3227975) (lf 132503030849705))) (node (node (lf 9731907719) (lf 4094074925) (lf 132506789404901) (lf 138552827412566)) (node (lf 1302559) (lf 15503909063) (lf 141303419363565) (lf 1302559)) (node (lf 1532079) (lf 16174948559) (lf 141303956119745) (lf 1532079)) (node (lf 3959857203) (lf 53332690001999) (lf 3342687) (lf 3959857203))) (node (node (lf 360297316978098184) (lf 4228341791) (lf 136905372803241) (lf 360297316978098184)) (node (lf 55528088969221) (lf 1044953874766020744) (lf 2056419) (lf 55528088969221)) (node (lf 1433647) (lf 14430134419) (lf 3293453) (lf 1433647)) (node (lf 846777897163571364) (lf 123710025162911) (lf 92368640737296) (lf 846777897163571364)))) (node (node (node (lf 13221568645) (lf 16711622825) (lf 194620404039779) (lf 117659019165736)) (node (lf 434197) (lf 106115691323553) (lf 132507057627309) (lf 434197)) (node (lf 1324114368627269638) (lf 15906480325) (lf 16980599003) (lf 1324114368627269638)) (node (lf 35737416605737) (lf 6376104027) (lf 3211569) (lf 35737416605737))) (node (node (lf 13355786375) (lf 35738222026805) (lf 60480052543558) (lf 138551351017536)) (node (lf 14429708439) (lf 178125984538628) (lf 132507191861423) (lf 14429708439)) (node (lf 101716168319113) (lf 16040845519) (lf 8188182622) (lf 101716168319113)) (node (lf 106114751766697) (lf 6510321741) (lf 3195211) (lf 106114751766697))) (node (node (lf 11342520453) (lf 106115557187765) (lf 136905372803303) (lf 126459138850916)) (node (lf 8191210140077751713934) (lf 1035945575865442438) (lf 9445818464107210014896) (lf 8191210140077751713934)) (node (lf 4094042157) (lf 15101206733) (lf 1157561459784024256) (lf 4094042157)) (node (lf 12550840499) (lf 53332689936415) (lf 3195245) (lf 12550840499))) (node (node (lf 1204243) (lf 106115691405471) (lf 1941613) (lf 1204243)) (node (lf 10773348927599370608644) (lf 745551) (lf 1859763) (lf 10773348927599370608644)) (node (lf 4228243495) (lf 52232641372183) (lf 3293463) (lf 4228243495)) (node (lf 846777897163456660) (lf 1843297) (lf 126453501706256) (lf 846777897163456660))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a334c1dd0419 0x13ac2a1466b8a2a 0x19be23482f28cdb 0x113a338c3db070d) (w 0x12b42a0467389fe 0x19de28a852c8ceb 0x19e61fa82d30725 0x93433dc09f03d9)) (q (w 0x2bc338467d89e6 0x193424a86448ce3 0x152431c467f8c92 0x155c31f46818a96) (w 0x562340c6810cba 0x10fa13fc27f050a 0x17cc2df4285883a 0x1a1609284508d07))) (q (q (w 0xe42343c2d708a1 0x145429f468985ae 0x1a36275853e8d17 0x14542a0468f8702) (w 0x1a4e16c83928d23 0x14ea34ac1bf02b1 0x15b42bf4697892a 0x16642ea85c48adb)) (q (w 0x83a2bfc1510602 0xcdc34746998246 0x72c15943338666 0x1a3e1338536866f) (w 0x166e0a885710b35 0x56234dc4f10859 0x17bc2bd469d8a42 0x1a7e25685448af7)))) (q (q (q (w 0x5622c0c5710b01 0x126c29d46a182d2 0x1a960f2800c8d47 0x842353c12508a5) (w 0x11fc29d46a98242 0x1ab628d85428d57 0x83a357c49509b9 0x13b42a146b18a02)) (q (w 0x1ad61e4840e8d67 0x5222ccc59902a1 0x83a35bc469024e 0x1ae609282db0d4a) (w 0x1aee23c81cb0291 0xf0435ec25b0a59 0x1b0607a81f08d7f 0x14aa361c1970529))) (q (q (w 0xebc29246c58a2a 0x1b2629185028d8f 0xe02365c25b03d5 0x1a0c2f346cd87b2) (w 0x9d414946cf8602 0x165c2f785648da3 0x5c425346d3800a 0x56236ac433086e)) (q (w 0x10aa36bc26304d6 0x7740fd46d989d2 0x16e02d814a8db7 0x10b236ec4a10865) (w 0x15c42b746df81ea 0x24e0f080928adf 0x10122b8c1e30a05 0x3d409b46e187b2))))) (q (q (q (q (w 0x1b960f181588dc7 0x1922373c5150a51 0xa52173c2e709ca 0x6a430e46e9849e) (w 0x18b4375c24f052a 0x1bbe244852a8ddb 0x1012376c6ed0c69 0x1b0c17346f18782)) (q (w 0x112c223862d049e 0x87410c86ed0c6a 0xb9e09284470a12 0x101a225c1a90dd1) (w 0x111c28546c3869e 0x159400242e785ce 0x61415945658ace 0x145435e45678316))) (q (q (w 0x1bb602980ca8d7b 0x18361ec83e10c19 0x31a379c59b0bd9 0xc5429446f5814e) (w 0x1be6372820c8def 0x7740fb46fb8256 0x1b4e36981508dfb 0x54237fc2190db5)) (q (w 0x13a421445978b2e 0x17062e083008e03 0x7e2381c25f02b1 0x5b40fc4705804a) (w 0x1c2610c86fc8e0f 0x10d2385c2190cd1 0x1584002470d8946 0xf642a145618ac6)))) (q (q (q (w 0x1c3e05383868ac7 0x1c46053826f0e15 0x31a389c1e30475 0x8f414a4715812a) (w 0x190238cc5370e2f 0x9c4379471b85ae 0x14fc2a181830972 0x1c7604f80cc8de7)) (q (w 0x27c21986c10c89 0x1294316861d049a 0x56428f830905c6 0xdb428182d50a42) (w 0x112416483d90702 0x142c10082190a12 0x49431a812b088e 0x111c285821d0e36))) (q (q (w 0xb2433e86cc8403 0xdb631682d70c82 0x1b341c387110cd9 0x19f6164871b07b2) (w 0x8042a5863506da 0xdb61f0860a8403 0x1b82388c5f10b05 0xb8c287471f8782)) (q (w 0x1914219855d043a 0xb9c1ff847f0902 0x111c22482010c9a 0xf042944447898e) (w 0x111c100864d0893 0x111e100864d0a2a 0x101a390c0a10199 0x1ba40cf86f3065a)))))) (q (q (q (q (q (w 0x155431a843d0a7e 0x111c1ec86490a2a 0x19f431681250c3a 0x1c6c100864d05ce) (w 0xb9e28a86be8403 0xa52223c1d50419 0xf6430f467d8352 0x1ba61f086f08d7f)) (q (w 0x8de11c82370a05 0x8e624482590a55 0x1a0e18086830ba5 0x1c0a38dc1a70529) (w 0x12cc29f470384ca 0x1c9610c850a8e47 0xa52393c3f70821 0x9d42a1472984aa))) (q (q (w 0x13c4215472b87d6 0x10fa397c1ef0e5b 0x292398c38509de 0x5a40fb47338112) (w 0x1cd60b5853509f6 0x14fa39bc06700f5 0x154c2854739895a 0x554145473b88be)) (q (w 0x1084228473d82a6 0x30a3a0c4590e7f 0x7e23a1c009000e 0x1c14384474583ba) (w 0x1c442c9470583ba 0xe3207fc15101fe 0xe42388c37507e2 0x323a3c0b906ee)))) (q (q (q (w 0x29c06247498172 0x10a42748528818b 0x1d36057860a8e97 0x16ba3a7c41d0881) (w 0x11bc28745af8be6 0x44c0fb4751873a 0x83a3a9c15503be 0x130a3aac045008e)) (q (w 0x12dc2bf4757867a 0x108422744b7896a 0x1d6e232850e8eb3 0x12b4267475d873a) (w 0xf241af84188ebf 0x1d8e1fb84168ec3 0x11523b2c4810a55 0xfac30b47678592))) (q (q (w 0x29c10746178cae 0x1dae22c850e8ed3 0x5623b6c0670329 0xaec13e8281038a) (w 0x4ac105476f856a 0x1dce13e81588ee3 0x191a3bac4950a69 0x1a823bbc649095a)) (q (w 0xfc22846a1830e 0x7fc0ef86a0807f 0x1392350c2bb03f2 0x123bcc46d06ca) (w 0x6ec381456f8ade 0x1df6096820e8ef7 0xaec15c82810e05 0xa2e116828a8eff))))) (q (q (q (q (w 0x82a3c0c10f03f5 0x62c1074783831e 0x5640c5c1dd0cd2 0x62c14547858a42) (w 0xb6c17b428b8cd2 0x7ee38381fa8f0f 0x1c1e08b826f0421 0x1922395c5150e55)) (q (w 0x2923c4c5fb0356 0x10ca3c5c00b000e 0x5623c6c4970582 0x9b23c7c26904c2) (w 0x1dba3c8c15302ae 0x10e23bdc77f0ef6 0xad221cc53309ee 0x44a350c2670d42))) (q (q (w 0x19e20b7c02302de 0x16435b4679872e 0x1c1610c87048d6f 0x1cd23bfc39b0a1d) (w 0xfa4199473584d6 0x15ae2b580048667 0x542002c5690009 0x16540a845698b26)) (q (w 0x76e2d181da82a3 0xc022c9c5bd0601 0x170c18045958b7e 0x16f62e283008b47) (w 0xdca180c5c70601 0x176c20f43738b9e 0x107e2ec841e8b7f 0x17922bcc5f10af1)))) (q (q (q (w 0x17c42b445c38be2 0x164e2f885928ad3 0x107a1b9c5f106e5 0x17cc2c2441f8be2) (w 0x17162f985de8b0b 0x16520a8c5f302a1 0x17bc2b945958be6 0x161e2f785868ae7)) (q (w 0x16c22c6c5ef0b19 0x17bc2db45b18bde 0x76e2f781da8b6f 0x168a002c5e90009) (w 0x17542bb45a38bd2 0x16ce2ea85b28aef 0x172a2dcc5d50b71 0x17542b545c78baa))) (q (q (w 0x16f62ea85bc8ad7 0x16422c5c5ab0b15 0x16ac2ba45918b56 0x16862d585a08aeb) (w 0x1cba2d5c6fb0421 0x1a6c0f545cb81ea 0x75c36945cf81ea 0x7b407985d583b2)) (q (w 0xb1417c45d983e2 0xa422edc46d06ca 0xc542bf45df84ea 0x1796215842d02c2) (w 0x6ae0d580530279 0x1dca2f4c0f503d5 0xaec15a81b90386 0x17c614082b88bdf))))))) (q (q (q (q (q (q (w 0x17be2f7878f0372 0x17a22f9c3b50809 0x150234dc76509da 0x940fb46fb8956) (w 0x1d4e3a981df0e5f 0xad439a818702b2 0xafa350c6a10576 0x164c07b87358b5a)) (q (w 0x10223b9c42b0852 0x5ac34e4793869a 0x1b4a34ec53b0a6e 0x19a208cc1190236) (w 0x9bc368860b017e 0x1a823cac1a90526 0x3841b646a184ce 0x1024202834f0bf6))) (q (q (w 0x940b8811286db 0x14dc27d81f703f2 0xdb41da87978a76 0x1e5431a82670d42) (w 0x45c09b436d8262 0x77437e820b01da 0xffc146855e8f2b 0x1d4c0fc4799898e)) (q (w 0x6e40ac475383be 0x12403e41c38386 0x4c4076816f027a 0x70c14182b082df) (w 0xd3c1f085fb0c16 0x1d123cdc409080a 0x784052479d812a 0x5bc0ff81f70042)))) (q (q (q (w 0xb5c1ca402180fa 0x12b429c864709f2 0x101c268847f079e 0x70c010834509a6) (w 0x12402980a70bf6 0xed43ce80cd018e 0x4c413387530f36 0x5be13387448043)) (q (w 0x132426586d90a81 0xf84141860a8387 0x33409a81c3080e 0xac4137816f012a) (w 0x99c3228021032e 0x861b687990c6a 0xc042a282770b35 0xefc1dc83470992))) (q (q (w 0x182c1f08405080e 0x6843c480e102df 0x8415187950336 0x131c3cc863504ce) (w 0xf4c356402186da 0xd1c1a683008387 0xa8e24184cc83c3 0x3321b6c4f90721)) (q (w 0xf542024395813a 0x8610a80208993 0x1ab6268853d080d 0xf4c28d83b90751) (w 0x21404386ad03c2 0x166c04a8565018e 0x3dc02681fd0b2e 0x4dc09d80ed01e2))))) (q (q (q (q (w 0x182c05f8213022e 0x9bc0ee86d104e6 0x6a41498295044e 0x190432280210c6a) (w 0x99c33e86348043 0x15f2010c021047a 0x1e52002c0b3000a 0x17842494087842a)) (q (w 0xa0c04343a98b7a 0xa0c10640878c22 0x77410a80bf0afb 0x45c3b480c68d5b) (w 0x7e40768095026e 0x1b660ee82150dfa 0x31a3a2c3d30809 0x85437e47898152))) (q (q (w 0x25407681fc8f2b 0x1d123cdc1dd0f33 0x1e760f087458772 0x10a421580f7057d) (w 0x15aa3d0c4e90f3f 0x85410647a3812e 0x1e9e13b85428f4b 0x5ba05ec0bd0d25)) (q (w 0x5be0d0819b0d5a 0x18d2349c5150ec9 0x7820b7c1a902de 0x102428b82290b36) (w 0x1dca114c52f0a52 0xd3422484e90a2e 0x112624084d3068e 0x5bc010864d0c8a)))) (q (q (q (w 0x8a4265840882df 0x14415f42298782 0x14b2265c13d085e 0x8a228cc2490a32) (w 0x195c224819b0342 0x86010816f0ca2 0x15020b7c0c10e91 0x1512114c17b02fa)) (q (w 0x7f2224c17b02fa 0xd409c474983ba 0x167a3b9c04d0196 0xc3c0d984910b8a) (w 0x177424845c582c2 0x1eae0b087a98b26 0x6cc3d6c5690b39 0x17262c985c88f5f))) (q (q (w 0x1ab430547b186a6 0x58424847b387c2 0xafc2b785b48f6b 0x7e23dcc0170f6f) (w 0x10123ddc1dd042a 0xa243b647b38f66 0x56425e812b0c16 0x98c2fd86490c8e)) (q (w 0x33404a874904d6 0x10bc20e80ed026a 0x1ec4185830f0852 0x69c31a476d832e) (w 0xcac1f083d30eda 0x5e00b80cc8edb 0x102401087b30ed9 0x1604180476d880a)))))) (q (q (q (q (q (w 0x165a3d9c7730166 0x15020edc22b03b6 0x1db4326422b8972 0xcac124857e8edb) (w 0x57c11483d30812 0x1454294848b0cee 0x122c185874a8f7b 0x10143de876c8e97)) (q (w 0xde01b84428edb 0x1ef60be81790e9d 0x7fa3dfc41d0855 0x10fa3e0c2150e06) (w 0x5a3e1c32f066a 0x99c3dd401780a2 0xd601a80368f8b 0x10a201bc30b057d))) (q (q (w 0x1b5c0fe4429883a 0x1f060ee87c10c7e 0x1f1e10a82670df9 0x1f0606680950f81) (w 0x6cc2cf83bf0b29 0x57409a87c102ee 0xc643d447c981da 0x17962f2842b029e)) (q (w 0x1ea61898319085d 0x1f2e2e080970ac9 0x53c3e6c27b0a81 0x17ac11481b30972) (w 0x16f427485a70b42 0x1efc21585a30602 0xe7c3e487a90f56 0x34403b414f87ba)))) (q (q (q (w 0x20407b80050066 0xcc3d487b28067 0x14c06580cd0102 0xe7c1f083dd029e) (w 0x20c1b940338802 0x107425c40778742 0x14fc0ed832d09ea 0x2042e180770a86)) (q (w 0x32c066859d0a3a 0x57409a81b30f5e 0xda03bc44903ce 0xcb425c85e70b5e) (w 0x10bc27480170a7e 0x171403b87bf0856 0x18d200bc4070892 0x29c3e0818b042a))) (q (q (w 0x179203bc0530196 0x9bc0e1854309d2 0x3b409c81170426 0xd2406580a700ee) (w 0x1124203801700a6 0x843b681dd0066 0xce24e827e802f 0x15fa03bc3190f55)) (q (w 0x8f41488271077e 0x4d406680950e92 0xe7c0cf819901da 0x179c115408387ba) (w 0x13a42bf859504e2 0x20c3d4842b0f7e 0x841cf83dd00ee 0x5c0cf81990eda))))) (q (q (q (q (w 0x3462cd85e28107 0x13a429f414f8f6a 0xee42bf832d0f3e 0x9c40a7859b0b6a) (w 0x2543a4823d0522 0x6640768135019a 0x6ce203830d033e 0x53c03b82710385)) (q (w 0x1efc27486f280ef 0x10aa03bc0770856 0x14fc13884e9029e 0xc3403b832d0a8a) (w 0x8404184070366 0x5c0cf81990eda 0x9c428e8542802f 0x20e1b484e080ef))) (q (q (w 0xd20a7c2d70899 0x106c2154035883a 0x101c196853e8367 0x9c414841db87ba) (w 0x9fe0ee87a48457 0x5a1a4c0290019 0x33200bc76d0782 0x100602687730f32)) (q (w 0x101200bc0170c89 0x1e840ed441b87c2 0xee41df85bd0922 0x15a42cc85ad0bba) (w 0x15a61498295044e 0x132c08f85910b69 0x4dc3d487730f7e 0xa542b480f102ce)))) (q (q (q (w 0x3dc028813c8997 0x15ac04b878881ef 0x9cc14940978b32 0x5c01083c10996) (w 0x132e13f86348043 0x1c5432687c50c69 0x1b62265c4cb014e 0x18d426582810e06)) (q (w 0x8601080170782 0x132e066879b0279 0x84a2b4c26f0a85 0x2fc3054591817e) (w 0x45c0bf8213012e 0xc44180409784de 0x9cc1e980d30b36 0x31c06c8005010a))) (q (q (w 0x4dc0768749012a 0x7741958401012e 0xa4c07b8409080a 0xa5411e82510482) (w 0x25e01080170c6a 0x5dc180848d0b35 0x8f438183d50a5e 0x146435686d90c16)) (q (w 0x1024202832b0e96 0xc4613386d881b3 0x8400b80d90c9a 0x8f433b4021812e) (w 0x36628e8540812f 0x45c09b816301fd 0x2fc265821300a2 0x9d4139861103ba)))))))) (q (q (q (q (q (q (q (w 0x8f4149826f044e 0x5c0f3863b052a 0x8f404340ff8042 0xf04202867707c2) (w 0x16f42f0848e810f 0x10062f684b887ab 0x3fc04383110cc5 0x139a00bc0170042)) (q (w 0x8aa010c2b70066 0x67c2cc40338486 0x4ac22740878332 0x5c32040ff897a) (w 0x8ae2458528802f 0xc4616c80c10721 0xada03bc0770afd 0x82265c1cf01c2))) (q (q (w 0x153c0e7836901c2 0x1466255853e8043 0xbda297c2c90725 0x14d22cac46105ae) (w 0x1c14089459d8a42 0x14d22d0c2190dfa 0x1cf42d045a3893a 0x14b2145c70b0516)) (q (w 0x16f22d3c3c104aa 0x169a2d6c3dd07a6 0xf4c2e045a78a2a 0x6ec0ac45af87ba) (w 0xb4c18445c3838a 0x179610c80168b8b 0xa522f3c2c305f1 0x7c17745eb84a6)))) (q (q (q (w 0xb1c177401f85ee 0x9d41f0854485ef 0x14c4382800c8bdb 0x19f432445318a06) (w 0x18d40068705047a 0xe6c28784750e8e 0x1b66098828b0182 0x1b6405c83890a61)) (q (w 0x108c098828b0182 0xffc2ae81dd08ca 0xa2e1cd850f08ea 0x7ea1c4c0a50dfd) (w 0x1c1c48113014a 0x62c107812f0016 0x4c40ee828b017e 0xe6c2f2850f08ca))) (q (q (w 0x1cbc0fc400b802e 0xa2e28a867483f7 0xe6c00582190a19 0xeac292400b802e) (w 0x1d3c09984ce8713 0xf8429f43ab8856 0xb6406083928a63 0x12b428a853085b3)) (q (w 0x152c323864d0c16 0x1434356850f08ca 0x1554324839b0446 0x2c1cd82230a1a) (w 0x1512005c641002e 0x12b41d5401784ea 0x1ef41494223883a 0x14c63e184068757))))) (q (q (q (q (w 0x10fa2f2c039059d 0x14c433ac32d0652 0x68e0d182948a63 0x82a1efc3df080d) (w 0x93c29546d98242 0x1bfe2ee848e8de7 0x14ca385c4ad0d15 0xf401f472f892a)) (q (w 0x1d2624b84e6807f 0x1d2e2268201089d 0x10ca3a7c46b0a15 0x1e0a3b6c4590842) (w 0x4b43a047738322 0x1e26021812e8f07 0xce23ccc4590a15 0xb5c17743338666))) (q (q (w 0x11bc3bf43398736 0x1d6e1cd875a8eff 0x1afc1f086ad0c09 0x1e7e0c2812e8f37) (w 0x17ba3d0c36509cd 0xf4420245ef81ce 0xabc20847a5876e 0xabe1fa8355081e)) (q (w 0x31a208c4210a05 0xe5c20747a9813e 0xb5422647ab86ca 0x53e210814e8f5f) (w 0xbd23d9c1710221 0x7c17b42f585ae 0xd941cb849b05ef 0x69c14947b58f42)))) (q (q (q (w 0x1f0e1ce85088f83 0x14223e4c45f0a11 0x1141c747cf88b2 0x9a429b4045871a) (w 0x2f61fb80bc8fa3 0x16723e9c1970da1 0x5d4253459d892a 0x1f5e21084368fab)) (q (w 0x1bba3ecc5510d1d 0x49c0a346ef84a6 0x1f6e1ba838e824f 0x13f421b87b30865) (w 0x1f761b282f88f67 0x1a5a3efc125028d 0x49410746978a9a 0x11a402f81468fc3))) (q (q (w 0x1f9612782908fc7 0xbbc00f831f058d 0x1fa60c484c28fcf 0x1fae08481df03ed) (w 0x44234ac1b50d29 0x108434247ed8052 0xd541af83088fdf 0x17562ea81ec8fe3)) (q (w 0xb423f7c45d0fdd 0x19b41c147f38652 0x19da3fac3eb04ea 0x30434c47f7876a) (w 0x1fe602981388d33 0x1d623fac0af0fe9 0x8f42ef47598256 0x1a3634683828ff7)))))) (q (q (q (q (q (w 0x1c323fec0530199 0x4040a147ff821a 0x200e0c487569003 0x201628a83d90a7d) (w 0x97e110825f0fd5 0x82a3f5c1030295 0x87c287480783c6 0x1aae11e86aa9013)) (q (w 0x76c19484eb0d99 0x11d623a85089017 0x126e24d836309cd 0x2f2284c3230fa9) (w 0xe5c15740bd872e 0x1dee10a877a855f 0x17ba115c30d0455 0x15343da45ef8aa2))) (q (q (w 0x1f5608087c68f6b 0x1e8a36fc41d0dbd 0x3ec0f747a3813a 0x46c0268138901b) (w 0x204610f850a901f 0x204e24e81c709cd 0x178240ac4230a05 0xc7c29d45c78b8e)) (q (w 0xdc40558384902f 0x11de23b88109033 0x33406580810f71 0x206e05583828103) (w 0x100a40ec60d0809 0x134240fc3a1074a 0xea20c0c1790302 0x208626684d102c2)))) (q (q (q (w 0x14fa411c2d70e21 0x1a32412c51b07c6 0xe0a1f5c0af07d6 0xb421f2c0af07ca) (w 0xfa42bf45bb8b76 0xc34202482787c6 0x11c44044829880e 0x11de2a384769057)) (q (w 0x83a416c45b029d 0x1174227482f8ce6 0x187a418c421024a 0x1622419c65101ea) (w 0x4441ac0fd0ad6 0x165c2c6811c906f 0x11ec1cd8808823b 0x20ee2b783009073))) (q (q (w 0x20f61bb80b9071d 0xf2a40bc31d102d 0x20fe29a853b0a3e 0x50a420c0f503dd) (w 0x20d2421c149003a 0x21160f581ed002a 0x5ae0b9816b056d 0x12c429f832b0999)) (q (w 0x212605780c6908f 0x12e2425c2170df9 0x29c3d444b982fa 0x17262e48350909b) (w 0x15fa297c52f0889 0x2643dc44898912 0x82c3c4820c909f 0x3d404f81f08f13))))) (q (q (q (q (w 0x16ee2b785ba90a3 0x1c3e10982c90e1d 0x1fb621a87ed0865 0x143a429c37109e9) (w 0x1ac41c74855873a 0x215e1da86e08d63 0x216610b81dd0415 0x58e0b181670855)) (q (w 0x4660eb81d90231 0x163a42dc24d0cf9 0x4cc220458f8ad6 0x21761e785448267) (w 0x217e24284830afd 0x21861ee84b50a7d 0x1012431c0510e41 0x9c406c4865876e))) (q (q (w 0x1c9e1cb872690cf 0x21a619584b109a1 0x4ea435c5a504f5 0xbc09b486d82fe) (w 0xe7c294486f827a 0xedc0f048718a2e 0x15ba439c405080e 0x15fa43ac0ab0162)) (q (w 0x86c15c487782be 0x21ee1b3841490f3 0x133243ec26f0521 0xc362438529061a) (w 0x166243fc1d503d9 0x21e2440c27304e2 0x3bc2ec48798506 0xdac271488383e2)))) (q (q (q (w 0x2216274844086d7 0x15fa443c4ad0e72 0x1e742034889865a 0x5fc0c184409117) (w 0x13405880c8911b 0xe8e1d184f4911f 0xfa41c083310d15 0x1236246852a8663)) (q (w 0x4e409e8179023d 0x1f1c01280a48273 0x2ac06340258f8a 0x99c2a887969123) (w 0x14e4289853e9127 0x225e0c1827a912b 0x226612580f903e1 0x139a246c2530919))) (q (q (w 0x1a7a44dc49508da 0x114234fc8870e0e 0x15a4106412d825a 0xa040ac45698a26) (w 0x221e106870784fa 0x2276077824b03e1 0x12423d3c51d0f4d 0x3d42e581f102ce)) (q (w 0x22862598544913f 0x228e28e82270a85 0x229624a846d0875 0x95e077825703e1) (w 0x10ca453c4f70865 0x1dea22bc42108ae 0x6a426948a98ab2 0x22b624e855e9157))))))) (q (q (q (q (q (q (w 0x1c0a457c1cb10f1 0x98434a48b18242 0xad413e86949167 0x1a542f842bb8576) (w 0x17c615d82610f1e 0x16623ebc45d0fad 0x10b245ac23f0496 0xb5433748b7883a)) (q (w 0x11e43d042d586b2 0x73423c814886b3 0x19be240842e839b 0x56245cc04b0195) (w 0x1ea20dbc1b70382 0x42442541c1815e 0xa2414381589097 0xa264598878850f))) (q (q (w 0x13920b6c16d0a75 0x1a1243cc36508f2 0x22ce23487e109fe 0xaea45dc1250415) (w 0xa262a880e50512 0x15020dbc1b70291 0x1d5c41842bb8966 0x78c0db47ef8fde)) (q (w 0x49445987e105d2 0x12e414741b788f2 0x8a414744b98a82 0x22fe25984ce917b) (w 0x7ba35cc6b91165 0x170c15b48b381fa 0x11ee23d88549183 0xbc242ac757089d)))) (q (q (q (w 0x1d5a461c35f0586 0x1a142878191036e 0x13fc10884670ce6 0x119c28541b7841e) (w 0xb7e16f82f2918b 0x113a0e6c0610399 0x12fc27148c7897a 0x49e2348126897f)) (q (w 0x22fa217c485085d 0x16409348c98452 0x77c0808158824f 0x12220efc1f903fe) (w 0xb0421d41ff890e 0xf24184443b892e 0x9cc45e4489878e 0x6de09281b6917b))) (q (q (w 0x232e05a80bb0019 0x201a068c0d1091d 0x139a150c6950542 0x11c440848cd86c2) (w 0x231610f88c488e3 0x49434282e90291 0xb34165883a919f 0x1fbc0c882109077)) (q (w 0x2282468c1251062 0x1f7a450c5991102 0x6d434e48d388d2 0x78c463815891ab) (w 0x235e143821309fe 0x128416088a70a65 0x236600881f0914f 0x1cc20dbc21f036d))))) (q (q (q (q (w 0x1a7a398c0b1059a 0x1e5a46dc383014e 0x103613386a1081a 0x2940978089041d) (w 0x1f0a3c5c78b02a6 0x14c064479788ca 0x1cce39988868f87 0x237610585670f11)) (q (w 0x1aae0f886ab0b95 0x139246bc12b11ad 0x43c21b48df8976 0xd5c27348e1858a) (w 0x147c2e182c10612 0x1a540a448e38866 0x167427b88e291cb 0x1f12471c4950eea))) (q (q (w 0x42c3eb48e7812a 0x6243ac47d7858a 0x215642a84508313 0x238a474c7070415) (w 0x86c14448e388da 0x23b63ea870691d7 0x220a44dc3651135 0x16742e148ef82ee)) (q (w 0x1b7616086dc91e3 0x14da46fc35711bd 0x12740ac45f38be6 0x148407f853b11e7) (w 0x1eba47ac53709ee 0x61426f47af8976 0x17ce1ec85f291ef 0x139a47bc18f11ed)))) (q (q (q (w 0x1fb421a82ed02d2 0x562176c46b0866 0x11ae27b852101fe 0xea247cc2870b55) (w 0x13406548fb868e 0x23fe2c7811e91fb 0x5b6251816d0e19 0x8ec04883b106f5)) (q (w 0x208a11dc1e30ae2 0x11b421d43b1872e 0x126e2a6849a8877 0x226a030c06105a9) (w 0x11843d742d58a9a 0xf961b783e48ae3 0xa822f8c21b0be1 0x11a446742a1855a))) (q (q (w 0x1c3616a87b4855b 0x10322b4c4fb0ad1 0x1d543c1440d8aa2 0x1e5e2a487968eab) (w 0x1c140fc878b0b41 0x23ca382c1dd0432 0x1e2e29b853b0a42 0x1f220b3c167099d)) (q (w 0x1b5c0ef47af8a8e 0x1ed627f820c83bf 0x12ac109826f0a89 0x29c228845309fe) (w 0xf6436683830592 0x1fbe0c887ee9047 0x191444dc6c10c39 0x23ce31688cf849a)))))) (q (q (q (q (q (w 0x7ba355c0f50d55 0x2204149490183b2 0x15ac44e88809207 0x14402689010526) (w 0x228411f828e920b 0x2414077856b1102 0x22440d4804d00a2 0x175211fc0cd07b2)) (q (w 0xa3e44c81f101f6 0x16f43f983a10701 0x220414847f38b72 0x192c3cb86429133) (w 0x47e017811e920b 0x1ebc2a3849505d9 0x8fc32447af8842 0x192c47989050f5e))) (q (q (w 0x142a11fc62d0c3a 0x119431a854b043a 0x12f4272423f847e 0x840e7850b8f1e) (w 0x8fe11f864a8043 0x6e615b81b90d39 0x4d40f8464b847a 0x118447a4135852a)) (q (w 0x15a61ec85688d3b 0x215c09a823d0a6e 0x23ce06680c7014e 0x29c1b4881311f1) (w 0x11843fe80c70bf2 0x1fd430388f30c66 0x13ec2f9481391e6 0x31c13780a7041a)))) (q (q (q (w 0x6a414a823d0526 0x5cc29945f39026 0x1b841da85690a6e 0x31c30280a711f2) (w 0xa3411285f31092 0x822f9c23f0a0a 0x116c0b6402188c2 0x182431d88f90842)) (q (w 0x31c05380af0d56 0x5b6282862b044a 0x7b427284ed0a31 0x118434e823d054a) (w 0xa9439b878e8a33 0x146430080e10372 0x15a43e841b98506 0xf6414181b90b56))) (q (q (w 0x73c28588f48373 0x6e430a85f508c2 0x181c01085f88373 0x101c1a281b90c66) (w 0x31c02480a707b2 0x782010c7fd019a 0x16ec366836f0ade 0x6e61ec8407068e)) (q (w 0x33406380510156 0x5b421e8021111e 0x21242f986e1076a 0x235c3c74021847e) (w 0x5b6230869d04d2 0x44070864b03e1 0x189c1a781b90bee 0xb405383b502da))))) (q (q (q (q (w 0x3340638405080e 0x181435f82831122 0xdf401086190c36 0x8642485f3087a) (w 0x5b611e88ef0f1d 0xa961ff85051159 0x7b4315856b1131 0xa9429c823d06df)) (q (w 0x56c10681d509f6 0xdbc2768562854b 0x157c24e8539047a 0x56c152826f0ad2) (w 0x841ff885711f2 0x2ac0668051111e 0x141411280c7014e 0x66448142a5847e))) (q (q (w 0x22742b58135116a 0xa94304860706df 0x33406380510156 0x111a152c849111e) (w 0x93414881ed04de 0x186430d80c7014e 0x8fc2828225054a 0x8fe4058406844b)) (q (w 0xefc2b783d90602 0x14405586e10772 0xa9644780cd018e 0x13b435988970a7d) (w 0x16a40f881ef1146 0xd1c0dc87f30022 0x10144148407005a 0x189c44880cd018e)))) (q (q (q (w 0x153c15286190d7e 0x10f41be8225051a 0x84a010c8490042 0x7b4383812b03aa) (w 0x6e611e82690f1e 0x2ac028836f0c69 0x18b430e80cd0162 0x3cc09c4225818e)) (q (w 0xfe403480dc8273 0x191422d88a680d3 0x21ec1f983090d56 0x39c14180690912) (w 0x29c05785fb0c16 0x187406680c700a6 0x8431686430aa2 0x9341484021844a))) (q (q (w 0x1bd443e821280d3 0x512112c1ed03aa 0x152c46241458fd2 0x14d40b88142854b) (w 0x84427d829f0e0e 0x17c4092821b0fc2 0x896126822486df 0x8921fcc8490c0d)) (q (w 0x6944404225824a 0x114c339870e834b 0x19b429f826f0956 0x111e1ec882309d6) (w 0x1a14076833d0289 0x75427f867303de 0x17c0064145824a 0x7940a2803f09f7))))))))) (q (q (q (q (q (q (q (q (w 0x40c3ef414589fe 0x2d40068207050e 0x1fbc41845058176 0x18d4112862c8a17) (w 0x9442cc42258042 0x69414a45198482 0x3e42ea41a58522 0x6e41b7455f83e2)) (q (w 0xfe40dcc0c7014e 0xa262a8821b0512 0x1240a287690191 0x6e42a782a10292) (w 0x18c20a2c21b024a 0xa240928145088e 0x86010822508d2 0x84a0a2c0130859))) (q (q (w 0x75c0f641b983c6 0x115427f820a844b 0x19b416484ab04de 0xa261c183870d1a) (w 0x19b425587670701 0x57414a42c98a8a 0x133a125c24b03e2 0x27c010436f861e)) (q (w 0x2c447e40218c5a 0x94412088a087f3 0x9c404341a5834a 0x10062cd840088ab) (w 0x1ee22b1c0a31019 0x1efa2b4c1f103b2 0x13bc1c045a981ea 0x72c11082b28703)))) (q (q (q (w 0x19642d4865a8be7 0x170c25f45a98c42 0x1e2a25fc2610f1e 0x27c35545f58f1e) (w 0x17e61aa840e8bef 0x138a286c21d0a19 0xd6c25f4601898a 0x12fe0f3802086b7)) (q (w 0x102204ec09d018d 0x6641494607877e 0x182604f87fc8333 0x237a0d1c2510345) (w 0x9cc0cc461588c2 0x6f60de81588333 0x47e09e811f026d 0x20a40d287450b79))) (q (q (w 0x1ce427588da834b 0x16f6473884889d7 0x26c051811b0add 0xea40778257026e) (w 0x2094268830f0602 0x181a04dc4ad0ebe 0x15a42e740a3869a 0x21d208dc0f50bd2)) (q (w 0x3340f0856980a2 0x173e2038745018e 0x1343e545e9813e 0x181e43a80c70196) (w 0x181c1cac0510729 0x12bc16582848c0f 0x8fe1ec823e850b 0x946128819f0529))))) (q (q (q (q (w 0x1012257c6070601 0x2092303c3d10772 0x9e42a24619895a 0x28404c856e8c37) (w 0x1c8407d81448c43 0x23b42a785f2828b 0x2c441a45f384ce 0x31c12581f103b2)) (q (w 0x18ae126809f03da 0x18ac318c8d90199 0x201a315c24d013e 0x1152319c8e504fa) (w 0x33414882950f46 0x1e8c448856a88ab 0xa5413880870c97 0x8c088466d8522))) (q (q (w 0x19ce3d185188047 0x13b4274813303dd 0x5442d2827b0a82 0x27c4478883048a) (w 0x1a3601e82128267 0xd5e1ab83610611 0xb3605882cd070d 0xa3a34ec3711035)) (q (w 0x9343d482730162 0x1c4a034c069013e 0x2c406546ab84fa 0x49442c445588aa) (w 0x1ac4137885c8d7f 0x9d43f246b18422 0x15f610e857c8d9b 0x197632e85530ccd)))) (q (q (q (w 0xe0633a832b0701 0x1c6233ac559115d 0x17ec1b28649035a 0x6b61e3851f0c6a) (w 0x104c072840f01c6 0x20f432046f5878e 0x3a4347862d0382 0x104c1d98231019e)) (q (w 0x103c1b386f50c16 0x33e28f83c70a6e 0x3a434781c10c59 0x33c1ba86410c16) (w 0xd9c37a84130a3e 0x15ba067c3c7081e 0x3a618080a9015a 0x1872118c21b0d51))) (q (q (w 0x6b42fd88eb00a6 0x704305841510f6 0x18b41e3809f019a 0x4d431543b38c82) (w 0x39431a8069049a 0x70430580cd0766 0x1a6320862d013e 0x85c0ee82870db1)) (q (w 0x9ac029861d026b 0x147c1e385370dae 0x18721d9c0e30bf6 0x8f41d9813508aa) (w 0xf1c29b86d704d6 0x21ec0d641358a3e 0x1fd43058135082a 0xf1c03487d90c6a)))))) (q (q (q (q (q (w 0x33c1cb86410a3e 0xfc41cb80ce80d3 0x10c408a41358aa2 0x30a0a0c1490282) (w 0x1d0c0f2814100b2 0x1e3c09086a90416 0x14cc13482990552 0x187a061c68f0a6e)) (q (w 0x1a3c31785fd0c12 0x4d407280c301ce 0x30e28f83c70aa2 0x50631681c10c15) (w 0x147c1e3868f0186 0x14da061c0e50aa2 0x147c1e380c3054e 0x5b429b40c38aa2))) (q (q (w 0x18bc04f80cd009a 0x147c1e3861f0d1e 0x4d42a885f10aa2 0xfcc0a040c38186) (w 0xf1c34780c300d2 0x1b8a034c5510a3e 0xadc0cb80f70232 0x95c3238283047a)) (q (w 0x840a081f103de 0x18740f380f5013e 0x17c410a86a08187 0x18b406186448233) (w 0x1544061c5f10232 0x1dd424a835a826b 0x66c099416d8aa2 0x27c0e082570136)))) (q (q (q (w 0x1924099c7770137 0x149c244832702da 0x17c430e8135084a 0x191c146862d0aa2) (w 0xc9c099416d8042 0x14cc32484a10612 0x18b4323816d0e5e 0x1a414685270042)) (q (w 0x17c430e8135084a 0x1c1c15a41338aa2 0x1f1c10a8267021a 0x154409a813302db) (w 0x1ce41f4809a8267 0x109429386490eee 0x18b42f8861d0c8e 0xb5204dc28d02da))) (q (q (w 0x5b4010809b0b86 0x4cc29085130aa2 0x182a04dc5510186 0x30e04d80e50b7a) (w 0x2bc06187a90c59 0x26e04d80e50c16 0x23c40e885670415 0x154408687070566)) (q (w 0x17bc3e381dd04ce 0x20f401240c3842a 0x224c206840b0c82 0x154410a80c30232) (w 0xb4c1c640c38136 0x19142a885f68233 0x16cc1ca82be8267 0x27c263889f0bc2))))) (q (q (q (q (w 0x39c1cb8416826b 0x19240d585fb06ba 0x13c42168315026a 0x27c07a85cb1082) (w 0x18b4099848907ea 0x149c320861d0c8a 0x4ce04d80c30aa2 0x29c07387c30bf5)) (q (w 0xfd41aa8679082e 0xe5c2a88489013e 0x1284153853a826b 0x4d415783090ec2) (w 0x4d61cb80690aa2 0x14ec21c82690045 0xd7c16084a1064a 0xfd42fc40238aa2))) (q (q (w 0x1544011830902db 0x31433c4023872e 0x14c0118489013e 0x1a409a85ef0bf6) (w 0x30c320862d0c3a 0x10a2011c1330136 0x191c27c853508fe 0xb4c01488d3071a)) (q (w 0xb1c1fa839700be 0x154415e88170612 0x30e322821b00d2 0xb4c17882d909f5) (w 0x3161fa883d06aa 0x129438388d50565 0x31418484890a76 0x154403480c3072e)))) (q (q (q (w 0x128429d40c38436 0x32099c3090912 0x31416282d9107a 0x30c09983f5072e) (w 0x82a034c55100d2 0xa643c7812110fe 0x18b404f8069047a 0x1a610d85510be2)) (q (w 0x1f5401280b9110d 0x86c320806903ba 0x1e3a011c09b0046 0x9610d82990d52) (w 0x13e41fa83970231 0x26e00f800c80d3 0xd5416982d9107a 0x33a061c3f5072e))) (q (q (w 0xdb429940c587e2 0xf742588544819f 0x4ce073807a8233 0x32c01780310885) (w 0x178c249402f806a 0xd3415140358b36 0x6ae22c8436826b 0x4ac2d58191105d)) (q (w 0x78c2e141ad82a6 0xa663c482b903a3 0xa8e10f84670fbd 0x1f22153c0e50ce9) (w 0x1a0c1f742b58aa6 0xc963d681ae85b3 0xd5622085e5087d 0xd6e07d872d1019))))))) (q (q (q (q (q (q (w 0x1c9a1aec0e50ec5 0x63c261436786ce 0x32a1c6c451089a 0x16dc1aa43b38092) (w 0xfce23786d486ab 0x15fa205c4810b95 0xeec124825d1192 0x112206c7650786)) (q (w 0x211c206404587e2 0x103624085150dce 0xeae20e888d0755 0x10220efc1df0ab9) (w 0x15543a74413877a 0xfec3ed4417843a 0x10c612781ea87f7 0xe4a21cc6e5110d))) (q (q (w 0x7c2221c33d067e 0x6c2226c09f04b6 0x15ac2cf80b11172 0xa440bd859902a2) (w 0xfc43ed40b1852a 0x6ae21081aa88ab 0x124e0af815d03e1 0x1ba250c49f1199)) (q (w 0x6a4368406f8326 0x13ee0d48728894b 0x1a2a20ac7f70829 0x6ec26245338956) (w 0x5743df44dd89ba 0x16a29bc4850ebe 0x744159405b8392 0x74626e84e68393)))) (q (q (q (w 0xe74232821d0a21 0xd843a444dd8aae 0x6e613e81b889cf 0x14460dd878f11e1) (w 0x1ba22bc49708ad 0x153c288406f8682 0x116c0c784508a23 0x130426182d70842)) (q (w 0x154638085428983 0x16ae0f280b9041d 0xdae0e7855906d5 0x130a2dbc15f0525) (w 0xbc36945bd8322 0xe022f1c41d0f7a 0xbac1c843818652 0x17be04f862e8bcb))) (q (q (w 0x15922fcc013057d 0x4b2317c0a9015a 0xde4364467585b6 0x8142de844e8d07) (w 0x1a3e0ee823b03f2 0x7740fc82090125 0x1d640c882128127 0x1e3434741918256)) (q (w 0x84c19e822d0612 0x13e40ee842108a2 0xde4047808b06ee 0x8b410281f88d1f) (w 0x15c4184422d83ba 0x10dc21a831f094e 0x19a413181f3086f 0x13e40aa84210476))))) (q (q (q (q (w 0x7ce1bc808f06ee 0x7cc116868f089d 0xc220f9c4210116 0x113c19e87570f1a) (w 0x7cc281852308a2 0x8b60ab842103ba 0x22433481f5086d 0x148c11a822d0126)) (q (w 0x140c11b85210466 0x774210815503e6 0x7ce12a86348127 0x193428185130a56) (w 0x5cc0fe87950116 0x4343ff843508fe 0x774210812b02b2 0x12642de408b8126))) (q (q (w 0x83c0ac81f5086a 0x77404481910426 0x113c228833d0126 0x7f20fac4210116) (w 0x8b6086843502e6 0x8ce36e851f0611 0x183a11ac60d0d15 0x8d431c864f0e56)) (q (w 0xb84171840f0c9a 0xe2418283af0daa 0x140c119855b0a4a 0x86405c80b5011e) (w 0x231c3b98191042a 0x12ac0fa822d02b2 0x22c228844f067a 0x22e0ee84210126)))) (q (q (q (w 0x22c00684210ce9 0x4b2045c42111c2 0x116c045409385ba 0x149418384c28117) (w 0x1c0c0868794825b 0x3043be41f58e0e 0x1d5c0ab8524845b 0x8d60d387288467)) (q (w 0x14ac25c83190d9d 0x14b41cf85150cee 0x1a4433583350a2a 0x12542368434846f) (w 0x19ac0c1868a8477 0x8c6140823085bb 0x1120b6c39702d9 0x38c1b3404586ea))) (q (q (w 0xcf623684e685c3 0x238a0fac28103e9 0x153c2fa43678a9e 0xebe04c890086f3) (w 0x9f438386951001 0x82a207c1250d7e 0x142c33a800d011a 0x23621088d1024a)) (q (w 0x10de0f287d70019 0x12e6383821b1175 0x14b2160c2c108ad 0x10aa22bc517073e) (w 0x854474415d82ba 0x13e612d867a89cf 0x145e210845b0d0d 0xcae196832b0d15)))))) (q (q (q (q (q (w 0x5fe0bf81830889 0x22ea0c1c21f0c51 0xcb63a18505043e 0x60e0c1847b0c51) (w 0xbbe177831d05ed 0xbde31f86810a19 0x19741ce84750ccd 0x216c0c1447587fe)) (q (w 0xe741ff82f708ea 0x24182837a88f7 0x11bc27e87b307e6 0x4c438b87048013) (w 0x1d4423a875d0352 0xbdc0c1862d0432 0x60e1ff839d08f6 0x50a17bc2190eb9))) (q (q (w 0x884084825f0d2a 0x97e02f87ea8443 0x78c40486950559 0x52a1bdc21f09fe) (w 0x1e442b343f38216 0xec43f8801e88df 0x11d60ee820e8763 0x33223dc1250c65)) (q (w 0x17aa282c0c70ad2 0x784209419f833e 0xf5c1e883010827 0xc8c25443d190e6) (w 0xf6416e417582ea 0x14362c987348647 0x17e219cc4650671 0x1ee404085050b6a)))) (q (q (q (w 0x1dcc3c4408187f2 0x6f60e381bc8a47 0x1f3a0e3c05f0bcd 0x40c3f1455b8aba) (w 0xe541fc866c8acf 0x164e04e883a8ad3 0xef4201830f0a51 0x2bc34e85928807)) (q (w 0x2302294c3db0ce2 0x17c1f945938a9e 0x13440b0832487e7 0x1d4c2e14325899a) (w 0x14460e582670a22 0x22222dec54d0d5d 0x1e9c414840702be 0x177c2f684490386))) (q (q (w 0x18b20e1c2750526 0x99c31644498e06 0x17ae18986f68bcf 0x10b421583150101) (w 0x17b62a686b48103 0xcd42bf82bb07a9 0x13e21eac66b0a82 0x142c10545f583aa)) (q (w 0x16e4167450b824a 0x183637685fa859f 0x182a319c0f50899 0x197605380af0afa) (w 0x3aa110c8b10441 0x207202dc10700b6 0x14a42dd41078782 0x101c41483290062))))) (q (q (q (q (w 0x32c04e83870d3a 0xc6437f40318f4a 0x95c36280f50ac2 0x96c226888f0cee) (w 0x18b204ec62d013e 0x3cc04e4319842a 0x3ce27c844d03b2 0xbc2194c1d910a5)) (q (w 0x11ea01ec047007a 0x12a2023c21b08d2 0x1e841f981c704be 0x8c10d81cb08f2) (w 0x10e20e3c3650ab2 0x1c1c13f821108de 0x9b41178788870f 0x72446e422f8f22))) (q (q (w 0x9b61d988c28393 0xfd41f8838b0612 0x15641c380a7072e 0xc8425443b38046) (w 0x148c0ee822e8873 0xaa43d084e308c2 0x11be1b285590046 0x11ee23082d7003d)) (q (w 0xd9406184c509c9 0xc1c1e6816c8187 0xd0a0b6c4c50606 0xaa169c2d307ea) (w 0x29c17282eb0e2a 0xb4c18484550e22 0x138c24f817502e2 0xa0403580c302da)))) (q (q (q (w 0x724073829f0e0e 0x15641ae80070ede 0x71c1b2847b0046 0x5b4271402b872e) (w 0xa0414b8173053f 0xd942ac80230e0e 0x6ec1548298852f 0x11bc0a9816c8533)) (q (w 0xae41b2802309c6 0xecc3d5416d8ab2 0x8c2ac81730872 0xa5c14c816c8553) (w 0x6c36d416d8ab2 0xaa4117810f0bb6 0x8c0e4816d02e6 0xe5c0e3836508f6))) (q (q (w 0x11b4015401b8ab2 0xa0414b85c30186 0x11ec2ac801b04fa 0x138a00dc365072e) (w 0x106426283090642 0xa6c14e867908aa 0x11ec2ac82070502 0x140a015c365072e)) (q (w 0xc241ba84550406 0xe24073806b05a6 0x10e4190815502d6 0xe5c1ae80070046) (w 0x43e12d86c480d7 0x6e4053838b04d9 0xfc4184849f02b2 0x135403587ab055e)))))))) (q (q (q (q (q (q (q (w 0x4bc00d802b0ab2 0x11b421181c7000e 0xa7c1b2839708f6 0x11ec2ac80230186) (w 0x18b2035c365072e 0xed4011864d0d7a 0xf3c29984e28187 0x5b61b287ab02d7)) (q (w 0x5b40b9c47f021d 0x18a4304860282db 0x18b40e380c302da 0xe5c3c882b701ce) (w 0x156410a802300d6 0x1932015c01b0056 0xaac20c83b50d7a 0x6c10a862d0056))) (q (q (w 0x8c2ac8365072e 0xae04f862c8037 0x1282035c0530bf5 0x3b422640c3838a) (w 0x191412d86c082db 0x6e60f3802b0c3a 0x5b60dc816d0875 0x11e402f804705bd)) (q (w 0x11e1618303000e 0x6c326836502da 0x183430e416d8046 0x19040e4c74d038f) (w 0x18b445480e501ce 0x6c1b2804702da 0xdac3bc8174808f 0x17403e807b00de)))) (q (q (q (w 0xd942ac80e7039e 0x12ac1f54007800e 0x72430581cb10f2 0xfcc254406f8ab2) (w 0x72c23c835904be 0x1ee2ac80230436 0x1c037c06f0c81 0x76404e40078046)) (q (w 0x190430e862d09f2 0x1ec00380e50ef6 0x3c00d80470c9a 0x1e32485590046) (w 0x193432080f30c39 0x1dec31682a70046 0x182a007c55901ca 0x6e01586411092))) (q (q (w 0x6c45480e700dd 0x3e324800f0037 0x1712023c4550611 0xe5c05c874708aa) (w 0x11433c830880df 0x32022c3970182 0x1c007804500de 0x106415584e2801f)) (q (w 0xf4262831d063e 0x1564109820d0252 0x1404060830306ca 0x180201ec3970622) (w 0x1c1c14085c3093e 0x156401e804584fa 0x11201ec30306ca 0x149440a40458606))))) (q (q (q (q (w 0x4bc3cf8157067a 0x11410983050046 0x2e42ac836506ee 0x10f401e800d03ca) (w 0x2e4022820d0436 0x10f401e800d03ca 0xe1a03dc3650ab2 0x86c23c80c302de)) (q (w 0x180203ec5590046 0x714250849f08c2 0x1564011838702a6 0x17fa04ec30306ca) (w 0x1e7c0c681330ff2 0x1141098117025e 0x340f283770bca 0x197c01e862501ea))) (q (q (w 0xd942ac846d08c2 0x27410a862d072e 0x5cc0e8403d80fa 0xc0c1b280230cca) (w 0x8542ac803d0c5a 0x1a34006407d813a 0x1a242ca87470a02 0x30c383807d05ae)) (q (w 0xe5c1b28559007a 0x17f201ec07b02de 0x1ee0e4861f0dda 0x1aea03ec1cf0265) (w 0xec03e807b0436 0xd9405d80430082 0x2d400d403b814e 0x21e201dc03b001a)))) (q (q (q (w 0x72c35c8231098a 0x10e18185590436 0x1b1420a847f02d5 0xd942ac82b7047a) (w 0x6e203dc0230c9a 0x1ec0e281110876 0xa0c072877b0c5a 0x8c32680430036)) (q (w 0x3c01e803b0ab2 0x172a003c649000e 0x86c19b400f88fe 0x1b140b281f08037) (w 0x884425403b84b2 0x12dc1aa85ae807b 0x19dc115825d0492 0x194c328841d0812))) (q (q (w 0xf741e983d90a2a 0x3402d82b08087 0x1a64356827f0172 0x150202dc21503ba) (w 0x974124826f096e 0x102433b805b0456 0x1ab404b86130c22 0x11e4207803d0086)) (q (w 0xf8428a82150396 0x171c247403d87a6 0x10243fe830f06a6 0x9743dd80950dce) (w 0x2c2968425047a 0xf641ee803d0f36 0x18b40038649080a 0x2bc018403d8a2a)))))) (q (q (q (q (q (w 0x9dc13c857e8063 0x19341e0803c8087 0x11201ec0070c86 0x20fc1b084a108c2) (w 0xacc089849d008b 0x1f1c28881fb06ce 0xf42a785f304ce 0x1924316821503ba)) (q (w 0x1bec271403d800e 0x9f42e1804480b7 0x1c2a78707093a 0x116140878f0c92) (w 0x1ee32483b506f1 0x190c03d841b0c15 0xc54427407b800e 0x1b7c40787bf0ffa))) (q (q (w 0x187c32888330bfa 0x3d41d7808080fb 0x1f4322861d083a 0x2cc064407d8c8e) (w 0x17e400180a10103 0x17842bc85b3057e 0x46c0b184910bba 0x1b7c40787bf062a)) (q (w 0x191404bc41d01ea 0x27606b85270c3a 0x191a057c5a302b1 0x132c03e837d013a) (w 0x11400d803d00f6 0x1ee32483670a9e 0x205c17980490e39 0x153c16b83cb06c2)))) (q (q (q (w 0x3a03ec3ad08c2 0x187c32885350bde 0xd9c355837900fa 0x79c010854f0036) (w 0xc22007c54f015e 0x147c23585710186 0x1ec230800f09ee 0x153c022803d000e)) (q (w 0xda4036400f8c92 0x139410980db0082 0x4ac30a84ff032a 0x10623080ff097a) (w 0x187c32885ef0b95 0x25c309406d83ce 0x1ee20d86050c22 0x1ec321407d8b52))) (q (q (w 0x79c00380e10282 0x6ec020803d0a4e 0x19242a780450036 0x1ac30e407b876a) (w 0x1ec04bc02b019a 0x55c2c9803d03ce 0x153c022801b001e 0x25a03dc64906ce)) (q (w 0x10141ec807d0996 0x11fc29381e7000e 0x164c020807b0a76 0x3c0dd836702ae) (w 0x19242a780450036 0x14c4286407d807a 0x10a41df83b90032 0x189431187bf083a))))) (q (q (q (q (w 0x642fb86448033 0x164c020803d00fa 0x6c00781bb02ae 0x14ec23f8367008a) (w 0x16a4324854f00f6 0x10401e801b000e 0x3c0dd81570b26 0x14ec23f8367008a)) (q (w 0x3e324854f00f6 0x1ea4066802d1105 0x157a00cc623013e 0x107404f802f028a) (w 0x8f400c88510c4a 0x1b200cc78f02ee 0x137c229847f05ae 0x118425e812b0042))) (q (q (w 0x6ec2a781e70032 0xf4324800f0f1e 0x13fc42682128033 0x11b424a87ed11ee) (w 0x153c01e81e70032 0x3c3c78269008a 0x2d400640198c92 0x210c02c80eb0037)) (q (w 0x9409088e5039a 0x6410d84790be2 0x3c3c782610376 0x3e324854f000e) (w 0x1efc45b83150bf1 0x960a8886a8033 0xab2020c5550985 0x108410f847109b6)))) (q (q (q (w 0x18b40ea8430808b 0x41a036c0ed0116 0x1f9203dc0b9016a 0x3403d820d04de) (w 0x10d4014806d0eaa 0x1d2c26b85070866 0x22c31684590842 0x22c02282ec80db)) (q (w 0x1ee22c84210e96 0x3203ec6830611 0x125c0ac807d058a 0x12ec07f807b0932) (w 0x19d422c84210e96 0x1b603684590842 0x1db423f85150de5 0x1b6045862d00da))) (q (q (w 0x126421a80ed0d95 0x1b40ea81e302b2 0x18b422c842101fe 0xe3a036c64d0116) (w 0x7941bb84110d8e 0x1904049816f0692 0x1fb40148155100a 0x1f3c26b8433086a)) (q (w 0x22c326806d1056 0x1164210874b0956 0x7b404c88448053 0xa341ff855a80db) (w 0x129c3f6407b8052 0x81406f810680fb 0x130c228833f0682 0x244004819105c6))))))) (q (q (q (q (q (q (w 0x1164210874b011e 0x1e6403d864d03ca 0xffc014855d118a 0x1f2004c08b051a) (w 0x8cc0aa838d0606 0x22c00485030a4a 0x79422c84210e96 0xffc014855d118a)) (q (w 0xb8c36a4009851a 0x241838305071a 0x11642108675001a 0x1ec1cd807b0052) (w 0x1924375864c8013 0x18b401480090fae 0xe6c17a40098116 0x18b442d861c8053))) (q (q (w 0x84320407b8116 0x87c3eb808c8123 0x110a03dc45900f6 0x1dfc28b84c10412) (w 0x8403d86550736 0x1164210874b0116 0x11dc3d7407b8012 0x26045800900f6)) (q (w 0xd240f283770821 0x1ee22c84210126 0xe42022c0451055 0xb5c1ba808d8412) (w 0x25e1cd877f0a2e 0xc2404b88050c6d 0x1143d782c10c7e 0x12ac04584170976)))) (q (q (q (w 0x2422c84210e96 0x260048634812f 0x14241748079038d 0x1f43a080a70636) (w 0x4ac0c981ad0fda 0x152c3b581530312 0x1d2c045821d0f32 0x41a03cc4590842)) (q (w 0x794281808f0afa 0x152c32682c5001a 0x1dfc210821d0f32 0x1f436a8155025a) (w 0x1043ab83030f06 0x10843a5808b00f2 0x1e642a5809708b2 0x142a020c009043a))) (q (q (w 0x10410e845906f6 0x190a004c0970012 0x10610e87990aae 0x5c4088801d0051) (w 0x22c22c876d0356 0xa4162816e8053 0x23e22c814e80f3 0x1ec0a9875706d9)) (q (w 0x116421084350fda 0x5c307407b8116 0xc243ed83fb079e 0x54c3ab40178c72) (w 0x5c2a4807d071a 0x1f3c221807b063e 0x1e404784ab0736 0x22c22c84210052))))) (q (q (q (q (w 0x18d200bc0090082 0x18b430e86490896 0x1f3c04585490306 0x193c010855c8053) (w 0x22c02087cf0052 0x1061ce86428053 0x5e00480170052 0x5c02082b50c85)) (q (w 0x19d421b40098012 0x87c41880450a16 0x2621084590012 0x1a1422788030559) (w 0x5e092821f08ce 0x5a439e81270035 0x13fc45d81250ace 0x1d0c16380608037))) (q (q (w 0xa8400d828703a6 0x22ec2618303024a 0x45200dc4ff0ee6 0x190a014c4b903be) (w 0x1cf4152864d020e 0x3405a80890052 0x6c42181430d6e 0x20443ae81250ee6)) (q (w 0x13fc45d8839036e 0x87c2338809002e 0x5a40c380288037 0x3415181490112) (w 0x1a9c16d82e9065a 0x5c27f88bb0036 0x20443ae8839036e 0x49410f84671012)))) (q (q (q (w 0x96c34940178012 0x18ea014c6230037 0x96c34d84dd09f6 0x5c00480290c5a) (w 0x60a014c2f70c5a 0x60a014c0290f2e 0x18b431387970c66 0x2401482f70cc2)) (q (w 0xa043b84029802e 0x86010864c8083 0x233a022c21d0c69 0x5c00480450056) (w 0x18b2022c2190c5a 0x1143ad40618016 0x19bc2f582be80f3 0x96412385970b62))) (q (q (w 0x1c8c205869b0142 0x8407a83d90a2a 0x24324864503ce 0x5c30e80790c82) (w 0x77438b81f88043 0x1342b5890280f3 0x16840ad80cd00a2 0x1e404a88910e2e)) (q (w 0x187400586350352 0xe0c277842a80f3 0x191432e848107b2 0x1194392854b0c9a) (w 0x104381870901da 0x18740ee800b00f2 0x2402280210c5a 0xa43218649002e)))))) (q (q (q (q (q (w 0x2c39d86428017 0x93c015889a802f 0x1e5c0c186350c5a 0x154c39280090c8a) (w 0x874005845f0c86 0x23200bc017043e 0x1932010c0170402 0x117c392839b0122)) (q (w 0x1902014c00b0f92 0x1c7c00587c90736 0xce2014c0170052 0xc2426c800d0586) (w 0x1d2c04985710057 0x5c22f84fd06ea 0xb5c3a3800b0052 0x8422940418736))) (q (q (w 0x3400f84d90a1e 0xb5c3a380410622 0x2c014845f0736 0x7c38f8636803f) (w 0x15542a3863f002e 0x190200fc00b0052 0x193400b86f107b2 0x1d6c00580290a8e)) (q (w 0xfe405840218432 0x10605080990ad6 0x3343d4802d051d 0x9cc13888810082) (w 0x1904322848d0fca 0x106326824f0a2a 0xff43a580930055 0x1a241fd839309fa)))) (q (q (q (w 0x1934366860b017e 0x1041cd82d70e8e 0x5c22f84c70012 0x7c00580290a8e) (w 0x1e1a004c0210c5a 0x12c40ff400b807e 0xddc05b838e802f 0x43413281f6803f)) (q (w 0xa60fd862c8043 0x70a015c62f0f51 0xf6c018403f87c2 0x1061b185ec8063) (w 0x116259822909a1 0x91c0eb869300d9 0x1d7a036c5150472 0x27c125407982ca))) (q (q (w 0x1f6080862c80f7 0x18b2044c1f70c59 0x994316408d8432 0x2460fe862c811f) (w 0x18b204bc2170c59 0x98c316409d83ba 0x2c6084862c815f 0x45205ac10d0c59)) (q (w 0x9ac31640b783ce 0x30e37e862c8177 0x18b206bc6d70c59 0x1e0431640db8316) (w 0x38613f862c81bf 0x18b2072c7c50c59 0x1b6c31640e78d5a 0x3ce3c2862c81d7))))) (q (q (q (w 0x18b207ac84b0c59 0x22c31640ff83ea 0x406273862c8117 0x18b2083c4750c59) (w 0xf9c02140218042 0xcd416c404387da 0x42628a85410cd6 0x21c4113822910ed)) (q (w 0x1a443628847099e 0x43628a830d0d16 0x171203bc82900ed 0xd72088c3c70792) (w 0x44e1cb83650ab2 0x8d41da82e10bf5 0x5840ae41158cee 0x49e01186348237))) (q (q (w 0x4ae32681298c86 0x76c2bf412d84e6 0x14141fc86208267 0xcc099414187a2) (w 0xa541de83b702c2 0x93c33b86f3117a 0x9d433541338a2a 0xe601c811c829f)) (q (w 0x12b402281811109 0x54e2db8290823b 0x55611481791109 0x1eda0abc3c90d45) (w 0x10b421580130906 0x219c13988268027 0x12b4145870b061a 0xaec5150dde)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3172975101312455720964),(3,15101075568),(4,2040039),(5,8560329705974465691783),(7,16980123760),(9,34155881087788719414517766),(11,37783101327077308130345006),(12,1459222910895161353),(13,68727060865077),(15,999917878961758355),(16,8449478081654073696308),(17,16980385985),(18,2361467000100271521822),(20,846777896961876020),(21,218256615137284),(23,56631627628551),(24,68725987008543),(25,8389140539),(26,37480722248663321169739820),(27,178126320082948),(28,2619698892536864374823),(29,68723033874452),(30,12952928308),(31,6510092319),(32,9335137992517187469517),(33,427883750270271519),(34,67077793251375),(35,8302007728900136337558),(45,77380144848943668265959486),(48,1026874047126208553),(52,138003810541775),(53,9664012297),(54,4612194957624430886918),(55,123709488201875),(59,29319919518907466661609516),(60,508963385963290661),(61,4362510381),(62,95119098552372),(64,84023517438316390830374918),(65,8892402629997260832913),(67,1819489987478298665),(68,846777896962129972),(69,15504023604),(70,16711622708),(71,106115557072948),(72,846774597487591476),(73,1044962122311327879),(75,12416524340),(77,8560262142083242016902),(78,1466420),(81,7584096333),(87,139100906020916),(88,125905424130100),(90,125905692565556),(91,1026915284114505781),(93,139100905906228),(94,123709487833223),(97,103366442385460),(98,9445872500154771898583),(103,633901773380059439514267467926),(104,33853944789819433645621292),(107,139100905914420),(108,7382483003),(109,101166815035444),(111,8449437545956878884916),(112,106115623993396),(114,139101174136884),(115,118210453299252),(116,3320765255822176608260),(117,101166076821556),(121,9335183005970116821044),(122,125906699231284),(123,55528558764037),(127,125907034955828),(128,869292596161462324),(131,101166211055668),(132,37782474043190564507598878),(134,68727060938860),(135,8389492789),(136,1139534415615680711),(137,1085491219684401311),(138,68010010169415650775629865),(140,62128917176382),(141,55531914272813),(142,62129319837743),(143,10847144908894574551076),(147,16980385856),(148,16979329088),(149,8322285632),(150,68176163889199),(153,68725986828341),(154,508967237811183693),(156,88859811116179601865359365),(160,4612194978517433622569),(162,55531914305541),(167,68725785501727),(168,216057927548972),(169,4362584109),(170,60480052142127),(171,9445872508951267483836),(174,563012082741207105),(179,508967235126427693),(183,14429642884),(191,56629546967087),(204,4362461225),(207,68723839180841),(209,4362444817),(210,508960090515685441),(217,124801818337316),(222,132503634845841),(224,5838905375),(240,1837530776884428881),(249,12885925949),(273,508966138433806377),(274,32989308690452),(276,8187682863),(278,1040449723772059783),(283,4612190477665109000252),(284,563017031214342189),(285,1139543212245663908),(287,6510272591),(296,4362444841),(299,29140078370836),(322,508963389520404559),(323,12819202207),(324,8523224515651023069206),(325,68727060881470),(349,67077793103919),(356,8523413666835372630078),(358,56631157776391),(359,1824005133320118278),(362,1139543212245655728),(364,29017724957496355706208286),(366,8389378095),(371,8389402677),(375,8560316192426804510918),(384,224306412503116),(390,563017031214809165),(396,12953526324),(401,68725987008559),(402,279807697290302658488111005712),(404,549493036447866899),(405,8389271631),(408,68725315878991),(409,4058707082415199346758),(420,108312969494662),(427,16175022289),(429,486444288650149893),(439,508967236468842544),(441,1751949738842415122),(448,56630687965263),(458,335877),(465,441403896880578610),(468,37480722248671019093557292),(469,56631627358255),(471,3557064723),(472,70126220946839223789994117),(490,2535603290772962774459620784554028),(495,53331683303455),(498,6107619359),(508,5838807047),(512,33854018585804027250196524),(513,563017030140936269),(517,4612194980714175078420),(518,8389533797),(521,15053106176229332697165),(527,213861857525859),(532,59380540940356),(535,508962287793840164),(547,1044962118283829335),(548,106115557081140),(550,8389042212),(555,68725852823612),(580,139103322218702),(582,563017030409134125),(585,29140346839060),(589,9335137996365679403184),(594,62126769381407),(599,405371800454266921),(607,139103723774005),(608,1080995317578129614),(612,53332488708127),(629,828724460756123735),(636,8389042226),(637,68727060570153),(652,222105711386670),(663,67103352950408152362049574),(667,62129320009773),(680,486444291402006590),(689,55528894382085),(690,218254266122244),(692,47833118375977),(693,222652312633348),(694,3318039),(695,224851335888900),(697,3252489),(698,3350793),(699,3318029),(701,3252503),(703,3320765255823988736044),(704,3350807),(706,3219749),(707,3252517),(709,3350821),(710,3252519),(711,162179173105668),(712,968378385436033183),(715,217707194990636),(716,222105241501740),(717,224854020571180),(718,9445872508951535780027),(723,8389402689),(725,118209849376915),(726,222657614962764),(729,3318085),(732,3318087),(734,76473450493253093336817872),(735,224307217989731),(736,217709342736460),(738,119861197504711),(740,3542180230654153293840),(743,4169401061505098915860),(746,18135842856281024290144260),(748,18135842856281025699545094),(751,4362567711),(753,31133566358615309953417220),(755,139101174472756),(756,4169401061505099014185),(757,68727664648261),(762,12013510709),(771,6510305367),(779,1135024764445753439),(780,62129319927895),(781,60479448145951),(784,224853684822022),(789,450407795855368232),(791,218255138676740),(792,32988905766917),(805,222656943144964),(821,8389378110),(822,3210026235789341409284),(825,292767513970909190),(826,127558852821127),(827,8389361724),(828,123709488226454),(829,4026966066),(830,62126769537065),(831,130300450308196),(837,8389509214),(840,8389509182),(841,68727060865084),(843,9335137994716412084412),(846,6308945939),(847,828744802392399966),(850,12013584516),(856,7969961814928622010478),(857,6308741171),(862,8389361717),(865,62128917299217),(866,8389492796),(872,4362469407),(880,6510313559),(884,8389402655),(892,855785095948501142),(899,12953575596),(901,68727060881502),(902,76473450466227646342152368),(906,1220630),(909,35738154770449),(910,434184),(911,8389402711),(912,3556835333),(916,8389140528),(920,60480052453383),(921,7121271972651401912452),(924,67077793439838),(927,1044962122512515238),(930,794715),(931,118761685827731),(943,62129655570480),(946,563017031214735420),(952,1040435979876712623),(969,62128917282893),(974,224307956162641),(977,27179261958),(980,434198),(981,9445818456959444811991),(984,4132476041012858945552),(986,124807321944214),(992,35738288988177),(998,96114104160348151795269662),(1001,11878801439),(1006,8892375602351109079176),(1011,8744801651410700206278),(1018,5839003679),(1021,12684107807),(1030,454892702778163205),(1031,56627600588807),(1034,1126026365982359730),(1036,5839044627),(1039,53332421533776),(1040,307043285955912527111399260236),(1043,3505273228957730586668),(1044,6510329933),(1046,130857387729111),(1051,30224768984008543076163590),(1052,16711868585),(1054,122060287959187),(1056,454892702778335252),(1066,8855482117502895767718),(1071,34156176249234388490338350),(1072,67077122302031),(1073,3557105669),(1074,68725987065947),(1075,7382507579),(1076,62128782958640),(1078,283753167957860360),(1079,26391030824967),(1086,12818325564),(1088,222105711403052),(1090,67627347927078),(1091,869295895099048086),(1093,224307956162654),(1094,56631426015279),(1095,47831507435527),(1096,5838635027),(1098,9335115471767988977758),(1106,1139543212245418148),(1109,508966136890007593),(1113,722987208043732522256977526788),(1118,67074571862063),(1119,62129655119919),(1125,10671546500),(1149,2515298598248603998723620597235756),(1151,3763342978061292322820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690513,get4 s2690513 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690513 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xcac25a83e90665 0x3d607a861c82c3 0x58e059800300a9 0x18720b2c35705e1) (w 0x2c430e414b8296 0x51e0a3861c8163 0x100206cc22701b1 0x4b415d4169866a)) (q (w 0x5b6187803482d7 0xa4403d817b0ba9 0x3340638295005a 0x10a20b8c09f049a) (w 0x18720b9c48b0bd6 0x11b42de41759072 0x15340ab417986ca 0x60622b886482af))) (q (q (w 0x4020c1c4790c39 0x5f40aa4101813a 0x5e259801682ab 0x5820bec5151179) (w 0x107401741618596 0x61e0df861c805f 0x1872081c1030c39 0x6d430e407d80fa)) (q (w 0x62e0e5861c8313 0x18720c6c45d0c39 0x118c30e419188e6 0x656234861c8327) (w 0x18720d5c21b0c39 0x25c30e405980b2 0x486090861c812f 0x1872092c1250c39)))) (q (q (q (w 0x42c30e4105820a 0x17e02f861c8217 0x187209fc13f0c39 0x50c30e41238246) (w 0x5260a4861c8287 0x11f2097c131025d 0xedc26441318262 0x6d60c58148835b)) (q (w 0x8420dbc12508a1 0x920dcc1250356 0x440f741bb8076 0x320dfc0a10192) (w 0x7600e813f0b56 0x1c1a09fc1ab0369 0x6ac0a3820b0206 0x93431881708207))) (q (q (w 0xfdc3054171813e 0x6ac10541b58c82 0x196032812e8387 0xb22097c4bf0c8d) (w 0x844107826f09fe 0x7160928289014e 0x130419d800b0135 0xb5c416845b0842)) (q (w 0xf3c08b852e8017 0x26e256869f0d62 0x2dc0ac81e30205 0x5240a381870312) (w 0x26a05bc195024a 0x3aa046c08d017e 0x64c0a4409b8162 0x91c11240b1824a))))) (q (q (q (q (w 0xe14197838281d7 0x4940c6873e8207 0x5261ec82cc828f 0x23c22481210201) (w 0x1960338064811f 0x19e25181050869 0x41a080c07d0185 0x41604b81230182)) (q (w 0x40604b80bb0201 0xf7a083c3a10745 0x4c417c4123868e 0x15bc20985c08263) (w 0x31c02680990aca 0x6b409188630196 0x61e1de879282b3 0x48c0d680e902b1))) (q (q (w 0x52a074c18710c6 0x42e02f81910216 0x1be2091c18d0869 0x53c0da4159850e) (w 0x4840ac414f879e 0x19e3da821100ce 0x165a0c3c19d09a1 0x11a0cec24704b2)) (q (w 0x1f72023c3970cf2 0x3402f814b0692 0x1714386414b8306 0xe5c2a680c50936) (w 0x44608882ee835b 0x3720e3c2d70761 0x13aa032c20900ca 0x42c35240dd8356)))) (q (q (q (w 0x215414081890ee2 0x4940ca84210cea 0x19ac16e80248217 0x48a0c4c3e307ca) (w 0x63422741238842 0x15aa0c6c421024a 0xf642f441c9809e 0x17c02c800c8397)) (q (w 0x5f60be85d880b3 0xdca0afc15f02cd 0x160c20f84f5103e 0x21b415d416781fa) (w 0x8c31b41cd8336 0x8a443482d8839f 0x42400b80250d16 0x1af407584870776))) (q (q (w 0x5e28a809f021e 0x1e6249807903e1 0x1102084c1270c99 0x195a01cc43f0072) (w 0x57c03c410f839e 0x4e42b24079895a 0x5fc01241278b1a 0x4e6075828b0076)) (q (w 0x18ea0bfc62b0c79 0x11fc0bf81230c56 0x13b407687650a56 0x48e12d81ed03e2) (w 0x9433581690d21 0x24c27f822c82ff 0x6ac09f8143003a 0x7609281930316)))))) (q (q (q (q (q (w 0x24e3238125088d 0x4fe01d80eb02fd 0x196c09285f50415 0x50e14181ab0646) (w 0x5fe05c81e5110d 0x134a083c1070809 0x16b436181af0f3a 0x167c2cd8599006a)) (q (w 0x41a0c5c0a302a2 0xd3420f81e10b5a 0x59c2c185890b16 0x7b400a809901fa) (w 0x91428e81d703d6 0xdbc19240158316 0x196401186628133 0x18bc28d87cc820f))) (q (q (w 0xd2c39080cb0afe 0x133426781af00ea 0x16942cf8597006a 0xfbc2a2403582a2) (w 0x8c32d407584f6 0x8e083818d0cca 0x18bc02781af0131 0xbf403a87a9019a)) (q (w 0x8c255803505f6 0x175c2cf85a5013e 0x542cd81510b2e 0x12ac06c867a806b) (w 0x5401a81d70046 0x6441418066802b 0x6ac332865f0c26 0xd40c680b6806b)))) (q (q (q (w 0xd3c0b140358356 0x170441085730af6 0x131c01a84c3064e 0xd60168049014e) (w 0x332027c3e10c35 0x1ea40518745006a 0x12cc0bb804f013e 0x2cc0df4035802a)) (q (w 0x160407e80030002 0xfbc2e985d70b0a 0x2b441b80cc80cf 0x7bc03387a90152) (w 0x8c2618327013e 0x4b4276851b0a8a 0x5dc259803502d6 0x13d200ac4c7002a))) (q (q (w 0x9140f64023884e 0x16b4445403583ae 0x28c01a859b0b32 0xf9c0404067813e) (w 0x13c4359885f0026 0x4406835b01f6 0x2142b240018006 0x1c7402587a901a6)) (q (w 0xc5c18584d3035e 0xfbc2a8809f0626 0x166c2eb857f10be 0x165c01581510b3e) (w 0x332001c09f006a 0x27c3d48013805a 0x8e01181ee80eb 0x8c27881e90859))))) (q (q (q (q (w 0x6bc03184d301aa 0x8c269406386a2 0x1594038807303b2 0x18c38e804b01a6) (w 0xe941cf83a7057e 0xc17e851b0a86 0x17342da85970002 0x16642b685770b36)) (q (w 0x27c01a81510b3e 0x514278880c8003 0x165c00080250056 0x31a000c09f006a) (w 0x43c32740038026 0x5425880008027 0x214069402380ce 0x1c43d48565078a))) (q (q (w 0x158c0d7871d0096 0x15042a284ed10d2 0x512025c2ff05f6 0x10c015853f09d2) (w 0x17442cf804b004a 0xbec2cd81510b2e 0x8c04f8001006a 0x61a000c01500ce)) (q (w 0x203402a4023869e 0xaec18084ed0aea 0x16040b140258232 0x5ec26881e10aea) (w 0x1d140668075004a 0x4d4011804f0f52 0x4ac04f80238966 0x5c431a80150002)))) (q (q (q (w 0x1994007863c8003 0x960078636802b 0x1924320801d0c69 0x60b88001002a) (w 0x5605b85ab00b1 0x191200ec00f0c69 0x1d1c005402b828e 0x17c46581b88017)) (q (w 0x42c30b80b70506 0x1c0d584c7038a 0x65404986430c7e 0xd60b8837d0c8e) (w 0x1642000c001025e 0x1c1c0e1404b850e 0x3e40d981b680ab 0x65400e802b090a))) (q (q (w 0x40b8864705ae 0x1540b8863e80bf 0xb5c09281b709fe 0x56c323805f032a) (w 0x16405b405f8002 0x154263810b03ca 0x49431b80250356 0x425f815b02e2)) (q (w 0x195a000c05f0c8e 0x602f8001006a 0xd1c0ec88410751 0x22fc02784d1000a) (w 0x1d14431819b0966 0x1ea403380a300ea 0xdf404f801d006b 0x13e00081710252))))))) (q (q (q (q (q (q (w 0x47c43780510b1d 0x3bc0a681a1027a 0x1ec07783af003a 0x23fa027c04f0002) (w 0x4dc1d78051009a 0x3bc0a681a1027a 0x13e027864c809b 0x134009809f0069)) (q (w 0x13c32384bf004a 0x632681710002 0x55401188fb117d 0x1d1403c8067023a) (w 0x74000809f0146 0xf6406e801c8027 0x600080130c6a 0x72c04f82570069))) (q (q (w 0x5c40008635001e 0xc05581c88003 0x4aa007c0c7019a 0x6326800102e2) (w 0x3ac0dd401385ce 0xc040ce8180803b 0x7405086210aca 0xc434e866b0806)) (q (w 0x218419183d90266 0x101a011c5150292 0x12012c3d70702 0x13e422681d90022) (w 0x406380cd005a 0x19440d5810a805b 0xb604f802c8063 0x32405381b90c8d)))) (q (q (q (w 0x9bc2c380fd0022 0x48c28a83d50b82 0x1a4c27983c30662 0x13e422686770d8a) (w 0xec075818904b6 0x18e40a1860e8023 0x1e0038634806b 0x27c008813f006a)) (q (w 0x4601680130002 0xdfc27881bf1165 0x18842cd8139111a 0x1704180806d0b0e) (w 0x43418687310902 0x1864256870b0472 0xd60b085150516 0xd4026c0070c85))) (q (q (w 0x4c000802d0022 0x6ac39f80148023 0x193c0ca82d7024a 0x194a00ac65b0c72) (w 0xb5c015402d8062 0xb431b402b8c8e 0x4263801b0056 0xac00380148057)) (q (w 0x10c39c40158026 0x12b4145830d0472 0x54026802b8a2a 0x70400880130002) (w 0x5a008c1710022 0x182c08986490076 0x5c41ff86350c82 0xb5c0054013813e))))) (q (q (q (q (w 0x6c01586450c8e 0x4c1cb8007098e 0x2e00081710c82 0x2c00082e70c85) (w 0x4e127817c8017 0xca42b58051024d 0x166c2cb828b0b7e 0x4c075801d0b32)) (q (w 0x5628a8239111e 0xfa4029830d0b91 0xb740e684b3008a 0x3ac0098189002a) (w 0x5628a8239111e 0x4e447803b0025 0x5200bc171000d 0xffc00ac09f0816))) (q (q (w 0x4400081c1002e 0x8c09f40178016 0x27c00986430646 0x50400a80138382) (w 0x3a432140158026 0x2c00b8013002a 0x11a000c0110002 0x2bc2ce400b817e)) (q (w 0xf0c06840118002 0x32009c6770d8a 0x22200ac05700ba 0x418c40178002) (w 0x7600080908037 0x2d2011c0010139 0x42f3402b8002 0xc600080ba805b)))) (q (q (q (w 0x35a01ac0010185 0x406d403b8002 0x11600080de8087 0x392023c00101c1) (w 0x4030404d8002 0xa60008028809f 0x3fa029c00101e5 0x404540558002)) (q (w 0xf6000803c80af 0x39a010c0010041 0x404b40598002 0x17e000807c80bb) (w 0x26a030c00101e9 0x408040638002 0x1b6000808c80cf 0x23a038c0010209))) (q (q (w 0x94c0b440018002 0x8dc33586910486 0x29c43e820c80e7 0x18411e8023018e) (w 0x18e02e8063012a 0x18c03080010c69 0x9c03f80a48003 0xc02888a5000a)) (q (w 0x7404a80cd018e 0xe000837d0046 0x111443082cf010d 0x1384255888510ce) (w 0x69c2fd836908da 0x12c08b8137032e 0x8c076802b101e 0x15c323800106fa)))))) (q (q (q (q (q (w 0x17ec2368082800b 0x1c6c0258185031e 0xc11e80310076 0x190c01f860b000a) (w 0x1222001c0010046 0x153434b853500d2 0x38c03240058006 0x2fc02585fb0086)) (q (w 0x9d430581b50e36 0xc401d829104de 0x8c0018005047a 0x19fc02b837d0002) (w 0xe3268649084a 0x13443af815f02d9 0x109433e819910ce 0x1625680010352))) (q (q (w 0xe02b86470006 0x4e0cf81f30025 0xcc0cc828d084a 0x427d80010006) (w 0x144c02d40038006 0xe0018640803b 0xf6411f860700ed 0x6f4035813c804f)) (q (w 0x8ec27080ed032e 0x225427b85210956 0xae23680010a72 0xd14015823d0ad1) (w 0xf643708407076a 0x19cc007402b8002 0x219c14a85fb0b32 0x12ac0cb81bd04a2)))) (q (q (q (w 0x15340bc82d50022 0x193433f802b0c86 0xfe40cc84250c92 0x4a008c0010006) (w 0x10940cc80110066 0x12008c001051a 0x15c323801102ba 0x1c5402240038006)) (q (w 0x11c05380c1001a 0x15400d802102fe 0xc01186350c82 0x460018634800b) (w 0xc342574013807a 0xf641f4812b0a2a 0x4c25684eb0c32 0x6c00180570c8e))) (q (q (w 0x600280010022 0x1932001c03f0c15 0x10c0ac80670b4e 0xc05f804f00ba) (w 0x18d432186410002 0x19c01487328007 0xb40d58023009a 0x182a002c0030c9a)) (q (w 0xc00286e900b2 0x190c000804f0c86 0x68c3d840038c82 0x20a42038607004e) (w 0x191431a80250756 0x191a002c00107b2 0x1740028011838a 0x9a002c00307b2))))) (q (q (q (q (w 0x1431a82510332 0x1912002c03d0006 0x13ac00840138002 0x8fc0d2401180ba) (w 0x1400183d90c6a 0x2542e780108037 0xc32683d9009a 0xc38f801b000a)) (q (w 0x206408182d08007 0x161fc80ab06e2 0x1eaa001c0030c85 0xe5c1b281830222) (w 0x6b2008c0010a9a 0x5bc067401b8fa6 0x11840e387e705de 0x15341cb836505ae))) (q (q (w 0x7429a40218002 0x15fa00ec0030a9a 0xcd41f3807302e6 0x1b44348866b0452) (w 0x1454246803304ea 0x4432640258026 0x19340c1801b036a 0xaf40b240118006)) (q (w 0x1bc2e28429002a 0x8f400e815708fe 0x1f042ef81970bf6 0x191c1b282750da2) (w 0xe5c2a680c50042 0x10400540158006 0x4400a860b036a 0x4600183970c9a)))) (q (q (q (w 0x16ac02981251029 0xa400683770172 0x8c02e807100ce 0x48401d40158002) (w 0x19c30580150096 0x44009401b8046 0x1ca40cb814a8023 0x53c02e8071107a)) (q (w 0x760088003072e 0xc30582550229 0x460088025003a 0x190400880070005) (w 0x1240cb80b08023 0x83c05380cb0526 0x174092820b04de 0x1fec00d401d8046))) (q (q (w 0x443244015802a 0x33407680188023 0x146433980350b66 0x3c0d84019847a) (w 0x5442cc859f0f46 0xa4414a82710236 0x107400c80130022 0x191c00983ab005e)) (q (w 0xc02e8007003a 0x19cc44885e2801f 0x54c14983950482 0x220200cc3f90522) (w 0x6412883950c96 0x44009819907f2 0x16e4002856a8033 0x641ca866d0a32)))))))) (q (q (q (q (w 0x3c008819907f2 0x3e0848002800b 0x19240018005000d 0x1e078842e800b) (w 0xeac29b88670071 0x4600284ad083a 0x4c200ac0150c99 0xd7c00682d70586)) (q (w 0x2c05e801f0726 0xfdc00284c7072e 0x12400080bf0006 0x9bc2c881170276) (w 0x6a425282930c16 0x60118005002a 0x14005c40d0025 0x129400240018002))) (q (q (w 0xe64036860a801b 0x5d4002800d0006 0x400486470002 0x14005800f0c82) (w 0x219c42f82228003 0xeac00882850c32 0x400284ad0026 0x182a004c0030212)) (q (w 0x5c02f82870fea 0x82c1378291047a 0xc02e81250212 0x400486470046) (w 0x16d401b80068007 0x1a742b2856f0b2e 0x66445584cf0a7a 0xfe407b867d044e)))) (q (q (w 0x4c00281a90526 0x15aa003c0030002 0x120c44088270d3a 0x3dc1fc8007090a) (w 0x6a433e8293044e 0x400980050332 0x14005800f0006 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h42 h44 h52 h58 h59 h63 h64 h91 h100 h106 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690513 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1369 91),Z2437,Z3914⟩,⟨(R u1 Z408 1),(R u91 Z1584 91),Z2764,(R u1 Z408 1)⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2944 121),Z920⟩,⟨(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3430,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1431,(R u121 Z2516 121),Z4025⟩,⟨(R u12 Z473 12),Z1641,Z2796,(R u12 Z473 12)⟩,⟨(R u91 Z967 91),(R u101 Z1939 101),(R u121 Z3138 121),(R u91 Z967 91)⟩,⟨Z1195,(R u37 Z2281 37),Z3551,Z1195⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1503 14),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4114 u42 42) u106 106)⟩,⟨(R u91 Z558 91),(R u100 Z1750 100),(R (R Z2853 u117 117) u127 127),(R u91 Z558 91)⟩,⟨Z1036,(R u101 Z2000 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z1036⟩,⟨Z1221,(R u14 Z2345 14),Z3665,Z1221⟩⟩,⟨⟨(R u100 Z186 100),Z1530,(R u100 Z2679 100),Z4144⟩,⟨Z811,(R u100 Z1845 100),Z2908,Z811⟩,⟨(R u21 Z1080 21),(R u100 Z2049 100),Z3317,(R u21 Z1080 21)⟩,⟨(R u121 Z1271 121),(R u63 Z2392 63),Z3816,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1375 91),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3966⟩,⟨(R u65 Z434 65),(R u91 Z1596 91),Z2768,(R u65 Z434 65)⟩,⟨Z924,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3099 u122 122) u123 123),Z924⟩,⟨(R u85 Z1159 85),Z2211,Z3495,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1456 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4032⟩,⟨(R u12 Z513 12),Z1646,(R Z2804 u117 117),(R u12 Z513 12)⟩,⟨(R u91 Z979 91),(R u37 Z1959 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u91 Z979 91)⟩,⟨Z1200,(R Z2299 u173 173),Z3611,Z1200⟩⟩,⟨⟨Z141,(R u14 Z1510 14),Z2636,(R (R Z4120 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1765,Z2869,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1040,Z2020,Z3302,Z1040⟩,⟨Z1225,Z2369,Z3689,Z1225⟩⟩,⟨⟨Z335,Z1541,(R u100 Z2683 100),Z335⟩,⟨(R (R Z824 u76 76) u78 78),(R u100 Z1853 100),(R u57 Z2923 57),(R (R Z824 u76 76) u78 78)⟩,⟨(R u85 Z1103 85),(R u100 Z2056 100),Z3323,(R u85 Z1103 85)⟩,⟨Z1293,(R u63 Z2399 63),Z3823,Z1293⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u91 Z1392 91) u123 123),Z2483,Z3973⟩,⟨(R u65 Z450 65),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2777 u53 53),(R u65 Z450 65)⟩,⟨(R Z930 u81 81),(R u37 Z1909 37),(R Z3104 u122 122),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),(R Z2220 u123 123),Z3506,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1481 85),Z2580,Z4041⟩,⟨(R u12 Z521 12),Z1653,(R u63 Z2814 63),(R u12 Z521 12)⟩,⟨Z989,(R u37 Z1970 37),Z3188,Z989⟩,⟨Z1205,(R u101 Z2320 101),Z3635,Z1205⟩⟩,⟨⟨(R u12 Z155 12),(R u14 Z1514 14),(R Z2644 u123 123),Z4125⟩,⟨(R u14 Z689 14),(R (R Z1788 u33 33) u36 36),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u14 Z689 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2033 u36 36),Z3306,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1231,Z2383,Z3749,Z1231⟩⟩,⟨⟨Z365,(R u63 Z1557 63),Z2688,Z365⟩,⟨Z896,(R u100 Z1866 100),(R u57 Z2927 57),Z896⟩,⟨(R u85 Z1109 85),(R u57 Z2080 57),Z3328,(R u85 Z1109 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2409,Z3866,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1424 91),Z2487,Z4017⟩,⟨(R u12 Z462 12),Z1635,Z2792,(R u12 Z462 12)⟩,⟨Z943,(R u37 Z1913 37),(R u57 Z3112 57),Z943⟩,⟨Z1187,Z2255,Z3524,Z1187⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1493 85),(R Z2592 u122 122),Z4070⟩,⟨(R u91 Z554 91),Z1657,(R Z2829 u53 53),(R u91 Z554 91)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z1983 u167 167),(R Z3209 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R u14 Z2333 14),Z3649,Z1216⟩⟩,⟨⟨(R u100 Z177 100),Z1518,Z2675,Z4133⟩,⟨Z743,(R u100 Z1800 100),Z2893,Z743⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2044 100),Z3310,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u57 Z1245 57),(R u63 Z2388 63),Z3765,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,(R u63 Z1573 63),(R u100 Z2692 100),Z402⟩,⟨Z901,(R u100 Z1870 100),(R u121 Z2940 121),Z901⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),Z3422,(R u21 Z1130 21)⟩,⟨(R Z1337 u122 122),Z2417,Z3901,(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1370 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u1 Z415 1),(R u91 Z1585 91),Z2765,(R u1 Z415 1)⟩,⟨Z921,(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z921⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3488,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1433,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4026⟩,⟨(R u14 Z476 14),Z1642,Z2797,(R u14 Z476 14)⟩,⟨(R u91 Z970 91),(R u101 Z1941 101),(R u121 Z3150 121),(R u91 Z970 91)⟩,⟨Z1196,(R u37 Z2284 37),Z3557,Z1196⟩⟩,⟨⟨(R u65 Z128 65),Z1504,(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z4115 u42 42) u106 106)⟩,⟨(R Z560 u76 76),(R u100 Z1751 100),(R (R Z2856 u117 117) u127 127),(R Z560 u76 76)⟩,⟨Z1037,Z2009,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z1037⟩,⟨Z1222,(R u14 Z2349 14),Z3666,Z1222⟩⟩,⟨⟨(R Z270 u5 5),Z1533,Z2680,Z4146⟩,⟨Z812,(R u100 Z1846 100),Z2909,Z812⟩,⟨(R u21 Z1081 21),Z2051,Z3318,(R u21 Z1081 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u63 Z2394 63),Z3817,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u91 Z1389 91) u123 123),Z2465,(R (R Z3970 u42 42) u106 106)⟩,⟨(R u65 Z441 65),(R Z1603 u127 127),Z2770,(R u65 Z441 65)⟩,⟨Z925,(R u37 Z1906 37),(R (R Z3100 u122 122) u123 123),Z925⟩,⟨(R u85 Z1166 85),Z2214,Z3496,(R u85 Z1166 85)⟩⟩,⟨⟨Z87,(R u21 Z1458 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4035⟩,⟨(R u12 Z516 12),Z1649,Z2806,(R u12 Z516 12)⟩,⟨(R u91 Z980 91),(R u37 Z1960 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u91 Z980 91)⟩,⟨Z1201,(R u101 Z2310 101),Z3613,Z1201⟩⟩,⟨⟨(R u12 Z146 12),Z1511,Z2639,(R (R Z4121 u42 42) u106 106)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1782,Z2875,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1041,Z2021,Z3303,Z1041⟩,⟨Z1226,(R (R Z2377 u78 78) u106 106),Z3694,Z1226⟩⟩,⟨⟨(R Z347 u69 69),Z1544,Z2684,(R Z347 u69 69)⟩,⟨(R (R Z825 u76 76) u78 78),(R u100 Z1854 100),(R u57 Z2924 57),(R (R Z825 u76 76) u78 78)⟩,⟨(R u85 Z1106 85),Z2057,Z3325,(R u85 Z1106 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 Z2401 63),Z3824,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u91 Z1393 91) u123 123),Z2484,Z3974⟩,⟨Z455,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2778 u53 53),Z455⟩,⟨(R Z932 u81 81),(R u37 Z1910 37),Z3105,(R Z932 u81 81)⟩,⟨(R u85 Z1171 85),(R Z2221 u123 123),Z3517,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1482 85),(R Z2588 u122 122),Z4046⟩,⟨(R Z538 u27 27),Z1654,(R u63 Z2815 63),(R Z538 u27 27)⟩,⟨Z990,(R u37 Z1971 37),(R Z3205 u122 122),Z990⟩,⟨Z1206,Z2325,Z3639,Z1206⟩⟩,⟨⟨(R u12 Z158 12),Z1515,(R Z2645 u123 123),Z4126⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u100 Z1796 100),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R u14 Z693 14) u16 16) u142 142)⟩,⟨(R u85 Z1060 85),(R Z2034 u36 36),Z3307,(R u85 Z1060 85)⟩,⟨Z1232,(R u63 Z2385 63),Z3752,Z1232⟩⟩,⟨⟨Z366,(R u63 Z1562 63),(R u100 Z2689 100),Z366⟩,⟨Z897,(R u100 Z1867 100),(R u57 Z2928 57),Z897⟩,⟨(R u85 Z1111 85),(R (R Z2086 u33 33) u42 42),Z3353,(R u85 Z1111 85)⟩,⟨Z1325,Z2412,Z3868,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1425 91),Z2488,Z4019⟩,⟨(R u14 Z465 14),Z1637,Z2793,(R u14 Z465 14)⟩,⟨Z946,(R u101 Z1934 101),(R u63 (R u57 Z3117 57) 63),Z946⟩,⟨Z1189,(R u100 Z2257 100),Z3525,Z1189⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R Z2593 u122 122),Z4071⟩,⟨(R u91 Z555 91),Z1658,Z2838,(R u91 Z555 91)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1987 101),(R Z3210 u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1217,(R u14 Z2339 14),Z3651,Z1217⟩⟩,⟨⟨Z179,(R u14 Z1519 14),(R u100 Z2676 100),Z4134⟩,⟨Z755,(R u100 Z1801 100),Z2894,Z755⟩,⟨Z1076,Z2045,(R Z3312 u127 127),Z1076⟩,⟨(R (R Z1256 u17 17) u27 27),Z2389,Z3774,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z404,(R Z1574 u27 27),(R u100 Z2693 100),Z404⟩,⟨Z903,(R u37 Z1873 37),(R u121 Z2941 121),Z903⟩,⟨(R u21 Z1131 21),(R (R Z2112 u97 97) u106 106),Z3425,(R u21 Z1131 21)⟩,⟨(R Z1338 u122 122),Z2421,(R (R Z3907 u42 42) u106 106),(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u91 Z1372 91),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3963⟩,⟨(R u1 Z417 1),Z1587,Z2766,(R u1 Z417 1)⟩,⟨Z922,(R u101 Z1891 101),Z3052,Z922⟩,⟨(R u85 Z1156 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3489,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1446 u76 76),Z2541,Z4027⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z1643,Z2799,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u91 Z971 91),Z1957,(R (R Z3155 u117 117) u127 127),(R u91 Z971 91)⟩,⟨Z1197,(R u37 Z2287 37),Z3608,Z1197⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1506 14),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z4116 u42 42) u106 106)⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u100 Z1754 100),(R (R Z2858 u117 117) u127 127),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,⟨Z1038,Z2011,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z1038⟩,⟨Z1223,(R Z2350 u42 42),Z3668,Z1223⟩⟩,⟨⟨Z331,Z1537,(R u100 Z2681 100),Z4152⟩,⟨Z813,(R u100 Z1847 100),Z2910,Z813⟩,⟨(R u21 Z1083 21),(R u100 Z2054 100),Z3321,(R u21 Z1083 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2395,Z3818,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u91 Z1390 91) u123 123),Z2474,Z3971⟩,⟨(R u65 Z446 65),Z1606,Z2771,(R u65 Z446 65)⟩,⟨Z927,(R u37 Z1907 37),(R (R Z3101 u122 122) u123 123),Z927⟩,⟨(R u85 Z1167 85),(R Z2217 u123 123),Z3501,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1475 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R (R Z4039 u42 42) u106 106)⟩,⟨(R u12 Z517 12),Z1650,(R u63 Z2811 63),(R u12 Z517 12)⟩,⟨(R u91 Z982 91),(R u37 Z1961 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u91 Z982 91)⟩,⟨Z1202,(R u101 Z2311 101),Z3632,Z1202⟩⟩,⟨⟨(R u12 Z149 12),(R u14 Z1512 14),(R Z2641 u123 123),(R (R Z4122 u42 42) u106 106)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1785,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1044 21),Z2025,Z3304,(R u21 Z1044 21)⟩,⟨Z1227,(R (R Z2380 u78 78) u106 106),Z3696,Z1227⟩⟩,⟨⟨(R Z348 u69 69),(R Z1551 u78 78),(R u100 Z2685 100),(R Z348 u69 69)⟩,⟨Z883,(R u100 Z1855 100),(R u57 Z2925 57),Z883⟩,⟨(R u85 Z1107 85),Z2064,Z3326,(R u85 Z1107 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2402 63),Z3825,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u91 Z1421 91),Z2485,Z3977⟩,⟨Z459,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2790,Z459⟩,⟨(R Z934 u81 81),(R u37 Z1911 37),(R u63 (R u57 Z3106 57) 63),(R Z934 u81 81)⟩,⟨Z1180,(R Z2222 u123 123),Z3519,Z1180⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1488 85),(R Z2589 u122 122),(R (R Z4068 u42 42) u106 106)⟩,⟨(R u91 Z550 91),Z1655,(R u63 Z2823 63),(R u91 Z550 91)⟩,⟨Z1001,(R u37 Z1972 37),(R Z3206 u122 122),Z1001⟩,⟨Z1213,Z2329,Z3641,Z1213⟩⟩,⟨⟨(R Z164 u36 36),(R u14 Z1516 14),(R Z2646 u123 123),Z4129⟩,⟨(R (R u14 Z696 14) u142 142),(R u100 Z1797 100),Z2886,(R (R u14 Z696 14) u142 142)⟩,⟨(R u85 Z1062 85),(R u100 Z2042 100),Z3308,(R u85 Z1062 85)⟩,⟨Z1235,Z2386,Z3756,Z1235⟩⟩,⟨⟨Z372,(R u63 Z1563 63),(R u100 Z2690 100),Z372⟩,⟨Z898,(R u100 Z1868 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z898⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),Z3359,(R u85 Z1112 85)⟩,⟨Z1328,Z2413,Z3897,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1427 91),(R u57 Z2490 57),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1638,Z2794,(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1936 101),(R u63 (R u57 Z3118 57) 63),(R (R Z957 u17 17) u27 27)⟩,⟨Z1192,(R u100 Z2266 100),Z3545,Z1192⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2594,Z4072⟩,⟨Z556,Z1712,Z2839,Z556⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u63 Z3231 63),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1218,Z2343,Z3661,Z1218⟩⟩,⟨⟨(R u100 Z180 100),(R u14 Z1520 14),Z2677,Z4139⟩,⟨Z775,Z1811,Z2906,Z775⟩,⟨(R u21 Z1077 21),Z2046,(R Z3314 u127 127),(R u21 Z1077 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u63 Z2390 63),Z3810,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z405,(R u91 Z1580 91),Z2695,Z405⟩,⟨(R Z906 u17 17),(R u37 Z1875 37),(R u121 Z2942 121),(R Z906 u17 17)⟩,⟨(R u21 Z1133 21),Z2170,Z3427,(R u21 Z1133 21)⟩,⟨(R Z1339 u122 122),Z2426,Z3908,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u91 Z1373 91),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3964⟩,⟨(R u1 Z421 1),(R u91 Z1591 91),Z2767,(R u1 Z421 1)⟩,⟨Z923,(R u101 Z1895 101),Z3097,Z923⟩,⟨(R u85 Z1157 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3491,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1449 21),Z2548,Z4030⟩,⟨Z512,Z1644,(R Z2803 u117 117),Z512⟩,⟨Z972,Z1958,Z3158,Z972⟩,⟨Z1199,(R u37 Z2291 37),Z3610,Z1199⟩⟩,⟨⟨(R u65 Z130 65),Z1507,Z2630,(R (R Z4117 u42 42) u106 106)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R Z1763 u97 97) u106 106),Z2859,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1039,Z2019,Z3301,Z1039⟩,⟨Z1224,Z2358,Z3670,Z1224⟩⟩,⟨⟨Z334,Z1539,Z2682,Z4163⟩,⟨Z823,(R u100 Z1849 100),Z2911,Z823⟩,⟨(R u21 Z1085 21),(R u100 Z2055 100),Z3322,(R u21 Z1085 21)⟩,⟨Z1288,(R u63 Z2398 63),Z3820,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1391 91) u123 123),Z2482,Z3972⟩,⟨(R u65 Z447 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2776 u53 53),(R u65 Z447 65)⟩,⟨Z929,(R u37 Z1908 37),(R (R Z3102 u122 122) u123 123),Z929⟩,⟨(R u85 Z1168 85),(R Z2219 u123 123),Z3505,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1478 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4040⟩,⟨(R u12 Z519 12),Z1651,Z2812,(R u12 Z519 12)⟩,⟨(R Z985 u81 81),(R u37 Z1969 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z985 u81 81)⟩,⟨Z1203,(R u101 Z2316 101),Z3633,Z1203⟩⟩,⟨⟨(R u12 Z152 12),Z1513,(R Z2642 u123 123),Z4124⟩,⟨(R (R Z665 u69 69) u78 78),(R (R Z1787 u33 33) u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z665 u69 69) u78 78)⟩,⟨(R u21 Z1046 21),Z2031,Z3305,(R u21 Z1046 21)⟩,⟨Z1228,Z2382,Z3697,Z1228⟩⟩,⟨⟨(R Z352 u69 69),Z1553,(R u100 Z2687 100),(R Z352 u69 69)⟩,⟨Z894,(R u100 Z1865 100),(R u57 Z2926 57),Z894⟩,⟨(R u85 Z1108 85),(R u57 Z2076 57),Z3327,(R u85 Z1108 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2404,Z3854,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u91 Z1422 91),Z2486,Z3979⟩,⟨(R u14 (R u12 Z460 12) 14),Z1634,Z2791,(R u14 (R u12 Z460 12) 14)⟩,⟨Z936,(R u37 Z1912 37),(R u57 Z3111 57),Z936⟩,⟨Z1182,(R u100 Z2254 100),Z3521,Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1490 85),(R Z2591 u122 122),Z4069⟩,⟨Z551,Z1656,(R u63 Z2824 63),Z551⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1974 37),(R Z3207 u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1215,Z2332,Z3645,Z1215⟩⟩,⟨⟨(R u100 Z174 100),(R u14 Z1517 14),Z2674,Z4131⟩,⟨Z724,(R u100 Z1799 100),Z2887,Z724⟩,⟨(R u85 Z1066 85),(R u100 Z2043 100),Z3309,(R u85 Z1066 85)⟩,⟨(R u57 Z1242 57),Z2387,Z3757,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R u63 Z1569 63),Z2691,(R (R Z375 u16 16) u136 136)⟩,⟨Z899,(R u100 Z1869 100),(R u121 Z2939 121),Z899⟩,⟨Z1129,(R u121 Z2106 121),Z3378,Z1129⟩,⟨(R Z1336 u122 122),Z2415,Z3900,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u91 Z1429 91),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4024⟩,⟨(R u14 (R u12 Z471 12) 14),Z1640,Z2795,(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1937 101),(R u121 Z3137 121),(R (R Z962 u17 17) u27 27)⟩,⟨Z1193,(R u37 Z2278 37),Z3546,Z1193⟩⟩,⟨⟨(R u65 Z118 65),Z1501,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4077⟩,⟨(R u91 Z557 91),(R (R (R Z1734 u33 33) u36 36) u42 42),Z2842,(R u91 Z557 91)⟩,⟨Z1029,(R u101 Z1998 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1029⟩,⟨Z1219,(R u14 Z2344 14),Z3663,Z1219⟩⟩,⟨⟨(R u100 Z183 100),Z1527,Z2678,Z4141⟩,⟨Z776,(R Z1817 u97 97),Z2907,Z776⟩,⟨(R u21 Z1078 21),(R u100 Z2048 100),(R Z3315 u127 127),(R u21 Z1078 21)⟩,⟨(R u121 Z1268 121),Z2391,Z3811,(R u121 Z1268 121)⟩⟩,⟨⟨Z406,Z1582,Z2753,Z406⟩,⟨(R Z908 u17 17),(R u37 Z1879 37),(R u121 Z2943 121),(R Z908 u17 17)⟩,⟨(R u21 Z1140 21),Z2188,Z3428,(R u21 Z1140 21)⟩,⟨(R Z1340 u122 122),Z2435,Z3911,(R Z1340 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
