import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044931) (lf 155655) (lf 155655)) (lf 12684992653) (lf 1540282755446358086) (lf 140754267521214)) (node (lf 13892722831) (lf 1396146124410372118) (lf 1827035) (lf 3375425)) (node (lf 10478020867438799962124) (lf 581699) (lf 132506789388457) (lf 3506545)) (node (lf 56628003282983) (lf 15906480325) (lf 141303419363561) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 125358687682646) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 15101272279) (lf 3227907)) (node (lf 14161240211) (lf 12550824091) (lf 8302034753247350751392) (lf 3244363)) (node (lf 999903581619568782) (lf 125908377247941) (lf 62129722662989) (lf 3539325)) (node (lf 127005875298439) (lf 14966972559) (lf 811059) (lf 116559507521576))) (node (node (node (lf 11208302727) (lf 15772450916) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 123709890978005) (lf 3440925)) (node (lf 1237139) (lf 68723570810909) (lf 1603340847750348836) (lf 3318163)) (node (lf 303139) (lf 127008023044231) (lf 139104127590573) (lf 138548129792016)) (node (lf 1044931881915957412) (lf 132505178595473) (lf 2056315) (lf 125356405981236))) (node (node (node (lf 9731907717) (lf 138554572243056) (lf 9731907717) (lf 9731907717)) (lf 12282388627) (lf 1826911) (lf 3260715)) (node (lf 14563860617) (lf 1564859) (lf 131407277777063) (lf 3408231)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 16040911055) (lf 138548935098396)) (node (lf 1417261) (lf 14698586323) (lf 139105067049149) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 12617996332616565440534) (lf 17249050873)) (node (lf 1187857) (lf 100617260679318) (lf 1827023) (lf 3506497)) (node (lf 14832345243) (lf 1630403) (lf 1117020816129425576) (lf 3424627)) (node (lf 56628540203047) (lf 1695823) (lf 141303419347121) (lf 1335403))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 3288719401) (lf 16711885013) (lf 3350935)) (node (lf 14295670931) (lf 4094124061) (lf 9445746396616225063072) (lf 3375445)) (node (lf 2214830097) (lf 1026932878448541828) (lf 68726792429645) (lf 10939924496)) (node (lf 8486322024707295297670) (lf 7583965263) (lf 2056403) (lf 126455112319016))) (node (node (node (lf 11208417415) (lf 15435915366) (lf 11208417415) (lf 11208417415)) (lf 797232803100295312) (lf 139103053766813) (lf 3227941)) (node (lf 1499287) (lf 139100905971885) (lf 1062977070778040484) (lf 3473761)) (node (lf 1351843) (lf 4765294601) (lf 9298240007368015970476) (lf 100066027552796)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 2072827) (lf 131953475846196))) (node (node (lf 756683911430455428) (lf 1387141674136125476) (lf 1576312102422495310) (lf 3391797)) (node (lf 118757994446984) (lf 1564847) (lf 1071984270166999238) (lf 3178861)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 8855513644349823500462) (lf 12080930868)) (node (lf 7315267629) (lf 1744981) (lf 1153060609606910140) (lf 14228676692)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 999917878962176198) (lf 17249018081)) (node (lf 7674566190327676371080) (lf 4228341787) (lf 193520556818464) (lf 3375433)) (node (lf 14966841505) (lf 5704884293) (lf 876643) (lf 3219847)) (node (lf 100617059377319) (lf 14027448519) (lf 8892402629997261095088) (lf 2031651))) (node (node (node (lf 1613957) (lf 126458870415456) (lf 1613957) (lf 1613957)) (lf 7583703085) (lf 6376087635) (lf 3514795)) (node (lf 1482885) (lf 4094074925) (lf 15504023779) (lf 3490133)) (node (lf 1319069) (lf 6912860231) (lf 110016824868412175078228012) (lf 13087408144)) (node (lf 1333088032240467976) (lf 62128917192781) (lf 1728691) (lf 16644374568))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 123709890863261) (lf 3375401)) (node (lf 14429905047) (lf 1135011022429913244) (lf 1892455) (lf 3342691)) (node (lf 1351717) (lf 180325276237832) (lf 13503521126143666798638) (lf 117658213859356)) (node (lf 1532077) (lf 1080987069898653840) (lf 2056379) (lf 13087719478))) (node (node (lf 95117487743109) (lf 169328817643556) (lf 123710025162959) (lf 3522869)) (node (lf 12550643867) (lf 1441185969645944864) (lf 1071983720075411622) (lf 3244399)) (node (lf 125906229502117) (lf 5436448781) (lf 1657386792662171728) (lf 1597603)) (node (lf 7315234829) (lf 186922681647172) (lf 17249034479) (lf 15033983072)))) (node (node (node (node (lf 1089541) (lf 131955623329876) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 999917328870719638) (lf 141304224686305)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 123710025212121) (lf 3490121)) (node (lf 14966841487) (lf 6778560517) (lf 1925347) (lf 3416479)) (node (lf 127005875314855) (lf 14966972615) (lf 1007715) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 16644833376) (lf 2617434119) (lf 2617434119)) (lf 7583703057) (lf 14967087323) (lf 3227913)) (node (lf 954862087519223940) (lf 8389107757) (lf 59930162274341) (lf 3473751)) (node (lf 1843361) (lf 56630687948871) (lf 139104396091597) (lf 125353990062096)) (node (lf 128104984289447) (lf 7583965201) (lf 17181909224) (lf 13087703092))) (node (node (node (lf 9740061023700435124228) (lf 2031851) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691405331) (lf 139103053652125) (lf 3506473)) (node (lf 14429642887) (lf 4228341815) (lf 1612345298024710182) (lf 3457381)) (node (lf 55528894308389) (lf 1679555) (lf 132507192058031) (lf 10469859356)) (node (lf 1925295) (lf 5704933395) (lf 1711436586065690684) (lf 125356540198966))) (node (node (lf 112711552868493) (lf 1499191) (lf 15101321423) (lf 3506487)) (node (lf 14698373275) (lf 175926021586976) (lf 136905372803303) (lf 3408241)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 1657386792527724592) (lf 14362632278)) (node (lf 15906250925) (lf 14564368581) (lf 17248805055) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107724912) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 1540282755446358038) (lf 140754267390142)) (node (lf 11745222791) (lf 105015642841255) (lf 14967038159) (lf 3408193)) (node (lf 1279055281669775372) (lf 680003) (lf 136904835899561) (lf 3539313)) (node (lf 30239321546759) (lf 13758931085) (lf 141303419363537) (lf 15435874339))) (node (node (node (lf 9463472261) (lf 126458199326806) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 16711885015) (lf 3252619)) (node (lf 1286291) (lf 9224227824150620029082) (lf 9445746397716005191840) (lf 3260747)) (node (lf 999903581619536014) (lf 125907840311429) (lf 62129722662957) (lf 3383707)) (node (lf 6715398561535624495238) (lf 16040714383) (lf 679987) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 131956697071716) (lf 13355786375) (lf 13355786375)) (lf 132503030833321) (lf 139103322218715) (lf 3490077)) (node (lf 12282159251) (lf 68723570745373) (lf 128108474425541) (lf 3375457)) (node (lf 319523) (lf 1035945575865442498) (lf 130307497500845) (lf 10940022812)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 8389615707) (lf 126455917625396))) (node (node (node (lf 92918464454789) (lf 16913465468) (lf 92918464454789) (lf 92918464454789)) (lf 6863008549520194945170) (lf 53332690034775) (lf 3309867)) (node (lf 1777825) (lf 12819292335) (lf 128108608413863) (lf 3457383)) (node (lf 88255274378863047984037892) (lf 1925327) (lf 16040911023) (lf 11274616867)) (node (lf 3288703013) (lf 14698602707) (lf 141304224653533) (lf 16644489270)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 119311441748119) (lf 17249050865)) (node (lf 82209907429036952849072136) (lf 104465886920854) (lf 1843297) (lf 3522881)) (node (lf 12684894365) (lf 1728707) (lf 1117024664621465768) (lf 3252619)) (node (lf 56628540137479) (lf 6376005711) (lf 141303419314353) (lf 1925283))) (node (node (node (lf 11074117765) (lf 16644751446) (lf 11074117765) (lf 11074117765)) (lf 7583703087) (lf 16711950553) (lf 3416479)) (node (lf 1286277) (lf 8389107771) (lf 1859683) (lf 3391829)) (node (lf 53328528777233) (lf 1026937276495052932) (lf 68726792429613) (lf 92368640737296)) (node (lf 1384489) (lf 62128917192783) (lf 2056371) (lf 11275165736))) (node (node (node (lf 13355901063) (lf 15772467302) (lf 13355901063) (lf 13355901063)) (lf 1080961229026328744) (lf 123709890928845) (lf 3309861)) (node (lf 1761431) (lf 139100905971869) (lf 1044961022799544484) (lf 3490145)) (node (lf 1368227) (lf 180325276237892) (lf 1957999) (lf 10469531676)) (node (lf 10994736881380318609442) (lf 1080987069898670284) (lf 16980599003) (lf 16644472884))) (node (node (lf 1155085) (lf 169328817643570) (lf 123710025195735) (lf 3424565)) (node (lf 1269787) (lf 4228358193) (lf 1071984270166999206) (lf 3309933)) (node (lf 125905692598437) (lf 1679437) (lf 1974385) (lf 12214255651)) (node (lf 4094009381) (lf 186922681647172) (lf 1153060609606779068) (lf 14362001475)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 4228243471) (lf 999917878962176150) (lf 17248952545)) (node (lf 7674638247921714299016) (lf 8254873627) (lf 1585320401457250336) (lf 3408201)) (node (lf 10403111055) (lf 6778626117) (lf 1007723) (lf 3309947)) (node (lf 96218610196615) (lf 14966989007) (lf 9445818464107209818288) (lf 2031779))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 3288670225) (lf 8255168603) (lf 3547567)) (node (lf 1745029) (lf 4094074909) (lf 8634112179769926238370) (lf 3539285)) (node (lf 10805813393) (lf 6912925767) (lf 139104396091621) (lf 116557896908816)) (node (lf 1333091880732508168) (lf 53331750395921) (lf 137454121795762) (lf 138549740404776))) (node (node (node (lf 2751537159) (lf 16107044971) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 139103322218653) (lf 3408169)) (node (lf 14429642899) (lf 1135011022429847708) (lf 61029808136231) (lf 3375461)) (node (lf 29140078370853) (lf 180325276221448) (lf 13503516619794991923246) (lf 123155772080156)) (node (lf 1925293) (lf 1728595) (lf 2072701) (lf 116560447045686))) (node (node (lf 112709673787525) (lf 12685058227) (lf 15101321431) (lf 3359031)) (node (lf 14698127515) (lf 175926021685296) (lf 132506789404901) (lf 3285391)) (node (lf 125905692565637) (lf 7315497029) (lf 1657386792662171696) (lf 14227767331)) (node (lf 11879686309) (lf 186922681647172) (lf 17249034431) (lf 15301640259)))) (node (node (node (node (lf 2483101701) (lf 16644735060) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 136903762043093) (lf 141303956250849)) (node (lf 1237139) (lf 16845873339) (lf 141302345490649) (lf 3539273)) (node (lf 855771900466610318) (lf 55531042086981) (lf 2056427) (lf 3441021)) (node (lf 127004935774343) (lf 16040714439) (lf 1007699) (lf 100066832859176))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 97318524493969) (lf 14967070931) (lf 3490065)) (node (lf 1237015) (lf 8389107741) (lf 1603340847750594628) (lf 3490135)) (node (lf 10805813393) (lf 56630687883271) (lf 139104396091565) (lf 15771762704)) (node (lf 128104447402121) (lf 62128917192721) (lf 17181909208) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 16912449643) (lf 9731907719) (lf 9731907719)) (lf 12282405043) (lf 8265136760400524181660) (lf 3522857)) (node (lf 14429905047) (lf 4228309039) (lf 1612349146650951718) (lf 3506533)) (node (lf 55528088969221) (lf 1794253) (lf 16175194319) (lf 15771861020)) (node (lf 1532067) (lf 6107619411) (lf 208915598884924) (lf 126456051843126))) (node (node (lf 918828892453707908) (lf 34638307581975) (lf 1843423) (lf 3522871)) (node (lf 981886983818403986) (lf 175925887369248) (lf 132506789404841) (lf 3441009)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 132507192107241) (lf 15033172003)) (node (lf 12684992677) (lf 990910679573217476) (lf 16846282975) (lf 1925187))))) (node (node (node (node (node (lf 1106053) (lf 2031683) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 1540278906820018198) (lf 140753462083774)) (node (lf 13892706439) (lf 104465887019174) (lf 14967038159) (lf 3440961)) (node (lf 10805813403) (lf 811075) (lf 136905372803241) (lf 3359091)) (node (lf 56628540153895) (lf 15906611405) (lf 141303419363505) (lf 15436374118))) (node (node (node (lf 1122437) (lf 14362173526) (lf 1122437) (lf 1122437)) (lf 16040452239) (lf 136904298930389) (lf 3293443)) (node (lf 1482899) (lf 1548349) (lf 9445746397716005126304) (lf 3293515)) (node (lf 999903581216882830) (lf 125908377182341) (lf 68727060930637) (lf 85771570872336)) (node (lf 8486322024707362447522) (lf 1712209) (lf 1666398938913718322) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 16644866148) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 123709890977949) (lf 3522845)) (node (lf 14429642899) (lf 139100906021045) (lf 130307766132901) (lf 3408225)) (node (lf 417827) (lf 963883583311200390) (lf 139104127393965) (lf 92369446043676)) (node (lf 1044928033423917192) (lf 123709085556881) (lf 8389615675) (lf 12080472116))) (node (node (lf 11342520453) (lf 1482805) (lf 53332690001999) (lf 3326251)) (node (lf 1777801) (lf 12819292335) (lf 127008828350631) (lf 3506535)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 131407143362735) (lf 11275624488)) (node (lf 4094042157) (lf 14430134419) (lf 141304224653501) (lf 138550679928886)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 119311441649815) (lf 17249050849)) (node (lf 82209907429036952849055752) (lf 855784546461073558) (lf 53332689952801) (lf 3547567)) (node (lf 14832607389) (lf 1859779) (lf 893035) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 9445818464107210014928) (lf 16107044899))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 3288703017) (lf 1117015867454570708) (lf 3449251)) (node (lf 1482909) (lf 68723570860085) (lf 6913040483) (lf 3424597)) (node (lf 6509830173) (lf 1630279) (lf 110016382146554406048989228) (lf 98965710602256)) (node (lf 22542605918217) (lf 6510223437) (lf 1859795) (lf 15771959336))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 1080961229026328720) (lf 139103322218709) (lf 3326245)) (node (lf 12282159239) (lf 139100905906333) (lf 1062975421309026468) (lf 3514795)) (node (lf 1466531) (lf 1477224662940811272) (lf 62129856897103) (lf 13087506460)) (node (lf 1433773) (lf 1080978823360118928) (lf 16980598971) (lf 138550545711156))) (node (node (lf 24740957888517) (lf 169328347856932) (lf 15101321435) (lf 3473717)) (node (lf 1270064576834265106) (lf 4228358177) (lf 1044962122311188646) (lf 3342701)) (node (lf 125906229469349) (lf 5436448837) (lf 62129856946257) (lf 12215148598)) (node (lf 7315234853) (lf 186922681647172) (lf 1139548160517701820) (lf 14362894422)))) (node (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 972895731106496662) (lf 141304224751857)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 1585320401457250336) (lf 3424585)) (node (lf 12819030159) (lf 6778691653) (lf 1941739) (lf 3375485)) (node (lf 127005338443943) (lf 16040730831) (lf 9445818464106941382832) (lf 16912449571))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 7583703081) (lf 6376087579) (lf 3383707)) (node (lf 1745077) (lf 8389107765) (lf 1876069) (lf 3359063)) (node (lf 15100813469) (lf 5839052807) (lf 132507057823949) (lf 117657408552976)) (node (lf 1333091880732491784) (lf 7584096337) (lf 141303956185305) (lf 100067638165556))) (node (node (node (lf 2751537157) (lf 16108052592) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 139103053717709) (lf 3424553)) (node (lf 118209782145171) (lf 1135011022027194524) (lf 1612349146651181126) (lf 3391845)) (node (lf 55528357437477) (lf 12175328519692063703106) (lf 16175194343) (lf 125354795368476)) (node (lf 1433763) (lf 5839167571) (lf 68727732019261) (lf 117659958689846))) (node (node (lf 95118293082253) (lf 12685058213) (lf 15101321431) (lf 3408183)) (node (lf 12550627475) (lf 175926021685280) (lf 136904835916005) (lf 3342703)) (node (lf 125906229436549) (lf 7315496973) (lf 13577312605488510795824) (lf 14228414548)) (node (lf 12685025453) (lf 22817710148) (lf 17248936159) (lf 15302418532)))) (node (node (node (node (lf 4630585349) (lf 138552693194836) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 14564384981) (lf 1157563659344281824)) (node (lf 1728659) (lf 12819325083) (lf 141302345474209) (lf 3162443)) (node (lf 999887088542466190) (lf 55531042021381) (lf 1941613) (lf 3473789)) (node (lf 127005875364007) (lf 13893165199) (lf 1007667) (lf 11274838056))) (node (node (node (lf 9597689991) (lf 126459138850916) (lf 9597689991) (lf 9597689991)) (lf 132503030849705) (lf 14698569883) (lf 3277083)) (node (lf 47832446984211) (lf 33538661785629) (lf 1603340847750594596) (lf 3539287)) (node (lf 15100813469) (lf 127008023109831) (lf 132507057627309) (lf 131951059927056)) (node (lf 128104984289417) (lf 132506252353743) (lf 16712007896) (lf 117659824472116))) (node (node (node (lf 92918464454791) (lf 16913358972) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 9298167940976811278492) (lf 3162411)) (node (lf 118209782145159) (lf 1432179320012849198) (lf 13208364209366475784230) (lf 3539301)) (node (lf 55528894341157) (lf 1925325) (lf 16175194287) (lf 131951865233436)) (node (lf 1925307) (lf 5839151123) (lf 1711436586065690684) (lf 12214689846))) (node (node (lf 9731956871) (lf 1396149973036711974) (lf 14967070935) (lf 3277119)) (node (lf 1286173) (lf 1597507) (lf 136904835915945) (lf 3457393)) (node (lf 1368103) (lf 14027432077) (lf 141303419363565) (lf 15033720928)) (node (lf 11611185293) (lf 1761367) (lf 16846282943) (lf 1597547))))) (node (node (node (node (node (lf 1204357) (lf 2031811) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 1540282755446259734) (lf 137454927200446)) (node (lf 927837190414786694) (lf 104465887019158) (lf 1827031) (lf 3473729)) (node (lf 10537361549) (lf 1614019) (lf 1080992019110461608) (lf 3391859)) (node (lf 56627600613383) (lf 15906480269) (lf 141303419347177) (lf 1925155))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 15101272277) (lf 3326211)) (node (lf 1745043) (lf 4094124085) (lf 9445746397715736690848) (lf 3342667)) (node (lf 1318945) (lf 954875284410613892) (lf 68727060930605) (lf 9663963152)) (node (lf 8486285992611741450374) (lf 6510223439) (lf 2056419) (lf 125355600674856))) (node (node (node (lf 13355835527) (lf 138553766936676) (lf 13355835527) (lf 13355835527)) (lf 132503030800529) (lf 139103053766869) (lf 3178789)) (node (lf 1237127) (lf 139100906021021) (lf 1062977070778040516) (lf 3440993)) (node (lf 811043) (lf 1035941177349128326) (lf 8855504637150434525356) (lf 98966515908636)) (node (lf 1044931881915957384) (lf 132505178579089) (lf 13946297033705294348346) (lf 15772057652))) (node (node (lf 11342585993) (lf 1387141674136125476) (lf 1576312652513886286) (lf 3375413)) (node (lf 14563942537) (lf 1564855) (lf 131407143297191) (lf 3539303)) (node (lf 99517413531813) (lf 1925339) (lf 16040714415) (lf 12080021539)) (node (lf 3288702989) (lf 8043744303020015894674) (lf 1153060609606910172) (lf 14227767363)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 122609976533143) (lf 17249018097)) (node (lf 6493974569610265067656) (lf 4228358203) (lf 193520556818512) (lf 3227973)) (node (lf 121508719730829) (lf 1613893) (lf 909419) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 9445818464107210014896) (lf 16107462768))) (node (node (node (lf 1351813) (lf 125359358771296) (lf 1351813) (lf 1351813)) (lf 3288702993) (lf 1794139) (lf 3482023)) (node (lf 1745053) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 6509830161) (lf 5839118407) (lf 110016824881924623630434348) (lf 9664225296)) (node (lf 1333091880732508196) (lf 7583965261) (lf 1859763) (lf 131952670539816))) (node (node (node (lf 7305658333200028598407) (lf 16644882534) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 139103322218701) (lf 3227943)) (node (lf 14429642887) (lf 851282596235411612) (lf 1062977070777794724) (lf 3539297)) (node (lf 1859747) (lf 180324605132808) (lf 62129856897071) (lf 116558702215196)) (node (lf 1417379) (lf 1080987069898670224) (lf 2056411) (lf 12214362166))) (node (node (lf 86321394720901) (lf 1387141674136125476) (lf 15101321435) (lf 3506485)) (node (lf 10537361555) (lf 4094042145) (lf 1071984270166769830) (lf 3211631)) (node (lf 125905424130181) (lf 7315529805) (lf 62129856946225) (lf 1335363)) (node (lf 7315365933) (lf 22817710162) (lf 1153060608667254972) (lf 15033172035)))) (node (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 999917878962077846) (lf 141304224751841)) (node (lf 7674638256168252850312) (lf 12685107379) (lf 193520556703776) (lf 3457353)) (node (lf 14966841495) (lf 5704818693) (lf 1958123) (lf 3391869)) (node (lf 100616656707719) (lf 14027448463) (lf 9445818463007429755056) (lf 16912769148))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 62125695639569) (lf 8255135771) (lf 3211529)) (node (lf 14295670941) (lf 4094009373) (lf 59930162520133) (lf 3408215)) (node (lf 1319057) (lf 6912794631) (lf 132507057823917) (lf 123154966773776)) (node (lf 97318121824421) (lf 6510223377) (lf 140754200363224) (lf 12080144436))) (node (node (node (lf 2751602697) (lf 2031723) (lf 2751602697) (lf 2751602697)) (lf 3959873587) (lf 139103053717661) (lf 3457321)) (node (lf 12282159239) (lf 1564735) (lf 1612349146651181094) (lf 3424613)) (node (lf 29139809902597) (lf 1695949) (lf 132507192058063) (lf 126454307012636)) (node (lf 1532079) (lf 6107603027) (lf 208915598884972) (lf 123157516910646))) (node (node (lf 112710479126669) (lf 103366241173668) (lf 15101321423) (lf 3473719)) (node (lf 14698111123) (lf 1441185969645944864) (lf 128108608659625) (lf 3375473)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 1657386792661942320) (lf 14362001443)) (node (lf 11879686285) (lf 14295916741) (lf 17248936127) (lf 15435874371)))) (node (node (node (node (lf 2483134469) (lf 123159664394326) (lf 2483134469) (lf 2483134469)) (lf 11745419407) (lf 136904298930391) (lf 3195139)) (node (lf 12013756563) (lf 16845889723) (lf 9445746397716005191888) (lf 3195211)) (node (lf 999903581619568790) (lf 97926681115943859833552900) (lf 68727060930661) (lf 3506557)) (node (lf 127005338427527) (lf 16040845519) (lf 811091) (lf 13087604776))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 9224371956933029675162) (lf 3391773)) (node (lf 47832446984199) (lf 68723570810925) (lf 1603336999258325028) (lf 3211615)) (node (lf 15100813457) (lf 118211393151111) (lf 139104127590605) (lf 16644177936)) (node (lf 792726454291169416) (lf 123709085573265) (lf 140754200363224) (lf 123157382692916))) (node (node (node (lf 11342520455) (lf 16644964464) (lf 11342520455) (lf 11342520455)) (lf 12550856883) (lf 9298154428528259072156) (lf 3244331)) (node (lf 1777815) (lf 12819325111) (lf 131407277777095) (lf 3359079)) (node (lf 55528894275589) (lf 1695939) (lf 132507191861423) (lf 16644276252)) (node (lf 1053944579064430754) (lf 14430150867) (lf 208915598770236) (lf 15772074038))) (node (node (lf 11745239183) (lf 1396149973036711958) (lf 14967070935) (lf 3350935)) (node (lf 1279055281669775386) (lf 565315) (lf 136905372803301) (lf 3482023)) (node (lf 30239724216359) (lf 14832738501) (lf 132507192107217) (lf 15301640227)) (node (lf 15906218149) (lf 52232641372183) (lf 140754267521246) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10022e3c5130b8d 0x119420048658666 0x115c3af48678672 0xa9415985ed10d3) (w 0x21b638686c690d7 0x100a437c25b050d 0x166c1f5487187aa 0x1c6c35788738bae)) (q (w 0x1b5c36c862d0c5e 0x21d628f83150982 0x1be443bc7190da9 0x21ee241841090f3) (w 0x1a4443ec7230d69 0x13642d0828090ff 0x18bc31886e30cf2 0x61420386b90d76))) (q (q (w 0x1c8c339462f8666 0x220e38c87169103 0x221e2eb88858d8a 0x17fa444c5af09d5) (w 0xc4194488b8b52 0x172c2f383fb0a66 0x17242f3488d87c2 0x22461ea83ee911f)) (q (w 0x5a449c0cb0825 0x5a44ac0a50162 0x1be244bc0c1018e 0x15c42eb88999106) (w 0x98412f80fa9137 0x227e09c80e8913b 0x18fa450c4ad09a9 0x1aa2451c6c50e32)))) (q (q (q (w 0x1902452c6b50e46 0x99c081866b0e1a 0x1c643414267857a 0x223a31fc63f057b) (w 0x1c4434f46418a66 0x22a62e485ea914f 0xfc2455c7230d85 0x1c142d248ad914a)) (q (w 0xba40ef47058c6a 0x22c630485b6915f 0x1ae2459c70d0cd5 0x1a8a45ac6e30dfe) (w 0x18f61aa863d0de6 0x12fa351c2e70515 0xb9c14348b78b3e 0x22ee38c86aa9173))) (q (q (w 0x22ac35a48bd8d8a 0x1b2a45fc4011157 0x230e34488c18d9a 0x231e17b88c5892a) (w 0xbc4464c2bd0cd1 0x10dc14980ec9197 0x18ac334826c81db 0x10de38686ac8527)) (q (w 0x17a21f6c3d507d9 0x21040ef48cd8b92 0x233e0a4816702da 0x22a2468c19b009d) (w 0x1c8c38a48d38c1a 0x235e440868091ab 0x1d3a46cc1310235 0x47246dc747016a))))) (q (q (q (q (w 0x19cc13e48dd8262 0x238605a879891bf 0x1c8c37b48e38f42 0x2d43e948e58dbe) (w 0x2d440d48e78f6a 0x14cc2f748e98f96 0x190e318864291d7 0x2062476c8790af1)) (q (w 0x1a92477c7c9016a 0x72c1aa86630d82 0x23ce0cb828891e3 0x19960e586290cc9) (w 0x125a47ac1970515 0x168425f48f78d8a 0x224e243889291f3 0x23ee05680af0f75))) (q (q (w 0x230c17c48db91b6 0x1c6433448fd892a 0x1e4c403801691ff 0x116429c85ee900f) (w 0x1ac4366866e9203 0xfc4482c26d1207 0x1aba484c251120f 0xfc4485c6d90dfe)) (q (w 0x125a487c4bf121b 0xb7c0ef4911917a 0x245648883f49227 0xfc248bc6cd0d61) (w 0x18242dc49199206 0x5240a581c49237 0x247e23a8416923b 0x1b4c490c7230dbd)))) (q (q (q (w 0x24962d882889247 0x72a493c5a307e1 0x11ec25346638cc6 0x1fb444b49298272) (w 0x225a495c0cb0ef2 0x1db2496c7e90eea 0x24be0a5814d0512 0x1c6a46bc8d705e9)) (q (w 0x1c3438d48b39166 0x24ce45985da9263 0x20a249ac8c904d5 0x24de2ef851f0c1e) (w 0x204249cc6f90af1 0x16a4303493b8992 0x5a49ec4871126 0x1c5a49fc0ab0146))) (q (q (w 0x250617a82bd857a 0x250e33487190ca5 0x56411a8269035e 0x1ccc11c82fa928b) (w 0x19543868684928f 0x252e1c085489293 0x1a524a6c5a304d5 0x2546363894f8e1a)) (q (w 0x255624a895386a2 0x18824abc5c90bfd 0xc32f89598e16 0x132c0ff854892b7) (w 0x7fc0e4495d898e 0x77a4afc54903f2 0x1c3432a49618592 0x258237dc6fb12c7)))))) (q (q (q (q (q (w 0x25643504961858a 0x123a4acc3550006 0x16ac3034887910e 0x18ac38b85da92cb) (w 0x25a644285da92cf 0xc944ae496b892e 0x25be128826892db 0x12f24b8c70b0d41)) (q (w 0x1c6434949738b32 0x25de1a589758d56 0x10fa46fc63511bd 0x13224bcc0f30892) (w 0x94413e497b8a7e 0xb1c16681de92fb 0x26060ac84be92ff 0x252a313c6290c4d))) (q (q (w 0x72426581f90b12 0x12ea2c4c16d0992 0x1aac36a83eb0b3e 0x1b5634986298c56) (w 0x123a4a5c25f0b65 0xc3c26349839182 0x1b3435d498587d6 0x6ba4c3c6790d77)) (q (w 0x97c0ef498982b2 0x263644284969317 0x263e24888c305e9 0x9aa45fc8bf0921) (w 0xf542004991856a 0x25064a085da9327 0x9ac4cac8c905e9 0x26661da8496932f)))) (q (q (q (w 0x163c1c8853d06d1 0x1f0229ec3090b2a 0x147428f84c7056a 0x12424cdc5d70bb6) (w 0x7e42c6496992d2 0xb9c300499d8b2a 0x26861cc8344933f 0x6ca4d1c5d103bd)) (q (w 0x18c432c89a5846a 0x269e1da83510d32 0x17624c3c9870501 0x26ae15a89a98a4e) (w 0x19644d6c6cd0d31 0x26c60d98351135f 0xfd24d9c47f0825 0xc541f549b5862a))) (q (q (w 0x26e621b871a936f 0x147418785d707ea 0xfba4ddc4c90996 0x1ac44dec5db0b36) (w 0x19bc31686310e36 0x1884001466b8cd6 0x1ab41f746218c46 0x9ac38d85a30c5a)) (q (w 0x47a311c66b0bb6 0xcc0bb49bf81e2 0x270e18a87c09383 0x52c0ce898b050d) (w 0x18b434a834a938b 0x9da34ac4970d8e 0xedc39649c784b6 0x195643686549393))))) (q (q (q (q (w 0x6cc32dc6330cb5 0x19ee319867a90db 0x19c24e5c3b506a1 0x256c0e546718c66) (w 0xa41c0832692b7 0x5b42c484c90996 0x25464a88496939b 0x16744e7c66b04d5)) (q (w 0x274e1da834a93a3 0x181a32fc65f0395 0x17044eac27d05ae 0x19cc38d85d70b3a) (w 0x1aa435686350c5a 0x18d64dc83ee8c5b 0x166425d46ad8bae 0x1a86350835493af))) (q (q (w 0x176a4ecc2bd0bbd 0x1aac38b83eb0b36 0x1bfc37e49db8c56 0x15e44eec6c90dfb) (w 0x118430349df892e 0xed418a869493c3 0x278e18a834a8d2b 0x2796304860f10c1)) (q (w 0xc9a4f3c3b51229 0x21dc34949e98066 0x27b611a898893d7 0x19a4355892704d9) (w 0x21dc32949ef8c56 0x15e4319870293e3 0x1bfc34b46338d16 0x27e04f82628d2f)))) (q (q (q (w 0xa8a4f9c97507e1 0xf2c04c49f581e2 0x27e62a084c893ef 0x18ac4fdc68305f5) (w 0x1bfc32b49fd8d56 0x28064c3840493ff 0x2662501c2e70c0d 0x146c4d14a058d8a)) (q (w 0x12442e089e09347 0x18c438b86cb0bb6 0xbec34186890c56 0x266e187899a93c3) (w 0xfaa503c3d5117d 0x266e35587171336 0x28262e784810c0d 0x208428e859b1309))) (q (q (w 0x1aac49b85df0bb6 0x172430049378e2e 0x282e1848344930b 0x283620285a30501) (w 0x2832507c3250995 0x2662339c6730d6a 0x18c634486310d96 0x25f235ac2b50bb1)) (q (w 0x16742ed48d791ae 0x1c5c508c26b141b 0x235a315c62b0cd2 0xb843034669856a) (w 0x1c7c3378a108e2f 0x284621485bc91af 0xbe4509c8c3092d 0x285e30487cc942b))))))) (q (q (q (q (q (q (w 0x285a50cc137012d 0x134184814b112a 0x1a4250bc4e30b72 0x1b6c2604a1b8e46) (w 0x108c2de44c18d9a 0x279250fc4e3143b 0x1a4c1a58a21876a 0x289602989a69447)) (q (w 0x1b3432c89ed13c9 0x289e18a834b0d32 0x28a638c86ab07d5 0x16ca511c3d51446) (w 0x97c00383e70ba2 0x132c29b81df02ee 0x288c187895d098e 0x52c0be8a27108e))) (q (q (w 0x9942728309065a 0x20b4271819d142e 0x242511c1990f66 0x28845114a2780c2) (w 0xc241a2836106ae 0x16ca510ca1f009a 0x15c4d34a2387ce 0x28863048a209457)) (q (w 0x16e451086091039 0x28741a24a2189c6 0xc245088a2106c6 0x1942510c4e3009a) (w 0x18542ca4a2d8e46 0x28c6271891a945f 0x288a519c4e30b79 0x3c404f80ef0be6)))) (q (q (q (w 0x280405d88dd0246 0xf541b08399073a 0x28cc214881d068a 0xc24196814b02fa) (w 0x13941288265009a 0x20b450b8a210fca 0x17ce0988a31143e 0x24461ea891107dd)) (q (w 0xed44888a111039 0x1d8409689e5105a 0x28742718a310be6 0xe6409145f389c6) (w 0x138c2f985b8942f 0x273e16089ce8be7 0x9ba4cac99504d1 0x147c2eb4a218cd6))) (q (q (w 0xc2420789a09447 0xedc3658496881f 0x8cc17d86890d9a 0x28ce455848e9463) (w 0xfbc35886cd11ad 0xd5445386be946b 0x1bc513446988d2 0x20844ae8327114f)) (q (w 0x278c1ab8391073a 0x1d4439a83b5068a 0x2664093812d025e 0x24dc38c86930d8a) (w 0xcb44138829056a 0xfa42e9804d0612 0x68c16f8606926f 0xb7e0a581d70ba2))))) (q (q (q (q (w 0x21a2e8c5d10e2d 0x3bc08e4717843e 0xe744538017112e 0x225e18483990722) (w 0xf5451a4a27868a 0x183c49b8a35856a 0x24de2f984e309ca 0x1b2c366868905f5)) (q (w 0x8cc17d4a37892e 0xc241ce83449473 0x225c3994a3b809a 0x49c096812f0e9e) (w 0x1ccc11c89e0947b 0x1a044a349e1826e 0x19cc07d8723112e 0x48c09080bb0182))) (q (q (w 0x28f433482d713c2 0x284440c834506c2 0xc24196814b02fa 0x28ec2e882b5009a) (w 0x24dc30784e709c6 0x259445c46738be6 0x28443e980c905ce 0x24dc33984e709c6)) (q (w 0x19cc508880c8ce7 0x1c72339c93709c6 0x167432b85d90dfe 0x147c15a894513da) (w 0xc244d086728caf 0x19ce2718a1d009a 0x269c39680511431 0xcb41a283911456)))) (q (q (q (w 0x17044cd47238612 0x1b1423087190c0e 0xeec0978497140e 0x1c8c3cc489787aa) (w 0x5f410b821f032a 0x287c30787c9009a 0x289c39641958ce6 0x49c096812f0e8e)) (q (w 0x1c8e02683090296 0x134184814b144d 0x48406080fa926f 0xe641ce85d10246) (w 0xc2449b834506c2 0x1cb249bc137009a 0x28443dd8937112e 0x1d1a44bc7bd065a))) (q (q (w 0x1a2417b82bb127e 0xeec24b86cb0d9a 0x7f404746cb8472 0x4dc12080670392) (w 0x68c51d86cb0e5a 0x174416b82e703be 0x1c8c5038461112e 0x52c30787c9032a)) (q (w 0x13940268309065a 0x1eec2f987c709ce 0x287c3de84e31422 0xc240a588950ce6) (w 0x74416a4195809a 0x138c2dc42d185a2 0xa1a0cac19505ab 0x10a42db45f38192)))))) (q (q (q (q (q (w 0x1b2e4f484c88ce7 0x1322391c47b0bfd 0x24de26588978702 0x15244ae89c10991) (w 0x259621585bc928f 0x266e0d989af069d 0xfaa4d0c3910941 0x26be18a85df1372)) (q (w 0x134184814b1129 0x15e437d81b29383 0x24c39b83b900ae 0xcc264851d03f2) (w 0xc9c014802d03be 0xe441ce895d05be 0x108c1a283570732 0x1efc32b882f0b7a))) (q (q (w 0x5f40ce8a111382 0x138c02683090296 0x20ec41a84e709ca 0x20dc11a81ab0c12) (w 0xb5430881950c1e 0x25742a486ca85bf 0x108c214834506ae 0x24f41a246cb8612)) (q (w 0x20bc365894706ae 0x52c0be87bf0cae 0x20ec41a804d0612 0x87444a88370356) (w 0x52c16f81a3039a 0x1394271804d0612 0x183c0d5860909ce 0xb7e16a8611032a)))) (q (q (q (w 0x94449f89cf0ea5 0x18b41f546578296 0x2734417851f062a 0x203c1ea86570f7e) (w 0x1394271817d1422 0x20d4307883709ce 0x6643eb86091076 0xd141cc82df0f4a)) (q (w 0x65416a8611103e 0x138c50e804d0612 0xb7e2d084bc85ab 0xd162ca837b0b1d) (w 0x1396202859f09a9 0x13b2316c4250b75 0xd4a32bc4f50962 0x24c436b46cb92ea))) (q (q (w 0x24c601789c6912b 0x1b9249ec8a507dd 0x11ec301493f8d9a 0x25d618784cc928f) (w 0x176a46ac8d50dbd 0x22d420246358c6a 0x136449f86989383 0x9740bc82768d33)) (q (w 0x1c64370493f83a2 0x12c0268288939b 0x27a64f5834e93c3 0xd3a503c59f09b1) (w 0x12c4275487f90fe 0xa1c10e81a69433 0x3a250fc5b1124a 0x22942024a278082))))) (q (q (q (q (w 0x28ae1ea83331122 0x15ca51dc9230979 0x2ec5154a3d90f2 0xfcc4dc85dc947f) (w 0x1b5e38686d69483 0x17a2485c90b0975 0x1ae42004a438a3a 0x1b8e37f86e2948b)) (q (w 0xfc2355c9cd0d55 0x291e1ea89cd9386 0x129a524c3bd094d 0x3444974a4b88ea) (w 0x28b651686de949b 0x13c2527c51f0bb1 0x5f42a58a51865a 0x130626086b094a7))) (q (q (w 0x1ac620a84e30511 0x29560be80bb0511 0x3a236cc6ff0db1 0x13d42de4025804a) (w 0x295e50384048dff 0x17a252cc1711089 0xf544114a5b8a66 0xccc4144a5d9026)) (q (w 0x298602184ec94bf 0x298e2eb88990af1 0x9da532c5a70c01 0xee41a94a678b5e) (w 0x189e313800294d3 0xa22535c05706a5 0xac04c4a6d8342 0x29be03f81228057)))) (q (q (q (w 0x244a538c07d012d 0x152c300491385ca 0x8841424a7385ae 0x1724172860114eb) (w 0x21bc10e828894ef 0x12b426b4a7984b6 0x29f6239841294f7 0x1a2a53fc9f3069d)) (q (w 0x87c091468b8d1a 0x15e2171c2e30516 0x244c4374a818772 0xccc25684d89507) (w 0x96c53b8960950b 0x1d0411b8860950f 0x1b7c50d834e9513 0x293236fca85062a))) (q (q (w 0x12c42744a1b84f2 0x130626083ea949b 0x1814301855d1345 0xd544b8868e9517) (w 0x2a3606488b892e3 0x22bc5454a8f84b6 0x1332457c5550ba2 0x180a548c5e70b4e)) (q (w 0x2a4e4d181df05c2 0x1c5a54ac315108d 0x52c0d24717808a 0x98e0a68262834b) (w 0xd0a2b4c5170ad1 0xc241a343438612 0x12ce18684b2868f 0xc9a1f3c30b07cd)))))))) (q (q (q (q (q (q (q (w 0xc1c1944327860e 0xcae183832a8653 0x6a20d1c14b0345 0x52c0d341a98296) (w 0x151e28a8546834f 0x5e22a4c5150a91 0x5240bb41798292 0x5ee0a4817a82ef)) (q (w 0x14c204fc2a1013d 0x143429742a18a1a 0x14b6286852c8a5f 0x63a0c6c1430319) (w 0xbfc18f418f8286 0x5860a08160863f 0x154a298c50f0aa1 0x144425745518a1e))) (q (q (w 0x58e0a08162895f 0x229a0b2c14102c9 0x74c29e45538276 0x229e28a895e8a7b) (w 0x223249fc1db127d 0x1894001488d86ca 0xe30f80028c4b 0x72a30fc65d0395)) (q (w 0x1a741aa41cb8cc2 0x198634f83548cbb 0xd5234ec6a506a9 0x1b4425743558d4e) (w 0x1a7e38385a4895f 0x171a2d2c7090b49 0x1c6434f45c78e26 0x169638685a48d3f)))) (q (q (q (w 0x191231dc6cd0c75 0x1c3c30f46458d1a 0x1976387865c8c3f 0x1982001c7110005) (w 0x1c2c31c46618e22 0x192638586488c73 0x1a3a327c70b0c9d 0x1bcc0e5468d8e16)) (q (w 0x189636086248397 0x1932347c6c10d39 0x1ffc00b464d8cfe 0xd7e1af80168cff) (w 0x5a185c30b002d 0x1ff400b4307860e 0xbf617e80168d3b 0x5a184c309002d))) (q (q (w 0xd6400b430d861a 0xd961b2801686b3 0x5a352c79f002d 0x1fa400b46a78fea) (w 0x1b3640580168d83 0x5a368c803002d 0x1f4400b46f38fda 0x1c263fc80168e0f)) (q (w 0x5a385c7f1002d 0x1cc400b470d8f72 0x5e3a680168e1f 0xda200ac01506d1) (w 0x2c1b447118ee2 0x4600883688017 0x19fa1b4c78b0e21 0x53c259467f8f16))))) (q (q (q (q (w 0x27e0a6809e8967 0xbf234ec7890d39 0x53c18642fd8ede 0x12be0a384ae861b) (w 0x1a9a352c7650d49 0x1dd436046a78f02 0x1b363cb86cc8d83 0x1bca368c78f0da1)) (q (w 0x1db438346f38ef2 0x1c263c287088e0f 0x1c32385c77d0e15 0x1ca4387470d8ed2) (w 0x5e3a180168e1f 0x2232388c9c50515 0x140c2c4471386b6 0x56447c82688b13))) (q (q (w 0xacc15a87608e33 0x954129895a8e53 0x23fc43b87188e63 0x4400a88068e33) (w 0x201a3a6c8590016 0x9a23b8c0cd0186 0x1c6c33886d705be 0x56428f85d90e42)) (q (w 0x1e7e0cc84ec85bf 0x1ee629a83c30b19 0x151c3e8c2030bd5 0x1fb648982868fd3) (w 0x1fc605380b30d49 0x1fd611c851f1501 0x163a3fcc3330f85 0x18823fec4fb0aaa)))) (q (q (q (w 0x100c20383dd066a 0xad415d87468fff 0x1fa63f485e69007 0x223c2e483fb0702) (w 0x1b6425e480b889a 0xb7c13485990cda 0xb7c2ce851f02b2 0x974017827685bf)) (q (w 0x16642eb488d927e 0x23e643b8883097a 0x24fe1ec83d712b1 0xd4a4acc3b506a5) (w 0x22ec1fa495f92a2 0x22ec493826a938b 0x2744311492791fe 0x6040c3895a8c47))) (q (q (w 0x61e2e486028303 0xd524adc54b0ae5 0x29ea4e8c3ab0762 0x11842ff4a81830a) (w 0x8d417d4a978a96 0x143428785729533 0x50c0a081ae9537 0x11fc1f18978953b)) (q (w 0x1bac15049798b96 0x96413f4a9f8d1e 0x12de25b869e9543 0x181a34fc47d0e99) (w 0x1f40914aa3890e 0x2a9e1c1807a954b 0x17aa554c18509b1 0x121434f4385870a)))))) (q (q (q (q (q (w 0x2aae34582fa8d3f 0x23a556c1830501 0x125a557c07d00ea 0x12f43bf43b18762) (w 0x12ea558c141028e 0x1fcc4048ab38a3e 0x23e255ac2ff060a 0x5043bf87950a3e)) (q (w 0x2ade28985d691f3 0xabc55cc5c50bb5 0x34c06c8806855f 0xc0c17f83ea9577) (w 0x1974374852e957b 0x182c4ab452f8a1a 0x2afe17381868cbb 0x9f2560c5a109b1))) (q (q (w 0x143455b4ac38416 0x7960f285de956f 0x2b16294831b0c51 0x1362563c2ab1571) (w 0x82453d403b8076 0xe3c26a4ac9841a 0xe401d4acb871a 0xb9c24386028073)) (q (w 0x15542ca403b8b92 0x2b3e25684ba959b 0xc1a568c9d70bb1 0x443534ad38066) (w 0x79256ac00b002a 0x155430e41e583d2 0x2b4a56bc6030c0e 0xdbc3144ad38292)))) (q (q (q (w 0x1704303436d86da 0x143428884ba95b3 0x2b7629d88cc95b7 0x182c45442c98592) (w 0x1a3c375852c95bf 0x8a411686628a5b 0x15640ce84ea8dd7 0x2b8630582c88ab3)) (q (w 0x5400580110de5 0x19f416e4ae3904e 0x19f64a9849685bb 0x254e22c84490e99) (w 0x12f2572c8950975 0x17342f44ae783d2 0x255c1118a9295d3 0x5e2164c2c9030e))) (q (q (w 0x17a20bcc9c71262 0x24c60ef89610a76 0x13aa575c8b707d5 0x183c2aa85ff0b4e) (w 0x169c2744aed89f2 0x15540ca8aef8bfe 0x2bb630784f915da 0x2a2a578c67b0dcd)) (q (w 0xaec4a04af385d2 0x6cc4a482f09283 0x230e46184909293 0x18a257ac6091199) (w 0x181a57bcaf50a3a 0x146c2ff4af98736 0x147c3144afb8a2e 0x2bfe43b84ba95fb))))) (q (q (q (q (w 0x2c06340888104fd 0xae429389d905f5 0x13a411081a293b3 0x22f41fa4b0389da) (w 0x12ce28c84b2960b 0xfba583c6550365 0x15a2584c491117a 0x61c4ab8b0b8446)) (q (w 0x2c3e1c28af4961b 0xc2a521c2a51485 0xb843004b1187ca 0x91411f89a303be) (w 0x14e422a888e847f 0x157417486009627 0x5e65438178962b 0x271a58bc07d011d))) (q (q (w 0x2a1c0bc85e903fe 0x16520bcc6090b92 0x183c2db423f847e 0xd2c1c684948b2b) (w 0x14a425d438d874e 0x2af43f34b198626 0x90c11e81de9637 0x2a8a58ec5910ba2)) (q (w 0xbfc1a54aa385ae 0x155458e4b1f8602 0xb6c0c4827c963b 0x2c8e0c582809643) (w 0x14c258ec4fb1639 0x8c04a4b258dde 0x11f42084b27812e 0xb5616a84ea9653)))) (q (q (q (w 0xe6c1a34b2b89d2 0x103a597c4df165b 0x108c2dd440f8096 0x25c011807a9663) (w 0x15a43004023812a 0x2cce30b85ba80f7 0x16ea59ac883149d 0x10ac5994b378c22)) (q (w 0x2ce629985e69667 0x29062cc859f1481 0x177425d859b1219 0x10453045dd9482) (w 0x29062158b36921b 0xad428f8ae50bbd 0x1244455840294c3 0x134088828a95cb))) (q (q (w 0x2cee1ef84150826 0x16f259ec0d10825 0x18542dd4b3f89f2 0x34449284149683) (w 0x8e41dd89de9687 0x104c1cc8346968b 0x3a25a3c3e5082a 0x2d2602d8137018e)) (q (w 0x2d2e2a6833109a9 0x15dc5a6c9dd092d 0x25a42cd8ae4969f 0x219454b84d496a3) (w 0x26342ef4b538666 0x2d562a085ec931b 0x21925abc8e509b5 0x5c42644a07940e))))))) (q (q (q (q (q (q (w 0x13e42dc4b598a6e 0x130618a84c096b7 0x13aa5aec12d1221 0x26da5afc4e9032a) (w 0x2d8e4328b61914a 0x16e25b2c4b10991 0x2da63078b6789fe 0x2dae2ed859909b1)) (q (w 0x1adc35c88830dc6 0x2db619983d510ca 0x2dbe27a84b1098d 0x105253ac22314e9) (w 0x68432b4b7187be 0x2dd630a8b6696e7 0x69a5bbc333080d 0x12c45af4b798092))) (q (q (w 0x13d42dc4b7b89ea 0x2dfe0f6852e96fb 0x268a559c4ad1565 0x244c302860314ea) (w 0x2e0618a890e94eb 0x24842724b83895a 0x242c1f844e590fa 0x2e1606e8b709217)) (q (w 0x2b925c3c4ad0979 0x177a5c4c46307b6 0x22162928999110a 0x79615c81e505f5) (w 0x9f2218c43107dd 0x16ca5c5c143028a 0x9441354b8d8962 0x2e4615a82de971f)))) (q (q (q (w 0x14143fb8aa90f39 0xd2c1da880109f2 0x1a5c18282ff0602 0x4e42514b938dc6) (w 0x2e5e0968490972b 0x18125ccc90304d5 0x8940914b9b8aba 0x2c417e4b9d8c0a)) (q (w 0xbfc18089d2973f 0x12925d0c9ad13a7 0x15542ff4ba38792 0xf7c20e8892974b) (w 0x2ea64e98800974f 0xd2a4d0c4711341 0x18125d5c4a5074a 0x24a25d6c55b08ee))) (q (q (w 0xbfc4c04baf8c26 0xc045544bb1860a 0x11ec3024bb3860a 0x156c2448604976b) (w 0x1fcc27f8ba8976f 0x1abc34b86d91762 0x2ea617f830307d6 0x251a5dcc5c91629)) (q (w 0x2eee30b85c905d2 0x10525dec6710db9 0x104a5dfc4130732 0x18240c34bc18836) (w 0x19b436c84be9787 0x2f062418bc0978b 0x1352580cb0105e9 0x8cc17c4bc78a96))))) (q (q (q (q (w 0x2f2e27a85b69793 0x104a5e6c6110b6d 0x105a5e7c4110096 0x16ea5e8c0d9067e) (w 0x2f562118bd38c12 0x106e1ef841b179d 0x13225ebc901064d 0xc9c2654bd98a66)) (q (w 0x128a5eec97b17b7 0xed449c4bdf827a 0x12ec3ce8877046a 0x147c18282ff09fa) (w 0xc045c98a449273 0x229455e4a458606 0x2f8e21587ee97c3 0x16fa5f2c5a71655))) (q (q (w 0x2f8c59b4be789fe 0x2c2c3014be38fde 0x2e843724b0b8bfe 0xcfc20c4ba19766) (w 0x2fa62d48bce867f 0x2ba25f5c1390951 0x8642c94ae98a66 0x2fbe25884ca97db)) (q (w 0x18125cccb9907e1 0x179a5f8c393072a 0xddc1bd83fb0b52 0x2fd6159899697e7) (w 0x1fda15cc2b91351 0x2cdc40249a99766 0x8e41dc857697ef 0x2fee1f18bce97f3)))) (q (q (q (w 0x20025fec0a705f9 0x13f42de4bff8a0a 0x300e4d68b1e9803 0x10ac5fb4c058dca) (w 0x274c3f74bf7900a 0x2bda603c69717ee 0x255c2b187e712c2 0x21dc2308ab50852)) (q (w 0x2c7c3f58693148a 0x1fcc28385bb0846 0x1f3c17f87fb0ede 0x2fdc3f783b50ad6) (w 0x30145d94a458356 0x1f3c52284f50fee 0x29165fb87ef076a 0x1f3c5fb8ba10fdd))) (q (q (w 0x260460186da9743 0x2e843fb84f50fe6 0xc1417f8a450f6e 0x29165fb87ef076a) (w 0x13542a5848712ad 0x1a4443b8921156a 0xc141808b1f0d26 0x140c5fb87ef076a)) (q (w 0x29143ce84fd0fee 0x2ad42e48b529743 0x1a4c34888771242 0x1fdc5d087eb163e) (w 0x29143ce84fd0a06 0xc0c60386b9076a 0x16e45fb87ef060a 0x2d4e11a8576948b)))))) (q (q (q (q (q (w 0x9a25d0c2b50bbd 0x25dc55e4bb3856a 0x300e1da82ff0602 0x1e72602cbf70fde) (w 0x2ad428184f51352 0x1a4c34888771242 0x28443f349a9963e 0x1fbc1da89a9180a)) (q (w 0x1f3c522860917ee 0x291627e8a1c9353 0x16ea5fec0b317f9 0x26a44008c058c1e) (w 0x302630785b8980f 0x26da605c9a91002 0x13fc5c987f30d5e 0x2fdc3f783031816))) (q (q (w 0x10a43f389a91002 0x16e23e7c7cf180e 0xe542c749a98a0a 0x182c5dc4b938b2e) (w 0xb2630582c89773 0x163a5fbc151099d 0x4b417a455f8abe 0x302e1a38410980f)) (q (w 0x2012606c19b0389 0xf8c4d947cf8f9e 0x303e08880e89367 0x712608c2610511) (w 0x16f44024c138332 0x1a2c11a82f6982b 0x202437381270582 0xb5c30484d901d2)))) (q (q (q (w 0x2494143817d0082 0x33418283010b62 0x8d45554c178f9e 0xed44a88b1e9557) (w 0x1276093849d0fde 0xee41a689ad11ad 0x3a4028805b0e5e 0x33417f8301093a)) (q (w 0x2cec074434d8f9e 0x12760668b850086 0x182440482c10699 0x1edc3a58c1707f6) (w 0x2cc05a80af05fa 0x1fdc3ce85bb014e 0x274c59b87ee869b 0x1f9c55e86af0d2e))) (q (q (w 0x140c37f8801069a 0xd364028c1509fe 0x1f3a397c2d705e5 0x244c388474b8192) (w 0x1c463e787fb0ede 0x2dbc38881ff0995 0x12c43a5880509ea 0x14cc30585e68e23)) (q (w 0x172450147fb8b92 0x15f42634abd8a96 0x16ac2d786030c0e 0x100423082e71172) (w 0x2f843e783030602 0x5f426c4b3b89fe 0x274c34889210d46 0x1fac3f38b3b1002))))) (q (q (q (q (w 0x10ac21184290fde 0x1d2c38887f7100a 0x1f3c1828301069a 0x1c4645d89b6869b) (w 0xc0c4e9874b8d26 0xb9c1424b3b8fe6 0x29843db4b858f9e 0x13640be8b8504b6)) (q (w 0x24e436987f71242 0xc045e98809156a 0x1f3c3f9830505fe 0x2cec3f384291422) (w 0x1a8a1a6c805069a 0x16ea49cc0bb02fa 0x183c58d8a618852 0x24e426c4b3b8d52))) (q (q (w 0x2cec43e8921080a 0x1f3c18283030602 0x2cee30a85b89273 0x1fdc5c2c4f91811) (w 0xd3440088051272 0x24e645d8b1a869b 0x138c58dc04d068d 0x16f420984150732)) (q (w 0x34414582870b62 0x1e725f0c4230f9e 0x49c48a4ba99752 0x6ec40080e9076a) (w 0xbfc2de8ba90a0a 0x201421187cf01a2 0x2e7a5d4c34d0fd6 0x3440cc8197168e)))) (q (q (q (w 0x105a5cfc4230f9e 0x69c4f08041181e 0x874141842301a2 0x274c49c8692981f) (w 0x2e7c60784f91002 0x1f3c2de8ba90f6e 0x20143f38be10846 0x16ea49cc34d0fd6)) (q (w 0x249420989d38bf2 0x1f3c0688be11272 0xd343f588050846 0x1f3c24e8bfc9273) (w 0xd343f588050846 0x1e721a6cbe31272 0x1fcc5d88ab517fe 0x1fae22683fa893b))) (q (q (w 0x24e6226860d111d 0xa221a6c34d1009 0x10c5a14b9f8332 0x1cbc1454b438082) (w 0x2ff405780411006 0x2ea63e780e9016a 0x1b245d48127092d 0x2c7c34d86970d16)) (q (w 0x1fbc3ce83b5046a 0x10a45088a410a06 0x6845fe4b1f900a 0xc040be84d90fee) (w 0x248435187cf060a 0x174c3e78ab50da6 0x19c41384301963e 0x2014508849d0dba))))))))) (q (q (q (q (q (q (q (q (w 0x127625a85d302b2 0xbca3fbc5051421 0x201255ac2d7044e 0x200424e879d0fee) (w 0x2d43db449d8602 0xaec46d449d893a 0x127624e83e9056a 0x1fcc40284ff1421)) (q (w 0xc061808801093a 0x202424ec42917a5 0x2ff2180c8050602 0xc063e78301019a) (w 0xc041a680310655 0x2da460188008657 0x2f8c18087e70656 0xcae27c8b3a8603))) (q (q (w 0x20121a6c12701d1 0xad417a43018602 0x2c00a86c08fef 0x1b02400c8170022) (w 0x2c4258fc0a50162 0x2ea620b84130682 0x1b02468c07d11a1 0x2f860518bb18156)) (q (w 0x2f8e0b6825d04ed 0x2a1419981ad069d 0x13be2aa84ee835b 0x5da5fec4250b6d) (w 0x8440c64bff8066 0x3ea0c6c4d509b2 0x18344a3429d853a 0x244c4c24c038b52)))) (q (q (q (w 0x80c14a81de981f 0x9aa60ac5eb0bce 0xf8c59447318e62 0xa7614e811c9653) (w 0x58a60bc2bf0bb5 0x189432480bf155a 0x177a556c6630cbe 0xe8c2b44c1983da)) (q (w 0x30641344225844a 0x306644188ff057e 0x8d426c8a2d1539 0x13fc3c1878d0666) (w 0x28b60a3814309ea 0x5045168b810efd 0x1dcc2dc83d5028e 0x2e0621184290eee))) (q (q (w 0x2eca60dc315097d 0x2c425d9c141028a 0x32c4498b49004a 0x8d454e4b118846) (w 0x25a260fc65b183b 0x270426c4c218576 0x50c19984d89383 0x34420a4c23828e)) (q (w 0x51c0a08c1a984b 0x30a606d8288984f 0x308a615cc270efd 0x67450c4c2d9242) (w 0x30be61187829433 0x1e42618c6171661 0x10ac3c84c33966e 0x5d41934c339866))))) (q (q (q (q (w 0x278c05a8772986b 0xccc1da86e5135a 0x1dfc3c1878d150a 0x50c28184fd0a0a) (w 0x2cc43bb8c330ef6 0x5c44fc4c338b72 0x1d8c5c085ba986f 0x2cc43bb4b819866)) (q (w 0x30e62aa89849867 0x1e325c0cb810f21 0x18243c84c3b983a 0x30743b14b819702) (w 0x2a7437d8576987b 0x15da37dc3b5046a 0x1bec3c64c3f876a 0x194c54e4c4196d2))) (q (q (w 0x183c3c688f9046a 0x23e65c08c411662 0x1e3428188750efd 0x2e9c30785bd0ee6) (w 0x31060a08b310846 0x1d8a621c5051811 0x2e043ca88f91882 0x31061c0832691f3)) (q (w 0x311630385a90831 0xbac2ec848715b1 0x1c745c5857905ae 0x21dc36c867b0df2) (w 0xed428f84bd0dba 0x51c0a085030efe 0x2e043ca8a8f0ed6 0x2b6650e88f90a96)))) (q (q (q (w 0x181c2da85a90825 0xb5c05d84870c0a 0x19444408b8b0502 0x2b643b18235153a) (w 0x50c47c854b143a 0x1dae547876b028a 0x1e3447cc60f1661 0x107c59b476b8ed6)) (q (w 0x2b643b5877a95b3 0x12f460f86dc8ed7 0x1e540a381410a3e 0x29843b94b8b9702) (w 0x1b8443b8c270c1e 0x1e3427c87831846 0x1ddc516877f1716 0x28ec6114c1f8ed6))) (q (q (w 0x1e343bf87830a3e 0x1d8c282850309fa 0x1e540a38141183e 0x51e3b587771702) (w 0x21d451dca110ee5 0x2e043ca8141028e 0x1c9c0338588983f 0x125c3c1812f0962)) (q (w 0x1b142dc83b51846 0xfbc35488bb1242 0x1dac3bb878707aa 0x29043bd8b81028e) (w 0x51c51d8c1f0efe 0x1c9c37d87628e4f 0x194237dca410ef6 0x1c9c3b18c1d185a)))))) (q (q (q (q (q (w 0x1dfa3b5c76b0eee 0x1dac3c18b7b1716 0x1c9c3b186fb0a96 0x302237dca410ef6) (w 0x1e4437d878d028e 0x1bee1db8496828f 0x13242658381114d 0x1dae1cd8a0a8e4f)) (q (w 0x23fc5d9477b89d6 0x1e323c3c1470ece 0x14143bf8ab10a3e 0x2ecc3b34a3b8a06) (w 0x5a40e44b81828e 0x27b43bf4b8b80ca 0x1e0c27a84fd0ec6 0x1d9c0a18a111846))) (q (q (w 0x1e1c3708653028e 0x28425d9c7730f22 0x2ecc3c68c2f09f2 0x1dcc3c887870dc2) (w 0x30762aa8b2a9767 0x2a1460fc923184d 0x13fc27c877f0f06 0x51451041438286)) (q (w 0xad40a387670282 0x28865d981470ece 0x2ece1c382050a8d 0x308a613c2eb04d1) (w 0x140c3c1877f183e 0x1e423bfc5b909fa 0x28b45584c1f8b72 0x9a415285e90a3a)))) (q (q (q (w 0x2a7432988ff10ee 0x50c3c682350b92 0x5143bf8763183e 0x1e440a387670282) (w 0x9b20a1ca210f2a 0x51c3b38141028a 0x1e4430481428eff 0x1dca0a1ca210f2a)) (q (w 0x1e5430481430ce6 0x19c43734a2d9442 0x13f43c18c2304da 0x51c3b38141028a) (w 0xa4c3294783945a 0x1e0c3b18235153a 0x5142148b410f1a 0x1dcc0a387670282))) (q (q (w 0x50651087950286 0x1e420a1c3930951 0x97c4fa41418282 0x51e48183ee828b) (w 0x30ca149c4f91839 0x30ec3b3c60f0282 0x1dda3c1c66d13fe 0x9a24fac14117aa)) (q (w 0x1e52510c9ff0cda 0x30f2516c9f51702 0x28b433686d91476 0x1d9c3c687870ca6) (w 0x1d9e50889f50f2a 0x1d9c3b985031855 0x50450e87768ecf 0x1b643c187630ece))))) (q (q (q (q (w 0xc9a0a0c77f0cda 0xf2425347638066 0x5043c84767827e 0xc1618284ae8283) (w 0x2c7a257c60b1871 0xf7c5e04773816a 0x1dfe1bc8bf28eef 0x2d1a389c4470e25)) (q (w 0x17245874783801a 0x1e36306880a8f0f 0x25023c8c50d153d 0x8c44ec4795825a) (w 0xf441ab83ce9017 0xf463048786879f 0x9b23c3c4ad1301 0x12fa4a0c2510ce2))) (q (q (w 0x6c44a086dd0692 0xd26256818509b2 0xfaa4a0c15f04d9 0xf5418a86cb8d96) (w 0x276630689569303 0x9c24fac6131745 0x17a415283ef1206 0x28ee2828b3a945b)) (q (w 0x12fa355c6ab1509 0x248434b86d9035a 0xf544db86a90d5e 0xdfc3b141ad895a) (w 0x2a765e2826c86ff 0x18d254fc2e70c05 0x263231ac59d0b46 0x1352558c3b50a3e)))) (q (q (q (w 0x2c7e2568b0f8666 0x16ca56ac84115a9 0x10843b34b3b8b92 0x2a3c3f24b4788e6) (w 0x17c0cb81c49703 0x3400280b89747 0x198435f84668173 0x1afe199840488cf)) (q (w 0x2f065428af10501 0x3ea1f1c3e30831 0x2f1609181250262 0x2fce05e82590501) (w 0x59260ec2110aa1 0x17c42d94c1f8c8e 0x30ae2b186069847 0x1c2a616c193037d))) (q (q (w 0x128a617c0c70182 0x18244ab41438286 0x123c45588709867 0xf0c22884a49157) (w 0x82410885769873 0x12402684168413 0xfc02184169877 0x311e0698ba8987b)) (q (w 0x602624c60d157d 0x50400141818282 0x24fe0a0893e8007 0x1882313c1410c4d) (w 0x50431246218282 0x198e0a086628c4b 0x197a332c1410cc9 0x50430f465f8282))))))) (q (q (q (q (q (q (w 0x72e0a081ca8c3f 0x23c23ffc1410ffd 0x50437548f18282 0x1cc60a087308dd7) (w 0x16f20a0c1411559 0x10744154aad8a06 0x28c4034c4b8852 0x17c0cb81c6989b)) (q (w 0x13f4281883c989f 0x314e211880c98a3 0x315640e86151031 0x201a62bc4291031) (w 0x314a62cc0a30156 0x297c4264c539896 0xa2262dc50509fa 0x5643d14c5d9112))) (q (q (w 0x19c0df4c5f9042 0x318e1db874098c3 0x319628083b510bd 0x3a2633c4631611) (w 0x2ac3b8880700be 0x2c008870a98d3 0xd52635c835002a 0xb643754c6d8c4e)) (q (w 0xd2a637c2f505f6 0x116a638c3a7065e 0x31ce2f485ef0b96 0x70263ac15904d9) (w 0x12ea013c1c7004e 0xd1c20b49e993d2 0x5cc2674c779752 0x7340eb82ce82e7)))) (q (q (q (w 0x72e0e582dc98f3 0xb7623284630d41 0xa2c14381911315 0x31ee48986069317) (w 0x31b263ec2b304d5 0xc41934c7f8622 0x29460be8a509903 0xd7426387630991)) (q (w 0x282a3b1c5190a2a 0x13cc2754c838086 0x321e0ac81b4990b 0x145c275804d09d1) (w 0x26c0744c898a32 0x32360c2897c9917 0x106e20d83df1815 0x1c02605c52711e1))) (q (q (w 0x6140d949839306 0xa145bc8286991f 0x324645a886496f3 0x298440b83d5150a) (w 0x325618a81ac9927 0x6d264bc3330695 0x28860ac82511442 0x131a64cc057190d)) (q (w 0x100a5ffc4c917fe 0x11c5e24c9b817a 0x2f1264ec00d0096 0x327e0068049008a) (w 0x1632513c049144d 0x2d7c41a861b0792 0x216428c85150a2e 0x7640e9824b0492))))) (q (q (q (q (w 0x328427c88589943 0x32860ec81d30496 0x2162651c4fd10b1 0x146428b8ca316be) (w 0x1322651c8351942 0x7740ec8841119e 0x1d6a0eec5190a2a 0x32963e388cf815a)) (q (w 0x107c5054ca7825a 0x13f464484e90b7a 0x14641b1851710b2 0x104a644cca31942) (w 0x3241454ca1924a 0x7ac0f784bc9947 0x77643a81dc9953 0x1f1c655c2b50c45))) (q (q (w 0x19c0e2815103ba 0x21541268a11102e 0x7640e985b90c1e 0x77642c891b10ba) (w 0xb4a656c8c905e5 0x1e1a169c277015a 0x184c2c64787862a 0xf2628a85170792)) (q (w 0x209a503c333140d 0x295a657ca07090e 0x32ba52bc33b017e 0x212c23087df030a) (w 0xb9c490887d1912 0x1184300848f0d86 0xe9428b851b0bfe 0x145c28a860f0b1a)))) (q (q (q (w 0x92c1e4883510b2 0x74c0ee87ad0492 0x146c4cf41dd83b2 0x324c41342498a2e) (w 0x9243ef8185090e 0x13fc4208c891096 0x74c0d5824b03ba 0x146c2ff846103b2)) (q (w 0x233a124c8590a2e 0x28c33f43c9825a 0x13c096875b0aa6 0x2c4408b81190686) (w 0x6f4644878b024e 0x145c28d85ff0c02 0xf2c0e981d9049a 0x2164245835d0a0a))) (q (q (w 0xd8c0ee82490f5a 0x154e28f885c822f 0xa9437e8af50af2 0x45c24a88c70d92) (w 0x215416b8461076a 0x141442086010bfe 0x9243d688590a06 0x89c28a85170a36)) (q (w 0x154c420411783ba 0x277c124c5030c12 0x215411383b510b2 0x77408b858b0496) (w 0x19fa2a9c1d903a6 0x17e446e458d8156 0x31c04881070236 0x28c2c6810780fa)))))) (q (q (q (q (q (w 0x49c096875b0796 0x1636245836306ba 0x93412581bd0aa6 0x45c2c581d303b2) (w 0x170c2eb411783ba 0x20d43088858837b 0x2b0413e41dd822e 0x19fe33d89210aa7)) (q (w 0x45c41a81dd0e45 0x105a08bc5170a36 0x248450341dd8196 0x6dc264472390fa) (w 0x45c28c85150372 0x233e33286f4836f 0x28724cfc54f11e1 0x2b0642c81170372))) (q (q (w 0xc545428a290dc1 0xf540db88411927 0x284440b8ac1104e 0x21640be8c891096) (w 0x26220dbc1170372 0x13fc420878713e2 0x5f4644884b044e 0x92c3d68859022e)) (q (w 0x6e60db81d903a6 0x6dc0e9860f0495 0x16e44f8c85903b2 0xf9a0dcc8590372) (w 0x146c12d85b31662 0x6e43e381a50a32 0x6dc0d3800d10b2 0xd9c644811703b2)))) (q (q (q (w 0x162c50e4ac187d2 0x96c2d983e71582 0x146c1f481b90f8e 0x74c125851906ce) (w 0x6dc0d281a7001a 0x2164644811703b2 0x205c4f88a60822f 0x264a08bc859022e)) (q (w 0x17fc23081a59466 0x2d7c1da884b0666 0x108c41a8817104e 0x146428d842b0852) (w 0x145c08b858f10aa 0x18240dbc5bf0a2a 0x74e4908b0e8373 0x278c28f83150da9))) (q (q (w 0xed419988410b17 0x212c50e88270ec6 0x215428c851716be 0x284440b81b70c1e) (w 0x20d20dcc1b910ba 0x6de0db81b90c22 0x205c413833313c5 0x13f44258a611662)) (q (w 0x253c0db85031082 0x20d41da848f0d8e 0x2c2c5e984610932 0x141442a84fd06c6) (w 0x146c28a85e7036e 0x14661da848e8373 0xd8c28d8b0b08c2 0xc5425d86db1182))))) (q (q (q (q (w 0x215428f8a61102e 0x12b40dc885d0a0a 0x140c42084fd1096 0x290441a41b9836e) (w 0x2c3a0dcc1b90dab 0x19c2c6476391ca 0x1f1a2c6c12f0e76 0xed44c682b5016a)) (q (w 0x12ec4f5834a93e3 0xc544f8881693d7 0x1eb4199858d13d6 0x210442a83b5095a) (w 0x2b062e188f093e3 0xc3c1fd80af08b9 0x125436288770976 0xd741ef841b08c2))) (q (q (w 0x212c256836706c6 0x2bf447b4367906a 0x21741b38817062a 0x209c2c68835076a) (w 0x92441a885d13e2 0x13f4425861117a6 0x141442a85031082 0x6dc3d681b90b6a)) (q (w 0x9f42d188648373 0x1b9c372867b0d76 0xb9c3ef8185150a 0x18042ff82d708c2) (w 0x21040dc85170a36 0x13e4425882709fe 0x183c59881b710aa 0x230c17d424990aa)))) (q (q (q (w 0xb5c23088fc86cf 0x106e30489851866 0x106c42e851f13bd 0xed40dc82350a2e) (w 0x43c04a441b8492 0x30cc46685e70232 0x145c28d8609130a 0x329a087c1170a2a)) (q (w 0x1be444185df056a 0x43c42e851f0af2 0x4bc096873b0eb6 0xf2c0dc8235024e) (w 0xd8c245856b06ba 0x46620d8249076a 0xb5c23082a5118d 0x18244c28c33119a))) (q (q (w 0x6e411a85150a2e 0x329220dc249076a 0x8d417d82b50576 0x1a2c20d885d0372) (w 0x9241da84950d9e 0x145616b8a148837 0x146c20d84610c0e 0xed40dc82350a2e)) (q (w 0x10a41a6441b8492 0x2db405d8051102e 0xccc0c2862f134e 0x209c1e487c7056a) (w 0x13d4425878b1622 0x6e40db81191082 0x4b43ad810f10ba 0x106c093812f0e76)))))))) (q (q (q (q (q (q (q (w 0x9242b5835d0796 0x69a087c3630916 0x180435185b5144e 0x145c28d82e70192) (w 0x6e40d581b703b2 0x16d408a80e883b3 0x14457d8607012e 0x146c08789a708c2)) (q (w 0xd741e581170a2e 0xd8c24582490ad6 0x1cec58888270666 0x1f7c0c2878b025e) (w 0x6e420d812703b2 0x46442084f51096 0x1484478410f836e 0x26e44db41158a46))) (q (q (w 0x1b5208cc5d7022f 0x945d4410f821e 0x9a20dbc1390196 0x18c417d41b982b2) (w 0x926023834683b3 0x13621aec25704f9 0x134c0d943638302 0x56c18e84be8793)) (q (w 0x14841b6857882b7 0x197c0c1862086db 0x134e11a85788837 0x2b0228bc23505e5) (w 0xab42ec451b8b8a 0xdbc15045238b8a 0x18c618989ea8b1b 0x197a36ac04b1415)))) (q (q (q (w 0xc4c1a546398c72 0x1d6e16b82f48e77 0x1c8a087c10f10b1 0xeb424b478b830a) (w 0x1f1e05f86208f5b 0x23c23efc18b14ad 0x205e16d82ed0762 0x22da413c31707e9)) (q (w 0x2f2241ac9b7062a 0x168c1f74841825e 0x212e33888bb18fa 0xe2e1c7838b0aed) (w 0x176a42ac47b1891 0x18340c348598576 0x22de18d83ea90bb 0x27d2461c3d5136d))) (q (q (w 0x184c30248c788f6 0x23f62aa847b05ce 0x17624dcc25b0511 0x15c442949f18b8a) (w 0x143428986b493eb 0x158c1748984942b 0x295e0d084ec944f 0x9c2463c139118d)) (q (w 0x133257dc1530562 0x15545264b118a82 0x21544174bc989e6 0x48c1d186069893) (w 0xdce1b985789913 0xd52397c2a50e5d 0x10121b9c9d106e6 0x15546424ca5817a))))) (q (q (q (q (w 0x61426d4c858962 0x32be27984c6994f 0x5da550c0bd1541 0x12c46574cb18a82) (w 0x77e08781de995f 0x16224b6c10f12d9 0x43c4bf4589821e 0x2576087895c92ff)) (q (w 0x244a457c10f115d 0x43c4b04913821e 0x2a4e0878a9292c3 0x2a0a543c10f150d) (w 0x43c3f64a83821e 0x2e087800a8fdb 0x52008c10f0021 0x43c1644015821e))) (q (q (w 0x24c608789308593 0x8fa58ec10f1639 0x43c0bc423f821e 0x29d60878a7482f3) (w 0x303a60ac10f1829 0x43c4c54c0f821e 0x43e0878c7a9317 0x216a63dc2570e09)) (q (w 0x3043664cb3956e 0x31ee2e28c7a996b 0x198a65bc00b0e19 0x543834cb985b6) (w 0x443844cbb8016 0x1afa65ec00b002a 0x4465b48a5914a 0xb9c4c54cb7802a)))) (q (q (q (w 0x180a660c0c9197f 0x32417388b90b56 0x10cc56584669987 0x5435244338b32) (w 0x2c545494acb8016 0x2e6e1748b9a998b 0xba40ef4cc792c2 0x21414e81229993)) (q (w 0xe40c64ccb818e 0x33362ce8268831b 0x198a5f7c4f717dd 0x1d12667c2a70562) (w 0x33342ed4cd18576 0x33562ae896099a7 0x335e05f83350809 0x2e7266cc2250245))) (q (q (w 0x15042f44b9d85d2 0x4e45ce89611526 0x296a66dc60d0b92 0xba46154cc7998e) (w 0x33762a586049857 0x1d4a66fcb9d1525 0x1c92670c1310272 0x22a2671c131026e)) (q (w 0x4c43a248a992fe 0x2fbe0b68bee99cb 0x23d2454c60d1151 0x2ac38548f5819a) (w 0x90c0ef4ce78146 0xd845e24ce9847a 0xfc25e2c2250ad2 0x89c178497792ee)))))) (q (q (q (q (q (w 0x33a42ae859285e3 0x17a41bc82c512c2 0x33ae2e485390bce 0x33b60c98083009d) (w 0x2c00a8011002d 0x664244807a802f 0x22e43518cc30b56 0x2b2417b407b85ce)) (q (w 0xac40ae82689593 0x114c5ce88a899df 0x25f2678c60d08f6 0x30762a88c1d05b6) (w 0x32ea565c0111595 0x83c0c74cbb8022 0x77a0c7cbf31542 0xc5c63f420f8546))) (q (q (w 0x328a63fc2ff0547 0x8640df4ca39226 0x13dc0e24cf392c2 0x22ec45b4cf58336) (w 0x33e61de84a499ef 0x26fc0ef4cfb8c32 0x7ac0b14cfd9226 0x13b20f5c26d04d6)) (q (w 0x33fe27e877b8ef6 0x15da45ac8b50d7d 0x147c3e449dd93ba 0x33ce13a8cf29a03) (w 0x291a681c0c90d45 0x26ea355c7c10d56 0x248426c85990956 0x18243e683ef0d52)))) (q (q (q (w 0x1aac281816b0b72 0x1f0c3e583d50ff2 0x340c0be8199197e 0x1aae54787690192) (w 0x28124ddc461153d 0x13f42dc4a059176 0x3040638806948f 0x1116222874c953f)) (q (w 0x34161df83c50e99 0x264a37dc12f0df5 0x2e9442783330866 0x217c2ed86130b82) (w 0x14a435b86e10e3e 0x26bc4e289170a3e 0x122c1ea8315136e 0x1f3c3af82bb08f6))) (q (q (w 0x213a683c0ad0d56 0x23c458e82db1592 0xabc2308463074a 0x1c7c6388b97092e) (w 0x1a0c34986c50dc2 0x1474295852910be 0x26bc55889c5122e 0x1e4c1ea8315136e)) (q (w 0x341c41c82bb025a 0x1f8c05687cf0ebe 0x11e43a64ac98d56 0x17c0528806963b) (w 0x11e467d4d0780ca 0x179c1bd84a499f7 0x1724306847b0fd2 0x9d461688069a13))))) (q (q (q (q (w 0x8f468380a50162 0x218c616c79312c2 0x172c29c874c9a0f 0x33ec68385eb0bde) (w 0x172e09c88630c32 0x2940588ccb100d 0x113c3a6847919f7 0x2b42e58d078886)) (q (w 0x34222e5c8630272 0x2b42e58d070272 0x20e443184b50272 0x281650289b68b97) (w 0x12043a64d0790be 0x116c2408cc49a17 0x2b846758c2d15be 0x2b42e487930c16))) (q (q (w 0x4b468383e90916 0x172c1ea80ad0ebe 0x22944db45cb90c6 0x2b242e548a587aa) (w 0x213c02f8cf48b97 0x5b40588a2b100e 0xd2a564c845014a 0xe3c21982a306de)) (q (w 0x177c2cc85c3161e 0x100415d83330bb6 0x1c7c67a884f0666 0x17c43e89210d2e) (w 0x201c35486af122e 0x2b405883ef0ebe 0x2b2405e80bf014a 0x5b43f187cf07aa)))) (q (q (q (w 0x2ac54f4433908a 0x72416d82f095bf 0xdd40f88c6511e2 0x40c24b82af0bbe) (w 0x1a2c32286c50e3e 0x1acc45d891700be 0x119405883ef100e 0xaec0968b8915ca)) (q (w 0x5b405280ad0ebe 0x119431e41f187aa 0x176c2ef837501da 0x1c7c08180ff172e) (w 0x22ec48b86450d8a 0x4b41f78c670d66 0x2f4056875f0576 0x1f3c1ea843303e2))) (q (q (w 0x172c42286ab0fc6 0x7c602e8aae81db 0xbc629985010991 0x33b46798a170685) (w 0xd0e4b081930106 0x20c0df82190245 0x150424d81df0326 0x1d32219c5ed0bd6)) (q (w 0x110c227849919f6 0x2f8c13b85ab0866 0x17c67a889f0686 0x1e4c09c80b1100e) (w 0xd0e0b680ad014a 0x2f8c219c9f903bd 0x64c26c89610956 0xffc63281c502fa))))))) (q (q (q (q (q (q (w 0x33d42488497109e 0x22ec02f89210d8a 0x2c41f788070d52 0x2943c983d5025a) (w 0xff405d83431072 0x2b240b680ad0ebe 0x172c42280ed10c6 0x2f8c533843281db)) (q (w 0x7140e4821712c2 0xa8e05e82a28687 0x16fa08bc1170bb5 0x3b2219c5050c36) (w 0x275c51144999482 0x1abc48b86d90e3e 0x20dc24dc9b70a3e 0x30322dfc3151886))) (q (q (w 0x1b44426805f09fa 0x93c38284ad1886 0x45c51182a504ee 0x26dc48b871f0d52) (w 0x1b440cd884c8b97 0x16f407281c51886 0x6c1a7833318b6 0x147c295864d02c2)) (q (w 0x12ec58c84bf06aa 0x2c42e585990b86 0x1f3c0d583fd014a 0x1abc36c80ed0d56) (w 0x1a4c63883d5136e 0x1d722e5c315138a 0x166408b8c430576 0x172c0a88875097e)))) (q (q (q (w 0x16fc4db86af0db2 0x2b407683d5062a 0x17c36644bf8932 0x4b450245bf80ca) (w 0x1d8462188610b97 0x126425f883b015a 0x1a9a24cc0ed07aa 0xe042a444bf8182)) (q (w 0x132231ec4cb0992 0x2664421464d9882 0x22ec3628c43025a 0xf543aa882f07de) (w 0x2a9c1bb80908e0b 0x93428e84cf064e 0x11415281f50bbe 0x714533830d0326))) (q (q (w 0x39407185890392 0x2945b485bd0b72 0x245c38f85030162 0xfa4520870507de) (w 0x3b424c80ad07aa 0x5b452087049333 0x126407680ad1332 0x136425585888e0b)) (q (w 0xfbc35489210b72 0x1b3467a88510666 0x16fc0e2817d0162 0x211c281816d014a) (w 0x3b41ea84990e0a 0x1c1631082dc8933 0x20c442685cb0ead 0x152c2308c329333))))) (q (q (q (q (w 0xccc4ebcb1f1326 0x1aa443e89211332 0x26661ea831507e2 0x26644fcc4fd1235) (w 0x266659980ad1476 0x1afc1a584630545 0x335c199886510ce 0x1a2c3814a1787aa)) (q (w 0x3144606883c954f 0x21f44a78a16955f 0x4b424b86c30d8e 0x20bc51d8843076a) (w 0x2abc05687551482 0x29405886a700be 0x26663e789990fb2 0xc541ea84ad121d))) (q (q (w 0xf442a38af4955f 0x59c13a8a3b1593 0x1aac07684991332 0x5b448e834284eb) (w 0x17c1868bdc8687 0x5b4052834300ca 0x3b41f482750a06 0x147c4f540ed8932)) (q (w 0xd0e452884c84eb 0x132c26480311881 0x7c612081f08933 0x24762a7818909ad) (w 0x242a4ccc5251815 0x1f041ea87c3095a 0x13f45e64ae59386 0x10cc3e4851f15ca)))) (q (q (q (w 0x1f043e587bf0856 0x1f0c1da8a168867 0x1f2c28284fd0f92 0x152c61f87c895cb) (w 0x85c0d48b5f0526 0x2c3e0e281c9044e 0x21d43e182930f91 0x1f0a43ac7cb155e)) (q (w 0x2c3c0be819b150a 0x27244c04aaf838a 0x2aba4c0c05100ce 0x24843e5887502a2) (w 0x1abc34b8ae50dfa 0xf544db86a910fa 0x260435587cf0f6a 0x340425d487581da))) (q (q (w 0x1b6443a84ab1886 0xf5421989b70d5e 0x3b44e187c10f96 0x2662219c0ed0f9a) (w 0x152c61f85710456 0x2b1c3e1846316f6 0x1c7c6388a17091e 0x21f434b86fd0d8a)) (q (w 0x1aa435788bb122e 0xed43e583d507d6 0x188416e81a48977 0x1fe451580bd017e) (w 0x22ec44841a58f86 0x15c44c0c6f910eb 0x2dec5b7854b0a3a 0xc3c1888317034a)))))) (q (q (q (q (q (w 0x2da43e483b50976 0x1ed43e78a410f7e 0x1f2c21987cd0d56 0x29043e541a581da) (w 0x1cb225dc0ed0867 0x1d2c4f146ab825e 0x291c3e487f9076a 0x6941ea86091886)) (q (w 0x1f0425d87bf0f96 0x140c48d44bb81da 0x6943e584bb0e97 0xc5424d40ed81da) (w 0x126e11582f8834b 0x21fa25dc5670c0d 0x25722b3ccd7066a 0x2bcc549487f864e))) (q (q (w 0x2abe28185b89393 0x2b962308ba5109d 0x1d34427856113b1 0x110c22788a515e7) (w 0x211409c847b1a12 0x11162288444961f 0x77a228c46d1639 0x2b944384b1d84ba)) (q (w 0x26dc354887d114a 0x12246854ae587aa 0x2f3621c845a9713 0x242a5eeca41106d) (w 0x2ee44bf4be3862a 0x1da42308cc49817 0x110c2278cb6981b 0x24260af8908985b)))) (q (q (q (w 0x32d2620ca9f01d1 0xad42ed4c5b818e 0x8943034c659106 0xe2c23342258246) (w 0x331665580ec996b 0x66467f4cd790c6 0x33b63088cd699d7 0x5f40cc8a85109d)) (q (w 0x33d6655886299e7 0x2e7c14585f71111 0x4bc5a24b9f8332 0x2d8e1ea8b62968b) (w 0x278a67dc4fd173d 0xc541da833313e6 0x33ec4288d0187aa 0x33b441d89e50192))) (q (q (w 0x341e66b8cc5108e 0xcd42b380371401 0xb6c31c8058806f 0x9fc677801905b2) (w 0x30433d86710d9a 0x1b2c359812f018e 0xed401b89b7140a 0x9440d583d5062a)) (q (w 0x31f200cc0bb01da 0x94401bc3ef1206 0x1f9400c88468acf 0x214446886cc8033) (w 0xd2c50b80a3065a 0x21f434b80ab0e82 0x1aa4357812f00a2 0xed44db8a050d96))))) (q (q (q (q (w 0x159c3b08809062a 0x641ea80ed0fca 0x33b441d8d0713ca 0x6666b8cc5108e) (w 0x229a31cc33312ed 0xc1c365c38100ca 0x16bc13084cb0992 0x32fc0b588b91746)) (q (w 0x3242818b69125e 0x229e13c8cd70032 0x714468c2170351 0xd644ae492f8392) (w 0x5bc06380c115a6 0x2e32393c4b10e4e 0x27c07980ef07ce 0x17c42fb8131023e))) (q (q (w 0xa024bbcb7b0bea 0x5bc62d4a0582fa 0xccc500817d038a 0x1c9c4284ba38176) (w 0x183c2de80e11746 0x9443cb850307aa 0x21f434b8a168e4f 0x2e8e333866d142f)) (q (w 0x285e3548a170d5d 0x316e40483b51122 0x9941fe83e912ed 0x1c9c1ea85670ec2) (w 0x229c3f28cd70032 0x33140768ced1076 0x214462d89e48033 0x20ec45387e50032)))) (q (q (q (w 0x6666b8cc519da 0x1c9e1da8a3310c9 0x26fa453c47b1985 0xc545cc497785c2) (w 0x28ce1de874c937f 0x1ee65f81cd00f5 0xfbc45ec8bd091d 0x33b61e184a898b7)) (q (w 0x33aa683c46d0e99 0x26a466b4ceb81ae 0x12ac14949a98032 0x34365208cd69a17) (w 0x330a5efc47b17bd 0x2abc4174d0f88c2 0x26a468088609a23 0x2abc523884710a2))) (q (q (w 0x6466b8d0d1076 0x13f44264019998a 0x193c16e49a98a0a 0x33161ca8b0a8c9f) (w 0x2a7c074805f1899 0x159c3af81310156 0x9846344c4d885a 0x1d7c06481311172)) (q (w 0x182c42f83b516ba 0xfa43068839085a 0x18346264c6987fa 0xff41f48c690fc6) (w 0x313600c80ed07aa 0x15e41f585c7096d 0xdb424682a70d1e 0x1a0445d82f905e6)))))))))) (q (q (q (q (w 0x9fc33b88810dfa 0x22dc478436d84a2 0x33bc1b682d905b6 0xdb612888ff1176) (w 0xb6c303811512b5 0x1be413f82d705b2 0x1194231836d0cea 0x20142e983d508c2)) (q (w 0x3b412880190b92 0x4bc11c82f886db 0x12de31982f2891b 0xffc1b682eb04fd) (w 0x278c24780ed04a2 0x22ec33d86970d8a 0xfc45cc86b30d5e 0x3b412883d5062a))) (q (q (w 0xed4455436d876a 0x9ac17684948b8f 0x19ec33886c304fe 0x94443886bd10fa) (w 0x1be460e857085db 0x242c31484ad0cea 0x27441aa85210636 0xc7448448ab8dea)) (q (w 0x9fa45bc627063b 0xa9c33d86c5102e 0x2e6435988bb0562 0x77a153c25107e2) (w 0x123211dc2410476 0x205e1dd812f118a 0x15e2484c12f05f5 0x2d84438495b8456)))) (q (q (q (w 0x256c33149d187aa 0x2d865b1884e92b7 0x9ba634c8a71071 0x31a266bc90f0b42) (w 0xb5c0c34c69989a 0xfc4359867b04fe 0x343612883d5062a 0x26fe3af82b3137d)) (q (w 0x3b46348d0d0fc5 0x34362308c4d0032 0x344e221844f0e99 0x4a439f82411945) (w 0x5440df822705ee 0x114c3af82b319ae 0xe9402882d7094a 0x33cc1a5834f0516))) (w 0x1a2c33889210d2e 0xfc435986a90d5e 0x11843c983d5062a 0x328e41c83ff0176))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(12,1135000021944164437),(17,515044718053547161499015979150),(18,118757994446981),(19,1044931881915957381),(21,62870636617056572025143429),(27,382851051860410397),(28,1612345298024325127),(29,140754468659383),(61,9445813930266516013206),(79,100067639189659),(92,116560313417863),(118,761166616981053492),(131,77681158476436849422303367),(135,9224444015624163000482),(138,2292182188181463838263381710028846),(139,4612235513112969232444),(140,4612235516962333696082),(160,28317776298909169624835092882556359134184931999748),(161,9445746396616225054880),(162,9224227824150620070045),(163,20737335378),(173,13134536697925339521029),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(185,8707908163811694452869),(187,810742502202318980),(188,76473745596095335159365794),(189,1026919682631049348),(192,2150190453584585897409895756611588),(195,140754468716734),(198,886453927976544622506294968343),(199,767611684168205080125381959686),(202,1121523314164293729),(209,819750800968704134),(210,563012082606973010),(211,1035923583082487942),(212,1035927981531652230),(214,3800484190580992671785),(219,8523409194030259167394),(220,11363649245956354228265),(222,208915598770267),(229,3910993502292410744876),(233,1860047126156558423),(236,508960088233738272),(238,122060287959238),(239,102266259734690),(242,1711543788650209312),(245,93098061459254595981475844),(248,6383334645811997974663),(260,1657386790648406055),(263,619027450555899340452879679642),(274,75566719199019676841803926),(285,837766848812695697),(287,77380144857964063808045201),(292,126457663250575),(305,837769598330101906),(307,16020111986982984108711948),(314,37783101282035263871696964),(329,136905372786914),(334,549711270947254737214635131022),(336,13429788191944442740780),(337,17614096576441723353639437664293937158),(339,1260136399559269761636302698350102545183449110),(343,208915598368797),(348,1711436586065731629),(350,3121473),(356,1139543211775533218),(360,138551150149788),(361,9297996782198054027428),(362,9187550532977523704007),(366,119687567288493311217205314),(367,4612194980714644938793),(369,999899734335553686),(374,240188780588241035893980700694),(376,9335137994716478775460),(382,80273342496835),(384,67),(386,224307217989731),(387,887298196832829572),(388,896305396087570564),(389,950348591616016516),(390,124804368744580),(398,3726625153941324079109),(399,11953940565911115702276),(403,116561924366468),(404,125358017388676),(405,139104932995303),(415,8191322758109539254407),(417,72544035183610346317979670),(418,9445818464106941358256),(419,126457663250566),(420,886454532439467932373360123940),(422,118757323243553),(426,15053020595190753755202),(428,923326993851793540),(430,1396149973305188390),(431,932334193106534532),(433,487301963791058876397327476192998517260292),(434,986377388634980484),(435,436900844928368672),(436,119860593524899),(438,5030456039594958292445629350846519),(441,67798091991571342324599619614803509296),(447,121510263562405),(450,9445872513899875115196),(453,1657386791655301168),(454,12987985061900917964832),(472,1585329197751574560),(484,89464606292576719952224264),(487,131956429430928),(488,139104932700348),(497,999919528229519510),(499,981902380739747986),(502,186922815889476),(519,14966907031),(525,17613609726801645310645872814238875652),(536,186923352809557),(537,15100969012),(539,3449173),(546,1117016417478754461),(552,136354543165644),(563,32040076422541273222185026),(564,32040039506532928642973762),(582,1441214009675595793),(588,1044961022799675556),(589,1441214007326662688),(590,16980582613),(599,139104396042430),(601,15436906723),(603,4169450593402741030960),(605,1126021966526398639),(607,1026903737162039396),(608,486444290798141476),(617,1657386792527724585),(626,15237506057473788264470),(631,1085495069048881318),(650,860240860510814240),(651,1441214007326769193),(652,193521630584926),(653,309522188201359284755134529580),(657,1711436585125765173),(662,2271899778577775274351287710793772),(663,307042983687519092713074475052),(664,1648379043718479918),(670,633898146676441616215547707565),(675,1080994217999302828),(676,1135039063399170220),(680,1648378493358686254),(681,108210298300744259745538086),(684,8892375605650314944687),(687,77380144848956864486310063),(691,382851051994652701),(692,1080995317645164718),(708,636377351706831180215142916232),(709,4612194980716322881606),(710,13429788191944442781740),(714,136905372795096),(722,1896082519909613618),(735,1135000024628928636),(739,4169401061505099276310),(741,4169419077552741957661),(744,15973728443),(750,114852565035852489783017532),(761,12752183474),(783,1751958533056086060),(784,1787965337157812228),(785,68725181481013),(786,1823994134176776196),(787,1842008532686258180),(788,1878060425020088388),(789,229256563490869),(790,140754200305877),(791,3800452665381587591190),(792,3984951637365066670150),(793,1445717610041311280),(794,68725181481011),(796,3800421139086496628804),(797,3514641),(798,76171182117838041390612644),(799,2629917),(800,1153060609002873052),(801,3514653),(802,3547421),(804,3252517),(806,70126147164364328347664516),(807,89162190343223924555874370),(810,2892073),(811,1121523316177813670),(813,3547433),(814,139104396099806),(815,1783483730447679532),(816,14499618272979467206722),(817,1819512527466643500),(818,1842030525603495980),(820,4611965271844411719712),(821,169882935795772),(824,3547445),(825,140754200363221),(829,3547447),(830,436893149017931784),(831,130881457447797740938911782),(837,3547457),(838,3252549),(839,14942340130748496445506),(842,4169419077552741859360),(843,3481929),(844,1481740908830965798),(846,80273342496875),(847,136354408882380),(848,14610298737421724516418),(849,12282282134),(850,756685010740740136),(851,1026900988382969956),(853,810727104273874977),(854,563017030879060050),(856,576949881743031782161245421718),(858,1711436586065690677),(861,3514711),(863,1540287703248683030),(864,954843394345042004),(869,76171182140357686848725125),(870,1134987379439861884),(872,1080944183911415920),(874,117661570228375),(875,3449189),(876,3481957),(879,31133566489239492101455880),(881,3481959),(885,1819512527466668073),(889,963850593599782998),(893,23623114769),(894,3481969),(895,136904701681880),(898,2150175607069896720337864199553028),(899,819735405523927094),(900,1035908187637710950),(901,1008886589873487968),(902,810728206269186100),(903,657604719426961424),(904,229254953082962),(905,9445872508950864920789),(907,113260906021007),(908,15385039458423552778281),(913,1860043277261791270),(915,4169428084752600719442),(916,138548934582325),(919,175934679785520),(920,6247244621162532862840330510188548),(925,1477236208484065350),(933,139104932896937),(934,136354073264332),(941,175934678728736),(945,1661888742552256599),(947,9445818456959444779153),(949,131406002446470),(952,136351724003460),(953,12147802196),(955,1121514519011123350),(957,8560329705974331129990),(959,9445872495206566863053),(961,1035946675980648595),(963,13134545706773861802025),(965,15237474527328594223145),(966,76473413554725100480798930),(968,307042076661112988414421516332),(970,563017030140674077),(975,8560329705973257527465),(982,193520556679200),(988,77380144857964065217847501),(995,119989097627488584571437060),(999,1491011),(1000,9445872513899875238061),(1007,13209409044479287418887),(1012,77380587633869427754893516),(1013,9335065929974743187652),(1014,824256599887724694),(1016,117109263745064),(1018,1657393389933207569),(1019,1441220604396478496),(1020,1035926876180766772),(1021,139104396026076),(1022,9445818463007362384041),(1023,119998505593084561080893444),(1024,981901280825409620),(1025,98966516506685),(1027,136349240836228),(1029,68727060406304),(1035,508960090515554321),(1043,22817710085),(1050,1603468391099310116),(1056,1441205211233591313),(1061,1950287892530503709),(1066,16980385975),(1068,208915598884893),(1070,139103322226878),(1074,1540287703718486098),(1075,12618036870511105556559),(1076,1139547059999383580),(1077,76473782579684614330622005),(1078,1950085029682266120),(1079,104465887043734),(1080,1540282755446382614),(1081,14021056788619290386500),(1082,27985109077),(1083,3416421),(1084,3023205),(1085,972895731106570438),(1086,3383639),(1087,623994323909329235074583462020),(1088,3383607),(1089,3416445),(1090,4612194978516762591264),(1091,4612235516962065334352),(1092,1071984270166614182),(1093,140753462083795),(1094,1026924081684324520),(1095,140754468831452),(1096,22817726549),(1097,14497276114),(1098,3121509),(1099,8560320698774472663204),(1100,3121521),(1101,4612235519711716933712),(1102,981885336094474395),(1103,123709554868360),(1104,1612349146651205702),(1105,2892061),(1106,463926292795531286),(1107,17181712567),(1108,9335065932171148804253),(1109,4549505845744415092766447696252020199858298933),(1110,188571949088836),(1111,9445818460257979302050),(1112,139104932921560),(1113,3121461),(1114,1616848896913981462),(1115,8295755617474168080316729261178886),(1116,12282380438),(1117,3416405),(1118,187473242865744),(1119,3579091736498885148704),(1120,3514721),(1121,186923755429973),(1122,1445708813008764960),(1123,132506252443793),(1124,2629941),(1125,1391646373744869408),(1126,140754468831420),(1127,1652879341253935148),(1128,1035927981732978822),(1129,139103322210492),(1130,3121511),(1131,235303877443637),(1132,855770251199168654),(1133,5637570588),(1134,999885439275024526),(1135,1860020734655873062),(1136,117109263073320),(1137,92364614303784),(1138,3023207),(1139,100061195714612),(1140,16643686452),(1141,9445872508951536042172),(1142,1607847196626649136),(1143,131948912214068),(1144,262470492037476332793191841836),(1145,824256599686299783),(1146,104465886945415),(1147,228704928792608),(1148,16712081623),(1149,10536779828),(1150,132506655137975),(1151,3416373),(1152,9445872508949925167261),(1153,2793781),(1154,187470289715236),(1155,3136315825087020679204),(1156,1441205211099430929),(1157,3984951637365402255428),(1158,1044962122310688903),(1159,3726683702387559399460),(1160,436896998315655200),(1161,105015642783906),(1162,436895898468384800),(1163,3514709),(1164,169880251416644),(1165,16980582632),(1166,13208377720165357772847),(1167,1013428677844189334),(1168,3383655),(1169,2941285),(1170,116010759012502),(1171,1878047778421571637),(1172,140752589619408),(1173,10134519894),(1174,116558367064148),(1175,70126183859670450447646854),(1176,633901773896662832675353378978),(1177,169882936098876),(1178,176475643224114),(1179,1044961022799618212),(1180,139104060448981),(1181,71335183664443397564563540),(1182,23019036754),(1183,262468981064678267941168398340),(1184,1387164214124494853),(1185,2531625),(1186,34155880916661281571020838),(1187,140754267414718),(1188,18740564029510922006691848),(1189,1126024165750956215),(1190,169330361204789),(1191,3449161),(1192,180876172984352),(1193,1139547059999326365),(1194,3579091732649788833800),(1195,140754468847838),(1196,1477242806694608904),(1197,1000366777087442415700165476396),(1198,76171182117838041390874820),(1199,436893148883714056),(1200,1139514621721690274),(1201,3449129),(1202,16712007905),(1203,229256563998780),(1204,4612235510914549776416),(1205,4612235510913610252320),(1206,623994323909329235074650570885),(1207,1387141674270367780),(1208,11990861078954968186946),(1209,1603349094557589540),(1210,1062975421308764229),(1211,999901932352151702),(1212,139102919516317),(1213,9335097462319832735908),(1214,1396149973036736550),(1215,1139514621251829917),(1216,24763883605),(1217,202866405654608),(1218,140754468847806),(1219,1544764912113598486),(1220,10920927384338698674214),(1221,7010587001310781128854),(1222,4612172460518827065376),(1223,436900845062684704),(1224,169333179719730),(1225,1540282755446382662),(1226,2287666510258040504352),(1227,279256165802983456),(1228,2535581007852476998544656895000622),(1229,2582850441485029261320),(1230,9445818464106941382829),(1231,18777597050402363529304283675741339692),(1232,68010194893611054185111712),(1233,138000387637410),(1234,1333127614860410888),(1235,4169401048307872350216),(1236,1121524411662205030),(1237,14020088513050473570349),(1238,3514697),(1239,4612172462718186045500),(1240,2951794330158475034632),(1241,120411020517526),(1242,22817841237),(1243,186923755413586),(1244,100617462005910),(1245,140754267070559),(1246,1711554783766814780),(1247,74959156655168303323848754),(1248,31133455808773400576704534),(1249,1026919676791791668),(1250,27985092676),(1251,103366375415972),(1252,1153054010657570978),(1253,1477242806694625288),(1254,12544812889799286997044),(1255,562996686222671901),(1256,454915245250093078),(1257,136904164704447),(1258,93700975464149376611794982),(1259,7261949465567914244981442413764678),(1260,139104194666718),(1261,1878069769795043388),(1262,1589832798251384880),(1263,4169450602749797728288),(1264,109413689344135),(1265,1477236208819634246),(1266,141303955292272),(1267,508960089911623712),(1268,3984951637364395507720),(1269,3984951637365066612804),(1270,10920981453922841731110),(1271,1878047778421514276),(1272,1711436585125773371),(1273,180875367694404),(1274,13577884562641187070032),(1275,4868332964281207526567476190085256),(1276,139104932913321),(1277,228702445502496),(1278,187470759460896),(1279,3481897),(1280,26297162157928486757777430),(1281,137454927200439),(1282,1396207697397170198),(1283,13209409044479757443110),(1284,15973703870),(1285,117661570228358),(1286,208915598377011),(1287,8560320698775009263749),(1288,16712007893),(1289,176478126473248),(1290,208915598762037),(1291,6916564149266967030471194399227959),(1292,8781695141208258961583),(1293,14429905059),(1294,16712007895),(1295,69521019978091384634785926),(1296,30527590802285351592599560),(1297,1711436586065731685),(1298,4169401048307872350215),(1299,140754468790447),(1300,229253879316548),(1301,56630687997974),(1302,633901773896640259145234554916),(1303,76473745654672370307825840),(1304,436882151955496977),(1305,9150670551779823460556),(1306,68725315903541),(1307,436893148346974240),(1308,1441184868859117585),(1309,139104932995241),(1310,1607847196761096240),(1311,83020040822869),(1312,2040033),(1313,1153060609605869629),(1314,136904701567145),(1315,140754200354985),(1316,77380144799411771631329440),(1317,9445746394417134698656),(1318,1071984270167023814),(1319,14020088513050473963580),(1320,1071983720074371111),(1321,1040455766186188839),(1322,100617259638807),(1323,8560329705973257527431),(1324,1116992225001381988),(1325,9445872513900143747260),(1326,1035945576267300947),(1327,1080981565830127687),(1328,17181909205),(1329,4612235519711582486576),(1330,140753462124734),(1331,124807187701924),(1332,1477242804748034056),(1333,1477224662806372369),(1334,1040432131183132807),(1335,8191210148874247389329),(1336,7674638256168252801159),(1337,140754266480703),(1338,9445732865473827405986),(1339,1153060605110141103),(1340,100617462079638),(1341,1612349146651205670),(1342,1013428677844287638),(1343,382851053001408520),(1344,13208364209366676987945),(1345,824258249155166358),(1346,1612345298226176038),(1347,9445872480361146392738),(1348,9298239956233342033961),(1349,9445818455308029493410),(1350,1499314),(1351,1499317),(1352,77380587570812985120686244),(1353,1153043562075881634),(1354,1135032458745126981),(1355,140754266480735),(1356,1441214007192395808),(1357,202317723689008),(1358,3726683693039764258852),(1359,16644235396),(1360,1396163717401862163),(1361,137454927142975),(1362,8191210140627239051399),(1363,3023169),(1364,13208332681418425950249),(1365,1950120765085261856),(1366,136904567357609),(1367,140754200338601),(1368,4612194980717128024096),(1369,13134644792563942072388),(1370,175934679687228),(1371,25502392427),(1372,208915598377019),(1373,136353871487108),(1374,139103120580719),(1375,140754468716727),(1376,2535605765745535260714062871642156),(1377,11437229051170506792998),(1378,1878069770868924493),(1379,25502392379),(1380,9335174029560946065580),(1381,981897982156013608),(1382,9445818460808339390640),(1383,1603340847884836932),(1384,114861087508179586625601596),(1385,108312969494662),(1386,1026940575633997924),(1387,76171551124778208997392574),(1388,16711950551),(1389,195720251220036),(1390,1153060609002537133),(1391,16644284567),(1392,139104395632813),(1393,981902380337037398),(1394,633900867128511098673080999958),(1395,13134536697922923634724),(1396,9445872508951535780027),(1397,13135613059885548732452),(1398,1121528813870366817),(1399,9445804950009457393862),(1400,2941239),(1401,76473708689117831818215526),(1402,139104932954300),(1403,126039851868826056583192644),(1404,1126021966526472382),(1405,169328347815977),(1406,15385147569556373020740),(1407,1878060425020194884),(1408,2287666511357552099350),(1409,70126220951332925597876358),(1410,23690125380),(1411,1589797059492626440),(1412,436900846606368800),(1413,9445858997602965242062),(1414,9445872508401847353550),(1415,626472622134682625904311181334),(1416,9335083949869669654692),(1417,1153060609002741965),(1418,140754267545775),(1419,6493974569610130817159),(1420,1603350193599430733),(1421,126457663250599),(1422,815249950523097250),(1423,1612349146651205719),(1424,1396172513025081391),(1425,11437445226701466550279),(1426,1765472634030112814),(1427,7674638256168252850309),(1428,120411020517574),(1429,1121527164670107874),(1430,131407076188294),(1431,131407277514886),(1432,17181909207),(1433,16980582625),(1434,15385147574504980783164),(1435,16711950552),(1436,9445872513900143747292),(1437,139103389237426),(1438,999917878962176183),(1439,136905372786904),(1440,139104932995288),(1441,972895729294057607),(1442,62129655521297),(1443,1153054010859249809),(1444,14496702599),(1445,1612350795918622799),(1446,202866405539872),(1447,4169459609949052469280),(1448,37782510954693659118010390),(1449,1657386792661942313),(1450,9335178527112722612397),(1451,1661888742552027174),(1452,8892375604550803300525),(1453,140754200436967),(1454,436896998315655197),(1455,9187550532977523703905),(1456,9150620944005878964309),(1457,463926293265309781),(1458,1062977070912282788),(1459,140754200436965),(1460,16712081637),(1461,114861161295153130604298278),(1462,37782732315622545310580774),(1463,1121526065091354820),(1464,972895731307823254),(1465,9187519006128649724039),(1466,139104932995301),(1467,1540287703718486038),(1468,8486358058452854882472),(1469,1121527164602982497),(1470,140754200355045),(1471,307042983687519092713074475045),(1472,138550612820022),(1473,463926292661288996),(1474,16712081639),(1475,1603340847884836900),(1476,16644825292),(1477,1044931882184417413),(1478,1126026915805282482),(1479,169328817659957),(1480,563012082606710825),(1481,9445818463007429746864),(1482,1153045214564942040),(1483,193520556818461),(1484,3136315825087490465842),(1485,140753663410351),(1486,1153043562142892182),(1487,9482671416006134800534),(1488,208915598770229),(1489,6267527041950113576904882358075447),(1490,1153058959735447774),(1491,1761493),(1492,69823657410009289765077124),(1493,812166045325699549844598210628),(1494,1153054010859184318),(1495,132506252411088),(1496,954849442464317524),(1497,131957302001805),(1498,140753462108350),(1499,140753663287486),(1500,16980517039),(1501,139104932864175),(1502,2924853),(1503,972895731106570390),(1504,31133566489222998084861974),(1505,139104932839614),(1506,4868370109736605151514842136494226),(1507,1612420065151172678),(1508,132506655170758),(1509,1153058409308528856),(1510,8265145769249046364316),(1511,999917878962176135),(1512,999917878962151559),(1513,16980582616),(1514,16980582615),(1515,633901773564490841007171281028),(1516,9335137996365948010660),(1517,70126147164364328817426564),(1518,136905304703072),(1519,1153045214430691485),(1520,116558769733716),(1521,486444291670581330),(1522,1130540411641463015),(1523,1153058409979617496),(1524,1130525566757953671),(1525,1153045214430691536),(1526,77380144857966262831538351),(1527,1040457421158785193),(1528,140751515803838),(1529,1396163716931960851),(1530,279252317310812189),(1531,1062977070777794597),(1532,202317723713553),(1533,999919528296767623),(1534,1153058409375604949),(1535,71335183677961894102401192),(1536,136904701575337),(1537,139103322136766),(1538,16712081624),(1539,1441205211233746973),(1540,16712081640),(1541,1139543209560785053),(1542,77380476912839599743295540),(1543,9445872507299181199522),(1544,100616455241875),(1545,8560329682331811217544),(1546,77380587633858430155210914),(1547,1711436586065240109),(1548,1878069767647412269),(1549,1603336999258464292),(1550,110628149976019908373700661),(1551,14315123789751604518916),(1552,4612235510914549547037),(1553,1157556511042060466),(1554,972895731106496695),(1555,11363478105322022117412),(1556,118209782366374),(1557,137454457438383),(1558,9335065932723052249140),(1559,123155436830816),(1560,139104932864215),(1561,139104932970718),(1562,8449563661043385147557),(1563,9335097462319832539309),(1564,77380144799411770892746909),(1565,999917878961823879),(1566,999917878961578119),(1567,1657386792662081584),(1568,1117011465582215300),(1569,16712081577),(1570,8781650096413811916950),(1571,69823657410009289765052548),(1572,1139536062332043360),(1573,14564368470),(1574,9482743439510144213077),(1575,1044935730676441223),(1576,1121524411662123108),(1577,136903760986196),(1578,9482747966750479745108),(1579,1121528263174127700),(1580,16644284550),(1581,436900846606368848),(1582,8781695141205171814550),(1583,8412679160296561352741),(1584,792726454291169425),(1585,1134986279256858705),(1586,229256563998773),(1587,3579078225700204462112),(1588,74960153085604604112724053),(1589,1008926177124515936),(1590,262470492037476332790507159556),(1591,122113314174699270299787296),(1592,1477234009930588228),(1593,633901773380077451713015414940),(1594,1387164214124494889),(1595,549710667369995814319500083332),(1596,103915929854108),(1597,15237573608719084118071),(1598,169328347856925),(1599,32039855016569794759639046),(1600,14228750533),(1601,117661570228361),(1602,132506655170726),(1603,10920927384338698674184),(1604,9224371949784257527958),(1605,118757994422408),(1606,11437445230550093045801),(1607,10920936392637465042952),(1608,1616848897383784530),(1609,3800484190580992786470),(1610,463926292795531305),(1611,1477237308465479748),(1612,10920927384338698674193),(1613,12617996332616565317651),(1614,8191336262859966857351),(1615,8191336257911895941255),(1616,8191327264456335212694),(1617,23386847579152578319184291656705074847434548879383),(1618,12617964804669589348371),(1619,13208364209364596613161),(1620,1603336999258267693),(1621,8389304373),(1622,169878707732528),(1623,1085497268072390852),(1624,76473302878739515617616004),(1625,25503432811),(1626,7464206540632769634495988763213872),(1627,981897982156111924),(1628,14905446627756328017964),(1629,981897982156128310),(1630,1035947774888738918),(1631,824253301151514774),(1632,100616858050722),(1633,17181687991),(1634,77380476908368439602299089),(1635,633901773896662856317604896930),(1636,105015844110498),(1637,67103426701361150826791047),(1638,1387176309222187044),(1639,1819512527668027438),(1640,756690507694317608),(1641,14020912673427993042980),(1642,9335138000211553984674),(1643,762601592713055343812012318756),(1644,72544367756494956485935254),(1645,76473007712843028371882134),(1646,140752388079727),(1647,9445732859425439613078),(1648,10805313564),(1649,10804756496),(1650,92369781587996),(1651,123155839500384),(1652,1085469776657326242),(1653,75264155684703895750516887),(1654,77380144799410672119685280),(1655,1387164214124494893),(1656,9335065900284372033686),(1658,138555108794421),(1659,1878056575655624781),(1660,77380144799411771899764896),(1661,9482747977199800098966),(1662,549700692219197857197966205078),(1663,75264155684703894810968198),(1664,4169428086951825301589),(1665,1499302),(1666,1117016417277452433),(1667,1117016417612972236),(1668,9335133490567028900000),(1669,136905372786787),(1670,5030456037479153618160193551114262),(1671,17181368415),(1672,9445854485203150209120),(1673,1139547060267884750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c3af84531755 0xfc45cc86af0566 0x94418a8bab9072 0xffc09c8ca30fc6) (w 0x3b41ea88391a1a 0x328e2308c4d0032 0x33ce0c5833b1401 0xc5457282a710bd)) (q (w 0x118c232880507aa 0x6455f87e30b92 0x2b960768461189a 0x213c4508b210a61) (w 0x2484455885f174a 0xfac35986a90cf6 0x201437a83550636 0x2fc05e88b704a2))) (q (q (w 0x2afc3f18ae507fe 0x328c23284630b92 0x6407683d508c2 0x274418dcc4d100a) (w 0x2ec3c98cf0916f 0x215441c49d1827a 0x9444e889be95cb 0x3b41ea8c690fc6)) (q (w 0x26fe45b88390032 0x2d824e8c2d91971 0x1ec29d82430ffa 0x1e4c00c87e3197e) (w 0x24045c447fd989a 0x2e6442782a5174a 0x17241ea831516c6 0x944626801910be)))) (q (q (q (w 0xf5407685670ebe 0x22dc05d87fd06da 0x1f8a18dc31b137e 0xdc3af436d8192) (w 0xf5454f80ab006f 0x213a1b6c36d04a2 0x113c515874d0ac2 0x61c0e68c150886)) (q (w 0x1e4c2e48cbf13b2 0x6462687e308c2 0x22a622988a88ffb 0x94409c8b9d006e) (w 0x3b41ea836d0ffa 0x20e400c8c4d0f26 0x229c3f1436d88c2 0x192c0a381ea8ffb))) (q (q (w 0x4e45d583170c4a 0x1ff412880bf017a 0xf54230836d07fe 0x313440280ed0356) (w 0x51e41c80190636 0x1d7a0f5cae50fc5 0x31f41b6ca9f0156 0x2ec43886bd0ce2)) (q (w 0x114c01b47fd84a2 0x179c1018cde806f 0xdc2e4847b11a6 0x7ac12887fd0272) (w 0x1e4c07683d5028e 0x51e41c8019189a 0x17ac4bf82e90c05 0xdb20f5c5c90f26))))) (q (q (q (q (w 0x6455f87e30ace 0xf540768461189a 0xdb62a088cc8407 0x2e744bb897f03be) (w 0x1d7c09882030ffb 0x118455f87e30ace 0x1e4c00c80ed07aa 0x80e18d8845189a)) (q (w 0x22e40b585af05e1 0x1f8c0648cc100f6 0x211462687930032 0x33a42af42f18636) (w 0x2e4a163c2c712fe 0x14cc1638ae919d2 0x14fc5c442c78a02 0x7ae2e481eb0bce))) (q (q (w 0xb1c05d85c710bd 0x11245c4874d0ffa 0x1d7c09881eb08b2 0xf5410182f10ace) (w 0x31343c9801901da 0x51e0a3831b108a 0x51a101c461157d 0x2442163c0190c12)) (q (w 0x1b1424742f18776 0xf5445e83f08637 0x15b4450455f876a 0x28a434986e113c6) (w 0x15b618a84ad1216 0x1ea3feca41105d 0x291c3c2807b8192 0x291c3ed48719476)))) (q (q (q (w 0x1e0403d487190e2 0x2d8a45bcaaf1476 0x22de43888b71a1e 0x2abc3f0856d0fb1) (w 0xccc1ea88b71886 0xb1c00c814710e2 0x21c64bf85ea8adb 0x22de5208a471061)) (q (w 0x28a435b86e113ad 0x22f619983d5062a 0x22dc45e8a411a21 0x22ac05e8626916f) (w 0x11942318035054e 0x2ac051855f0e12 0x31443ab831d062a 0x1f3c48d8a471352))) (q (q (w 0x9e445b83d50ace 0x640a382c70ada 0x285c1f742a781da 0x2abc18ec843076a) (w 0x1f3c1ea88bd1886 0xb1c2b688b704f2 0x6600c8147054e 0x21940c683ad0c9d)) (q (w 0x1a4c35b86e10696 0x14193418d8e22 0xb1e4908348854f 0x33ca201c9870805) (w 0x2ccc3d2456d817e 0x56418a89069157 0x20c45be882e916f 0x241648283ee9203)))))) (q (q (q (q (q (w 0x280232ac6550369 0x29a24c3c183066a 0xedc53549a980ae 0x13e427f883c937f) (w 0x1f6427f87e093af 0x1b4c32d82c693b3 0x12b40ac84bd0dba 0x278e02b89ca858f)) (q (w 0x1724300839f030d 0x9445d1826a9453 0x1f044e181ac94d3 0x8141b089f6835b) (w 0x2b2422d80e303f2 0xfa446683d10bd6 0x10e458542058b92 0x17ac056845b06c2))) (q (q (w 0x27de27a85c907a2 0x152c2308c91194d 0xccc2e48601030e 0x1dae3b58b0295d3) (w 0x22dc5b0c5a1121d 0xa2a45bc159062a 0xdb45494b938442 0xdb60c382e912c2)) (q (w 0x77a5d1c2210ad1 0x10e43a640838106 0x2fc0c184029757 0x131c65884ca8307) (w 0x31cc1bc85968807 0x17aa2cbc53311d6 0x14ec0ef48eb8892 0x314617081de989b)))) (q (q (q (w 0x2bd42578a270a76 0x14ec0fa858e98d3 0x5160a281de98e7 0x25fc166855d181d) (w 0x156c5d586029923 0x14ec29c8c0f1226 0x17243c988cd0bd6 0x2e2455f4bab8c16)) (q (w 0x15ee2bd8c0e9947 0x2c845f982d90281 0x54c0ab867b191a 0xf541f789050d66) (w 0x1322658c18504a2 0x15ea0f9cbff03e6 0x94c1b1457b8a76 0x9ac65cc5a104aa))) (q (q (w 0x1acc35486711242 0xa940a981571122 0x17242bd88cd145a 0x1e043f989d70666) (w 0x18541ea88b7107e 0x10ee21d83e68fe7 0x1fce30a87f30b71 0x1f0a260c1590981)) (q (w 0x13e43f981ad835a 0x20f23f9c6150b72 0x2c544bf8c691962 0x1f642e485670eaa) (w 0xf5445b883f0f02 0x1302678c7cf0c2a 0xb8466444c18a3a 0x1acc3388cd69993))))) (q (q (q (q (w 0xf540ac8315136e 0x242c68587c299af 0x14ec35b8c0d10ca 0x172457a8af70a3a) (w 0x270c3e0861507aa 0x147419689ea8a77 0x28bc2c784ef074a 0xa540ef8219043a)) (q (w 0x155425784ab18e6 0x6b430a84f90526 0x1da43e089c30a76 0x234a277c7f319e2) (w 0x130457a453b88a6 0x163e21585948983 0x13ba3f9c1270eb5 0x12b40c644ef96ea))) (q (q (w 0x13e43d48333114a 0x1eac30a83d50b72 0x22ac13c83150f3a 0x1d9430a8c68831b) (w 0x159c3a287651816 0x1ea40c6879b07aa 0x1e9a0c6c799117a 0x636277818d16ea)) (q (w 0x165a277c3d5116d 0x7cc0fd803317ae 0x12c45ff84c70992 0x23320f9c53309e6) (w 0x165e27788450a66 0x80c49ec93d10c9 0x21140f9884f07aa 0x1f2c3d883e909de)))) (q (q (q (w 0x4340f541f3831a 0x7cc3f185670ebe 0x13bc42283d50b2e 0x182c0c687cb0f62) (w 0x7ce30c8596821b 0x13bc42284530c81 0x1f2c3d8810d0c32 0x13cc5b24597831a)) (q (w 0x213c19983628c83 0x54c0ab89210c82 0x94c51686a902a2 0x17841f785a104aa) (w 0x201442b83d5006e 0x186427788450a66 0x1540c0436383e6 0x95412984d914fe))) (q (q (w 0x2e6419986e10b42 0x1904187884f124e 0xb3c0f081fb1522 0xf541b18b390b9a) (w 0x2114299880510ae 0x7cc152861909de 0x1ec408685970f96 0x2eec454410d831a)) (q (w 0x6362b489848303 0x3a20f9ca3d170d 0x1a0c17941fb8192 0x12245d1898484ab) (w 0x2afc17386a309ea 0x5121b1c0c90b72 0x5162f685411226 0x13be29f84590bcd))))))) (q (q (q (q (q (q (w 0x1ada2cbc4f51235 0x143b545e190ea 0x28b61ea87269153 0x210c26082a519ad) (w 0x3232517c3d50b2e 0x1f8251ecae905ae 0x1c444218a3d06c6 0x219435e86b70cf6)) (q (w 0xd8e1ea8a2f109a 0x152c57a872f1309 0x15e42bb87118a3a 0x1b3c364868b0dfa) (w 0x1cbe11a83b5091e 0xd8a517c4811979 0x150442143638e5e 0x1d7416684c115ea))) (q (q (w 0x1f8417485671526 0xf543c782031786 0x26045a944c188c2 0xfc2397cc330a96) (w 0x285c2b68a010546 0xccc1ea8251030a 0xed4230872e8547 0x230a1b1c3630982)) (q (w 0x23aa260c6c51176 0x15842b18acb12fe 0x13043d38b7b09de 0x1d142e48765091e) (w 0x23c2260c3b516ba 0x1c9c3d4472f84a6 0x1ea2260c3d50982 0x2b2c3d38561117a)))) (q (q (q (w 0xf4457a84490a82 0x88c549897f182a 0x13042308c331786 0xed42e48b5d0e8a) (w 0xd8e1b187650f5e 0x1fa2260c42b1795 0x1e040c047e986f6 0xf5445b8c488303)) (q (w 0x19bc48b8890917b 0x9444c0cc7d11d7 0x6043aa88bd0fb2 0x2df41ea88b7105e) (w 0x244c3eb418186c6 0x25fc57a8cb10a82 0x11846198bc30446 0x20c419985e10802))) (q (q (w 0x20bc3f7877d1066 0x2f7a2f0c3d5116e 0x17862f084530856 0x31f445ec3171971) (w 0x19c449386e315f6 0xacc35e86b70d72 0xd8422d8c14924f 0x2f0c585822306ae)) (q (w 0x249c20084611866 0x20cc3a988310666 0xf541f487ef0efa 0x28a40c644018b92) (w 0x10065998400831b 0x100251ec295059d 0x331461944018bc2 0x1786215847b1252))))) (q (q (q (q (w 0x6061b181810801 0x6060c083631155 0x17ba1b1c7e90bcd 0x10064bf81df0a8a) (w 0x144454d87631091 0x94463e47638a1e 0x77c12f85f28fd3 0x21e42694a7f9226)) (q (w 0x606304818090f3 0x1bf45a9871109a5 0x8d435986af0d16 0x1c9c3e147118c12) (w 0x1bdc4908ca69523 0x152c1738b530f6a 0x2a442308c331786 0x2a461da87c30ff2))) (q (q (w 0x24a461983951859 0x10ac304847b1a12 0x1c442cb89cc957f 0xf543e48a91076a) (w 0x12d409c8abe939b 0x178430484c09523 0x27343df8a910f82 0x6043cc85c90c12)) (q (w 0x4b44fe4181821a 0x280a260c3ef0566 0x11643a68b890ac2 0x267a2f0c5c90892) (w 0x3364501499f8a9a 0x7ca4e6c2e70192 0x223c4c2851d0a96 0x231646282fa83e7)))) (q (q (q (w 0x30aa4fec15304d1 0x17b429f81451712 0x5162f085c90f26 0x16c16d88170e7d) (w 0x3a43128c59199e 0xbb418b80bb017a 0x215c1ea855f0306 0x122c21683b5100a)) (q (w 0x4c412883fd07d2 0x13320c1c2b30ebe 0x15840a889570bc6 0x11644a989051902) (w 0x25da176c4b107d2 0x17b42a081df15be 0x60c2308c2b05da 0x5143f182510262))) (q (q (w 0x2114086885f0f26 0x17241ea87b1116e 0x1f2c159875f054a 0x14ec41c41838302) (w 0xacc3af818305db 0x60e0c087cb054a 0x145cc817712e9 0xe641468a0b049e)) (q (w 0x261427885e5081e 0x244c2b1819d0c0e 0xff40a282cd12fe 0x211425885c90f26) (w 0x8d4260875f116e 0x1f2c3d8810d10be 0x9aa0a2c18107aa 0x5143f1825111d6)))))) (q (q (q (q (q (w 0x5160c181810f96 0x18340c1c45303d5 0x180c5148d0683d7 0x179c63c853f182a) (w 0x18342e4879311a6 0x11dc2b0888a881f 0x113c127874d0b66 0x7ac20780370886)) (q (w 0x12c40a288390c1a 0x1f2c3d888b7108a 0x5160c085c907aa 0x7ae3f181311399) (w 0x118423284630546 0x201442b83b5145a 0x1d7c42785c910be 0xacc3af82ed0566))) (q (q (w 0x11840f542a3854a 0x13045168a690ebe 0x201442b83d5076a 0x213c2e4885f046a) (w 0x22dc0c1884483d7 0x337a0c1c60d07aa 0xdc2f381390a82 0x118442a87e304a2)) (q (w 0x249c35f88650176 0x20e430681830ebe 0x213c19982a303d6 0x201442b85c9028a) (w 0x22dc422810d0f26 0x6041ea87cb0f62 0x28421e83e6806f 0x43602981b28143)))) (q (q (q (w 0x261a0a2c05b100d 0x2bc5f04183817e 0xa8e23e83e283d7 0x24fa176c613168d) (w 0x121c16443038606 0xf8e3058c908593 0x6da207c5870af5 0x3466541b788ea)) (q (w 0x114e2868998887b 0x267a08ac50d0229 0xf6c63344c18a1e 0x6000818e8a77) (w 0x41a0c7c1590691 0x11ec66d41078266 0xbfe17f83728693 0x7c21b9c6170c59))) (q (q (w 0x10840db41f18266 0x10f61b0843c836f 0xbfa083c05b020d 0x289c4b042ff9536) (w 0x81607282048abf 0x26fc39e8a2712c2 0xc541f886af0d2e 0x2b4421878f106e)) (q (w 0xf541958bd31482 0x157c57a457b8c12 0x1d5409689df0a3a 0xed438889b70f02) (w 0x161e11a860907aa 0x29045e986090409 0x26a439b855f015a 0xc544db86af0d2e))))) (q (q (q (q (w 0x2b42c3882f0efa 0xf542bd856b1482 0x1d12102c5970c12 0x1ebc05688ab0b96) (w 0x1e9a2afc3d5170a 0x604102855f0b2e 0x29dc1738b78840b 0x8140c0825b0c12)) (q (w 0x15ee230836c8abf 0x1c9a2c3c2e11261 0x1f644ec857b8af6 0x290448d87d7192a) (w 0x18241ea87db0eda 0x258444689308bc3 0x1e142e48507162a 0x1d5c0968a368bc7))) (q (q (w 0x8d41da82a50596 0x178c5b4884d13ee 0xfa4520891b1062 0xba42c345e38c12) (w 0x324a2f2c5c90f02 0x1794283461787aa 0x4b411a81d88bcb 0x25820ecc7430f1e)) (q (w 0xb2c15281d905d2 0x246c2f28b6913ee 0xf541f4848b15d2 0x178c0c286170c12) (w 0x179623d836c83b3 0x1ae42a586e3194d 0x11841748865130a 0x1df44fb836d12c2)))) (q (q (q (w 0x1ff4520891b16d2 0x614199861703b2 0xf541f485e10bc6 0xeb429741d98c12) (w 0x2f8c0f6846508c6 0x2e0c6808b63142e 0x7b61ea89b7095a 0x1e9c5b4857b0f5d)) (q (w 0x1d9452087a503da 0x7643d587a90f36 0x8142af87cf0c12 0x6060c083d50ba6) (w 0x7661d7805518d9 0x31320f6c7c501d9 0x25fc2f585ef0b9a 0x1b6456d8018840b))) (q (q (w 0xf5418a89b70d5e 0x14be41f801886db 0x14ba1b6c36d0301 0x6041b6891b0a06) (w 0x24844ff818e8303 0xdb62d5828c831f 0x60442b8147006d 0x14be42b8146806f)) (q (w 0x157e4898a6f19f9 0x15ee359867f0d51 0xd3a2e6caf109b1 0x303a0ecc34b03b2) (w 0x182c3c98bab19aa 0x161c25745e195c2 0x161e30585c9144e 0xf542c3893d109d)))))))) (q (q (q (q (q (q (q (w 0x161e0c080370f26 0x61430b8cc71089 0x161c2308ba5109e 0x1f8c30585c90f26) (w 0x60401b885f0bc2 0x161c29787b08b0f 0xe14466452f8302 0x172c52c89c6870b)) (q (w 0x29e4541875f12c2 0xf542c3c793015a 0x2ec29780370302 0x15422f0c18115ca) (w 0xb6c19785e3919e 0x30fc26981ef05b2 0xbec17c88651326 0x1b24345887d0dfa))) (q (q (w 0xf5424a86cf0d86 0x1d7a197c3b5046a 0x7622f7c12d015a 0x11942318c7f12a2) (w 0xed42f7832f07fe 0x2fc05e880510ae 0x113c64a8af2865f 0xd2468488450886)) (q (w 0xcbc41c847b0272 0x1e4c05d85e10fc6 0x14bc2b580370302 0x161c0588770865f) (w 0x1f8c297803707aa 0x6043f18ae50302 0xb6416d86648693 0xbe41f682ff03de)))) (q (q (q (w 0x1a2c45d86fd05f6 0x277c36786c50d92 0x119423185ef092e 0xdc42b83b50b8e) (w 0x1ec4197852f046a 0x2c3a0f7c3490302 0x20e430687930bca 0x6043d8832f03de)) (q (w 0x51c297856b006e 0x47a01bc18110ae 0xda4549414781e6 0x18244ab855b0aba) (w 0x7be162888c8303 0x4bc1dd8a130919 0x122417484ba85ff 0x13d42b08b2a865f))) (q (q (w 0x114452443498962 0x1142227c44f1a26 0x113c25484a30786 0x1b8c2a9444f8272) (w 0x123635e86b90cf6 0xc9a25dc25f0475 0x16bc143452f86ee 0x161e4ee84948aa7)) (q (w 0x171e2e487d1111d 0x1d322f0c0810245 0x77a2f2c44708aa 0x115400b42198432) (w 0xadc3314017888e 0x78c17d44558552 0x1792158c2b104e2 0x115c43845ef9452))))) (q (q (q (q (w 0x4400a83068c2f 0xc96192832106d2 0x5060ac81530281 0x18b627e8cfb0b71) (w 0x9e43e782510281 0x172451386168283 0x19fe2448c328c2f 0x2312388c3dd1935)) (q (w 0x1caa3a1c3b5046a 0x1c2a395c2350472 0x2423e8c0a70166 0xacc67047fd80fa) (w 0xc2c18387ea90ab 0x44005801506d2 0x12a40a187130786 0x4e430c8427089a))) (q (q (w 0xca619487ea8287 0x1440da894304e1 0x32b40dc47eb81d2 0x223612881b890e3) (w 0xa9415988690bd5 0x147443b8b8690d3 0x1b42447c5e90dc2 0x7c0b148ab814e)) (q (w 0x1cee1d6873a803f 0x16ca45bc7230ccd 0x53c1b488c587c2 0xa5c2d948cd829a) (w 0x2c00881df0616 0x12042598369002a 0x17245e184af176e 0x12240c042979772)))) (q (q (q (w 0xa5c60a88cd06c2 0x17243fd85c70bd6 0x199a0c0cbb91626 0x152c25681b903a6) (w 0x2b5427f840283a7 0xacc2d9824f03a6 0x2b2c1858307061a 0x2c0088017197a)) (q (w 0x2edc4c28369002a 0x115c58985c9095e 0x19fa00bc181088e 0xb9c13141d38ab6) (w 0x1414339429785c2 0xc2c2d98297002e 0x2c008830d06d2 0x111c0e980150b92))) (q (q (w 0x305200bcb130302 0x6e20c0c5c905d2 0x290c0dc42978ce2 0x1732163c251058e) (w 0xb8650082810b3e 0x1e121b4ca0509d9 0x2e92201c14f0526 0x614542446d88da)) (q (w 0x19fe2448b9a8b9b 0x2a12227c427089d 0x21f4490840714aa 0x2cc19448cd8666) (w 0x233e16b8cdc8653 0x1022475c0570e6d 0x16a419444098b36 0xca622683630efe)))))) (q (q (q (q (q (w 0x42c51e8c790319 0x42e22688d30b8e 0x22da14bc2970dcd 0x93c35181b902fa) (w 0x32323bfca8d0192 0x152c16b8ca715e2 0x2edc33f8c50916f 0x234e2448a2e8cff)) (q (w 0x31ba493c3ad0cc1 0x8a417c493d88aa 0x8a114c93d05b6 0x804011493d8102) (w 0xa6408d4023812a 0x46e1d688f0812b 0xbec17a823113a1 0x94e12981b88403))) (q (q (w 0xa662a683391141 0x82408a8ccf04a5 0x125208ac4d313da 0x8b417d4253874e) (w 0x12c42854339856e 0x14740a884cd099e 0x29ac2bc81b5061e 0x22aa11bc23700ae)) (q (w 0xb6c24d43a78166 0x1156347820108aa 0x5240a58c610e1d 0x126e0098009001e) (w 0x21223e3c0bd0f8d 0x27d2450c50f163e 0x2c92455c50d0a1e 0x2c7c54286610422)))) (q (q (q (w 0x7418f42119142 0x329218fc3510696 0x16431b800307ba 0xcb41ff83688007) (w 0xd4400e800280b3 0xc0419987df0696 0x761d884548007 0xf2c1bd8377098d)) (q (w 0xd8c08584a886d3 0x11342e4860d016a 0x18340c08c028217 0x35e06b828c86c7) (w 0x197c31287c71645 0x136a1bbc2d913a2 0xdee49084e504f6 0x35a22ac7c70ffd))) (q (q (w 0x10a445840d78342 0xacc09689948953 0x19c42e482c68c6f 0x213c3e585cd0dce) (w 0x1f7e33988450f62 0x182c32d89ed10bd 0x1f2c2e681850dce 0x182442287b1109e)) (q (w 0x2c4c65147df8fbe 0x115c0c081f28fff 0x8d43a1812d0ebe 0x172443487ff10be) (w 0x1ec442781590f26 0x2e1a0c0c7e30406 0x1bf408a41f390f2 0x1a1c34788ff12c6))))) (q (q (q (q (w 0x119423186830d0a 0x8d41da874305f6 0x80e057875e822b 0x14844358115025a) (w 0x217c1da81f30a3a 0x215c18085c90c16 0x21143d8884f02b2 0x21143e581810f96)) (q (w 0x6063ef84a91072 0x32da00bc615002d 0x1854589801703a6 0x141c30a84290e26) (w 0x2faa00bc1810a12 0x606213844d0652 0x5c0a184270215 0x195424a4017816a))) (q (q (w 0x2c4c5c4410b80ae 0x7ce00b85c9174a 0x1e4c09686170ebd 0x152c23085868653) (w 0x14542e48601030e 0xed411a83290953 0x20e400b81f310be 0xe242a841f38f62)) (q (w 0x19942f686f50bca 0xadc154851d042a 0xbec2698b53054a 0x1b2434586fd05f2) (w 0x172411a88570d9e 0x13440968497042b 0x20e405b875f076a 0x452154c85f0f62)))) (q (q (q (w 0x4b415982150762 0x80c1da8857100a 0x134442f82a90f96 0x1ec44228839002e) (w 0x8cc1db810a802f 0x182c00b410b825e 0x4bc392401783e6 0x298400b4115825a)) (q (w 0xbec46481b883e7 0x7ca10ac12d0566 0x30fa00bc0170c12 0x1be44c4834b14a6) (w 0x7ce1da86530d26 0xe9a154c71913f5 0xdcc00b42b79692 0x6060c080168653))) (q (q (w 0x60400b8329089d 0x2bf200bc0170c1a 0xed44554181862a 0x17dc2dc438990a6) (w 0x20fa1d3c8890516 0x1bfc429885b1722 0x1eac2118b8517a6 0x168c48743b18c5a)) (q (w 0x113e0ac8315153a 0x1f7406d83b10fb9 0x144c286889a8763 0x13f40bc45098a1e) (w 0x12d4284885b1236 0x2e1442983b50f12 0x308c205886e8a13 0x1bfc5be8b7b0bee))))))) (q (q (q (q (q (q (w 0x20cc284883f0962 0xec43e2825b15b2 0x212442b88250fba 0x102e58d828a8763) (w 0x13140ff840f0a8d 0x2a1c4e38af507a2 0xb3457a44c58b72 0x14565ea88568a13)) (q (w 0x5f426e88d51965 0x143c20b8ca1065a 0x137624380d10a22 0x145426e842310ad) (w 0xec641287dd0762 0xfba26ec5571499 0x5fc20d4515929a 0x9a22a3c27d0837))) (q (q (w 0x94433d86710282 0x85611a82148aa3 0x2e60cb89b90171 0x140c40c8ab11021) (w 0x2f4c40e85bd1886 0xacc093889f101e 0x2e43b987bb0e9e 0x2e606481fb0262)) (q (w 0x98414481bb0b79 0x2e4032805f0d82 0x14142ca40b98192 0x19560968ab08c2f) (w 0x23641d0803d010d 0x68a01ec0e1023e 0x21e27584e9009a 0xe860ab8317120d)))) (q (q (q (w 0x2e5237ac60d1619 0x240c4db44438886 0x1eec01b87bc8e33 0x1f7e43b8ace8e4b) (w 0x20023ffc315159d 0xd1a434cae3006e 0x110a435c3910022 0xcf4274444388d6)) (q (w 0x11cc42e446b8ac2 0x17b62e485ec90bb 0x21e625884f509d1 0x1365e4804d1909) (w 0x1042444c2bf13f9 0x2e82450c3090616 0x22ae17986831106 0x16a42db8b2f0821))) (q (q (w 0x22ac16b86030c0a 0x107c28f84730c22 0x1f5401b87d2883f 0x8de1dc82368b6f) (w 0xa8633286ed0541 0x196c3388c271311 0x1eec54281590dce 0xa2c437824f02fa)) (q (w 0x1bb606482d70be6 0x265454282a5111d 0xa2c12785ab02fa 0xb9c0ac80c90be6) (w 0x1eea447c5d318aa 0x1dd4376888f02f2 0x16ea0bcc8110356 0x2062376c42b0c36))))) (q (q (q (q (w 0x2f4c5c2881d1722 0x1bfc4088a8f0f76 0x22ae27a84ca911f 0x1262464c0510699) (w 0x2e443608811005e 0x246c1d3881d0342 0x9842d78a8f0f76 0x1e845c28819151a)) (q (w 0x138430048d58c5a 0x16d435185ab0506 0x18b43d0888f11aa 0x2bd2447c0c9151a) (w 0x1d3c48d83e3081e 0x2dd43ba8179025a 0x1e84629888f1026 0x15ac599880f1682))) (q (q (w 0x1dfa0bcc81d1476 0x204c54787bb056a 0x183c68743e3911e 0xf8c5b48810881f) (w 0x1b020bcc40f02f2 0x262c13082431716 0x3243ba88f5050e 0x9c36043e38a0a)) (q (w 0x97c1418ce9189e 0x262013c77504c2 0x7240fe8283826e 0xe941db873300ce) (w 0x7240b5881083fb 0x25543618051119a 0x223c4098333092a 0xf8c01381fd081e)))) (q (q (q (w 0x7f60bc87a10a0a 0x103e09680a30e9d 0x1d3a3bfc775197d 0x103e096840f1762) (w 0x1dfc207824303f9 0xf8c0138289032e 0x5e43d080c90a0a 0x2032013c6ed101e)) (q (w 0xbca013c02711f2 0x2d5c61f4179856a 0x3a409b873283fb 0xccc4d3805100ae) (w 0x5f44078893101a 0x2a343518a410b62 0x223c40980b90f42 0x264205cc0271032))) (q (q (w 0x1824391881d0cce 0x152c303860108c2 0xf8e199823503fa 0x1d3c32a81f91275) (w 0x5a405582b50392 0x16d4360881d00ca 0x1ec66081970c12 0x16bc13083e30f42)) (q (w 0x2a34173824f0b56 0x2a3c3dd877502fa 0x2064447881318a6 0x2e4215880f004e) (w 0x101a013c0c90d46 0x1ee43e84e5152e 0x26da05cc4fd1825 0x13b21f1c44f0b3e)))))) (q (q (q (q (q (w 0xb4a207c14b029e 0x76c0a4814d039e 0x1a9c14b8a8083b7 0x24bc033824c852f) (w 0x52400781cf0382 0x2422169c1d50296 0x107c381877d0d16 0xad4007823917f2)) (q (w 0x49c49580e889cb 0x15cc381868b05f6 0x1c3c24d8067044e 0x108c1fe851f09ca) (w 0xad4009800f0012 0x1394556878089cb 0x19c413544e58846 0x30fc376c7030cab))) (q (q (w 0x1a9411a8a410efa 0x286c383825109ca 0xad4009800f0012 0x13962118bd30f2e) (w 0x2da420182970d49 0x94427286d10c2e 0x3c0048a1b0e0e 0x2f4c3cb82b50026)) (q (w 0x2ef460d42978846 0x5640dc877509cb 0x1a943538a61095a 0x185c5b4860f0806) (w 0x100e00780090026 0x6cc17d892b1191 0x19b447f89ff0d06 0x1bfc384818504d6)))) (q (q (q (w 0x4c5c882350f02 0xad4128800f0012 0x2e9c3ff87748e1f 0xed42bc86f910ee) (w 0xad4007841f0efa 0x8e424d441f8a3e 0x140c3c0449b844e 0x126c268841f05a6)) (q (w 0x1e3c1fe870f0eca 0x9443cb82b50806 0x76c3868a1b0e0e 0x24009842317a6) (w 0x13f4275441f801e 0x1c3c3b2841f0f0a 0xa5c2a584030f1e 0x1e5c3868251056a))) (q (q (w 0x286c5e981db0e0e 0x108c1fe814f0296 0xa5e009800f0012 0x2e443c084f50c79) (w 0x53c0a481cf0ba6 0x2bc42e641cf8f1e 0xdc3b94403991a 0xa5c3bc800f03b6)) (q (w 0x6464a86a483b7 0x3c3c48a610eea 0x1de430780130012 0x155c505441f852e) (w 0x1e1427c84ed09d6 0xa5c0a7814b083e 0xc9a20fc00f0f26 0xe04004863d9422))))) (q (q (q (q (w 0x52427f84cb0992 0x1e4c20f8781029e 0x1c3e2308a06883f 0x152c0bc87971866) (w 0x1aec340833309b6 0x19dc33c88810dc6 0x1c3414b8779191a 0x8d40c2879303b6)) (q (w 0x1e3c00780090026 0x18240c64679883e 0x197c3e382e0831b 0x199c0d7888902ae) (w 0x9443c4876f0ca2 0xccc16c82db030a 0x152c38786048ee7 0xccc43e892109b6))) (q (q (w 0x118c2298a628e1f 0x167c3be83b510ca 0x1364308854d0b32 0x21f4490870f09b6) (w 0x6343cb83330ee6 0x19e416b82db05b2 0x1dbc0ea8185046a 0x1de4268841f0f1e)) (q (w 0x1e4c0ed870d052e 0x136e00780090026 0x101437c859b1669 0x19e628f83b50af2) (w 0x19e43be86111769 0x2a1458f827b0a96 0xb5c199887d1242 0x15cc2e184c08cf3)))) (q (q (q (w 0x1bdc2ec8cef1632 0x19e438a86670da6 0x6343cb82b50a3e 0x1dbc0ea82d705b2) (w 0x12b412884d10f1e 0x17644f88ac083ab 0xebc1d48b2119de 0x12dc44088ff1106)) (q (w 0x5e428f86810d06 0x9443c4876f056a 0x182453086c0896f 0x12dc3cb80370bb3) (w 0xb4c28186a703aa 0x9e426d87650936 0x76c38682970ef2 0x4c268841f0f1e))) (q (q (w 0x7563c98009001e 0x5340ea8a8d0e0d 0x5360098009001e 0x53c0a5800f19fd) (w 0xca427a88b083ab 0x1e5c01b86c10852 0x1e140ea86a5039e 0x76c386841f029a)) (q (w 0x4c3c982970ef2 0x19020a6c00f0012 0x3c3bd41cf8a66 0x177a007c14f0296) (w 0x14fc26641d58972 0x17243058a5a83b7 0xe741d18c44852f 0x52449b42d38246))))))))) (q (q (q (q (q (q (q (q (w 0x60418d414f829e 0x2c14247431b876a 0xc4429288728653 0x199c0c7866c883f) (w 0x126e1bc84a2831f 0x12de38d86d70ffd 0x157a25cc4410945 0x32c48f44db81b6)) (q (w 0x108c40346798842 0x5341858309082a 0x1062387c3fd1256 0x5746664765890e) (w 0x1b023b7c9ab057e 0x99434e80ed016a 0xd641af870f15c6 0x31aa3b9c14d06ca))) (q (q (w 0x2dbc56a47759482 0x4623bdc51d0a3e 0x2c0c27a86a707aa 0x1dcc5478309061a) (w 0xc1c43486cd0ef6 0x1c3c57180b50d82 0x5341b2835906be 0x4642cc890a8233)) (q (w 0x2c0c27a86a7062a 0xc24183830d0ef6 0x1b3457183d50ee6 0xd641b2870f10d2) (w 0x2d4360814d06be 0x27cc0ec4119951e 0xf5405f80bd18fe 0x11942318a2b03b3)))) (q (q (q (w 0xf5417e869d0e4e 0x1a9454787070666 0x1b0408c87090ee6 0xd643878ae3016a) (w 0x1dd40a6836506be 0x5341b2835906be 0x1dce00c86a48233 0x1dee0bb85490999)) (q (w 0xd941ac835f0ee9 0xdb45014775829a 0x15a40d382e70eff 0x1dec0ec81cd0e0e) (w 0x15ac4ae85030d4a 0xc1c17e869d061a 0xccc26880bb0232 0x1c9c231846508c2))) (q (q (w 0x1c3c57183d5006e 0x5341b2835906be 0x12b413a45698eea 0xed42b486a7062a) (w 0xdc36683330eea 0xd641af870f15c6 0x162a13ac14d06ca 0x2e443b94569876a)) (q (w 0x2b8c01b86cd0d3a 0xd941ac835f0e1e 0x464386858b829a 0x2b5427a895c8ee7) (w 0x15ac13a87090ee6 0x2b8c01b8307061a 0xd941ac835f0e1e 0x22f41354275829a))))) (q (q (q (q (w 0x22ec37182b507e2 0x1af435b86b90ce2 0x1dec19986bf03c2 0x13d428187090d4a) (w 0x1a74186856b12ba 0x1c341ea830705fa 0x2b8c01b86cd0232 0xd941ac835f0e1e)) (q (w 0x1a9a13ac275029a 0x46438682750b16 0x9d627e8a108233 0x29041fd81eb08b9) (w 0x174c1b2830b0852 0xc1c1ac81190d82 0x4642ec41eb829a 0x46640381eb0d9a))) (q (q (w 0x7ae23c81390879 0x2f8a17ec3d50c71 0xbe2186c59b0b32 0x175a1acc6eb13a2) (w 0x2c4379430d861a 0x334379435f814a 0x19437943658186 0xaf454c445d80be)) (q (w 0x220c66942bd8bbe 0x1b3c36286710b17 0x19ac31a826e8bb3 0x220c50681b884df) (w 0x4bc51c463991fe 0x162e47f858a8cd7 0x1c4234ec5990bb5 0x18c2000c0010c9e)))) (q (q (q (w 0x21dc57545218a42 0x15f45b746319176 0x1ade31282288c9f 0x23a26ec33d09b9) (w 0x131a1cbc099072e 0x8d40d746b98a6a 0x1dd615a89948ee7 0xb860c2833305c1)) (q (w 0x27420bcc23502f1 0x1674527422f845e 0x1b64338871d04d2 0x1dee28f8b870dba) (w 0xe6e1cd839f082d 0x14c21cfc44b19d9 0x149c2ef4785871e 0x4a417d42c38586))) (q (q (w 0x186c5f347898576 0x1e5e25888aa8f1f 0x21a6128818f0371 0x212e367884b0d89) (w 0xb5625882d510f1 0x20ea439c47518ed 0x10a443ccbd3166e 0x22ae3098acc911f)) (q (w 0x105215ec8030579 0x32543e14803818a 0x22f62a58bb49163 0x22c2464ca0b1605) (w 0x15c4af48b189f2 0x1be42cc8afe919b 0x226e28f85711136 0x1c9224ec49d0f99)))))) (q (q (q (q (q (w 0x12763e6849d17aa 0x2842392c5a3136d 0x185459848d589ea 0x36406988a09213) (w 0x29043df40d39752 0x132436584ca9143 0x1f1c16e46cb82de 0x243e5328b5e9217)) (q (w 0x6b65b48b850359 0xd1a48fc3b50ae1 0x282a495cb2917f6 0x21ea49bcbc9009a) (w 0x21ee1ca83911116 0x1e6249dc0190f31 0x130426a41ed83da 0xe601c8b22927f))) (q (q (w 0x197237ac4730de9 0x2dfa4a1c55b0906 0x21dc60d87ff19ee 0x59418b83f0929b) (w 0xfc618883ea82cb 0x1ff226ec4f309b9 0x4cc26d495180b6 0x25561a0841489b7)) (q (w 0x25d613080d50511 0x1fd428f87df0df1 0x32a428d8a228fbf 0x756441887703aa) (w 0x255a28dc60b1625 0x17243018c150446 0xcfa4c3c60b12af 0x19c428a40d981b2)))) (q (q (q (w 0xcfe36288bb0d9e 0x262e43b888315a1 0x86614a81f50431 0x3082108c4d10421) (w 0xe6457c4999825a 0x88c14643999416 0x21ba111c19d1432 0x2742d9829f0136)) (q (w 0x1d3a04ec25b0962 0x2a424c486f8576 0x12c40ce81df02e2 0xa22009c09d0026) (w 0x4e009825b0136 0x26e18481750931 0x13ac274814b0342 0x83a04ec0130962))) (q (q (w 0x158c48980a112c2 0x12c461b8b3b0b92 0x1322054c09d04b6 0xd6c2a4895d186a) (w 0x12c44d185b307ce 0x1554054801304b6 0x5c424c40a9813a 0x16e4403414b8962)) (q (w 0x52c054420f8afa 0x88c36a84ec8153 0x12c4054819d0aca 0x2760a6809d04b6) (w 0xf8419286b90021 0x12c146829f0b66 0x77c12d84e71416 0x3c258855916b2))))) (q (q (q (q (w 0xc1a054c557013a 0x83a0a5c4cb141e 0x13b40d0814b02ea 0x3c25880130152) (w 0x52c56984c7013a 0x12c405484ed0342 0x2a604e800f0026 0x68418481750295)) (q (w 0x4c25884eb09d2 0x1b42107c09d001e 0x52c0ba82238232 0x5c41fb84ca8297) (w 0xa342fe89130b66 0x52c0d084ed0096 0x3c009825b0962 0x83c054820f013a))) (q (q (w 0x2761a08a56801f 0x1c3a054c031060d 0x103c05484cb02ea 0x12c4007809d0026) (w 0x2d4009809a8153 0x3c05484b1013a 0x5240a78bda801f 0x12c405a800f0012)) (q (w 0x2c19181da8013 0x2694414400f82ea 0x33453640138f46 0x88a04ec25b0137) (w 0x24279809d0162 0xdc3d14009814a 0x5c4588409d8f42 0x3360968b4e8153)))) (q (q (q (w 0x131a0a4c635139d 0x2604414414b864a 0x27820a7c8190eba 0x12c0d084f5074e) (w 0x218c4e7875e83b7 0x20aa107c81b0f96 0x2dba146c81b006e 0x23c214fc3870706)) (q (w 0xbd42ef820b06de 0xc1e0f28ac705f6 0x14cc657837f039d 0x12c40b68498839f) (w 0x13d416a432589f6 0x16645e3860685ab 0x112c3a6436f8b82 0x3441b2437f8882))) (q (q (w 0xe1e3058adc86cb 0x21ea1d3c3e51005 0x116420043f78906 0x103e30484c48803) (w 0xa82169c48905a5 0xb040a442a18a1a 0x1106099855e8293 0x28c2225c3150c61)) (q (w 0x4b400e44c5825e 0xc1e55b8306803b 0x2fda11bc1ab046d 0xc3c5d0858b0a3a) (w 0x21a273c2b51106 0x15662c884eb042e 0x11b630985cf08d9 0x13aa2afc9131515))))))) (q (q (q (q (q (q (w 0x15962d389a3042e 0x19322c5c00b0445 0x18c62588bef02da 0xc241858c250e0d) (w 0x18d62e185da8613 0x193641080371021 0x6ba35cc3d51611 0x14bc2ac46d19586)) (q (w 0x1904258817502da 0x292a297c4f3195e 0x21ca24dc4750936 0x4e401280e90086) (w 0x10e06586790842 0x132c42387291289 0x21840558031005e 0x280c36684e10aaa))) (q (q (w 0x93c2d58261034e 0x22e4171817d008a 0xb9c09185530d46 0x1d02017c7b30192) (w 0x20ec093813705e2 0x218c30889e5005e 0x4c40a3402f9986 0x11bc25c42e38902)) (q (w 0xfde1fb84a685e3 0x11be2518379094d 0x3a2251c85b0031 0x123443244b98196) (w 0x12361ea81850666 0x241a270c5ab1171 0x9842f9455396c2 0x1b5652088628ab3)))) (q (q (q (w 0x1c1e05880a50d99 0x2c0a387c00510fd 0xfa44c9832d054e 0x12c443184f504f2) (w 0x13241878381115a 0x211c27a84b10f2e 0xf54431815102b2 0x2a5448347298f66)) (q (w 0x2d4a401c251096a 0x2dec2a583b51306 0xf543948803108e 0x21443d986d51076) (w 0x242c202472990c6 0x21f448b805907e2 0xf54333866f1102 0xc9c00288c880b3))) (q (q (w 0x1e5c26484058702 0xe8402c826d02a2 0x216c1a484f50962 0xf541f483fd1012) (w 0x218c12882790f66 0x31d202cc6d51076 0x1ca402c884704a2 0x211c38c87b310a2)) (q (w 0xf54428872900b2 0xfc416e40598f9a 0x194445d872307e3 0x18843b983d50ca6) (w 0x216c17083a1017a 0x15b43d981851012 0x20ec3e6825100b2 0x1232310c3d50daa))))) (q (q (q (q (w 0x18944e8857b07e2 0xb8419980bd0f8e 0x1ecc0c2880910b6 0x1b5441d82510ada) (w 0x1ecc0ab815307aa 0x1f3402c862107e3 0xdde590837680b3 0x1c8a1f8c3f10f99)) (q (w 0x199c18b83110e0a 0x202442d890704da 0x9442b687b3030a 0xf5436a883b0f9a) (w 0x2f4170426d87e2 0x1f3412887b304da 0x9441ea890484db 0x155c20243f18f9a))) (q (q (w 0x2dec25886410f2e 0xfc40a88159108e 0x2184136885109f2 0xfa41fe87cd00b2) (w 0x1ecc43186d51076 0x2e14431405984f2 0x155411f426d90a2 0x172c056876087e3)) (q (w 0x1b5441d83d5108e 0x1016136886100b2 0x8d405680cd0ec1 0x10145bd854b0f66) (w 0x218c02c8851076a 0x9b443086d51076 0x33431787b2819b 0x27440aa8ae684db)))) (q (q (q (w 0x5544e8440590b6 0x61442d8405035e 0x33442384ad0f66 0x189424686d30ca2) (w 0x1b4c0ad8809017a 0x211c06684ad0f66 0x2fc4e0426d84da 0x1c8c136433b8676)) (q (w 0x61442384ad0676 0x9b61ea80cd0f66 0xf545b4872710c1 0x33443186d51076) (w 0x1b1400e426d84da 0x1d8435988bb0d16 0x202442d80ad07de 0x9b4231846507aa))) (q (q (w 0x7636a883b00b2 0x12b4542894d0dc1 0x744308b69108e 0x3340c283d51012) (w 0x118c23288630f66 0x7636a883b04da 0x2d6c4238c9510a1 0x279443187b316ce)) (q (w 0x243a02cc8630ad6 0x180a066c60f0aaa 0x306a136c5cf0902 0x22ec36c81f30956) (w 0x7ce18a81590d5e 0x743f28461005d 0x123600e8b80880b 0x8d41ea81f3136d)))))) (q (q (q (q (q (w 0x2dec2fa802e8aaf 0x1ecc2ab884716fa 0x16443086d51076 0x1f34431801d0fca) (w 0x1c9c428401d891a 0x12343e68405003a 0x218436a883b07aa 0x1b3200ec4a300b2)) (q (w 0x279a017c0cf018a 0x14142818861152a 0x20b45208a1d1076 0x218c05a881d003a) (w 0xf6463f4059824e 0x108c431440587ae 0xbc2df805901d2 0x7441680b1014a))) (q (q (w 0xfba017c0b5103a 0x29f202cc3f5080a 0x101621080c507ca 0x196c4288a89191d) (w 0x2a5436786ff09fe 0x11840958329092a 0x30f43f2874118c6 0x1445a1805b0ec2)) (q (w 0x1ecc07480ad0e0e 0x108c520883b005e 0x744168863143a 0x20b406580b5103a) (w 0xca605a881d003a 0x218454483c90b0d 0x1bfc27f846110a2 0xcb454a865b082e)))) (q (q (q (w 0x125c33e895f0d9e 0x4dc3a08c6300ae 0xca4093802f0f66 0x2874520883b0846) (w 0x2d440e801d105a 0x14c34586b6805f 0xca624b895f0d9e 0x20b443180cb005d)) (q (w 0xbe05a881d003a 0xc0a1e4c1370e81 0x56e2cf8b1902b6 0x20841db83151199) (w 0x8e43c4448d825e 0x155e24e87ca8947 0x23ec3a3812d0579 0x155c28f84330f7e))) (q (q (w 0x15e40c086f8857b 0x22820c0c5570a3e 0xaf411a8181076a 0x23b458c41818f96) (w 0x2c0215ec51f075e 0x1f0212bc2ab04ae 0xcb42de85690a06 0x185c3dd84170f92)) (q (w 0x1efc24e8ba70196 0xc32155c4871482 0x1aac33e43af896e 0x1e0c185832d00c2) (w 0x1efc3b48413082e 0x121c61e80511482 0x29043df83b50196 0x12de45d80588867))))) (q (q (q (q (w 0x19f42a686c500a6 0xed43e28b4f092e 0x2e9c3dd8a410f7e 0x1f0c0658417065a) (w 0x8d40c087c109ea 0x121c15587990f92 0x13d421980cb069a 0xaac3cc81810f82)) (q (w 0x278450f434d8f92 0x1aa44908aa90f6a 0x16c41e9832d136e 0x1eec0658413082e) (w 0x1f043e184ad174e 0x1da41a684ff09f2 0xaae24382ab0f32 0x16f2048c3830121))) (q (q (w 0x6b43cc42ab8556 0xd3615587bd0c2e 0x1bfc0748a3f0f85 0xe0e02882ab0f7a) (w 0x31fc0ec825905c1 0x1c9c17e846508c6 0x1edc3e287c30ff2 0x29043df83b507aa)) (q (w 0x1f0409b838283b3 0x24ec02b81810e5a 0xe0e15587bd0f8a 0x1f22219c4ff0b29) (w 0x29821c1c383069a 0x155e1c187bb0c1e 0x2ac22c3c38311b5 0x161c2cac12d0576)))) (q (q (q (w 0x1e6450885030f82 0x1f241c187bb093a 0x161e52087bf0aae 0xaec24b8aab0d9d) (w 0x12742dfc8db025a 0x29043df83b50706 0xe0e2ab87c90b0e 0x155e09682bb146d)) (q (w 0x16842d188b51551 0x2434581458785c2 0x8240ea46219906 0x1c0425e8a850532) (w 0x26b418988771242 0xd444f486930d22 0x30043e187f9095a 0x6041da851f0f32))) (q (q (w 0x1eec530860f0f92 0x1ef41c187b70f8a 0x127452087bf0556 0x1e6445887c883ab) (w 0x1a5c2de80ed12b2 0xf544e189b70d5e 0x1ef41c187c503aa 0x1f0452087bf0556)) (q (w 0x272c43a869281db 0x1efc1c1834d0f92 0x3b437f87f91482 0x3b646d82ab0f7a) (w 0x3b409683830cf9 0x259a0eaca410f7e 0x752104c6c50b36 0x16543e086ff0ff2)))))))) (q (q (q (q (q (q (w 0x127460287c9076a 0xaac3de8a410f7e 0x61451240ed81da 0x7563e187f903b2) (w 0x1f240c087c116fa 0x108c3de85b5035a 0x1efc07684290f76 0x7543df41d99482)) (q (w 0x1eec21187bd1482 0x24da0eac0ed0852 0x7642dc42ab8692 0x41c1cc8b02869b) (w 0x17c45a7812f0e5a 0x1d1c1b4854b0bee 0x155c1a484b116f6 0x60411a81d50f82))) (q (q (w 0xd3430787c9076a 0x1efc24e827903b2 0x6ac07684231482 0x1564055870c83ab) (w 0x4b43968747020e 0x152c2fb8b4f025e 0xd242588b7b06d2 0x1f241da84f516fa)) (q (w 0x7f2083ca410f7e 0x16ac0be86070a96 0x2a3406482e70d46 0x1f0c3fc872708c2) (w 0x60411a87c1020e 0x7543da81ad0f92 0x1eec1ea8a410f7e 0x3b421187bd0852)))) (q (q (q (w 0x28404f85b2820f 0x1eec08381ec8143 0x3b421184290f7a 0x2b1436287ac81db) (w 0x118c1ed88be820f 0x77c4d1894a8303 0x7562a1814a835b 0x30fa0ecc5c90c39)) (q (w 0xc1c24b41ed8a96 0x5f43bf43078576 0xb9c26a84d90a96 0xe0e16d861e869b) (w 0x21edcac711e1 0x1f1c31383dd0d7e 0x2e5c23183068003 0x15142f6449d825a))) (q (q (w 0x3b607687ca89ab 0x2082124c39d0491 0xe4c21e439d899e 0x25c047837d0796) (w 0x1b421bec07d00b6 0xe4e0bf867b0cb6 0x9aa21ec47719f1 0x151612882b31196)) (q (w 0x156625884f316b1 0x2b5225fc0c7097d 0x236409180f30912 0x1de03b84bf0266) (w 0x1da079c7811991 0x28c353407780de 0x1da099c06f00fa 0x1de03a813301e6))))) (q (q (q (q (w 0x3ce478822b0a59 0x25aa099c9550445 0x22ec16083ef0b36 0x88a115c4970d8a) (w 0x7440e44bf814a 0x155416a452d905a 0x22244598c168c3b 0x18be10e81a88c4f)) (q (w 0x88a320c2c11265 0xa2a06ac0dd01aa 0x3b201fc041007e 0xfe424c40dd9262) (w 0x1bfc25884fd0f2e 0x194e21587d687f3 0x10a4076826f0fa5 0x54437f87e5056a))) (q (q (w 0xfe61fc816d01da 0x1bfc1fc84290b6d 0x1324190854887f3 0x5dc27a84b10f2e) (w 0xad431187d28643 0x32ea311c7e501da 0x108c2db41d583aa 0x1bfa355c6ff11aa)) (q (w 0x5d45ff46538ca6 0x25742a483270992 0x7340cf8a0b06ae 0x12c404384eb09d2) (w 0x12e0258122810f 0x18c20baca4507f1 0x173c0ea419f89ea 0x23121fcc76d1346)))) (q (q (q (w 0xc840e881d504c6 0xfe4464800d000a 0xd2430e81750d56 0x12c43298b5f0ac6) (w 0x108c37f41d589ea 0xc840ea86228643 0x2b43a441d58d56 0x8d41da8b4f025a)) (q (w 0x5d43cd861d0fc2 0x12c45af854b03aa 0x14b20bac4f50ca6 0x7562de8a110846) (w 0xa1a0edc1db16e5 0x2d7c0618b7d0bee 0x88c13084f50962 0x18b20edc61d03b6))) (q (q (w 0x176424843f999d6 0x6b421483e689d3 0x6741918b6f0a86 0x141ab8a0b09da) (w 0xd6c0a684b109ea 0x1bfc0ed80070642 0xe8c1b48282833b 0x13d42588b5f0916)) (q (w 0xa0e1ca83ca835b 0x2d7c14181ad0125 0x24e24584f50962 0xf54414872b187d) (w 0x1be438d843707d6 0x9c15a89db1742 0x7e4049842303aa 0x132405c851d0a92)))))) (q (q (q (q (q (w 0xc3c5698029005a 0x3b40ce895d12da 0x12c45af854b0012 0x1c37f861d09ea) (w 0x5d42cb81db000a 0xb624081468053 0x21fa049ca411075 0x28d440f40b98016)) (q (w 0x24c2158a11004e 0x1bfc00480ed09ea 0x260ba80290642 0x9c0a3c037103d) (w 0x1bfc004842b1422 0x5d401484f50642 0x1e7c20683f88013 0x2e7c2fb82850b5e))) (q (q (w 0x13f42dc85bd0332 0xa40648c5c8053 0x1f52014c4fd0332 0x284421187d30032) (w 0xa601484fd0fba 0xcb423083d30821 0x5d62b4831b034a 0x3b2014c0291801)) (q (w 0xf540d2419d9722 0x75601b801d035b 0x76e3f080090fb2 0x1f540dbc14d036d) (w 0x2f543f2428383b6 0x108c14187d702ea 0x1f643f081db0faa 0x29c18441db8012)))) (q (q (q (w 0xf7c21489550166 0x1f4c141c14d0196 0x2e44473428583b6 0xa143ea80170fca) (w 0xa43cd80090fb2 0x76e0ed87d30fc2 0xa163a780370ea1 0x96c04d80b1097d)) (q (w 0xdc00b88188137 0xc8654681da8613 0x19ac39e8429056d 0xad413488ff0d06) (w 0xc8e0ac88610f5e 0x93c18487af1086 0xad438c81b88747 0x93c1d1881907aa))) (q (q (w 0x210c18488610642 0x26c07687af106e 0x2401481db1482 0x19b436c88348643) (w 0x4ca1d1c66f122e 0xf4c2a9413381aa 0x34418a8159082a 0x1cf409d875c8797)) (q (w 0xb5c012810b0c6e 0xa2c111824f08c2 0xd0414489751942 0x34450e83cb09c6) (w 0x2062085c1590846 0x20dc421810b0506 0x290404d80ed0f5e 0x20a4004802903b6))))) (q (q (q (q (w 0x984358410b8642 0x2bd206ac0d50266 0x65420a413b8a3a 0x108c2f9828b0b62) (w 0x6544ba432181a2 0x68449243a7874e 0x105a08cc1330232 0x3442118ca1032a)) (q (w 0x4cc08883208267 0x3441d38119004a 0x4460ed810b0846 0x35608c83e501a9) (w 0x2a6415981310ea1 0x258c64c4119824e 0x46409b86850e6a 0x8d40ac80c90fd6))) (q (q (w 0x4ce05787508233 0x5c62981190566 0x2e444164119804e 0x8541278a8c832b) (w 0x4645c880af0ec2 0x42c00480290222 0x1d5208cc1db004e 0x211c2ab81a1815e)) (q (w 0x4644108235002e 0x76c08883b5004e 0x46608580090052 0x208401b8cab108d) (w 0x8d40f983e28643 0x42c08881190642 0x167c2a941198012 0x5c04e41f3889e)))) (q (w 0x2bc3a243218f46 0xc843d98595074f 0x4643d3810b0222 0x1e821e5c0290012) (w 0xc843d983cb035a 0x2408c87a70f46 0x446088810b0052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37364062767750901858131376535997798576900618108932),(1,7261949488229886841417075192561680),(4,136904701681718),(5,119860593524869),(7,76473007717344430653874309),(8,119860593524871),(9,89469366052500624518725640),(10,119860593524883),(11,1139536064345866327),(12,92915846799445),(14,138546787311701),(15,10773348923201055662093),(17,515044718533180521813973803150),(18,118757994446981),(19,136903426236500),(20,136904701190198),(21,62870636617056572025143429),(22,986392782737481878),(23,16912916604),(27,16979255381),(28,108210298300759652438523911),(29,140754468659383),(30,537323407446474334105320423561),(31,104465886683271),(33,123709488218274),(37,8191250689517230866567),(38,132506655170695),(44,1531282153127133190),(59,1026907036435193956),(61,124831036734132739109339158),(65,837764099563708551),(67,41875550234859311318177533113709019304),(72,62871706672328035255042184),(73,138555176222816),(74,7010614031154278482062),(77,131956898980021),(78,1139528367697362984),(79,100067639189659),(80,75566202618122520841584795),(84,9335083949869669720237),(92,5111761501465225093734286793228492),(102,9187564043776405520481),(105,8523395679932774629508),(106,4868355254758143933514655932121201),(107,1040435979809603719),(108,999917328870793351),(110,633901773896662832674883518516),(118,1474612),(121,18112881625602677411431079099358388268),(131,4612140935321771155488),(133,1121528264113651766),(134,1333091880732508167),(135,9224444015624163000482),(136,9187559539618028634165),(138,85771571437601),(139,4612235513112969232444),(141,2150175605558518093897895155974188),(153,117662039064604),(157,139104932561005),(160,421967749017621098016838501415330152333316),(161,139104395993301),(162,1116972981668618372),(163,1139533865389129813),(164,68725181423645),(165,71335183677961896652873934),(166,163),(167,72543445338190188596600882),(173,7220847335950076860936111991889926),(176,10773132750418941878276),(177,10773348923201055662084),(178,841887481988622120654861598757),(185,8707908163811694452869),(186,65289926922153753148399701),(187,810742502202318980),(188,11806479219254102499369),(189,1026919682631049348),(192,436899197473046560),(193,3210102794234831904775),(195,140754468716734),(198,9335174029561080299694),(199,11400551763843150684201),(202,76170222351147474696445993),(206,810716659987554345),(207,75264155698213594986782852),(208,125358620573724),(209,819750800968704134),(210,563012082606973010),(211,1035923583082487942),(212,1035927981531652230),(214,563012082606989397),(219,15503990999),(220,11363649245956354228265),(222,208915598770267),(229,3910993502292410744876),(231,9335137995816192155860),(233,139104932995279),(234,62129185677397),(236,1157563109588467936),(237,1121528264114225206),(238,122060287959238),(239,102266259734690),(242,1711543788650209312),(245,123708950937735),(246,1657456062095958064),(247,1139536062601142440),(248,779215654804922503),(249,3726625146244608368676),(253,118759538032776),(254,34156213151733582917926950),(256,122113314206249756794478624),(257,16644743196),(258,77380587593326032367927453),(260,194072191590460),(263,9298276022417515315250),(264,7261379967809664439706084396597314),(266,34155881083294467783729181),(268,105016045478050),(273,131951194325124),(274,75566719199019676841803926),(276,122113314174696520581120029),(277,37782510914157413711216669),(279,14905446627756126642193),(283,7464738912279247243005853398540305),(285,837766848812695697),(287,77380144857964063808045201),(292,15436669071),(297,1585320401457242144),(298,228702579818544),(299,4611965274043569143830),(305,837769598330101906),(307,16020111986982984108711948),(310,17181663422),(311,562996686692458532),(314,136904701550761),(321,1121523315238412342),(322,1139528367697264668),(326,139104865665236),(329,136905372786914),(331,139104396026044),(332,13208377720165559361615),(334,549711270947254737214635131022),(335,1121523316177870989),(336,37480722248663321169739820),(337,120410953269398),(339,116561924366471),(340,30527885972708529082277920),(341,1121528813870424278),(343,208915598368797),(344,1441321209106374688),(347,1080982672120094832),(348,1711436586065731629),(350,4612194980717195272240),(353,1711436585461194781),(355,6247616059698610531864942471454761),(356,1139543211305771170),(360,138551150149788),(361,968387732090126486),(362,136905171460325),(366,119687567288493311217205314),(367,4612194980714644938793),(368,3800421122591674408982),(369,120409275211926),(374,132506252402833),(376,9445746396066469290144),(382,463918596079878212),(383,62128917037073),(384,67),(385,32039670540121858879045636),(386,224307217989731),(387,63145470000283397004500115044417404957),(388,9335133490563202809943),(389,950348591616016516),(390,1711436585126109269),(397,4612194980717128302677),(398,326708957392171258889111785486684678275127),(399,99143871148965503710101574),(401,343046002945980494789779158434249431203881),(402,8892371100950236405929),(403,116561924366468),(404,144295842086687948700211587999510292480004),(405,139104932995303),(407,16778911919),(412,1441176622521909277),(413,31133455808773399570071559),(415,194069507047477),(417,72544035183610346317979670),(418,9445818464106941358256),(419,126457663250566),(420,136904701681871),(422,108207052034119240271020102),(426,15053020595190753755202),(428,1000352269719127415096804188192),(430,1396149973305188390),(431,117659891974230),(433,1139534415548539042),(434,100615448461398),(435,436900844928368672),(436,72544109497576526230200526),(438,1130507972356915350),(439,13208868660355175080006),(441,139104932864213),(443,421967749342211455522458759613479662010372),(445,124825649622825273462874167),(446,72543814110944278179094663),(447,1117016417478811854),(449,14352044305545041469484),(450,1153060609606656188),(451,139104395690157),(452,202326246514785),(453,1657386791655301168),(454,12987985061900917964832),(457,15975128093302922223652),(459,7637744768020833730696),(460,1126017567943016582),(461,1076479072627450006),(462,71335183610391405943095382),(463,77380144799408472895103136),(464,3136315816840482070533),(465,169881325183012),(467,117109262975004),(471,563009333962252373),(472,7181353014),(484,138549270642704),(487,131956429430928),(488,139104932700348),(493,7707625166437311091212177925062700),(499,981902380739747986),(502,186922815889476),(504,77380144830941916288008337),(507,77379554490087315441574048),(512,77380587431177754084917405),(513,31133566489226846711226409),(514,15101255827),(516,12618126940854385426454),(517,8486430124843791212694),(519,1139547607204798626),(525,2150098843603716459575852614696964),(527,14021056788619625930829),(536,186923352809557),(537,136905372770520),(539,3449173),(541,1004420378876600466),(542,9445818456959310487712),(544,67102135271651103778979985),(545,9445872500154771898583),(546,1117016417478754461),(549,229254953082916),(552,136354543165644),(553,309519165997544756919495245870),(554,119998505593084561081163780),(558,963863238788849750),(563,32040076422541273222185026),(564,32040039506532928642973762),(565,1044962122311327951),(566,132506655138011),(567,9445746397715736666272),(582,68916667361393859205865489),(588,1044961022799675556),(589,9445746394417134674080),(590,7708187255893969360899243682316317),(593,1441220607818833937),(596,77380587016797653790228512),(599,139104396042430),(601,15436906723),(603,1878059324434661382),(604,118761685516424),(605,6752314572629116993681),(607,131953543135364),(608,279808000370424893023302664236),(610,53330340814865),(617,1657386792527724585),(618,1139531665762648237),(621,67103315912816914985099409),(622,1085494519158989007),(624,16845824150),(626,1391667816772050980),(627,15385629518489786556469),(628,37782510954678815241306144),(631,9445872513899338244253),(644,1139547610761502877),(650,1531393203801391157),(651,1441214007326769193),(652,193521630584926),(653,139104395894989),(656,4169419078102162186310),(657,1711436585125765173),(662,138552828133500),(663,596759038729724023150413791413),(664,1648379043718479918),(669,436899197473169440),(670,633898146676441616215547707565),(674,2287643992259769401373),(675,421967748591700400767235875257951832915972),(680,589386673542727774707744133008072867201028),(683,563003285104361501),(684,1085494519158710445),(687,9445818455307559731362),(690,75868876875959185482023074),(691,382851051994652701),(694,3800421137435417001991),(701,12581143367518601535526),(707,3800421130838347161622),(708,636377351706831180215142916232),(709,8855419053362740609158),(710,13429788191944442781740),(711,136905372795105),(714,563012082607071261),(722,1896082519909613618),(731,1139528367697477686),(735,37783101264013168780673065),(739,140754468700333),(741,4169419077552741957661),(742,13208332683068834242601),(744,15973728443),(750,114852565035852489783017532),(752,8191286718314249896081),(753,33551602663459632861003820),(754,1139547059999383758),(758,139104060407996),(759,9445872512799289811134),(779,136905372663977),(782,136905372786917),(783,1751958533056086060),(784,574474002033391397286920388745),(786,1823994134176776196),(787,4612235486722341052457),(788,1878060425020088388),(789,229256563490869),(791,1035932929870848134),(793,1445717610041311280),(794,208915598630972),(796,15385147562956551528489),(797,3514641),(798,1121523864255897732),(799,2629917),(800,1391681012521934877),(801,3514653),(802,3547421),(804,3252517),(806,1139536064413335652),(807,77682671474287549171409092),(810,238048294379570),(811,1121523316177813670),(813,3547433),(814,139104396099806),(815,1783483730447679532),(816,14499618272979467206722),(817,1819512527466643500),(818,1842030525603495980),(820,4611965271844411719712),(821,1441205211099373585),(824,3547445),(825,140754200363221),(828,15101255878),(829,3547447),(830,436893149017931784),(831,1153054009650938018),(837,3547457),(838,3252549),(839,14942340130748496445506),(842,4169419077552741859360),(843,3481929),(844,1481740908830965798),(846,208915598696508),(847,136354408882380),(848,14610298737421724516418),(849,12282282134),(850,756685010740740136),(851,1026900988382969956),(854,563017030879060050),(858,1711436586065690677),(860,436900846740611104),(861,3514711),(863,1540287703248683030),(864,954843394345042004),(869,76171182117838041390588037),(875,3449189),(876,3481957),(879,31133566489239492101455880),(881,3481959),(885,1819512527466668073),(886,202863922290738),(889,963850593599782998),(890,9335133491666540486862),(893,23623114769),(894,3481969),(895,136904701681880),(900,1035908187637710950),(901,1008886589873487968),(903,623994323909329235074583462023),(904,1540282755446136851),(905,9445872508950864920789),(907,113260906021007),(908,169881325183058),(913,1860043277261791270),(914,186923755413555),(915,4169428084752600719442),(917,92368641335345),(919,2150158270771006118239079124811820),(920,6247244621162532862840330510188548),(925,1477236209624916038),(929,4169401061503286976544),(933,139104932896937),(934,136354073264332),(941,175934678728736),(945,1035890043883544624),(946,118211594469526),(947,9445818456959444779153),(949,591805464999363113123472277638),(951,114859316620751259287593005),(952,136351724003460),(953,1333127614860410916),(954,4611965270744698748960),(955,1121514519011123350),(957,37783101291044111051563044),(961,1035946675980648595),(962,1648379043718619182),(963,13134545706773861802025),(964,1441220603456757777),(965,15237474527328594223145),(966,76473413554725100480798930),(967,1121528813736173784),(968,307042076661112988414421516332),(970,563017030140674077),(971,1121523316177797284),(982,193520556679200),(988,77380144857964065217847501),(995,14647106643980540108804),(999,1491011),(1000,123159597596768),(1007,4612194981816908152849),(1012,169328482099229),(1014,824256599887724694),(1016,117109263745064),(1017,175934679556156),(1018,1657393389933207569),(1019,1441220604396478496),(1021,139104396026076),(1022,7674566190327542120583),(1023,1603340847884836949),(1024,981901280825409620),(1027,136349240836228),(1029,68727060406304),(1035,508960090515554321),(1043,22817710085),(1056,1441205211233591313),(1061,194069506990109),(1066,88517128986677),(1068,208915598884893),(1070,139103322169534),(1074,1540287703718486098),(1075,12618036870511105556559),(1076,3800484175735572308009),(1077,1035947775090065607),(1078,1950085029682266120),(1079,954848891298807869),(1080,30527664611779644701933609),(1084,136903694188640),(1086,3383639),(1087,623994323909329235074583462020),(1088,3383607),(1089,3416445),(1090,4612194978516762591264),(1091,4612235516962065334352),(1092,11363757328498919055401),(1093,140753462083795),(1094,11363649245956488470569),(1095,136903492862048),(1096,22817726549),(1097,14497276114),(1098,3121509),(1099,8560320698774472663204),(1100,3121521),(1101,4612194985665198948420),(1102,981885336094474395),(1103,123709554868360),(1105,2892061),(1106,463926292795531286),(1107,17181712567),(1108,591805464999363113123472277637),(1109,8892375605650248040624),(1111,9445818460257979302050),(1115,72240364842119498454966313),(1116,12282380438),(1117,3416405),(1118,140752589406319),(1119,3579091736498885148704),(1120,3514721),(1121,186923755429973),(1123,132506252443793),(1124,574474002033391397286920388742),(1127,140752387432511),(1128,1035927981732978822),(1129,126458804142182),(1131,235303877443637),(1133,5637570588),(1134,999885439275024526),(1135,1860020734655873062),(1136,117109263073320),(1137,92364614303784),(1138,3023207),(1140,16643686452),(1141,1008885487810977801),(1143,131948912214068),(1144,262470492037476332793191841836),(1145,824256599686299783),(1146,104465886945415),(1147,228704928792608),(1148,16712081623),(1150,132506655137975),(1151,3416373),(1152,9445854485198653915232),(1153,2793781),(1156,139104932995287),(1158,1044962122310688903),(1160,436896998315655200),(1161,105015642783906),(1162,436895898468384800),(1163,3514709),(1164,169880251416644),(1165,16980582632),(1166,13208377720165357772847),(1167,1657386792662171745),(1168,3383655),(1169,2941285),(1171,118780872923779590154469442),(1172,140752589619408),(1173,8486502193434690511054),(1174,116558367064148),(1175,70126183859670450447646854),(1178,176475643224114),(1179,1085494519158980814),(1180,139104060448981),(1182,515045625780947561594479673489),(1183,59485244978705468047328412357676711980),(1184,1387164214124494853),(1185,139104395911375),(1187,140754267414718),(1188,18740564029510922006691848),(1191,3449161),(1192,936836693155217543),(1193,1139547059999326365),(1194,8523368657784918950023),(1195,1153060607727730850),(1197,1000366777087442415700165476396),(1199,436893148883714056),(1200,1139514621721690274),(1201,3449129),(1202,16712007905),(1204,4612235510914549776416),(1205,4612235510913610252320),(1207,1387141674270367780),(1208,11990861078954968186946),(1209,1603349094557589540),(1210,118209782268051),(1211,999901932352151702),(1212,139102919516317),(1213,9335097462319832735908),(1214,1396149973036736550),(1215,1139514621251829917),(1216,391859900382593053),(1218,140754468847806),(1219,1139543211775852706),(1220,10920927384338698674214),(1221,15385147566807593812028),(1222,4612172460518827065376),(1223,436900845062684704),(1224,169333179719730),(1225,1540282755446382662),(1226,2287666510258040504352),(1227,279256165802983456),(1228,563017030140936221),(1229,2582850441485029261320),(1230,9445818464106941382829),(1232,68010194893611054185111712),(1233,138000387637410),(1238,3514697),(1239,4612172462718186045500),(1240,2951794330158475034632),(1241,120411020517526),(1242,22817841237),(1243,186923755413586),(1244,100617462005910),(1245,140754267070559),(1246,1711554783766814780),(1250,27985092676),(1251,103366375415972),(1252,1153054010657570978),(1254,9224453027224081588384),(1256,1819512527802261548),(1257,136904164704447),(1258,93700975464149376611794982),(1259,1121528814003601508),(1261,1878069769795043388),(1263,4169450602749797728288),(1265,12101573072442370629649),(1267,508960089911623712),(1269,3984951637365066612804),(1271,1878047778421514276),(1276,139104932913321),(1279,3481897),(1281,137454927200439),(1284,15973703870),(1288,16712007893),(1290,208915598762037),(1294,16712007895),(1296,30527590802285351592599560),(1299,140754468790447),(1300,140754468593854),(1301,56630687997974),(1305,9150670551779823460556),(1306,68725315903541),(1307,436893148346974240),(1309,139104932995241),(1311,83020040822869),(1312,2040033),(1314,136904701567145),(1315,140754200354985),(1316,77380144799411771631329440),(1317,9445746394417134698656),(1320,1071983720074371111),(1322,100617259638807),(1326,1035945576267300947),(1327,1080981565830127687),(1328,17181909205),(1330,140753462124734),(1331,124807187701924),(1336,7674638256168252801159),(1337,140754266480703),(1338,9445732865473827405986),(1341,1612349146651205670),(1343,100616992293026),(1344,13208364209366676987945),(1346,1612345298226176038),(1349,9445818455308029493410),(1350,1499314),(1351,1499317),(1356,1441214007192395808),(1359,16644235396),(1360,1396163717401862163),(1361,137454927142975),(1362,8191210140627239051399),(1363,3023169),(1364,13208332681418425950249),(1365,1950120765085261856),(1366,136904567357609),(1367,140754200338601),(1368,4612194980717128024096),(1369,13134644792563942072388),(1370,175934679687228),(1371,25502392427),(1372,208915598377019),(1373,136353871487108),(1374,139103120580719),(1379,25502392379),(1380,9335174029560946065580),(1381,981897982156013608),(1383,1603340847884836932),(1384,114861087508179586625601596),(1386,1026940575633997924),(1387,76171551124778208997392574),(1388,16711950551),(1398,1121528813870366817),(1399,9445804950009457393862),(1402,139104932954300),(1403,126039851868826056583192644),(1405,169328347815977),(1408,2287666511357552099350),(1411,1589797059492626440),(1413,9445858997602965242062),(1418,140754267545775),(1419,6493974569610130817159),(1420,1603350193599430733),(1421,126457663250599),(1422,815249950523097250),(1424,1396172513025081391),(1427,7674638256168252850309),(1430,131407076188294),(1432,17181909207),(1438,999917878962176183),(1439,136905372786904),(1442,62129655521297),(1444,14496702599),(1445,1612350795918622799),(1446,202866405539872),(1447,4169459609949052469280),(1448,37782510954693659118010390),(1449,1657386792661942313),(1450,9335178527112722612397),(1453,140754200436967),(1454,436896998315655197),(1457,463926293265309781),(1460,16712081637),(1461,114861161295153130604298278),(1462,37782732315622545310580774),(1463,1121526065091354820),(1464,972895731307823254),(1466,139104932995301),(1467,1540287703718486038),(1469,1121527164602982497),(1470,140754200355045),(1473,463926292661288996),(1474,16712081639),(1476,16644825292),(1478,1126026915805282482),(1479,169328817659957),(1480,563012082606710825),(1481,1076464776828543126),(1483,193520556818461),(1485,140753663410351),(1486,1153043562142892182),(1488,208915598770229),(1490,1153058959735447774),(1491,1761493),(1492,69823657410009289765077124),(1494,1153054010859184318),(1495,132506252411088),(1497,131957302001805),(1499,140753663287486),(1500,16980517039),(1503,972895731106570390),(1504,31133566489222998084861974),(1505,139104932839614),(1506,4868370109736605151514842136494226),(1508,132506655170758),(1510,8265145769249046364316),(1511,999917878962176135),(1512,999917878962151559),(1513,16980582616),(1514,16980582615),(1516,9335137996365948010660),(1518,136905304703072),(1522,1130540411641463015),(1524,1130525566757953671),(1526,77380144857966262831538351),(1528,140751515803838),(1529,1396163716931960851),(1530,279252317310812189),(1532,202317723713553),(1534,1153058409375604949),(1536,136904701575337),(1538,16712081624),(1539,1441205211233746973),(1540,16712081640),(1544,100616455241875),(1548,1878069767647412269),(1549,1603336999258464292),(1550,110628149976019908373700661),(1551,14315123789751604518916),(1553,1157556511042060466),(1556,118209782366374),(1559,123155436830816),(1560,139104932864215),(1561,139104932970718),(1564,77380144799411770892746909),(1565,999917878961823879),(1566,999917878961578119),(1567,1657386792662081584),(1568,1117011465582215300),(1569,16712081577),(1571,69823657410009289765052548),(1573,14564368470),(1575,1044935730676441223),(1577,136903760986196),(1579,1121528263174127700),(1580,16644284550),(1581,436900846606368848),(1583,8412679160296561352741),(1586,229256563998773),(1592,1477234009930588228),(1597,15237573608719084118071),(1598,169328347856925),(1599,32039855016569794759639046),(1602,132506655170726),(1603,10920927384338698674184),(1604,9224371949784257527958),(1605,118757994422408),(1606,11437445230550093045801),(1610,463926292795531305),(1611,1477237308465479748),(1614,8191336262859966857351),(1615,8191336257911895941255),(1619,13208364209364596613161),(1621,8389304373),(1626,7464206540632769634495988763213872),(1631,824253301151514774),(1633,17181687991),(1636,12819202210),(1639,1819512527668027438),(1640,756690507694317608),(1648,10805313564),(1649,10804756496),(1650,92369781587996),(1651,123155839500384),(1658,138555108794421),(1663,75264155684703894810968198),(1665,1499302),(1666,1117016417277452433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a08cc09b01d9 0xf2e11a8321876a 0x4460ed81110231 0x1e94417809b0339) (w 0x49c42a82a88233 0x287406a8235004a 0x207c18a842301a2 0x20bc08c883b006e)) (q (w 0x35604d80ed0f4a 0x207c00b8b910125 0x26c07687a50506 0x42c06a880f105e) (w 0x2904004802903b6 0x155453240098222 0x14c0ad40298526 0xc5434b86d906a6))) (q (q (w 0xc540ac81f28137 0x42e5ad800881ab 0x44622484591001 0x26085860f0011) (w 0x1eb40f2868f06b1 0x42e56382790f9e 0x198a08cc2511321 0x19c41c98c7b1112)) (q (w 0x94460d86dd0da6 0x154194415b82b2 0x4b42e5895f07b2 0x6761da82790f9e) (w 0x8520edc635060d 0xa4447841e584a2 0x12245f2860683e7 0xb6412b42838ac2)))) (q (q (q (w 0x204428f891e84af 0x2e1442980188523 0x12c4365819e8553 0x284440c419f89fa) (w 0x13f41548b850653 0x2fc19a84068553 0x147c29280f2866b 0x1f3c11885df158e)) (q (w 0x118c23282b504f2 0xd66128865486a7 0x121c0694393856a 0x197c18c845481a7) (w 0x2b44106823106a6 0x1c8414885790a46 0xd6435e86dd0e06 0x9e43e788110a3e))) (q (q (w 0x8361da8815056a 0x49408f81370e2d 0x17dc2f8892d0142 0x2dec36583490bea) (w 0x99413c820d0962 0x174c5c283290846 0x291c308880f18a6 0xa4627e8a110012)) (q (w 0x24b402380a10249 0x33fc2fa85f70be2 0x12c45bd86cb0cae 0x203c5c2800904f2) (w 0x13f450884230c22 0x9946298291041a 0x174c5c283290012 0x28445238611101e))))) (q (q (q (q (w 0x236a023cc0109fa 0x259440780a18b2a 0x314c40882a909fa 0x67a106c0471802) (w 0x3b42e9820d064a 0x11e27e8a11008e 0x11c13a89f91039 0x83627e8964808f)) (q (w 0x83440f88330031 0x2adc00c420d808e 0x1c6c21b88908033 0x3b200cc0470032) (w 0x2b43a842759956 0x67c41085950523 0x2e142e983e91052 0x834023801904ea))) (q (q (w 0x644fc852c8033 0x125a00cc04707d2 0x291400c40479096 0x67e06782228033) (w 0x178a0a3c147101d 0x2a9c3fa420d85b6 0x1bb45fc42758946 0xda414f87fd0e6e)) (q (w 0x2e431088c90a96 0x12c427a80870692 0xad46708b91105e 0x2413c82510ace) (w 0x203c01b809307aa 0x2e63d28837103e 0xa441b81a51201 0x203c01b83d50126)))) (q (q (q (w 0x16ec2118429103e 0xa652082d709a2 0xf5414fc1a5105d 0x327c32b42a9903e) (w 0x308c12e8325993a 0x1443f835b07ce 0x21c46485f5001a 0x2413c82a90962)) (q (w 0x183c41b86090126 0x1daa043c80f0506 0x20bc30380c70962 0x33842e78481005a) (w 0xad405c82df0ea6 0xf5404380ed0ace 0x16d4214881f101e 0x1e9416b82790846))) (q (q (w 0x20dc30480930012 0x6452080290c1e 0xb7c37f882e805b 0x182404987a5056a) (w 0x1d4a05cc60f106e 0x20dc13a8283815a 0x2d2425f42a9905e 0xaa615487370162)) (q (w 0xb405c80ed0dfe 0xa4304860f0126 0x3b2014c0191482 0x20dc4178b910552) (w 0x2f4c04986ff0f4a 0xe04387402d967e 0xd243cb84c91192 0x54425884f50556)))))) (q (q (q (q (q (w 0x9e40dc8269105e 0x203c40f80370f4a 0x20ba05cc00904a2 0xa4c30e84ab02b6) (w 0x2a843128179106e 0x199c47f88810d06 0x9441d081830172 0x1e9441982790f9e)) (q (w 0xdc04983d50012 0x262a05cc80f103e 0x21a0adc51f062a 0x240427a82d50bee) (w 0x145c341815b105e 0x2e40768b85106e 0xdc04987a509a2 0x3b2043c81f101e))) (q (q (w 0x21c15a82bb0506 0x207c40780370126 0xa401684230852 0x2c45d440298032) (w 0x21e0cf8ba8805b 0x21a014ca410051 0x26c38e4087988e 0x69444d830d071e)) (q (w 0xed428f83150636 0x2e630783f08137 0x2620adc13712a1 0x1dac5bd41838b0a) (w 0x53427c80b8833f 0x2ac05182228173 0xc843aa41b982b6 0x1e9c42182350372)))) (q (q (q (w 0x12c427a819e8373 0xa400c800904f2 0xa400c80b90372 0x16145be40b982b6) (w 0x25c10d81f70496 0x2dec3b5890d00fa 0x2413c84b109ea 0x56e09b80290032)) (q (w 0x1d545c283cb1085 0x2e40ad87a700ee 0x1d5203bc0290032 0xad415d80ed015a) (w 0x13d431e87968173 0xc9c327887e82b7 0x12c42e98b7d1422 0x67e0148b7b09ea))) (q (q (w 0xf9c2b18b1d1845 0x640bb8b7d1422 0x2dec27a84b1029a 0xc920dcc35b0052) (w 0xf9c5c685fd0bf6 0x150c0b882630296 0x2413c81b903a2 0xa45bd84f50962)) (q (w 0x52e1ad8357001a 0x67c0a588970f2d 0x6400482790ed6 0xa45bd84f50962) (w 0x13d45bd88a90297 0x6400482790962 0x2e426241718052 0x1dc0b887a70e72))))) (q (q (q (q (w 0x204203bc0290032 0x2bb421484610d72 0xf3c014812f167e 0x226014848b0112) (w 0xb6c10684530ae9 0x220c37e82f9158e 0x1b3c36286c90d16 0x202c24b846508c6)) (q (w 0x1d5405788110d72 0x20fc1d282790f9e 0xa42688557046a 0x1e9c11a8009074a) (w 0x4b40d040b98032 0x177a0b8c0290172 0x2b4076419f8e42 0x20440fbccab0343))) (q (q (w 0x2e4096875502e2 0x2bb205cc0770052 0xf1c56a81718902 0x1ce405c88430782) (w 0x22603b80290112 0x2dbc26480330295 0x2dec27a84b10afe 0x2dec1ca83690052)) (q (w 0x1dc04484b109ea 0xc9a019c0290916 0x15f45b784c90372 0x345088b7d0ab2) (w 0x2dec00c876b000a 0x9e425884f50052 0x155c14840778012 0x1dc4148235076a)))) (q (q (q (w 0xcc41080190f46 0xda404840778052 0x158403e879702b6 0x25bc093873502a2) (w 0x1a2c3388a990cd6 0x30fc002890d0e06 0x2424582790ed6 0x2dec2a584f50962)) (q (w 0x3b415a80291042 0x1e8c414823500ee 0x12c414980190066 0x332019c0331042) (w 0x1de27c802905ae 0x3b404d80b51019 0x20945c288291722 0xcc01480190f46))) (q (q (w 0x5641d1888c8113 0x118c0854091856a 0xe9c3d0409b8922 0x28205cc1ad0b2a) (w 0x28605c8b91035a 0x1d74638812d0135 0x1a2c34b86c50e3e 0x1abc45d8917015a)) (q (w 0x224418a80ed0d66 0xc8a048c8530122 0x244477881904a2 0x6400480a10f5e) (w 0x22401985d30052 0x2264b986b48067 0xca048c9d104fd 0xf1c4004033970a))))))) (q (q (q (q (q (q (w 0x1ccc0b88489047e 0x183c27c812f029a 0x26e2aa802915da 0x34a050c14d01a5) (w 0x53421180cb004a 0xb205cc1270066 0x32c211814d090e 0xb5c4cb402d8066)) (q (w 0x16f426f860701a7 0x3b415a800904a2 0x121c20b88930b52 0xb401980cb0846) (w 0x2f54423402d8172 0xce21186ff005a 0x1bfc214891b0a59 0x204205cc02d09ea))) (q (q (w 0x211c4108037002e 0xb400c80330172 0x108c214864c8067 0x2bc06a881c8173) (w 0x2cfc43082150ec2 0x1ecc01780ed04a2 0xb400480190052 0x18244ab410b8066)) (q (w 0x1c0c09d84d28297 0x321c510865b054a 0xa41da8009046a 0x2f4c085415b8066) (w 0x5c609689148217 0x134a0dcc0d51019 0x2bd457b851d0df2 0x2b40968284841b)))) (q (q (q (w 0x258457a851d13be 0xc2411a83b5144e 0x53401480ed0656 0x14b404e8609096a) (w 0xb408584230852 0x44210dc0330032 0x17ac5d981f9072e 0x289c4bf8af51592)) (q (w 0x14402b81310e66 0x15ac0f2815b050a 0x12d4004814d0052 0x172400c809d0066) (w 0x108c29680370c12 0x86c0858429005a 0xa941c38cc882b7 0x1dc066809b132a))) (q (q (w 0x5640ad8c5709f2 0xa401b821b04a2 0x2740198009029a 0x108c214852d0032) (w 0x27203bc02d0216 0xb4214852d0372 0x108c03b80330032 0xb2c142409b8216)) (q (w 0x20a41da819d041a 0xc5404d80ed0656 0x27403b8c53104a 0x42c21184290a5a) (w 0xb401480190012 0xba409040098066 0x33443d9401980fe 0xb615d87508053))))) (q (q (q (q (w 0xce00a80110b15 0x221a03bc2750e9d 0x1d6a04dc4630b86 0x10e4019409d8d16) (w 0x172430483d10bd6 0x112422c8032819b 0x1b6439080888217 0xad4134866d0ce2)) (q (w 0x1dbc291895a8113 0x19dc47f88830dfa 0x117a090c51f0cea 0xd5c24f84a7027a) (w 0x6143b9415b86c2 0x6e616c8382833b 0x3b20b9c1f902e5 0x149418f41e58592))) (q (q (w 0xa94066420d8a3e 0xf4c62d421b84d6 0x92e2448c88847f 0x3b213ac4890bc1) (w 0x174c01482b5016e 0x15745f68600816f 0xa4624389c88507 0x1cac1da855719c9)) (q (w 0xd1c61e8b4901d2 0x121c06584170012 0x23e421187af06ae 0x119412942938f66) (w 0x11940f381f284a7 0x40c07f820b08c6 0x190c17a82fb172e 0x18ac46b86830d8a)))) (q (q (q (w 0x1e741d381e7856a 0x7ce3d1836b0f56 0x23840f9812d074d 0x1bea0f9c2930f66) (w 0x7dc3a242a99182 0x1e7429d830703ef 0x245c38f86b30d16 0xf54354887d10ce)) (q (w 0x22ec36280090f52 0x7da155c7a31122 0x7cc3d082ab025a 0x76a0f9c7b30526) (w 0x2b43a28029025a 0x1c7c4338cab01da 0x245c345887d0d8a 0x224435986a91176))) (q (q (w 0x1ea43d9879d07aa 0xdc408140298012 0x235c3628643092e 0x1d1409681e70c56) (w 0x1e8447180b7015e 0x1ecc3d5879d0052 0x2efc23f8aca8053 0xf7c3f88bcf019e)) (q (w 0x120c5e840ad8f42 0x1a9406789b31596 0x32ac07680b1014a 0xa43d18423015a) (w 0x48a014c1f30f66 0x24aa056c125020a 0x9aa05bc36108fa 0xbec10582b10e5e)))))) (q (q (q (q (q (w 0x170c4b440cf85ea 0x14a41d9898c820b 0x76e31586c4824b 0x16744cb41e7892e) (w 0x7ce1598795025a 0x3b20fbc2e704d9 0x994131416782ce 0x9de13b80ec84c7)) (q (w 0x3b205ac0b501d9 0x2c407640a5814a 0x96e12d80ec8163 0x3b2149c265059d) (w 0x974076427384e6 0xaae16280ec84bb 0x5da0b6c16d01d9 0x9940bd417784ca))) (q (q (w 0xb1613282d082f7 0x3b2164c9c701d9 0x99404f42cb8b12 0xb3e54780ec813f) (w 0x3b2168c96101d9 0x26e407642d594ce 0x7be0f780ec85bf 0x83a183c40f01d9)) (q (w 0x3c076420f84ca 0x2a605480ec801f 0x3b2132c52f01d9 0xd7c076402f805e) (w 0x3b62ac80ec8613 0x204a186c3c70131 0x2da18dc81b0012 0x29441a843218842)))) (q (q (q (w 0xbbc13543238366 0x181c0ec860485df 0xc6c01b882283b3 0xca634184a2864b) (w 0x18920eec48703b9 0x1dea086c41b021a 0x17720aec2bf02ba 0x266215fcacf112a)) (q (w 0x4d461c432b8b36 0x173c23e85fe8693 0x7601b801c86a7 0xfda1acc61b1661) (w 0x22ec28a435f88e6 0x32c20c436991fe 0x9441598b0086d7 0x208c004882a86e3))) (q (q (w 0xe3e5e9882c8707 0xeba1caca411055 0x208462983978a3e 0x244118aaf0b76) (w 0x38c04a81de874f 0xb540c981f50432 0x7240e28049008a 0x16f422e892f0596)) (q (w 0x208428180a502da 0x244118779072e 0x20ac1d385d304f2 0xb2c05a880c8597) (w 0xb2e4158c431052 0x147c1358671033d 0x185c28188291042 0x20ac4068c531422))))) (q (q (q (q (w 0x67e16582b504a2 0x67e0cf8cab0595 0x2082165ca3b1055 0x22ec48d8503136a) (w 0xed409684970d8a 0xebe0d08750874f 0xb2c414882b074e 0x25fa1d9c395103e)) (q (w 0x179c2f4810b065e 0xbbc2bc432f8b92 0x1b1437c8671092e 0xed43ff86290dba) (w 0x208c4148395103e 0xbbe18a882b0012 0x2084177851d065d 0x1d4448d86090a06))) (q (q (w 0x20a41d98251074e 0xe5440f87790596 0xb2e0cf882d1056 0x2d2464580b30de5) (w 0xbbe39a8067026e 0xb2c629838f1055 0x20aa0cfc82b033e 0x1fd417742cb8c2e)) (q (w 0xad42ef871d0dfa 0x20a41cb880d0a3e 0x208c55688210596 0x20ac1c7882b0012) (w 0xc543a588208597 0x8ae1158915105a 0x9ba177c12d076a 0x91c41681c902a2)))) (q (q (q (w 0xbbc4148a3b0a0a 0x12ec0df42ef8566 0x28c37981970512 0x2ac033877906ca) (w 0x140c0f8817a871f 0xa2412f823b189e 0xd9405186f3032e 0x1d443bc838f0156)) (q (w 0xb2c629806705de 0xe5440f819f0faa 0xc3c1ce417b9056 0x1b1445d89db136e) (w 0x263437d859b0a3a 0xedc09782b512d6 0x14742848cbe83e3 0x1de451d8829168a))) (q (q (w 0x207c0bd87351056 0x67c3ea8365072a 0x140c0b581f08477 0x22ec65f89b71042) (w 0x25ac37d859b0d8a 0xd9411d882d056a 0x314c0cf87d50ef2 0xedc097882b0596)) (q (w 0xe5440f817b0e6a 0x8ac3a841f18156 0x1cd409783b703e2 0x207c1658c5302f6) (w 0x23ca0bdc82b072a 0x96c058830906ca 0x5ee0cf87d502f6 0x1d443c482a90d11)))))))) (q (q (q (q (q (q (q (w 0x4dc39a82330262 0xe5440f817b0f46 0x20ac2468c52833f 0xe5440f8bd303e3) (w 0x1cd4415819f105a 0x8ae0bd87a3026e 0x5f40c28d030fa9 0x19ac34289630026)) (q (w 0x208c09887510566 0x5ec3d180570012 0xe5440f81370e6a 0x67c416822b16ea) (w 0xc1c3ea423b9056 0x1a144b18013030a 0x1e8c00488230ef2 0x61416487d48553))) (q (q (w 0x1e8c0da801302a2 0xdd410982a08027 0x1c0c046808b0af2 0x4c32c865b0c76) (w 0xbec19c828f054a 0x2441182a91082 0x20a441687a30466 0x8ac25a8b750476)) (q (w 0x207c4158057076e 0x49c0bd87a3072a 0x4dc39a81310ea2 0x2082009c19f105a) (w 0x2612045cb7501aa 0x632046c60905ce 0x32417386a30442 0x314c045808d0012)))) (q (q (q (w 0x5ec3d1882b17a6 0x894125821a8117 0x25f414082d70176 0x30fc381867b0ce2) (w 0x6140098395103e 0x1f5412880091046 0x8d441585c90116 0x2360bd87a31052)) (q (w 0xed4152813b0af1 0x220437e86810a2e 0x261416b8c8d0cee 0x20a411a808d0a96) (w 0xe5440f80091046 0x22c3ea817b0f46 0xb1a046c82b0c12 0x2345ba8821031e))) (q (q (w 0x2441185c90c12 0x1f540bd87a31056 0x245c392408b8116 0x1e1c1d186db04d2) (w 0x244118a61101a 0x20ac307817b0f46 0x208462f81951052 0x22c41682b50f46)) (q (w 0x139c4ed408d82f6 0x2da4046413b856a 0x32ac416408d9056 0x155c099418f8116) (w 0x207c0c7880d076a 0x8d4045882d072a 0x5ec3d1808d1052 0x23645d89b48117))))) (q (q (q (q (w 0x7bc2e48b1501b9 0x1de4416861516ea 0x20a4415808b02f6 0x4ce04581a081bb) (w 0x1b846038a7314f5 0x203418a89db0d06 0x183c5b48a611042 0x16ac12d87d5030a)) (q (w 0x5ec3d1808b1052 0xb441580091046 0x207c099875101ba 0x233c603418f872a) (w 0x11416f41959502 0x91406f8309012e 0x6543ea80e514ea 0x2e5c24b8461074a))) (q (q (w 0x1cd434186c50dc2 0x208440681f1011a 0x183c5b48a610b76 0x22c41480130ef2) (w 0x24411817b0f46 0x4b406e802d1056 0xe5440f81330ea2 0x155c1d74013831e)) (q (w 0xed40bd87a3046a 0x22c1ca881f0026 0x2bd417482d0805b 0x152c28e8609130a) (w 0x22c3bc8b4f13be 0x5ec3d182351056 0xb44168013076a 0x207c0968395103e)))) (q (q (q (w 0x4e0998751072a 0x1f92016c9130515 0x213a045c7490582 0x2360be8185190a) (w 0x2eb204bc0290f61 0x29043d840dd8c26 0x1e945e9802881bf 0x1ec421487b101be)) (q (w 0x4ce215878e8053 0x17b416684870881 0x63e1d4857082f7 0xd2a0cac4211679) (w 0x720cfc311075a 0x92409141b5946a 0x7c601a805883df 0x37c3d285d3012d))) (q (q (w 0x1ecc5ea87b0812f 0x1e8404b801d0f46 0x4b44f340298052 0x166c3208c7c812f) (w 0x235c48b83f30b46 0x84e5bb882a81bf 0x9e43e7810d0cc5 0x11341b1878c821b)) (q (w 0xdcc21381430f26 0x50c520828c8287 0x9ec1ee86be8287 0x86e13c87cf06ee) (w 0x43616d82d90219 0x24e429f845112ad 0x2d22115c44d0c1a 0x4a441c873f084e)))))) (q (q (q (q (q (w 0x29c403823b825a 0xa3405980af0ebe 0x8ac0a1424b87fa 0x2fd20a1c28d0f26) (w 0xacc49a425b84a2 0x78c133428184a2 0x23c4114800100da 0x1eb416e868f06aa)) (q (w 0x118c135866f1182 0xb6416d825108ca 0x215c14082fb04b6 0x21f444082b3100a) (w 0x84c13d87228003 0x96c1fe887d0002 0x94c0c088f08003 0x199c36182b10f5a))) (q (q (w 0xb6c16c82810002 0x215c402833304b6 0x1b609b837c8003 0x217c11382390e7e) (w 0x217c1da8a3703c7 0xacc000884f009a 0x2cc0538807006a 0x2bc3af803711d2)) (q (w 0x50c41c824b051a 0x10bc108400187fa 0x12bc28d874d109e 0x78c2b5860b176e) (w 0x1a0c3d6825305f6 0x19bc47f89211182 0x265c13582d70cce 0x50c41c8001108a)))) (q (q (q (w 0x201c40282510496 0x1d7c15980b3014e 0x23a41fe828d015e 0x182c2f74001806e) (w 0x5c11a885f0ff6 0xbec16b88f50052 0xd61fe828d05ea 0x5e2e38cbf002d)) (q (w 0x172430589bb0921 0x78c0f68a028287 0x217c1da849508c2 0x1bf446085c90286) (w 0x201c05786870d12 0x2cc00087e3014e 0xd441c83fd051a 0x1d7c15980a7100e))) (q (q (w 0x1f8c01b88e9015e 0xff414680b30002 0x18341158016806b 0x1dc43c98035089a) (w 0xa3405980010fc6 0x1d7c403823b07fa 0xa3405980af014e 0x6065882b07fa)) (q (w 0x5e1b0835b0799 0xd61dd812b092d 0x4ae1ab836108b5 0x33401984ef0525) (w 0x2f0c13681cd03ae 0x1724004818d1452 0x4dc2f040cd8c12 0x6360e480288287))))) (q (q (q (q (w 0x24520b6c16d0051 0x19720e4c315076e 0x21b435941d78d3e 0xa20f1c89100ae) (w 0x6144d8405f80be 0x24062878283db 0xfc3e840c58846 0xfe21487d703f6)) (q (w 0xa20fdc599127d 0x17241c241c5838a 0x44622b81108427 0x10f2115c0cb0ec9) (w 0x24585423b8c26 0x21e0a680868497 0xcea129c00915ad 0x240ec418b8316))) (q (q (w 0x96e1f788e883b3 0xf2133cb6d0039 0x534197403d81ce 0x5060ab814081cf) (w 0x37a079c1e901e5 0x141401440df8582 0x906120802883d3 0xa2121c2430051)) (q (w 0x59c014416982d2 0xa06281802882cf 0xa2147c5010051 0x13ec014429389ee) (w 0x91e12380288543 0xa211ec23d0051 0x194014406780ce 0x18e031802880cb)))) (q (q (q (w 0xa202ec05d0051 0x64401441bb8376 0x64e0c980288323 0xa20cdc19b0051) (w 0x5ac01441998332 0x5be0b7802882d7 0xa20cbc1970051 0x6fc01441c18382)) (q (w 0x71e0e38028837f 0x68a014c1c30051 0x6ac0d341a38356 0x5de0d58176834f) (w 0x141a0e1c1ab0a15 0x6ac03442a98356 0x6ae2b5823680d3 0x5da11bc16d0995))) (q (q (w 0x5de26384cb03fe 0x163a10ec21d0345 0x67c10842b183d2 0xb260f48c08833f) (w 0x1a9a165c8070446 0x1bcc3608c9516d2 0x1c2411184230852 0x301416588070012)) (q (w 0xa2111c223100e 0x262165c24302d6 0x18e038824100c6 0xc32166c1970445) (w 0x158c0ec42df848e 0x8f40ef41d985d2 0x56422542ef8486 0x312c06a881a860f))))))) (q (q (q (q (q (q (w 0x16a4124836a8613 0x32c24382250246 0x24d4100430d8262 0x6ec6088222865f) (w 0xafa0ddc06500be 0x2c11142bf862a 0x69a005c0150022 0x15340c7401580fa)) (q (w 0x2dc45df840a831f 0x304111433b87be 0x274c14540c1818e 0x34459e84151636) (w 0xd565df834b8012 0xb942fc8c3b034d 0x287414482870502 0xd6e00480d10b76))) (q (q (w 0x17fa1b0c2811439 0x121c065824b0736 0xad43338b8e86c7 0x50616c814086cb) (w 0x1a04490836f0bb5 0xdae19986831106 0xa2c05d840918c9 0x1a0c340887d02fa)) (q (w 0xccc1b5846116d6 0x220c34089210566 0x34419d436b8d06 0xfe093803e8677) (w 0x207c01f836b1531 0xacc00488310676 0x21e4530860f106e 0x1d4c3eb82e70fae)))) (q (q (q (w 0x5040ce403f9072 0x27fc13e8bf31642 0x944333866d1102 0x207c5c78141830a) (w 0x20cc27f8837174e 0x20c401f87530566 0x2aa201fc8390012 0x19c449087210d3a)) (q (w 0x16844ea433b8cce 0x24846538aa90a96 0x16f21b5c1851102 0x89c0df436f8502) (w 0x7bc20b437382a2 0x71c12f82ee83df 0x1b7c40743759852 0x6ec1448a1102fa))) (q (q (w 0x19438580c304c2 0x20c4199805100be 0x7a40e240c38012 0x2a14559817d106e) (w 0x1aa435789210db2 0xc545c189b702a2 0x24418801d07aa 0x30e1b7882f0186)) (q (w 0x203c3e881970d45 0x1f42061c0c90186 0x57c10d4197818e 0x24843bd815d150a) (w 0x265c41b888110fa 0x46415a81e90cce 0xdbc43c8a11105e 0x94400488311066))))) (q (q (q (q (w 0x1f42061c0c30fae 0x28420afc0e900be 0x65c0af41bb8502 0x57c09380c282bf) (w 0x69441b40c3816a 0xdbc41785bd03d2 0x30c40783d5003a 0x63446881c48187)) (q (w 0x31c617816f02bf 0x229441782810192 0x2441880bb01c2 0x3860618429101e) (w 0x97c145819103bd 0x6320cbc7ed1226 0xb3210dc1e90486 0xa2645c86a304c2))) (q (q (w 0x132411b838110fd 0x98c1cb882f0502 0x203c00488310b5e 0x86c41b800d03a2) (w 0x246408c400d80be 0x7e413b84cf061e 0x8de140818d03ea 0xc5454289231565)) (q (w 0x20dc0068237105e 0x5f40d4805f0436 0xff40a380091062 0x10a440783d5003a) (w 0x363eb81cd0186 0x51e0f482430381 0x264c1c5843108cd 0x220c43e8701083e)))) (q (q (q (w 0x1a4c34889ad1176 0x1cdc11c83b906a2 0x20cc3f7805100ce 0x7400488310666) (w 0x8de0618429101e 0x20bc39b83150fbd 0x7140df82810482 0x340a38837046e)) (q (w 0x7400488310512 0x3840618429101e 0x51e0c88a7e801b 0x1144c984610159) (w 0x4643338ce710fa 0xf5400e85670ea6 0x9dc0718094815b 0x64c02281df04ba))) (q (q (w 0x98c052870a84c7 0x51c3eb8cc9015a 0x2441883330efa 0x3840618429101e) (w 0xa7c41b40ad801a 0x17c0e281e90502 0xf5400e80a50446 0x2b40618429101e)) (q (w 0x46438c882e84c7 0xf214fc1c50502 0x7a40e0823d1992 0x1c2c0778237106e) (w 0x1d4c14f805f00ce 0xf5400e877d0ace 0x340618429101e 0x1f5a01ec263015a)))))) (q (q (q (q (q (w 0x34056803d005a 0x20ba006c0e10efa 0xf60b5802d9706 0x1df43eb828b1226) (w 0x5441ea80091062 0x9a425684e4815b 0x5ac15a8251105e 0x88a11bc15102ce)) (q (w 0x48c07780f10106 0x1184041ccc9023e 0x3384333887d1326 0x9442b382690ea6) (w 0x20c4199877d056a 0x3c600e83d50012 0x8dc078816d0059 0x741ea80091062))) (q (q (w 0x3840618429101e 0x51a078c00d02a2 0x3c43eb80ad007a 0x20c43be800d02a2) (w 0x10a440783d50012 0xb2006c0e10186 0x24418815102de 0x30c214880f07aa)) (q (w 0x1a6464b402d801a 0x132418783b90956 0x9040fc81730e6e 0xa040e2818d02fa) (w 0x20c410d88370666 0x51c0e2403d8012 0x3860f4821b015b 0x20bc140803d0159)))) (q (q (q (w 0x1df4070883703aa 0x1940618429101e 0x20ba01ec02d001a 0x7a4140883703aa) (w 0x194016803d02be 0x10a4407800d000a 0x2622006c0090186 0x21a417586e70cb6)) (q (w 0xb60c284030b9a 0x2984508860f0551 0x3254407403d8012 0x20c425a800d007a) (w 0x2bc01f403d8012 0x20bc214800d1422 0x464447403f807a 0x10cc41b80b50282))) (q (q (w 0x2441888330852 0x2b6006803d105e 0x2c844c98785194d 0x504440887d1242) (w 0x1bc408c82510cce 0x9441d082e10f8e 0x20c419988330fde 0x30e1ea801d0012)) (q (w 0x13640b285990571 0x220c4ff86e3033a 0x61433a86771176 0x13642cc86ac81c3) (w 0x1a82078c527030a 0x1bdc20f81bd031e 0x1b8449088bb1106 0x9f41bb852701e2))))) (q (q (q (q (w 0x1f1c312864b01c2 0x741ea81850666 0x266a070c2e1017a 0x592078c31700aa) (w 0x22ec441819d0572 0x1b9c370864b0cb6 0x168412c8aa90c4a 0x741ea80e10b3a)) (q (w 0xccc0c2823501e2 0x62c2d0856c81c3 0x30c5b4883701c2 0x1fbc056880f07aa) (w 0x24418800d1066 0x1f5a056c03d105e 0x9aa061c0ad059e 0x5e416b8287049e))) (q (q (w 0x38615a868b0ce2 0x219420f86351969 0x1acc35e87030e42 0xf5400e88330fde) (w 0x3c406480e081e3 0x203c00e80c3056a 0x20dc11a80091062 0x20bc05687d716d2)) (q (w 0x2d2006c00d007a 0x712006c00d007e 0x3441c403d82de 0x2b60528222807f) (w 0xd72061c05f00ca 0x38611686eb13a2 0xa0a02ec05d162d 0x84c2f382d106f2)))) (q (q (q (w 0x632078c5c90a72 0x64c02081df02ce 0x51e1de815a8083 0x56e147816d099d) (w 0x15920b2c4f30f71 0x59e2aa88ab133a 0x2a020c0410381 0x1fc00a416f877a)) (q (w 0xbc423c800a802b 0x17c032822282e7 0x7e40ff818c82f3 0x121c17382248317) (w 0x70601f881e837b 0x16a45f48b2d0821 0x7920eac6030c0a 0x32427041e5829a))) (q (q (w 0x2d2a0f4c47b139a 0x1fcc1af41f98b3e 0x7fe30686f510ba 0x7a2109cb4b08a5) (w 0x11bc00541e98272 0x10841908147027a 0x2a0a3c4730c26 0x86e30980dd04da)) (q (w 0x8de16b88bd06f5 0x4dc17182750015 0x22ec44189bc84c7 0x9ae0bc80e884d3) (w 0x2a0e7c1cf0ff5 0x169c0b3846b0786 0x11b43098473174a 0xa0e0b6849884db))))))))) (q (q (q (q (q (q (q (q (w 0x2a145c4b10526 0x250c30580f106a6 0xa84258828281e3 0x2bbc177853c8507) (w 0x155423d85d1115e 0xa7e309846d0542 0x7341728b93021d 0xdb400a8716821f)) (q (w 0x36c0de82d30246 0x16a4196836a802b 0x5206dc413082e 0x87c0d3401585ce) (w 0x2d4c2c68572834f 0x8920dec54b0dd2 0x2a6428b812705ae 0x6e40de8606839b))) (q (q (w 0x8d417c833905ae 0x5600a87e4837b 0x43210fc2d50931 0x1140d3410d904e) (w 0x32409189cd06da 0x89603e8222834f 0xea15ccaa50445 0x6e460f403b8c16)) (q (w 0xb3617387e48373 0x876642804d0439 0x952148c14d0521 0x2ae209dc13b056a) (w 0x15741684255855a 0x94a14bc29701e2 0x14d400585cf08fa 0x155426e821d04ca)))) (q (q (q (w 0x98e064826284cb 0x184c23681650015 0x333c39841658aaa 0xb4e223800a855b) (w 0x12e124804b068d 0xb8e0a682a104d9 0x5e2172c0b30445 0xa840cc837512ea)) (q (w 0xc8624284da85d7 0xc9c4bd815113dd 0xca0a8c177061e 0x14fc2a089790642) (w 0x6643514033829a 0x19c21184b882ef 0x1d404143218262 0x12e2037c14d00de))) (q (q (w 0x53417540758262 0xbae190873c8107 0x5344c3851b0d3d 0xc9e5d3881a8643) (w 0x1d5a19cc2810b71 0x121c0ec4347815e 0x25fc5aa81de86a7 0x5342e481d912ee)) (q (w 0xba6174830c83b3 0xba4664897f16a9 0xba60a685c9061a 0x28421aec0270fa5) (w 0xd521afc0090552 0x108c068835b0b62 0xd6e211843286ab 0xdb61df83c50015))))) (q (q (q (q (w 0x10e33c89a10085 0x8ec30983490015 0x10840214135826a 0x1512021c14d027a) (w 0x1a5c191423b844e 0x1794190432393fe 0x5340ef43219286 0xdd60a689a283bf)) (q (w 0xb421bcc14d12fd 0x53454542d1829a 0xc2e0a6830a86fb 0x10021c0c14d1751) (w 0x5341024385829a 0xe2e0a68cc8840b 0x255a1c7c14d130d 0x53410c4395829a))) (q (q (w 0xe6e0a6855e8433 0x52a1cec14d0ac9 0x5340bd414b829a 0xe860a6867e82f7) (w 0x102177c14d05dd 0x5340b34041829a 0x9b60a6826c82cf 0x3c20cbc14d032d)) (q (w 0x53414f40f1829a 0x43e0a6810e853f 0x125a0a6c14d052d 0xacc0968327067e) (w 0x1d7c42f8839076a 0xcb418881fa852f 0xb0c42c82550c6a 0x7fc431867901be)))) (q (q (q (w 0x19c449086830e42 0x206c3f4866711fe 0xacc2108805174e 0x1d7c14b884f10be) (w 0x37c0f487e281bf 0x37e14b81b7052e 0xe426c83310605 0xfbc18b83110b3e)) (q (w 0x1b84337891707ea 0x9441b48b8f0cea 0x6de06a88448073 0x14cc267816b0521) (w 0xa3c1fa830f0c16 0x19bc48b89b5108a 0x1d7c5d3881b0fd2 0x94410741fb81be))) (q (q (w 0x7ec0c2803883ff 0x215c5d3881b03fe 0xe6427875f0566 0x37c01c803b0fc5) (w 0xe40a488628073 0xe63af8ba71036 0x75c16b823b0689 0x37c3058555095e)) (q (w 0x1d7c41c812d0072 0xec5d381fe8077 0xec04187e28077 0xee01c80df0542) (w 0xc8440d81cf036d 0xee01d803901be 0x218c5d381491035 0xe201dc75f0076)))))) (q (q (q (q (q (w 0x20e01d80df05c6 0x8cc4228a210fc5 0x1cfc279819500ae 0x11cc176826d1116) (w 0x20c01c85550c26 0x37c3af82b30076 0x106412488dc8073 0xee06583e501de)) (q (w 0x1bc120805d18b1 0xb5c1c582ff0e7e 0x4c418680cb090e 0x1be41c885f0072) (w 0x5444a985ad01b1 0x2ac1748675100e 0x4ec3f18863191a 0x121c16b82e70076))) (q (q (w 0x8d44278039061a 0x107440d81c310be 0xee1fe8309108a 0xbfc39f8b4918b1) (w 0xec01c830d05ae 0xee41c806f10be 0x1b1419b8331096d 0xedc09786fb0cfa)) (q (w 0xe143a6406f80ae 0x250c30589791772 0x36613486c48107 0x33d206fc73f0df6) (w 0x2e9c4bb881b0106 0xe409880cb090e 0x316201dc03b0107 0x10c222847117a2)))) (q (q (q (w 0xee01c803b0842 0x77c08584d50021 0x121c4bb808506f2 0x461a082a306a6) (w 0x38c1a0819b009e 0xec01c80e518b2 0x13e20e881b19ea 0xe402780ab0141)) (q (w 0x13e04180cb0076 0x472041c6fd0355 0x13c40d180110212 0xd4c0858561067a) (w 0x12c413c848703b2 0xec1fe8309108a 0x4606580390262 0x2d3c364854b0645))) (q (q (w 0xed402b812f0df6 0xb9c13140a1846a 0x1f8c019817b08b2 0x28439f80390022) (w 0xff418488450962 0x32c01d883910be 0x4620e881b19ea 0x3164230823f12a9)) (q (w 0x2bc40d80250702 0xec01c81310196 0x4441c885f076a 0x73c4224011809e) (w 0xe405780110076 0x4406a804e8023 0x4601c80af1036 0x218c0578cab1035))))) (q (q (q (q (w 0x4601c80110067 0x10c33c833d0889 0x46008803b0072 0x79a01cc5410715) (w 0x1ddc1a5403b856a 0x10e1ef842301a2 0x13e4238cab1021 0x1a5439980771039)) (q (w 0x3a41968127026e 0x13c06581dd00ea 0x1d606c8496809f 0x3140bc8361009d) (w 0x1d72027c42317a6 0x1b1437d814905d6 0x210c15a831513b6 0x2e9c02788611032))) (q (q (w 0x13e2118bd306c2 0x10c33881190fad 0xe5c5d0880f0e42 0x20dc41780930a3e) (w 0x245e9804f1062 0x290400883610846 0x50c02540438022 0x11a027c137082e)) (q (w 0x4e40f74047825a 0x21aa03bc0cb08ea 0x4e433c8a4b0936 0x2860f882228127) (w 0x108c2e4860906c5 0x34665588128157 0x16440e40d590a2 0x7340d982b500a6)))) (q (q (q (w 0x1944354850f0a9a 0x16a406d81fd0d02 0x7744498487065a 0x1660c282350196) (w 0x32c24380db06c9 0x2e9c06a80591076 0x16600484230156 0x121c6718cab0029)) (q (w 0xec41da806f008e 0x2e9c06a835d07fa 0x5600480590156 0x1f5c5c88355105d) (w 0x16405580151076 0x1aa41f7401595b2 0x121c06d881907a6 0x21340658ba71126))) (q (q (w 0xd5415485bc808f 0x11a02cc4230012 0x1643f084230012 0x23e40218011002a) (w 0x18cc17d40118022 0xb9c1a4821a802b 0x15344b840438c26 0x11e2bc8577041a)) (q (w 0xed424782090e4d 0x16c030830a80b3 0x1be05382e480b7 0x1b3a055c0610289) (w 0x179437d8bb7013a 0xd204ec60b071e 0x8e417d86891182 0xacc096809d10be))))))) (q (q (q (q (q (q (w 0x76c37d403588c2 0xd6159803510c6 0x1b409182410715 0x1bc036c13700fa) (w 0x423080fd0916 0x6d440d80350e7e 0xe1a000c0111056 0xf0404080238046)) (q (w 0x146c1c785e50742 0x3f400082470c16 0xd439f813708c2 0x4441581b51036) (w 0xee1da803a8003 0x1cc16f40d5825a 0x81c28e898c81b3 0x18c0388169074a))) (q (q (w 0x1fc07c81de80c7 0x50c091811f0e9a 0xf0449e40db826e 0x125c451810081cb) (w 0x2c9c04783a500d6 0xa2047c0eb0226 0x181c2c085830056 0x23c00c81a906fa)) (q (w 0x3943a685cf04a6 0x364031838b01b6 0x4dc07e848b000a 0x66123886300ce) (w 0x3ac080863f05e9 0x48c08e806b05ae 0xb7a015c07d00ba 0x3dc0ef874d00f2)))) (q (q (q (w 0x48c08f807f01ea 0x17603381370286 0x88c02e82d703e5 0x91c00c8a9f0056) (w 0x218c16280d510be 0xd439f81370002 0xacc09680fd08c2 0x4441581b51036)) (q (w 0x9c400f81028003 0x189432f89410c92 0xcd416d82d90462 0x80460382fb0e22) (w 0x1a2c338864510fa 0xed424a86cf0d86 0x6612882b3025a 0x17944c782d7176d))) (q (q (w 0x182c28d8b89071e 0x2e5c32a86ce803f 0x1f8c12882b30002 0x54c0ce8c1c8003) (w 0x1eb433087910dde 0x258c37e88c1187e 0x1a242ab80151102 0x8d434086850d0e)) (q (w 0x4b41da8a99042a 0x8a00ac2510566 0xe841e08081048a 0xe3c39f85e5026e) (w 0x206c305851b013a 0x25ac313811a8047 0xb5c16d82530b82 0xb841b88257109e))))) (q (q (q (q (w 0x444158857100a 0x944159812d0916 0x1f4037402b90c6 0x2ec09b84610246) (w 0x17140ab841a806b 0x1e543ba866903c2 0x2f401a82d70716 0x218c262873f0056)) (q (w 0x119400a885f0046 0x215c402846108c6 0x944159812d01fa 0x20ac3f181b51036) (w 0x1542011c0010022 0x1b3c05e82db02ae 0x2d444c784e90b8a 0x7c4318999172e))) (q (q (w 0x4011874310be 0x215c3f181b51036 0xacc09680111056 0x90c2c0818c8003) (w 0x65c6618a03178a 0xa1c130825f0b56 0x1a8c0c8819905ce 0x2cc40d40238192)) (q (w 0x213c011846104ce 0x5f40cc806502d2 0x3243518289032e 0x218c55e8c3e8047) (w 0x8d434385570dfa 0xae09683b51532 0x1cc1e381831405 0x1fc1cd80db06ea)))) (q (q (q (w 0xb9c06481370246 0x160c504403580c2 0x1c407d809903ee 0x18401a81d1048a) (w 0x32409b811f000e 0x98445c400785ce 0x48c03e80070446 0x217c262873f026e)) (q (w 0x32417380fd0056 0x20ac15980010046 0x8b40e540078022 0x263c1b385c50416) (w 0x217c00f88631332 0x206c00384610e86 0x413c8023036a 0x4b4008882b10ae))) (q (q (w 0x182c0c340018566 0x4b419588be800f 0xcc057828c803f 0x600880010ebe) (w 0xad43fb822f05f5 0xae0da881a8047 0xacc128868f065d 0x1e52019c46508c6)) (q (w 0x1a3c47889d10b8a 0x27443e38370806b 0x1a0c47f8c191282 0x49416e868f0046) (w 0x119423182b304a2 0x1765a4806e8047 0x1cfc5f8812901a5 0x11bc4948d050e9a)))))) (q (q (q (q (q (w 0x4e4159825105e2 0x6d440d842708f6 0x441c80111056 0x5f4261802880c3) (w 0x25f42d9824102d6 0xfec04f82d70716 0x173c1f0843f0246 0x128c39f836d00fa)) (q (w 0x199c47f88810d06 0x218c3f1806f0232 0x4e423d84a10c1a 0x20e421380b3153e) (w 0xe4c39040298002 0x217c422851f1742 0x1d7c030860d10c6 0x18e00088390fc6))) (q (q (w 0xa601480a702f1 0x1ae1bf81eb00dd 0x206c03080630052 0x1f8c3af885f036a) (w 0x441c80111056 0x6d44154029815e 0xa4031c81b0022 0xe7c1788a328053)) (q (w 0x4e42138613175e 0x441c802900e3 0x6a415384ce80e7 0xa3c165816b0a6e) (w 0x46448188c280f3 0x77c03c8845003a 0x2e6c14f8ce112ee 0xa4309847b0692)))) (q (q (q (w 0x26043af80011072 0x1cc40d87e304a2 0xf203cc0111056 0x22940d48845051e) (w 0x1e405d8a9f018e 0x11ec5cd829f109e 0x20ac00088390c26 0xa4039881b0022)) (q (w 0xa405181788053 0x1f8c12889810ebe 0x4441580731036 0x3240bb81e88053) (w 0xf601480011072 0x441c8613114d 0x472014c03d0052 0x1cfa01ec109010a))) (q (q (w 0x46405588ff0652 0x183444f8863014e 0x20e4213885f00c2 0x18610187e30002) (w 0x18a039c33303d9 0x2cc54f406180c2 0x44415802b00c2 0x403888388057)) (q (w 0x213a031c02b00c3 0xe9402b823300e6 0x4d4252873f08da 0x1c623d8613118e) (w 0x211201ec03d18b1 0x213c33a821d060e 0x94401482e104fe 0xb5c008882b0fc6))))) (q (q (q (q (w 0x111423d803c80f3 0x26043af813d00e2 0x206c3f182510052 0x20e4008882b00c6) (w 0x1e201ec02b0002 0x111406e803d0176 0x26043af813d00e2 0x94401580631036)) (q (w 0xa4008882b0fc6 0x2272015c0011072 0x1bc03e80d7002e 0x47c09184270942) (w 0x69c03580c90272 0xa409c847b05ce 0x206c01580011072 0x20ac0da881b015e))) (q (q (w 0x93c52a40178022 0xf64c081e31456 0x206a030c061002d 0x20ac1198061007a) (w 0x213c3af802b0022 0x11443b340298052 0x4fc3098427073e 0x2ec23d834c807b)) (q (w 0xda451585a10dc2 0x1cfc01e881b1302 0x20ac42783330052 0x1d7c15980011072) (w 0x23f4008802b002e 0x441c80170056 0xa423d80428053 0x441c802b002e)))) (q (q (q (w 0x5e160896a8003 0x21f4490894f0005 0x92c530812a8053 0xae2e486090296) (w 0x1d0c00c8a611029 0x1824159802b08c2 0x440098301006e 0x29842db402b8002)) (q (w 0x400886090056 0xac62b8bd28057 0x40088013006e 0x2984013402b825a) (w 0xac5308284807b 0x4c3048037007a 0x440e080010022 0xde00880128057))) (q (q (w 0x10e00480d510a1 0x211c01984ad0a41 0x6ec19983b510b6 0x35442d80190a5a) (w 0x6600080430022 0x1d8c23184650029 0xacc00c82350e86 0x17200ac0010012)) (q (w 0x4b400a40198852 0x5601580370f9e 0xadc42180230e79 0x10a4096885306de) (w 0xce19d8b8e8047 0xb0400f814f0046 0x54426886114be 0xdc3e7801104a2)))))))) (q (q (q (q (q (q (w 0x5600080090056 0x3cc37e84c10aed 0x1b242e285270a4a 0x165424b8017131a) (w 0x1642318465025a 0x1f6c3f2808b076a 0xdc00a87dd0fc2 0xac00080090f9e)) (q (w 0x28445558280802b 0x125c1ae883d0d9e 0xb040968b5d0b2a 0xed413c800910a2) (w 0x32405982888047 0x69c4f183c88087 0x118434282cd129e 0x2402187431532))) (q (q (w 0xd7401182b30666 0xac01b83b51222 0x10e000801504f2 0x3cc4a786fd008d) (w 0x119436386c90a4a 0x125c4c685130b8a 0x2ac400b8181003e 0xc0448882b30086)) (q (w 0xdc0118333076a 0x4b4000802b002a 0x181c0878bc4802f 0x3242d5825f04c2) (w 0x7c2308a8d05ce 0x5c426886114be 0x240088015006e 0x1d8200ac02b0002)))) (q (q (q (w 0x32ac3a740178076 0x1d8400b81150032 0xac00080150eba 0x200ac0110382) (w 0x5600a80179482 0x253c13d88170005 0x1b1c43e89210e46 0x52001c3b50d86)) (q (w 0x2bec1564019815e 0x7f402a854f0c4a 0x2fc03980bd0282 0xccc1808235030a) (w 0xdcc25e4023876a 0xd4428e80510af2 0x1a4436986f701ce 0x12b45e0807b02fa))) (q (q (w 0xce405c8333076a 0x542e4860917a6 0x94440e8009064a 0x44009801d06ba) (w 0xc28c402b8002 0xc4c18c87c705ba 0x193428e84ad13d6 0xed4304833901ce)) (q (w 0xc9400a802b0666 0xd743f388150012 0x44009801d103a 0xe406640038002) (w 0x182407382c70c9a 0xd7400181410b92 0x2074192880f102a 0x7400a80090032))))) (q (q (q (q (w 0xe00880010026 0x5400180af1031 0x29040088013003a 0x22641c440038002) (w 0x23940c74015942a 0x954478402b8532 0x19ec4418c191642 0x1a3418f869b0d26)) (q (w 0xccc232846305ba 0xa438d403784a2 0xdc2928ba10e2a 0x33a014c3b50602) (w 0xc7c34d868b0ce2 0xb7434682b50666 0xad42328463110a 0x8c1704037876a))) (q (q (w 0x6b4409402384a2 0xee3e38a2a8073 0x64000800901a1 0x4bc01440438006) (w 0x1f4c02c8301006e 0x2e82014c2b5004e 0x245c0b1871f0a4e 0x192415a889104de)) (q (w 0x1c9c188831705ba 0x5401483d505fa 0x640008301076a 0x4400981c10006) (w 0x57404840298086 0x1a3c12887c70242 0xc6418987d30d42 0xac4f5809b004e)))) (q (q (q (w 0x419983b5072e 0x54256851f0032 0xc0402180290006 0x9e00880130382) (w 0x5400c802306b9 0x4c02180030002 0x9c0018cab0022 0x206200ac0110382)) (q (w 0x5400c80031956 0x4441024003802e 0xb4a00ac1d31772 0x146c61983950ab6) (w 0x5cc524800a802f 0x109400cc39f05e2 0x9e23181048047 0xa600182c90001))) (q (q (w 0x214428d88d3002d 0xc30780091026 0x2b1c37540178002 0x119434789d110e2) (w 0x4c424830108c6 0x224294852b0022 0x19c4390815904a2 0x1f6c00b82b5111a)) (q (w 0x19cc4eb8029007a 0xc30780091026 0x2e5c1a340378002 0xad431c86c5006e) (w 0x204c33989d7002e 0x4001860f0012 0x74c00540178052 0x2e307851b0e26)))))) (q (q (q (w 0x211c019c2b50065 0x4c19987d90016 0x10cc307803d0022 0x401480170852) (w 0x119410840378006 0x2bc3a4404388c6 0x1b8439d8043003e 0x15ac15a86390d26)) (q (w 0xb419983010006 0x1f92021c0110026 0xdc01680430016 0x440098429007a) (w 0xa400080030c1e 0x22dc003400b802e 0x1e00080031866 0x118400380330a59))) (q (q (w 0xd7400b80290666 0x4400980010016 0x545cb874e800f 0x46429640158c1e) (w 0x1e2c33386c3002a 0x5c005835d000e 0x4c00180010052 0x4e401140078022)) (w 0x70400080030c36 0x5c011000e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031669),(1,1966133),(3,6510247989),(4,2040039),(5,14294876213),(6,136904230830167),(7,76473007717344430653481012),(8,1761333),(9,1753174),(12,9445818456959042101408),(14,8322211925),(15,4612122919274128392221),(18,118757994446981),(19,4612122917624860868640),(21,4169450606049742217295),(22,3800484190578979282985),(23,16912449588),(26,170158797699029966205144363584085859598365),(28,69521056610340513069703255),(29,119989688017891031012270084),(31,15033172055),(32,70124560519167615516966952),(37,8486502186286723874976),(38,132506655170695),(39,69521425955105634350448785),(45,116008275812489),(47,9195020328),(50,9195003944),(51,9731907624),(52,648593671881523241),(54,594278926893937963927377862696),(57,31133049948863736691630088),(58,4612122914325856223264),(59,1035951623850614974),(65,1052348176231371143501888954385),(67,8855477608954795319428),(70,9150670553967906594855),(73,9445768917363275268311),(74,7010614031154278482062),(75,508960089911623709),(77,4612172460519565484112),(80,12544443568242972860494),(82,1204276),(84,9335083949869669654580),(86,8993669172),(88,1089588),(90,1744948),(91,126458535805143),(96,1237124),(97,9194340392),(98,16711868563),(111,9150233647632265945148),(112,122112945239815046927032358),(114,596749668373782659737821872273),(118,1085494519158644788),(120,1139543212849553460),(131,4612140935321771155488),(134,56498193676570585819562195255013220370),(139,4612235513112969232444),(149,1008927826794635420),(153,136905372770529),(163,76171219002316789793849501),(166,1139543212245573684),(173,8892393618947298459688),(175,70126183859667699789512744),(176,10773132750418941878276),(178,1085494519159070926),(179,77380513806356338425209040),(182,125905154768936),(183,1085491219885859020),(184,436895898468384797),(186,65289926922153753148399701),(192,436899197473046560),(197,1067480666646577192),(198,1044931881580167208),(201,96218475716648),(205,127004801294376),(206,10920981455022487576612),(207,3992279859613663092870163568574236057160695874),(208,1286196),(209,819750800901324841),(210,563012082606973010),(214,563012082606989397),(218,5839167541),(220,262473513798528463865146286084),(222,4103772719502171329529722789081453381609062429),(223,792724804889280552),(224,15034138720),(226,1044926384022028328),(227,1044931881714384936),(228,454916894382882833),(234,9445768915713873600702),(238,14497276102),(239,12483674284),(242,139104395911220),(252,1612350795918499919),(265,59485488392382837678799481556271841326),(268,12819341489),(270,8892371100948827127849),(271,8560320691076750147636),(273,9798992004),(274,80274080784516),(276,122113314174696520581120029),(277,14430126278),(283,1022615852003678195098229137463),(286,132503030849576),(291,132503030603816),(292,15436669071),(293,9445859002551438655694),(301,186933620391988),(302,12550823988),(306,41875570499936847467170453712248668201),(307,3800452665383601012774),(309,972865490509774888),(313,12685041716),(314,932349587208978577),(315,103366039732276),(320,136904835899432),(321,8892371100950235349032),(325,1040457422231470120),(327,132506789388328),(329,128108608659496),(334,549711270947254737214635131022),(335,132506655137832),(336,132506789404712),(340,1080992019110461481),(341,139100906020916),(343,208915598368797),(344,136905372737576),(348,67102393472018342376251524),(350,4612194980717195272240),(351,4612172463818771439676),(353,1711436585461194781),(356,16712081448),(359,1499188),(360,139100905914420),(362,124807187562548),(366,119687567288493311217205314),(369,1085494518890553384),(374,132506252402833),(375,132503634845736),(382,463918596079878212),(386,224307217989731),(397,14227914836),(398,326708957392171258889111785486684678275127),(412,140754200338472),(417,72544035183610346317979670),(428,136905372737751),(429,136905372770519),(430,136903425425462),(431,1121528263913152553),(432,136904567349288),(437,124830815247103063887372329),(443,421967749342211455522458759613479662010372),(445,124825649622825273462874167),(448,8523395679932774531204),(449,14362132566),(452,202326246514785),(454,12987985061900917964832),(459,563012082741321813),(460,1126017567943016582),(462,9261337509272361509036),(488,139104932700348),(493,7707625166437311091212177925062700),(502,186922815889476),(514,15101255827),(537,136905372770520),(541,1004420378876600466),(545,9445872500154771898583),(564,32040039506532928642973762),(566,132506655138011),(588,1044961022799675556),(590,7708187255893969360899243682316317),(593,1441220607818833937),(596,77380587016797653790228512),(601,15436906723),(651,1441214007326769193),(662,138552828133500),(664,1648379043718479918),(675,421967748591700400767235875257951832915972),(683,563003285104361501),(701,12581143367518601535526),(707,3800421130838347161622),(714,563012082607071261),(722,1896082519909613618),(735,37783101264013168780673065),(742,13208332683068834242601),(783,1751958533056086060),(786,1823994134176776196),(791,1035932929870848134),(802,3547421),(813,3547433),(818,1842030525603495980),(829,3547447),(837,3547457),(839,14942340130748496445506),(843,3481929),(848,14610298737421724516418),(861,3514711),(875,3449189),(876,3481957),(893,23623114769),(894,3481969),(915,4169428084752600719442),(925,1477236209624916038),(947,9445818456959444779153),(967,1121528813736173784),(970,563017030140674077),(995,14647106643980540108804),(999,1491011),(1023,1603340847884836949),(1029,68727060406304),(1043,22817710085),(1068,208915598884893),(1074,1540287703718486098),(1079,954848891298807869),(1088,3383607),(1089,3416445),(1090,4612194978516762591264),(1096,22817726549),(1097,14497276114),(1117,3416405),(1120,3514721),(1133,5637570588),(1135,1860020734655873062),(1138,3023207),(1140,16643686452),(1141,1008885487810977801),(1143,131948912214068),(1147,228704928792608),(1148,16712081623),(1156,139104932995287),(1163,3514709),(1165,16980582632),(1166,13208377720165357772847),(1168,3383655),(1171,118780872923779590154469442),(1172,140752589619408),(1174,116558367064148),(1179,1085494519158980814),(1187,140754267414718),(1188,18740564029510922006691848),(1191,3449161),(1201,3449129),(1202,16712007905),(1205,4612235510913610252320),(1222,4612172460518827065376),(1238,3514697),(1239,4612172462718186045500),(1243,186923755413586),(1250,27985092676),(1261,1878069769795043388),(1263,4169450602749797728288),(1294,16712007895),(1301,56630687997974),(1311,83020040822869),(1312,2040033),(1326,1035945576267300947),(1327,1080981565830127687),(1336,7674638256168252801159),(1346,1612345298226176038),(1356,1441214007192395808),(1360,1396163717401862163),(1361,137454927142975),(1364,13208332681418425950249),(1370,175934679687228),(1373,136353871487108),(1379,25502392379),(1388,16711950551),(1411,1589797059492626440),(1420,1603350193599430733),(1444,14496702599),(1445,1612350795918622799),(1446,202866405539872),(1447,4169459609949052469280),(1457,463926293265309781),(1460,16712081637),(1466,139104932995301),(1486,1153043562142892182),(1490,1153058959735447774),(1491,1761493),(1508,132506655170758),(1510,8265145769249046364316),(1513,16980582616),(1514,16980582615),(1516,9335137996365948010660),(1518,136905304703072),(1534,1153058409375604949),(1538,16712081624),(1549,1603336999258464292),(1560,139104932864215),(1566,999917878961578119),(1568,1117011465582215300),(1577,136903760986196),(1592,1477234009930588228),(1597,15237573608719084118071),(1599,32039855016569794759639046),(1602,132506655170726),(1610,463926292795531305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752600 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd7401684331021 0x4400980091026 0xc00082b10856 0x4400381c10016) (w 0x248434b819e8003 0x4a001c46308ca 0x60008011036a 0x2e92003c3c302dd)) (q (w 0x110c049400b82ce 0xef423b800a8023 0x1cea005c61302ca 0x6200ac2dd07fe) (w 0x5e30984270272 0x132200cc0010169 0x14742eb402385aa 0xe642e0839d0b22))) (q (q (w 0x13410e85550722 0x13cc07689371792 0x8cc03940298002 0xce1db802d80ae) (w 0x1664377892712d5 0x24841bd8aa90a62 0xccc0c082790f9e 0xf61998586806f)) (q (w 0x1540d88021069d 0x2b2010c6910ca2 0xaac018823d0082 0x2f640ad82d505a2) (w 0x4147816d0a66 0x88c032815e8063 0x63412380de8083 0xaec141804100be)))) (q (q (q (w 0x206c0d080a50ebe 0x641478031005e 0x682018c00102da 0x247410940438002) (w 0x16642e185c51242 0x263424b896b0d86 0x10c3af82bb025a 0xed4017828b109e)) (q (w 0x11e000801910be 0x64c028c0b10445 0x2942bc8227037e 0x3a02cc00102da) (w 0x181c255848308fa 0x88431784d70446 0x15bc0df817d0326 0x42e4816d044e))) (q (q (w 0xbdc2a58aa2801f 0xb4402c800f169e 0x1a2c2e480a5054a 0x1bf436189210d9e) (w 0x30c42784970d92 0x40d0875f025a 0x77c28e8058801f 0xfd418780a9099a)) (q (w 0x3c13b82d504ba 0x1bf436288bb0186 0x1d7c09684970d92 0x6440d816d0342) (w 0x1262007c001076a 0x11c00784b10526 0x1f3c00c87e310be 0x4009803102da))))) (q (q (q (q (w 0x8cc58386fa801f 0x167446f404780ae 0xaec3ca82f50d02 0xf940284059825a) (w 0x12c091822b00fa 0x121c065813704ea 0x10c3af805905ae 0x213c0c280470e7e)) (q (w 0x1f8c245802f04ca 0x12e0008019001e 0x20ac02580010299 0x146021875e8097) (w 0x217c1da802f0aae 0x2d340de405d8002 0x121c021875f025a 0xed44158857096a))) (q (q (w 0x1d7a030c5c90ba6 0x125c09680638342 0x17403086891182 0x1f8c42f8235076a) (w 0x3e000800f0096 0x405880a50141 0x1b1444180288097 0x7401986fb109e)) (q (w 0xff400c881b0fc6 0xdc35483ec8053 0x2fc05e846518fe 0x74013803d04ce) (w 0x85c1ab80e48067 0x321449b804d0346 0x213a01bc00101da 0x16416d80370066)))) (q (q (q (w 0x10c3af812d0576 0x234014873f026e 0x1f8c00e856b0062 0xff400c881b10ae) (w 0xeac01a4029801e 0x1642ab880b05b6 0x62c0114031825a 0x40b6818d03ea)) (q (w 0xc4401d82dc8047 0x213c17e8727062e 0xf543e7828b076a 0x217c40d88570fc6) (w 0xd201bc0010032 0x9c1d5803102fe 0xaec2ab880b110a 0x31fa013c235025a))) (q (q (w 0x11942318053017a 0x1c9c039803d05fa 0x18a018c3b507aa 0xa442f8037004e) (w 0x206c42b87e3003a 0x400787cf0032 0x9e00e8012801f 0xbc00c8b751031)) (q (w 0x2f5401740298002 0xa401ac01d0026 0xca014c001001e 0x4b415d805905b6) (w 0xde5b4800e8067 0x7e0368461003d 0x85c0d0824d0eba 0x3040c68023038a)))))) (q (q (q (q (q (w 0x297c020800500be 0xa041b080a50026 0x2134014848b02da 0x401b800f0012) (w 0x10c019875c8077 0x13a026c18510a6 0x16416b80cb090e 0x4c21180430eba)) (q (w 0x614023873d009a 0x1f8440c884d0076 0x2400c8029006e 0x8d42544029801e) (w 0xde1da86090672 0xbc01b812d11b5 0x7c3a740378002 0x71410b81a1049a))) (q (q (w 0xccc496818d0046 0x104009800500be 0x5b41408361014a 0xc6c2b580090916) (w 0x640078029006e 0xdc1da85bf0002 0x16000800f0052 0x7e0008019043d)) (q (w 0x40028035001d 0xa941da8074806b 0x3c0b68281003e 0x169201bc0010052) (w 0x9641ec819d060a 0xb6c08681b90cca 0xbe44138ac70baa 0x196c45d88831532)))) (q (q (q (w 0x1b14363850d0d16 0xed424b89df0d9e 0xdc000880b046a 0x1401484b5006a) (w 0x5b4140801e806b 0x2540ef401f8002 0x86410b80450092 0x17c0c68023038a)) (q (w 0xa0400f80a50082 0x3c093800902da 0x30f4034401f8002 0x224c074802500b6) (w 0x108c06280cb090e 0x1d640184023824e 0x8c00980430eae 0x3c004801f046a))) (q (q (w 0x1401a812d0052 0x12c0fc83ee800b 0x153445d804a803f 0x1f4c24b8b4f0d8a) (w 0x1f6c1da80190fba 0x3c1b082350012 0xd8401180050052 0x149c1ed4023801e)) (q (w 0x2d3c4ef88830a9e 0xdc24b82350d8a 0x118c23287dd0f9e 0xbf418883d50e4e) (w 0x4c00e80090fb6 0xa41da800f0046 0x3e00280190fa6 0x3c09680430e91))))) (q (q (q (q (w 0x239426b4005800a 0x3e28785110712 0x206440781331035 0x9da011c0050032) (w 0x405240258002 0xd600080b08053 0x9ca01bc00102c1 0x412e403b8002)) (q (w 0x11e00088da808b 0x23ba024c00111d1 0x4167404b8002 0x13e00082d0809b) (w 0x792029c00104b5 0x401740598002 0x16e000816c805f 0x3c202ec0010515))) (q (q (w 0x108400840018002 0x242426888390c32 0x14011801d0026 0x30c442f4011805e) (w 0x1400888371052 0x46011801d005e 0x1860e083611071 0xa6c0308613128d)) (q (w 0xbbc0228025052a 0xa4020805f031a 0xa3c02d84d1000a 0x7041ad8838804b) (w 0xaec4a44041800a 0xb5c119812900ae 0x51c0ea873f0ebe 0x108430982ed08e6)))) (q (q (q (w 0x174c268801906b2 0xb439f4045830a 0x11ec4948767074a 0x2242016c78f0c26) (w 0x15e19981850af6 0x15c11b86a900a5 0xb421583330c26 0x104022801307aa)) (q (w 0x460118011004a 0x217a011c28112c9 0x46002801117ba 0x1441880091071) (w 0x13cc00540258022 0x940998011109e 0x9600c805c8017 0x2c426800910bd))) (q (q (w 0x4cc3f1400b8022 0x1400587d70fc2 0x4e4124829c8017 0x2dc0ee80770196) (w 0x46202842108e6 0x1441c8043004a 0x22ec00f402d9056 0x7e34086831242)) (q (w 0x6fc0be857b00a5 0x892020c2f3044e 0xb5c51f8123006a 0x128c39f80670082) (w 0xaec23d8139003e 0x213c19980430ebe 0x16c0058029004a 0x215c41c801d07aa))))))) (q (q (q (q (q (q (w 0x64002881b005a 0xd8401181c0803f 0x4200fc01f000a 0x1441c84d10086) (w 0x213c01a80868047 0x15ac21084730046 0x20ac00288390016 0x253c4b180828047)) (q (w 0x151a012c6850d0e 0xabc16183170b3a 0x220c4ed8aa110b2 0x145c34086831102) (w 0x128a016c01d0576 0x30415c4025804a 0x9439f80350052 0x11ec09c802d05ae))) (q (q (w 0x7442b80430ebe 0x143e788390046 0x6440d801f0016 0x6cc5a488ea8047) (w 0xdac01a86510446 0x224c19685a9046a 0x614062842303ba 0x2c01180091062)) (q (w 0x2b640028487003e 0x29040e0400b8046 0x2e0058023000a 0x2c3eb8a410fc5) (w 0x166c42c4005800a 0x2e45d888307de 0x722002c04d0009 0xe94538401f825a)))) (q (q (q (w 0xa401a81710446 0x8e1238067026e 0x9601a80290445 0xb600482a91439) (w 0x9aa020c0051089 0x108409c80cb0052 0x14e55d8380808b 0xde30f8647006d)) (q (w 0x25a02bc3e90091 0x1d7c42f805b862a 0x11402180591072 0xbc02b881b004e) (w 0x8c3af40578082 0x1b1437d873f0086 0xe5c18a885f138a 0x10402b80191036))) (q (q (w 0x11602288388047 0xda011c82b0046 0x1ffc0c4801b0a56 0x1b64542834f1836) (w 0x1abc4908c7b0d2e 0xf5418a83eb0d52 0x12b419980191036 0x215c011804100ae)) (q (w 0x20aa00dc04d0fc6 0x66c0124023974e 0x1cfc0338247038e 0xc544ed86c50df6) (w 0x1d7c15d80230636 0x20e400088630086 0x211415082e30aaa 0x14415801b109e))))) (q (q (q (q (w 0x10c0b8875e8003 0xed4011831b062a 0x400d885f108a 0x64158045000a) (w 0x19c09b80351881 0x22ec36286fb0e7e 0xff4422842d136e 0x6418d83d50916)) (q (w 0x8e00280010036 0x20e400d829f109d 0x6b442f40238046 0x8c00083fd004e) (w 0x6c00c831b108a 0xaec15f4001800a 0x124c21a84688037 0x230407f8b4b1632))) (q (q (w 0x1c7c32289210dae 0x177c39087150e36 0x21bc1da84ad0a3e 0x204c40788151022) (w 0x49c021804b008e 0x314135802f0032 0x240098c5317aa 0x452082c90f9e)) (q (w 0x2f341254023800a 0x17242f583d10256 0x10ec5ce40258c12 0x9401d804f0b66) (w 0x2f4c304802901c6 0x1d3c2ca852d0b92 0x6440c88110086 0x12cc01183fd001a)))) (q (q (q (w 0x452082c90012 0x2c47b4023800a 0x210c4178755076a 0x4dc39e400b800a) (w 0x45ee875d003e 0x5d400d8752803f 0x2c211801f0a3e 0x2f5401781270086)) (q (w 0x41648a410026 0x21340ba88308037 0x49c021800b0036 0x108c062802f04d6) (w 0xb24004801317aa 0x2e01180011482 0x20fc3ec831d1079 0x6e00283d50f9e))) (q (q (w 0x1aa4357800316c5 0x6b44db884d14be 0x3400e83d50036 0x24011800b07fa) (w 0x452082c90f9e 0x6401a892c8007 0x32c001400b8006 0x141a18842801b)) (q (w 0x6b4515883c8037 0x3400980270036 0x2400180bb0016 0x13400280010592) (w 0x5541bb827c8003 0x38443281af0b46 0x843e38625002a 0x19ec32d89ad0d76)))))) (q (q (q (q (q (w 0x2fc37386e51242 0xf42e68333017a 0x205440d8c0518a6 0xc6c0c288110fce) (w 0x203c1ae80050002 0x217a001c0191036 0x14001881906be 0x290440d40038002)) (q (w 0x3600180170017 0x2430882a917f9 0x217c00ac001000a 0xe001800d1032) (w 0x1f1c04d802b0d41 0xf428f82bd00aa 0x246c629881d00e6 0x1f9c40a82350b7a))) (q (q (w 0xed4408831b095a 0x206c00482a9101e 0x4001856b0032 0x6440d835d000a) (w 0x15ac00a800a801b 0xe024800d0006 0x1a3c2e183d7022d 0x1a4c3628229071a)) (q (w 0xaec08389db0d06 0x1d7c096805910c6 0x1f8c40288570086 0x40018845062a) (w 0x16c3af400b800a 0x2114005885f0086 0x20e400280031056 0xc24e801c8017)))) (q (q (q (w 0x1c7c6388051001b 0x245c34586970d8a 0xfb435986af1176 0x211440283150016) (w 0x13400280031072 0x4401a80528017 0x10c00584730842 0x164c55a86008023)) (q (w 0x11b42aa8613000e 0x1474427885f0d06 0x32540d289db0b82 0x1d7c15d8117135e) (w 0x20ac01383d50086 0x2c42283150022 0x1e00280010006 0xb4003400b91f2))) (q (q (w 0x2e00280010016 0x20fc02180330ea9 0x2c0138013030a 0x325400280030002) (w 0x15ac00580130382 0x1d5a008c0010006 0x1c7c638800d0086 0x245c34586970d8a)) (q (w 0x26dc35986af1176 0xe0c41e8a5d062a 0x9e43e780111062 0xc003800b0012) (w 0x1f62006c0050032 0x4664a8005009a 0xc006800b0026 0x1343ed40158002))))) (q (q (w 0x1c004800d002a 0x210c11a8030801b 0xc0008185001e 0x40018c95000a) (w 0x2c009803f0022 0x60008003001a 0xe0c41e80391099 0x9c004800d0002)) (w 0x1400c80070016 0x290400340018006 0x2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h46 h52 h58 h59 h64 h74 h76 h79 h92 h100 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4095,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1110 85),(R (R Z2191 u44 44) u59 59),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z335 79),(R (R Z1365 u28 28) u59 59),(R u127 (R u79 Z2424 79) 127),Z3614⟩,⟨(R Z695 u46 46),(R u37 (R u1 Z1672 1) 37),Z2686,Z3831⟩,⟨Z943,(R u101 Z1937 101),Z2890,Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4125,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),(R u76 Z2256 76),Z3321⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),Z2483,Z3665⟩,⟨(R u79 Z774 79),Z1755,Z2765,Z3879⟩,⟨Z982,(R u101 Z1999 101),(R u57 Z2927 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4143,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,Z2356,Z3454⟩,⟨(R u79 (R u76 Z539 76) 79),Z1519,(R (R Z2567 u52 52) u58 58),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,Z2797,Z3916⟩,⟨(R Z1037 u92 92),Z2047,Z3105,Z4042⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4163,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1277 121),Z2382,Z3522⟩,⟨(R u76 Z600 76),(R u127 (R u79 Z1595 79) 127),Z2627,Z3786⟩,⟨Z904,(R u101 Z1895 101),(R u127 Z2849 127),Z3959⟩,⟨Z1076,(R u121 Z2096 121),Z3194,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1130 21),(R Z2196 u59 59),(R u127 Z3291 127)⟩,⟨Z353,(R (R Z1391 u92 92) u123 123),(R u127 (R u79 Z2428 79) 127),Z3618⟩,⟨(R u74 Z704 74),(R u101 (R u65 Z1698 65) 101),(R Z2697 u100 100),Z3837⟩,⟨Z954,Z1958,Z2900,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1187 32),(R u76 Z2265 76),Z3328⟩,⟨(R u74 Z495 74),(R u32 Z1503 32),Z2487,Z3707⟩,⟨(R u32 Z791 32),(R Z1761 u100 100),Z2770,Z3899⟩,⟨Z988,(R u36 Z2017 36),(R u121 Z2940 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1229 u96 96),Z2365,Z3491⟩,⟨(R u79 (R u76 Z544 76) 79),Z1544,(R Z2589 u122 122),Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1822 36),Z2803,Z3945⟩,⟨(R Z1041 u92 92),Z2057,(R u127 (R u121 Z3132 121) 127),Z4046⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1310 u28 28) u58 58),(R (R Z2408 u15 15) u63 63),Z3564⟩,⟨(R (R u76 Z616 76) u92 92),(R u127 (R u79 Z1599 79) 127),(R Z2641 u123 123),Z3810⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2855,Z3984⟩,⟨(R u21 Z1080 21),Z2117,(R Z3206 u122 122),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),(R Z2217 u123 123),(R u127 Z3296 127)⟩,⟨Z401,(R u21 Z1461 21),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3652⟩,⟨(R u79 Z760 79),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),Z3868⟩,⟨Z967,(R u101 Z1985 101),Z2908,(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4134,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u32 Z1197 32),(R u37 Z2287 37),Z3337⟩,⟨(R u76 (R u74 Z499 74) 76),(R u32 Z1511 32),(R u121 Z2516 121),Z3713⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1771 36),Z2778,Z3905⟩,⟨(R (R Z1013 u28 28) u52 52),Z2025,(R u121 Z2944 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u57 Z1239 57),Z2370,Z3508⟩,⟨(R u76 Z548 76),(R Z1549 u96 96),Z2594,Z3774⟩,⟨Z883,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2830 u63 63),Z3951⟩,⟨(R u85 Z1062 85),(R Z2063 u100 100),(R u127 (R u121 Z3144 121) 127),Z4052⟩⟩,⟨⟨Z285,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2413,Z3570⟩,⟨(R u79 Z647 79),(R u32 (R Z1627 u28 28) 32),(R Z2646 u123 123),Z3821⟩,⟨Z927,(R u37 Z1909 37),(R (R Z2880 u52 52) u64 64),Z3992⟩,⟨(R u21 Z1086 21),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u127 Z3239 127),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4120,Z35,Z35⟩,(R u85 Z1157 85),(R Z2222 u123 123),Z3304⟩,⟨Z405,(R u85 Z1481 85),Z2462,Z3658⟩,⟨(R u79 Z770 79),(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101),Z3875⟩,⟨Z971,(R u101 Z1995 101),(R u57 Z2923 57),Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4138 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3353⟩,⟨(R u74 Z510 74),(R u32 Z1515 32),Z2560,Z3721⟩,⟨(R u79 (R u76 Z810 76) 79),Z1782,Z2793,Z3910⟩,⟨Z1022,(R u36 Z2030 36),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4037⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4157 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1251 57),Z2375,Z3514⟩,⟨(R u79 Z556 79),(R u32 Z1554 32),(R (R Z2618 u52 52) u59 59),Z3780⟩,⟨Z898,(R u101 Z1890 101),Z2839,Z3955⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),(R (R Z3180 u58 58) u64 64),Z4057⟩⟩,⟨⟨Z289,Z1341,(R u79 Z2417 79),Z3578⟩,⟨(R u79 Z660 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2678,Z3827⟩,⟨Z932,(R u101 Z1933 101),(R (R Z2885 u52 52) u64 64),Z3998⟩,⟨(R u85 Z1106 85),(R u74 Z2158 74),(R u127 Z3247 127),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4096,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R (R Z2193 u44 44) u59 59),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u79 Z343 79),Z1378,(R u127 Z2425 127),Z3615⟩,⟨(R (R Z697 u10 10) u46 46),(R u37 (R u1 Z1677 1) 37),Z2688,Z3832⟩,⟨Z944,(R u101 Z1938 101),Z2893,Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4126,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),(R u76 Z2259 76),Z3322⟩,⟨(R u76 (R u74 Z486 74) 76),Z1496,Z2484,Z3666⟩,⟨(R u79 Z775 79),Z1757,Z2766,Z3881⟩,⟨Z983,(R u101 Z2000 101),(R u57 Z2928 57),Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1221,Z2358,Z3456⟩,⟨(R u76 Z541 76),Z1520,Z2570,Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1812 u100 100),Z2798,Z3942⟩,⟨Z1038,Z2051,(R u57 Z3111 57),Z4043⟩⟩,⟨⟨⟨Z179,(R Z4165 u60 60),Z179,Z179⟩,Z1282,Z2383,Z3524⟩,⟨(R u76 (R u74 Z604 74) 76),(R u79 Z1596 79),Z2630,Z3789⟩,⟨Z906,(R u101 Z1896 101),(R u127 Z2850 127),Z3981⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),Z3198,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),Z2200,(R u127 Z3292 127)⟩,⟨Z378,(R (R Z1392 u92 92) u123 123),Z2435,Z3619⟩,⟨(R u74 Z709 74),(R u101 (R u65 Z1703 65) 101),(R Z2698 u100 100),Z3854⟩,⟨Z956,(R u37 Z1960 37),Z2903,Z4008⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1191 32),(R u76 Z2268 76),Z3331⟩,⟨(R u76 (R u74 Z496 74) 76),(R u32 Z1504 32),Z2488,Z3708⟩,⟨Z792,(R Z1762 u100 100),Z2771,Z3900⟩,⟨Z989,Z2019,(R u121 Z2941 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1230 u96 96),Z2366,Z3495⟩,⟨(R u79 (R u76 Z545 76) 79),Z1545,(R Z2591 u122 122),Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2806,Z3947⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2058 u100 100),(R u121 Z3137 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z247,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2409,Z3566⟩,⟨Z618,(R u32 Z1608 32),(R Z2642 u123 123),Z3816⟩,⟨Z922,Z1905,Z2859,Z3985⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3207 u122 122),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1143 21),(R Z2219 u123 123),(R u127 Z3298 127)⟩,⟨Z402,(R u21 Z1467 21),(R (R Z2459 u46 46) u64 64),Z3653⟩,⟨(R u79 Z761 79),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3871⟩,⟨Z968,(R u101 Z1986 101),Z2909,(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1199 32),(R u37 Z2290 37),Z3339⟩,⟨(R u76 (R u74 Z500 74) 76),(R u32 Z1512 32),Z2537,Z3715⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),Z2790,Z3907⟩,⟨(R (R Z1014 u28 28) u52 52),Z2026,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4032⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4154,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1242 57),Z2371,Z3509⟩,⟨(R u79 Z551 79),(R Z1550 u96 96),Z2613,Z3775⟩,⟨Z894,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2832 u63 63),Z3952⟩,⟨(R u85 Z1064 85),Z2064,Z3158,Z4054⟩⟩,⟨⟨Z286,(R u74 Z1320 74),(R u127 Z2414 127),Z3572⟩,⟨(R u79 Z648 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2674,Z3823⟩,⟨Z928,(R u37 Z1911 37),(R (R Z2881 u52 52) u64 64),Z3995⟩,⟨(R u85 Z1103 85),(R (R (R Z2142 u10 10) u46 46) u58 58),(R u127 Z3241 127),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4121 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2252,Z3307⟩,⟨(R u74 (R u65 Z434 65) 74),(R u85 Z1482 85),Z2467,Z3660⟩,⟨(R u79 Z771 79),Z1729,(R u101 (R u85 Z2746 85) 101),Z3876⟩,⟨Z972,(R u101 Z1996 101),(R u57 Z2924 57),Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1214,(R u101 Z2313 101),Z3397⟩,⟨Z512,(R u32 Z1516 32),(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨(R u76 Z814 76),Z1785,Z2794,Z3913⟩,⟨Z1025,Z2031,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4039⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4158,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1265 121),Z2377,Z3515⟩,⟨(R u79 Z557 79),(R u32 Z1558 32),(R (R Z2619 u52 52) u59 59),Z3782⟩,⟨Z899,(R u101 Z1891 101),(R u127 Z2840 127),Z3956⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4058⟩⟩,⟨⟨(R Z298 u69 69),Z1358,(R u127 (R u79 Z2418 79) 127),Z3579⟩,⟨(R Z669 u69 69),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2680,Z3828⟩,⟨Z934,(R u101 Z1934 101),Z2886,Z3999⟩,⟨(R u85 Z1107 85),(R Z2164 u122 122),(R u127 Z3251 127),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4097 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R (R Z2194 u44 44) u59 59),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u79 Z344 79),(R (R Z1389 u92 92) u123 123),(R u79 Z2426 79),Z3616⟩,⟨(R u74 Z698 74),(R u37 (R u1 Z1678 1) 37),Z2691,Z3833⟩,⟨Z945,(R u101 Z1939 101),Z2894,Z4004⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4127,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1171 85),Z2261,Z3325⟩,⟨(R u76 (R u74 Z488 74) 76),Z1500,Z2485,Z3668⟩,⟨(R u79 Z776 79),Z1758,Z2767,Z3896⟩,⟨Z984,Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4145 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,Z2359,Z3458⟩,⟨(R u76 Z542 76),Z1533,Z2580,Z3759⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),Z2799,Z3943⟩,⟨(R Z1039 u92 92),Z2052,(R u57 Z3112 57),Z4044⟩⟩,⟨⟨(R u76 Z181 76),Z1288,Z2387,Z3525⟩,⟨(R u76 (R u74 Z606 74) 76),(R u127 Z1597 127),Z2636,Z3791⟩,⟨Z908,(R u101 Z1898 101),Z2851,Z3982⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),Z3199,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2205,(R u127 Z3293 127)⟩,⟨Z379,(R Z1393 u123 123),Z2444,Z3620⟩,⟨(R u74 Z716 74),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3861⟩,⟨Z957,(R u37 Z1969 37),Z2906,Z4009⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1193 32),(R Z2270 u100 100),Z3333⟩,⟨(R u76 (R u74 Z497 74) 76),Z1507,(R u57 Z2490 57),Z3710⟩,⟨(R u32 Z793 32),Z1765,Z2776,Z3901⟩,⟨Z992,(R u36 Z2022 36),(R u121 Z2942 121),Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1232 u96 96),Z2367,Z3496⟩,⟨(R u76 Z546 76),Z1546,(R Z2592 u122 122),Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1841 36) u52 52),Z2812,Z3948⟩,⟨(R u85 Z1060 85),(R Z2060 u100 100),(R u121 Z3138 121),Z4048⟩⟩,⟨⟨Z264,(R (R (R Z1312 u10 10) u28 28) u58 58),(R u127 Z2411 127),Z3568⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1609 32),(R Z2644 u123 123),Z3817⟩,⟨Z924,(R u37 Z1906 37),Z2862,Z3986⟩,⟨(R u21 Z1083 21),(R (R (R Z2139 u10 10) u44 44) u46 46),(R Z3209 u122 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R Z2220 u123 123),Z3301⟩,⟨Z403,(R u85 Z1475 85),(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨(R u79 Z767 79),(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101),Z3873⟩,⟨Z969,(R u101 Z1987 101),Z2910,Z4013⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R u32 Z1200 32),(R u37 Z2291 37),Z3341⟩,⟨(R u76 (R u74 Z501 74) 76),(R u32 Z1513 32),Z2541,Z3716⟩,⟨(R u79 Z807 79),(R u36 Z1774 36),Z2791,Z3908⟩,⟨(R (R Z1015 u28 28) u52 52),(R u36 Z2028 36),Z3095,Z4034⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4155,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u57 Z1245 57),Z2372,Z3510⟩,⟨Z554,(R Z1552 u96 96),(R (R Z2615 u52 52) u59 59),Z3776⟩,⟨Z896,(R u37 (R Z1888 u5 5) 37),(R u127 Z2837 127),Z3953⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),Z3167,Z4055⟩⟩,⟨⟨Z287,(R u74 Z1331 74),(R u79 Z2415 79),Z3574⟩,⟨(R u79 Z656 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2675,Z3825⟩,⟨Z929,(R u37 Z1915 37),(R Z2883 u64 64),Z3996⟩,⟨(R u85 Z1104 85),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),(R u127 Z3245 127),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4122,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),(R u76 Z2253 76),(R Z3316 u96 96)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u85 Z1487 85),Z2477,Z3661⟩,⟨(R u79 Z772 79),Z1732,Z2753,Z3877⟩,⟨Z980,(R u101 Z1997 101),(R u57 Z2925 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1215,(R u101 Z2320 101),Z3446⟩,⟨Z528,Z1517,(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨(R u76 Z816 76),Z1808,Z2795,Z3914⟩,⟨Z1034,Z2045,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4040⟩⟩,⟨⟨⟨Z173,Z4159,Z173,Z173⟩,(R u121 Z1268 121),Z2379,Z3517⟩,⟨Z558,(R (R Z1579 u15 15) u63 63),(R Z2620 u59 59),Z3783⟩,⟨Z901,(R u101 Z1892 101),(R u127 Z2841 127),Z3957⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),(R (R Z3183 u46 46) u58 58),Z4059⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1363 u28 28) u59 59),(R u127 Z2420 127),Z3610⟩,⟨Z671,Z1659,Z2682,Z3829⟩,⟨Z936,(R u101 Z1935 101),Z2887,Z4000⟩,⟨(R u85 Z1108 85),Z2170,(R u127 Z3252 127),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4098 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R (R Z2195 u44 44) u59 59),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R Z349 u69 69),(R (R Z1390 u92 92) u123 123),(R u127 (R u79 Z2427 79) 127),Z3617⟩,⟨(R u74 Z702 74),(R u101 (R u65 Z1692 65) 101),(R Z2696 u100 100),Z3835⟩,⟨Z946,(R u101 Z1941 101),Z2896,Z4006⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R u76 Z2262 76),Z3327⟩,⟨(R u76 (R u74 Z489 74) 76),(R u32 Z1501 32),Z2486,Z3670⟩,⟨Z777,(R Z1760 u100 100),Z2768,Z3898⟩,⟨Z985,(R u36 Z2016 36),(R u121 Z2939 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1227,Z2361,Z3488⟩,⟨(R u79 (R u76 Z543 76) 79),Z1536,(R Z2588 u122 122),Z3760⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),Z2802,Z3944⟩,⟨(R Z1040 u92 92),Z2053,(R Z3129 u63 63),Z4045⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1309 u10 10) u28 28),(R (R Z2406 u15 15) u63 63),Z3563⟩,⟨(R u76 Z609 76),(R u127 (R u79 Z1598 79) 127),Z2639,Z3792⟩,⟨Z920,(R u101 Z1901 101),(R u127 Z2852 127),Z3983⟩,⟨(R u21 Z1079 21),Z2112,(R Z3205 u122 122),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1140 21),Z2214,(R u127 Z3295 127)⟩,⟨Z400,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3635⟩,⟨Z717,Z1712,(R u37 (R u21 Z2716 21) 37),Z3866⟩,⟨Z959,(R u37 Z1972 37),Z2907,Z4010⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4133,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u32 Z1196 32),Z2276,Z3335⟩,⟨(R u76 (R u74 Z498 74) 76),Z1510,Z2511,Z3712⟩,⟨(R u32 Z797 32),(R u36 Z1770 36),Z2777,Z3904⟩,⟨(R (R Z1011 u28 28) u52 52),(R u36 Z2023 36),(R u121 Z2943 121),Z4030⟩⟩,⟨⟨⟨Z139,(R Z4151 u60 60),Z139,Z139⟩,Z1235,Z2369,Z3501⟩,⟨(R u76 Z547 76),(R Z1547 u96 96),(R Z2593 u122 122),Z3764⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2813,Z3950⟩,⟨(R u85 Z1061 85),(R Z2062 u100 100),(R u127 (R u121 Z3143 121) 127),Z4051⟩⟩,⟨⟨Z284,(R (R Z1313 u10 10) u58 58),(R u79 Z2412 79),Z3569⟩,⟨(R u79 Z645 79),(R u32 Z1620 32),(R Z2645 u123 123),Z3820⟩,⟨Z925,(R u37 Z1908 37),Z2863,Z3991⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),(R Z3210 u122 122),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R Z2221 u123 123),Z3302⟩,⟨Z404,(R u85 Z1478 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3656⟩,⟨(R u79 Z769 79),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z3874⟩,⟨Z970,(R u101 Z1988 101),Z2911,Z4014⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1201,(R u37 Z2296 37),Z3352⟩,⟨(R u74 Z504 74),(R u32 Z1514 32),Z2547,Z3718⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z1775 36),Z2792,Z3909⟩,⟨Z1016,(R u36 Z2029 36),(R (R Z3099 u122 122) u123 123),Z4036⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4156 u60 60),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1248 57),Z2374,Z3512⟩,⟨(R u79 Z555 79),Z1553,(R (R Z2616 u52 52) u59 59),Z3778⟩,⟨Z897,(R u101 Z1889 101),Z2838,Z3954⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4056⟩⟩,⟨⟨Z288,(R (R Z1336 u92 92) u122 122),(R u127 Z2416 127),Z3577⟩,⟨(R u79 Z657 79),(R (R u32 Z1630 32) u64 64),Z2677,Z3826⟩,⟨Z930,(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3997⟩,⟨(R u85 Z1105 85),(R u74 Z2152 74),(R u127 Z3246 127),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1167 85),Z2255,Z3319⟩,⟨(R u65 Z449 65),(R u85 Z1488 85),Z2482,Z3663⟩,⟨(R u79 Z773 79),Z1737,Z2764,Z3878⟩,⟨Z981,(R u101 Z1998 101),(R u57 Z2926 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,Z2325,Z3452⟩,⟨Z532,Z1518,(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨(R u76 Z821 76),Z1809,Z2796,(R Z3915 u60 60)⟩,⟨(R Z1036 u92 92),Z2046,(R (R Z3104 u92 92) u122 122),Z4041⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4162 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1274 121),Z2380,Z3521⟩,⟨(R u76 (R u74 Z595 74) 76),(R u127 Z1592 127),Z2626,Z3784⟩,⟨Z903,(R u101 Z1894 101),Z2842,(R Z3958 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4060⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1364 u28 28) u59 59),(R u79 Z2421 79),Z3613⟩,⟨(R (R Z694 u10 10) u46 46),(R u37 (R u1 Z1666 1) 37),Z2684,Z3830⟩,⟨Z941,(R u101 Z1936 101),Z2888,Z4001⟩,⟨(R u85 Z1109 85),Z2188,(R u127 (R Z3258 u123 123) 127),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
