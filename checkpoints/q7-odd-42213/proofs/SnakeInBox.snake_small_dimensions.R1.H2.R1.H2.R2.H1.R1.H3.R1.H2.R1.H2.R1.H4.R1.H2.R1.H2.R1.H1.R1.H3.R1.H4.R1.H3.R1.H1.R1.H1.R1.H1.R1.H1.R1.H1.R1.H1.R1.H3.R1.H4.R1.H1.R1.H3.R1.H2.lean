import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2710595 : Store4 := (node (node (node (node (node (lf 57349) (lf 3557179428) (lf 123710025162959) (lf 138548935098396)) (node (lf 95117487743109) (lf 125908377182341) (lf 128108608659625) (lf 1925187)) (node (lf 47830836371475) (lf 16040730831) (lf 139105067180253) (lf 47830836371475)) (node (lf 1859747) (lf 119311374647448) (lf 3293515) (lf 1859747))) (node (node (lf 1089541) (lf 101167016493206) (lf 141302345490641) (lf 12080021539)) (node (lf 10134659219) (lf 118211393151111) (lf 8389501005) (lf 138552827412566)) (node (lf 1677901832) (lf 123709085556881) (lf 17249050849) (lf 1677901832)) (node (lf 161630826807302) (lf 68725987057755) (lf 3342703) (lf 161630826807302))) (node (node (lf 13221798021) (lf 139100906021045) (lf 106993846205060452603936802) (lf 12080971828)) (node (lf 46730922074117) (lf 1794253) (lf 7449976913) (lf 46730922074117)) (node (lf 7969822190145161560200) (lf 1744981) (lf 3178773) (lf 7969822190145161560200)) (node (lf 163834346553378) (lf 105181121531399715726917660) (lf 1925264) (lf 163834346553378))) (node (node (lf 13356032135) (lf 1614019) (lf 1062975421309026468) (lf 125356405981236)) (node (lf 99516339658901) (lf 15906513101) (lf 1859763) (lf 99516339658901)) (node (lf 6375596055) (lf 51682885550102) (lf 3162411) (lf 6375596055)) (node (lf 15906218125) (lf 139103053652125) (lf 15771828248) (lf 15906218125)))) (node (node (node (lf 548883) (lf 103916265447589) (lf 14967038159) (lf 548894)) (node (lf 113809185431687) (lf 1630279) (lf 1925227) (lf 117661971955796)) (node (lf 10268893331) (lf 16040845519) (lf 1153060609606910172) (lf 10268893331)) (node (lf 1315106069256880132) (lf 6376104027) (lf 3244381) (lf 1315106069256880132))) (node (node (lf 2483134469) (lf 12416622745) (lf 123709890961569) (lf 1597603)) (node (lf 7748434236364146507923) (lf 5436399685) (lf 139104127590573) (lf 15772418144)) (node (lf 88520954929289) (lf 5839167571) (lf 3195139) (lf 88520954929289)) (node (lf 15503532199) (lf 68725718605853) (lf 10201727000) (lf 15503532199))) (node (node (lf 2617319431) (lf 139100905971869) (lf 55531981545509) (lf 14362673238)) (node (lf 46732801187861) (lf 1794243) (lf 7382859856) (lf 46732801187861)) (node (lf 119857237680274) (lf 46734747664404) (lf 3227927) (lf 119857237680274)) (node (lf 1925293) (lf 123709890977949) (lf 10200834072) (lf 1925293))) (node (node (lf 1677795333) (lf 1613893) (lf 60480052543526) (lf 138550545711156)) (node (lf 117110136316053) (lf 13758931085) (lf 8389615707) (lf 117110136316053)) (node (lf 123705863938193) (lf 118211661586583) (lf 3309867) (lf 123705863938193)) (node (lf 130853629116558) (lf 53332690034775) (lf 10940022812) (lf 130853629116558)))) (node (node (node (lf 1335429) (lf 846777897163571348) (lf 53332622934096) (lf 15033171998)) (node (lf 720655664502898824) (lf 5839052807) (lf 1007723) (lf 14227955796)) (node (lf 14429659287) (lf 6510223439) (lf 1153060608667254972) (lf 14429659287)) (node (lf 99517145063557) (lf 14967087323) (lf 3244383) (lf 99517145063557))) (node (node (lf 9463472261) (lf 1531963) (lf 141302345441441) (lf 14362632278)) (node (lf 46730922074131) (lf 4698177544) (lf 1957999) (lf 15772450916)) (node (lf 119307817394313) (lf 5839151123) (lf 3293443) (lf 119307817394313)) (node (lf 128104447402121) (lf 68725987057741) (lf 12080775220) (lf 128104447402121))) (node (node (lf 4764917767) (lf 1135011022429847708) (lf 55531914428452) (lf 1376363)) (node (lf 83418980840616371454885892) (lf 5436448837) (lf 811091) (lf 83418980840616371454885892)) (node (lf 15944663597068) (lf 990910679573217428) (lf 3227941) (lf 15944663597068)) (node (lf 1532067) (lf 139103322218709) (lf 10201096216) (lf 1532067))) (node (node (lf 92919001325703) (lf 5704818693) (lf 131407277777063) (lf 14362894422)) (node (lf 117110136283269) (lf 1695823) (lf 16980598971) (lf 117110136283269)) (node (lf 1335331) (lf 972895731106496662) (lf 3178821) (lf 1335331)) (node (lf 1482931) (lf 53332689936415) (lf 13087506460) (lf 1482931)))) (node (node (node (lf 1597575) (lf 12416508055) (lf 141302345490653) (lf 1925150)) (node (lf 936836693155217544) (lf 56630151012359) (lf 2056427) (lf 125358687682646)) (node (lf 1253401) (lf 663629) (lf 17181917422) (lf 1253401)) (node (lf 125906229436549) (lf 16846119067) (lf 3260781) (lf 125906229436549))) (node (node (lf 11074117765) (lf 12550824091) (lf 9445746397716005126304) (lf 1925155)) (node (lf 15944596496389) (lf 745539) (lf 16040911023) (lf 138553901154406)) (node (lf 7969714099905612644488) (lf 14698602707) (lf 3293449) (lf 7969714099905612644488)) (node (lf 1044936279962468516) (lf 51132995575837) (lf 14362476630) (lf 1044936279962468516))) (node (node (lf 10134610055) (lf 565315) (lf 128108474179749) (lf 13087703092)) (node (lf 99516339626131) (lf 7315497029) (lf 2056419) (lf 99516339626131)) (node (lf 121508719763613) (lf 1761367) (lf 3227943) (lf 121508719763613)) (node (lf 11611185293) (lf 139103322218653) (lf 123155503644696) (lf 11611185293))) (node (node (lf 92919001391241) (lf 97926681115943859833552900) (lf 1071984270166999206) (lf 15302418532)) (node (lf 47830433718291) (lf 7449731143) (lf 68727664902236) (lf 47830433718291)) (node (lf 811043) (lf 119311441764505) (lf 3162443) (lf 811043)) (node (lf 1466515) (lf 12913153249393756454942) (lf 125354795368476) (lf 1466515))))) (node (node (node (node (lf 155653) (lf 3557179412) (lf 15101321431) (lf 1335326)) (node (lf 112710479126669) (lf 954875284410613892) (lf 15638249700) (lf 1925315)) (node (lf 47830836371463) (lf 14966972615) (lf 139105067180221) (lf 47830836371463)) (node (lf 1351717) (lf 123159866687640) (lf 3342667) (lf 1351717))) (node (node (lf 1409359877) (lf 12349390998) (lf 141302345490593) (lf 12080930868)) (node (lf 10403111059) (lf 127008023044231) (lf 68726792429645) (lf 125359358771296)) (node (lf 1677885448) (lf 123159329751244) (lf 17249042656) (lf 1677885448)) (node (lf 11745435815) (lf 53332555816989) (lf 3252619) (lf 11745435815))) (node (node (lf 7231862348606289805445) (lf 139100906021021) (lf 15504023779) (lf 1376323)) (node (lf 46732801155093) (lf 1695939) (lf 909421) (lf 46732801155093)) (node (lf 50029859676187) (lf 51132995510293) (lf 3277077) (lf 50029859676187)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 16912613500) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 1062977070777794724) (lf 126455917625396)) (node (lf 117108525703317) (lf 14027432077) (lf 1728691) (lf 117108525703317)) (node (lf 423355409148067854) (lf 423386199232135190) (lf 3195179) (lf 423355409148067854)) (node (lf 1062952877763625100) (lf 9298167940976811344076) (lf 138548666662936) (lf 1062952877763625100)))) (node (node (node (lf 9518817198302440767492) (lf 103916265447573) (lf 1008928926708973774) (lf 1597470)) (node (lf 113261375783055) (lf 5839118407) (lf 893035) (lf 123159530176596)) (node (lf 118207768879251) (lf 14966972559) (lf 1153060609606910140) (lf 118207768879251)) (node (lf 99517413531813) (lf 8255152219) (lf 3277149) (lf 99517413531813))) (node (node (lf 2483200005) (lf 12416524441) (lf 123709890896033) (lf 14227767331)) (node (lf 1220629) (lf 4765294601) (lf 130307497500845) (lf 138553498501216)) (node (lf 101715631349911) (lf 6107603027) (lf 3227907) (lf 101715631349911)) (node (lf 127004935774343) (lf 53332555767885) (lf 1179678) (lf 127004935774343))) (node (node (lf 4764803079) (lf 139100905906333) (lf 59930162274341) (lf 15033761888)) (node (lf 46732801122309) (lf 1925339) (lf 1007715) (lf 46732801122309)) (node (lf 119859250954395) (lf 50583239688212) (lf 3277079) (lf 119859250954395)) (node (lf 1433763) (lf 139103053766869) (lf 10939990040) (lf 1433763))) (node (node (lf 1188963496369373188) (lf 5704884293) (lf 56631426072614) (lf 14227767363)) (node (lf 99516339626117) (lf 15906611405) (lf 8389615675) (lf 99516339626117)) (node (lf 123705863905425) (lf 122609976533143) (lf 3326251) (lf 123705863905425)) (node (lf 1466419) (lf 53332690034719) (lf 11275567132) (lf 1466419)))) (node (node (node (lf 1597573) (lf 828761849185206420) (lf 6510329948) (lf 15301640222)) (node (lf 936828446616682632) (lf 6912794631) (lf 1941739) (lf 15772319828)) (node (lf 14429642899) (lf 663631) (lf 17248936159) (lf 14429642899)) (node (lf 125906229469349) (lf 14832853203) (lf 3277151) (lf 125906229469349))) (node (node (lf 10000343173) (lf 483355) (lf 9445746397716005191888) (lf 15033720928)) (node (lf 29139004465171) (lf 5369282568) (lf 7449927759) (lf 138553766936676)) (node (lf 119309428072601) (lf 14430150867) (lf 3326211) (lf 119309428072601)) (node (lf 128105521160357) (lf 53332555702301) (lf 1179715) (lf 128105521160357))) (node (node (lf 10134560903) (lf 483359) (lf 59380406452260) (lf 1925288)) (node (lf 86321931657363) (lf 6241787981) (lf 811059) (lf 86321931657363)) (node (lf 50579481247764) (lf 972894631594852500) (lf 3309861) (lf 50579481247764)) (node (lf 1925307) (lf 123709890928797) (lf 13087473688) (lf 1925307))) (node (node (lf 84122371432581) (lf 6778560517) (lf 128108608413863) (lf 15033172035)) (node (lf 6641530511650192507012) (lf 5436465223) (lf 2056411) (lf 6641530511650192507012)) (node (lf 303139) (lf 999917878962077846) (lf 3227973) (lf 303139)) (node (lf 12550840499) (lf 52232909938719) (lf 116558702215196) (lf 12550840499)))) (node (node (node (lf 1335443) (lf 12013854871) (lf 123710025212065) (lf 16912449566)) (node (lf 1204243) (lf 56630687883271) (lf 1941613) (lf 126458199326806)) (node (lf 13745439023113) (lf 6510223437) (lf 17181917406) (lf 13745439023113)) (node (lf 6641602578041397330052) (lf 9224371956933029675162) (lf 3309933) (lf 6641602578041397330052))) (node (node (lf 13221601413) (lf 16845856923) (lf 9445746396616225063072) (lf 1335403)) (node (lf 29139004497941) (lf 12175328519692063703106) (lf 131407143362735) (lf 16912449643)) (node (lf 7969822190145161576596) (lf 14430134419) (lf 3326217) (lf 7969822190145161576596)) (node (lf 1044928033423917192) (lf 68725718556701) (lf 15033565280) (lf 1044928033423917192))) (node (node (lf 13355835527) (lf 581699) (lf 1062977070778040516) (lf 116560312827956)) (node (lf 117108525670547) (lf 7315628109) (lf 2056403) (lf 117108525670547)) (node (lf 8117288054694580748428) (lf 51682885648454) (lf 3260711) (lf 8117288054694580748428)) (node (lf 15906218149) (lf 139103053717709) (lf 125354526933016) (lf 15906218149))) (node (node (lf 756683911430455428) (lf 125908377247941) (lf 1044962122311188646) (lf 15435874371)) (node (lf 17044108140551) (lf 7449862223) (lf 8389607532) (lf 17044108140551)) (node (lf 1351843) (lf 123709622509721) (lf 3195211) (lf 1351843)) (node (lf 12550824083) (lf 12913148743045081579550) (lf 126454307012636) (lf 12550824083))))) (node (node (node (node (lf 548869) (lf 29140413874196) (lf 15101321423) (lf 1376286)) (node (lf 918828892453707908) (lf 1026932878448541828) (lf 15638249640) (lf 16912449603)) (node (lf 10256524826167014998022) (lf 16040714439) (lf 141304224653501) (lf 10256524826167014998022)) (node (lf 55528894275589) (lf 123159866671256) (lf 3178845) (lf 55528894275589))) (node (node (lf 2483101701) (lf 11946737814) (lf 123709890961617) (lf 1597475)) (node (lf 14161207443) (lf 963883583311200390) (lf 13429788191944845590604) (lf 126458870415456)) (node (lf 88520954929301) (lf 114912791199888) (lf 3162371) (lf 88520954929301)) (node (lf 127005338443943) (lf 68725718605909) (lf 3187075) (lf 127005338443943))) (node (node (lf 1105927) (lf 103915996946589) (lf 8634112179769926238370) (lf 1597608)) (node (lf 29139004465157) (lf 1794255) (lf 909393) (lf 29139004465157)) (node (lf 120407060603027) (lf 50583239802948) (lf 3326229) (lf 120407060603027)) (node (lf 1417379) (lf 123709890978005) (lf 85772107743256) (lf 1417379))) (node (node (lf 1122313) (lf 1728707) (lf 1892455) (lf 12080472116)) (node (lf 99516071190661) (lf 14832738501) (lf 137454121795762) (lf 99516071190661)) (node (lf 88521223381137) (lf 122610110881991) (lf 3244331) (lf 88521223381137)) (node (lf 16040452263) (lf 9298167940976811278492) (lf 10469228572) (lf 16040452263)))) (node (node (node (lf 1106053) (lf 101716973625493) (lf 1843297) (lf 14227767326)) (node (lf 113261375774854) (lf 6912860231) (lf 909419) (lf 125358553464916)) (node (lf 10268893319) (lf 16040714383) (lf 1153060609606779068) (lf 10268893319)) (node (lf 95119098552453) (lf 6376087635) (lf 3342685) (lf 95119098552453))) (node (node (lf 4630683653) (lf 101716973658265) (lf 141302345474209) (lf 14228414548)) (node (lf 15944596496403) (lf 5436399625) (lf 1067481769849749676) (lf 126459138850916)) (node (lf 101715631349909) (lf 5704933395) (lf 3252619) (lf 101715631349909)) (node (lf 15503581351) (lf 68725987057749) (lf 1335440) (lf 15503581351))) (node (node (lf 4764852231) (lf 851282596235411612) (lf 59380406698052) (lf 15302197348)) (node (lf 83417800140907063963435012) (lf 1053962173398220994) (lf 1007699) (lf 83417800140907063963435012)) (node (lf 119859250946194) (lf 117112149942421) (lf 3178789) (lf 119859250946194)) (node (lf 1532079) (lf 121510733455517) (lf 11275534360) (lf 1532079))) (node (node (lf 84122371432583) (lf 6778626117) (lf 60480052314150) (lf 14228676692)) (node (lf 117108525670533) (lf 15906480269) (lf 2072827) (lf 117108525670533)) (node (lf 123156108116120) (lf 999917878962176198) (lf 3277119) (lf 123156108116120)) (node (lf 3959857203) (lf 53332690001999) (lf 98966515908636) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 846776247694688404) (lf 6510329936) (lf 15435874334)) (node (lf 936836693155233932) (lf 56630687948871) (lf 1958123) (lf 138552693194836)) (node (lf 14429642887) (lf 6510223439) (lf 16846282975) (lf 14429642887)) (node (lf 125905424130181) (lf 16846135515) (lf 3318163) (lf 125905424130181))) (node (node (lf 11074084997) (lf 12685107355) (lf 8302034753247350751392) (lf 15302156388)) (node (lf 46731190509587) (lf 5369266184) (lf 1648378493627318350) (lf 15435915366)) (node (lf 119309428007049) (lf 14698586323) (lf 3350935) (lf 119309428007049)) (node (lf 128105521160329) (lf 68725987057693) (lf 1597584) (lf 128105521160329))) (node (node (lf 11208302727) (lf 21341093918) (lf 130307497681061) (lf 16912810108)) (node (lf 99516071190675) (lf 7315529805) (lf 679987) (lf 99516071190675)) (node (lf 88521223397517) (lf 990909030104334484) (lf 3326245) (lf 88521223397517)) (node (lf 1053944579064430754) (lf 139103322218701) (lf 116558433779736) (lf 1053944579064430754))) (node (node (lf 92918464454789) (lf 55531042086981) (lf 131407143297191) (lf 15033983072)) (node (lf 1237015) (lf 6376005711) (lf 2056379) (lf 1237015)) (node (lf 319523) (lf 999917328870719638) (lf 3342661) (lf 319523)) (node (lf 12148170899) (lf 52232641437727) (lf 117658213859356) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 12349489318) (lf 141302345490649) (lf 1376291)) (node (lf 1543675923) (lf 98531217821735768159698950) (lf 8389501029) (lf 14362173526)) (node (lf 1677901844) (lf 794705) (lf 17181819102) (lf 1677901844)) (node (lf 8412490009117514285188) (lf 1810525) (lf 3211631) (lf 8412490009117514285188))) (node (node (lf 11074183301) (lf 1126003273486450842) (lf 1859683) (lf 1925283)) (node (lf 46731190542357) (lf 1695949) (lf 16040714415) (lf 16913358972)) (node (lf 7969822186296669536392) (lf 14698569875) (lf 3293455) (lf 7969822186296669536392)) (node (lf 8560118005452542083208) (lf 68725718491165) (lf 15302000740) (lf 8560118005452542083208))) (node (node (lf 11208417415) (lf 680003) (lf 1062977070778040484) (lf 117659824472116)) (node (lf 117110136283283) (lf 14027432133) (lf 2056371) (lf 117110136283283)) (node (lf 8117414157133615890572) (lf 51682885648406) (lf 3309863) (lf 8117414157133615890572)) (node (lf 12684992653) (lf 121510330736797) (lf 126454038577176) (lf 12684992653))) (node (node (lf 756688309476966532) (lf 117111747289221) (lf 1071984270166769830) (lf 15436636262)) (node (lf 47830836387863) (lf 14027448519) (lf 8389607516) (lf 47830836387863)) (node (lf 1368227) (lf 123709622493337) (lf 3244363) (lf 1368227)) (node (lf 1482805) (lf 123710025195735) (lf 10469859356) (lf 1482805))))) (node (node (node (node (lf 548871) (lf 3557064724) (lf 14967070935) (lf 12080021534)) (node (lf 148439304364038) (lf 1026937276495052932) (lf 15638233256) (lf 16913031292)) (node (lf 10256777031044682629126) (lf 13893165199) (lf 141304224522429) (lf 10256777031044682629126)) (node (lf 1315079680977813508) (lf 1794139) (lf 3195229) (lf 1315079680977813508))) (node (node (lf 4630585349) (lf 12416622761) (lf 141302345474265) (lf 1335363)) (node (lf 14161240211) (lf 1035941177349128326) (lf 139104127590605) (lf 15033262176)) (node (lf 119307280507029) (lf 1728595) (lf 3187075) (lf 119307280507029)) (node (lf 11342766215) (lf 51133398294557) (lf 3219847) (lf 11342766215))) (node (node (lf 1543577607) (lf 139100905971885) (lf 1876069) (lf 14228455508)) (node (lf 46731190509573) (lf 1925327) (lf 893009) (lf 46731190509573)) (node (lf 102265051635858) (lf 50583239802900) (lf 3211543) (lf 102265051635858)) (node (lf 1532077) (lf 139103322218715) (lf 10200793112) (lf 1532077))) (node (node (lf 1677795335) (lf 1859779) (lf 60480052543558) (lf 15772057652)) (node (lf 117108257235077) (lf 15906480325) (lf 2056315) (lf 117108257235077)) (node (lf 123705863938201) (lf 122610110881943) (lf 3260715) (lf 123705863938201)) (node (lf 16040452239) (lf 1826911) (lf 10469269532) (lf 16040452239)))) (node (node (node (lf 1204357) (lf 846777897163571364) (lf 53332690051153) (lf 14362001438)) (node (lf 88520417992841) (lf 6912925767) (lf 876643) (lf 126458065109076)) (node (lf 118207768879239) (lf 1712209) (lf 1139548160517701820) (lf 118207768879239)) (node (lf 125905692598437) (lf 8255168603) (lf 3211615) (lf 125905692598437))) (node (node (lf 4630814725) (lf 101716906541208) (lf 141302345441489) (lf 14362001443)) (node (lf 29138736029715) (lf 5369282628) (lf 1135037413930401964) (lf 15301697636)) (node (lf 119309428007061) (lf 6107619411) (lf 3260675) (lf 119309428007061)) (node (lf 15503515783) (lf 53332555767837) (lf 1376400) (lf 15503515783))) (node (node (lf 2617434119) (lf 1135011022429913260) (lf 59380406698020) (lf 15436415078)) (node (lf 83418980732527781374738436) (lf 1679437) (lf 1007667) (lf 83418980732527781374738436)) (node (lf 1286173) (lf 990910679573217476) (lf 3195173) (lf 1286173)) (node (lf 1925295) (lf 123709890928845) (lf 98966247473176) (lf 1925295))) (node (node (lf 92918464454791) (lf 6778691653) (lf 131407277777095) (lf 14362001475)) (node (lf 117110136348821) (lf 8707854109071898083468) (lf 16980599003) (lf 117110136348821)) (node (lf 123156108116112) (lf 999917878962176150) (lf 3350935) (lf 123156108116112)) (node (lf 3557187603) (lf 53332690001951) (lf 10469531676) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 846777897163456660) (lf 6510313552) (lf 876574)) (node (lf 936836693155233928) (lf 47834057990151) (lf 1925347) (lf 123159664394326)) (node (lf 963853893275631750) (lf 6510223437) (lf 140754267521246) (lf 963853893275631750)) (node (lf 125906229502117) (lf 14698569883) (lf 3309923) (lf 125906229502117))) (node (node (lf 13221568645) (lf 16845873339) (lf 9445746397716005191840) (lf 15436374118)) (node (lf 46732801122323) (lf 647235) (lf 16040911055) (lf 15772467302)) (node (lf 6789122479188201341064) (lf 14295916691) (lf 3211529) (lf 6789122479188201341064)) (node (lf 828755251310133384) (lf 68725718556749) (lf 14228258900) (lf 828755251310133384))) (node (node (lf 13355786375) (lf 1597507) (lf 130307766132901) (lf 12080144436)) (node (lf 117108257235091) (lf 6241755205) (lf 67076786634802) (lf 117108257235091)) (node (lf 103914654638229) (lf 990910679573102740) (lf 3211559) (lf 103914654638229)) (node (lf 12684992677) (lf 123709890863261) (lf 117657945423896) (lf 12684992677))) (node (node (lf 92919001325701) (lf 55531042021381) (lf 1071984270166999238) (lf 15301640259)) (node (lf 17044108140563) (lf 6375989319) (lf 2072701) (lf 17044108140563)) (node (lf 417827) (lf 123709622509781) (lf 3342663) (lf 417827)) (node (lf 1532083) (lf 12913153249393756520526) (lf 123155772080156) (lf 1532083)))) (node (node (node (lf 873787397950718084) (lf 12349489302) (lf 123710025179297) (lf 1376419)) (node (lf 1812111379) (lf 127008023109831) (lf 7315693645) (lf 15772336214)) (node (lf 13745371906056) (lf 123709085573265) (lf 16779165918) (lf 13745371906056)) (node (lf 1368103) (lf 53332555817045) (lf 3285391) (lf 1368103))) (node (node (lf 13221666949) (lf 103916399665309) (lf 6913040483) (lf 16912769148)) (node (lf 29138736029701) (lf 1679555) (lf 1076488969238724782) (lf 29138736029701)) (node (lf 7969822190145161576584) (lf 8043744303020015894674) (lf 3326223) (lf 7969822190145161576584)) (node (lf 1044936279962452104) (lf 105180088500219139439820828) (lf 15436218470) (lf 1044936279962452104))) (node (node (lf 13355901063) (lf 811075) (lf 1044961022799544484) (lf 123157382692916)) (node (lf 86321931657349) (lf 14832771277) (lf 1859795) (lf 86321931657349)) (node (lf 2080595991) (lf 47834259308566) (lf 3326247) (lf 2080595991)) (node (lf 15906349229) (lf 139103053717661) (lf 10201423896) (lf 15906349229))) (node (node (lf 86321394720901) (lf 125907840311429) (lf 1071983720075411622) (lf 876611)) (node (lf 47830433718279) (lf 14966989007) (lf 8389492828) (lf 47830433718279)) (node (lf 1466531) (lf 123159866687700) (lf 3260747) (lf 1466531)) (node (lf 29140480991253) (lf 15101321435) (lf 15771861020) (lf 29140480991253))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87a35fc28f06b5 0x64410b46c183e2 0xca41ae46c381d6 0x13e426683448d8b) (w 0x1b261f783608d8f 0xdb2365c0c30405 0x8d40a646cd8812 0xd720a6c15b02ba)) (q (w 0x136c1a846cf89aa 0x13b428446d18a12 0x1b5619483468da7 0x1b5e26a80bb0405) (w 0x156a364c0fd0d91 0x10fc233455b8b3e 0x1b6e07483508db3 0x166236ec5a70af5))) (q (q (w 0x13b428645998b3e 0x13b4123850c8dbf 0x148436f46e18a42 0x1b96278823c8dc7) (w 0x752373c5470209 0x3a42f946e98316 0x126c28746eb8bda 0x15a42ca85808ddb)) (q (w 0x882377c1c10576 0x7d410846f1834e 0x14d42b546f381ba 0xccc1a8456b8382) (w 0x1bde0d382228deb 0x196a37cc4d308a1 0x1bae37580e101c6 0x190237dc3df06a1)))) (q (q (q (w 0x17aa37ec2290456 0x168c2c846ff8456 0x8ac32845498a92 0x11f60d4847c8b23) (w 0x88a380c2490421 0xca41a447038346 0x1c1e27182208e0b 0x702384c4d50691)) (q (w 0x5141cd45698ad2 0x182c00f4145867a 0x7c4380433d8c06 0x1c0624e84fe8c17) (w 0x80a385c39d09f9 0xe741a7470d89aa 0x1c4627685168e1f 0x1594389c5a30a55))) (q (q (w 0x76c25747158016 0x7520edc45b08be 0xe741aa4717848e 0x1c5e12087168e33) (w 0xaec00587130af9 0x1ba637482128e27 0x84a38dc4cb089d 0x92c0ea471d83e2)) (q (w 0x14d4299471f8486 0x14d60fa80a88a67 0x1c861a284d10899 0x182a391c1f709c9) (w 0x7dc0ea472581b2 0x1ca6075860a8e4f 0xd1a395c4ef09c9 0x812396c3af0192))))) (q (q (q (q (w 0xc7420a472f8306 0x1cce18e84168e63 0x48239ac4f503a9 0x2f42f6473781ea) (w 0x14b4295800a8e73 0x14b624e844c8a57 0x47239dc26f0cc1 0x104143473d81ea)) (q (w 0x1d060f8820e8e7f 0x7020d2c1a503a9 0x133c10147158e2a 0x1d1627e80c30e87) (w 0x7ec27247478c82 0xc7415741fb89ea 0x15962b281c08e93 0xaea3a5c4cb0899))) (q (q (w 0x8fc0ea457d8afa 0x8dc374474d848a 0x13f2374c49909ba 0x1d461a2874f899a) (w 0x11723a9c26f055d 0xd403e47558956 0x1d660eb82108eaf 0x1ce23adc0c30409)) (q (w 0x12a422e47398186 0x149c292800a8ebb 0x149e05284e48a4b 0x181a3afc0f506c1) (w 0x126439a476187de 0x1d8e27685188e6b 0xdba152c2630549 0xa0422f47658666)))) (q (q (q (w 0x77c11b82508ecf 0x1dae05f81228ed3 0x1db610184cf09f9 0xd5a3b7c0af0239) (w 0x7e427247718502 0xb8c1914773866e 0x80a171c0970122 0x8e427247758192)) (q (w 0x1b742c742398476 0x93a11dc3fb0576 0x13d428f46dd846a 0x1de6052833e8eef) (w 0x1dee22f82e708b9 0x18423bec2fd0869 0xeec36a477f81fa 0x1a0c3bc84e48f03))) (q (q (w 0x1de624c82cb092e 0x1e0e00d8017022d 0xd7c3c2c4d108cd 0x1e261dd83468f0f) (w 0x45a3c5c44308f5 0x7523c6c00f001a 0x10041b6478f8972 0xce41fe836c8f23)) (q (w 0x44c19d83708f27 0x17c03082208f2b 0x1e66268846a8f2f 0x4fa3cdc44308f1) (w 0x44410f479d80aa 0x50401a82128f3f 0x13541b1403581ca 0x1e8624e84fa86c7)))))) (q (q (q (q (q (w 0x114a3d1c28908fd 0xcc09d47a5893a 0x3d410f47a7827e 0x1eae0d6821c8f53) (w 0x1d923d6c28f06c1 0x15c23d47af86ee 0x1ece07483528f63 0x1eca3dac1470735)) (q (w 0xb8421d47b78666 0x14ce299800a8f73 0x11b23ddc1af0441 0xeec27e47bd851e) (w 0x1f060e682508f7f 0x8723e1c1990425 0x13b428c87c583ca 0x1f2621f84688f8f))) (q (q (w 0xdba3acc7590425 0x10fc23547cb8806 0x1c5a3e7c28f0f9b 0xd423e3c1f10f8e) (w 0xdc1a947d187a2 0x1f5613786b28fa7 0x5ec01c81d90339 0x12fe24a84be8faf)) (q (w 0x1112153c263054d 0x99419f444584ce 0xa0e1308282867f 0xa1a142c2610509) (w 0x124c256428784c2 0x12be24984ae895b 0x66a0cec17b0339 0x98439f419b82f6)))) (q (q (q (w 0x1da628187688e7f 0x12923dbc3790f6d 0x5d40d044a58916 0x68612c827882eb) (w 0x61a13cc25b0539 0x123425a418782e6 0x11062478440853b 0x2a0c4c1730311)) (q (w 0x14a400544b58a62 0x2e297800a8a53 0x702297c5610381 0x159c0e045318ac6) (w 0x15862bc82ba8383 0xaea2b1c57b0575 0x160415d45678afe 0xaee2c182ba8af3))) (q (q (w 0x14ba220c5970881 0x16942b0452f8b4a 0x153e2d3854e8ac3 0x14a22bdc5a70b0d) (w 0x169c29845298b4e 0x158e2d385628a63 0x15622a8c5a30aa1 0x168c2b945598b46)) (q (w 0x2e2cf800a8ae7 0x159a0e0c59f0381 0x165429c45678b3e 0x14f62ca853c8a73) (w 0x15e225ac5950969 0x15bc29f45798b2a 0x15562b785548a7f 0x14ea2afc56f0abd))))) (q (q (q (q (w 0x15bc2a2453b8ade 0x15be341801e8a8b 0x7a161c2c3003d 0x98400f426584ca) (w 0x15fe312801e84c3 0x7a12bc257003d 0x99c00f426384c6 0xafe15f801e84cf)) (q (w 0x7a164c2c9003d 0x19e400f45818c8a 0x161e336801e8b07 0x7a2cac687003d) (w 0x19f400f45978ce2 0x168e2e9801e8b3f 0x7a2d2c675003d 0x16d400f45a78cb2))) (q (q (w 0x7e2f8801e8b6b 0xb3200ec01d0599 0x4c16645d38c52 0x6600c82cc8027) (w 0x15ba166c63d0ba5 0x604222456f8c7a 0x15fe0b8857e888b 0x99a12bc62704ad)) (q (w 0x5e422042678302 0x110630f858082f3 0x161a2c0c6350b05 0x18fc2ca45838c5a) (w 0x165631885968b0f 0x168a2cbc6370b3d 0x18cc2d2459f8b96 0x169631185a68b47)))) (q (q (q (w 0x7a2d3c5ad0b69 0x126c230401f8bd2 0x7bc0f687148b5b 0x43408482608b6b) (w 0x17c60d4847a8ba7 0x12b4312c1df0a19 0x18f617384db0c53 0x1916368835106ae)) (q (w 0x944108465987a2 0x19b626e84f50eb2 0x19c60c981f50425 0x110233ac0c90691) (w 0x198a33cc0d701ce 0xa44295467d851e 0x1a0e1ae83610662 0x7c4343c1910425))) (q (q (w 0x1c1c0d382648e2b 0x18a631485088fb3 0x1b6c3edc33704c1 0xb9c31447dd86ae) (w 0x1b4c27687df869e 0x42422047e187a2 0x4242d247e3821a 0x9a41aa47e5821a)) (q (w 0x1fa601e820e8fcf 0x1fae10b87d702b9 0x1c4e196832b0e25 0xdd23f6c31d0569) (w 0x1c2410147ef87ce 0x1fce276851a8fe3 0x1fd618a831b0575 0x104a3fbc49f0991))))))) (q (q (q (q (q (q (w 0xf9c28b47f987d6 0x2c2a547fb8962 0x166c25247fd820e 0x2ac1a445798af2) (w 0x1ffe1cf87f88b37 0x2c4400c0f70239 0x201617584ac9007 0x12d22a1c00b0a85)) (q (w 0x126c2644807815a 0x202e18d84169013 0x2036245848d0991 0x97c33b852d0d09) (w 0xeb420b480f84b2 0x124427d86ba9023 0xeb438048138916 0x205e0558350902b))) (q (q (w 0x13f240cc49109f1 0x9641a2481b89d6 0x7c410a481d84ba 0x4540898586903f) (w 0x206624588189043 0x128c168874b09f1 0x3462a180d09047 0x113a2a1c05108d5)) (q (w 0x13c2a14825887e 0x150e21f844c809f 0x209e16b82db08a5 0x162c05880ad0785) (w 0x20a62be85670a56 0xd52415c2db0899 0x1d2c27d482d8666 0x20be02082608e97)))) (q (q (q (w 0x4c00e80190b01 0x20ce291851a9063 0xd5241ac0f10b0d 0x20ba41bc33301de) (w 0x139c28f482f82f6 0xb4416a86c69073 0x4c00c85949077 0x95241ec69f003a)) (q (w 0xccc1ba42558ada 0x20fe13982b08adb 0xd441a982e50509 0x210e00780dd1083) (w 0xfea422c0130509 0xc1428f43fb8712 0x212617e8322908f 0x104a425c3ad0825))) (q (q (w 0x5ec107484d876a 0xa241ba420f82fe 0x7a428c0f5109f 0x98a429c0ef01e2) (w 0x374429485581ba 0x111624b844490a7 0xdca3f4c7e90421 0xcec1324857822a)) (q (w 0x3bc3a6821090b3 0xabc17b841490b7 0x217e2aa818690bb 0x105a42ec31110b9) (w 0x128c2264861861e 0x1940dd44a384da 0x96412f844c90c7 0x219e0d1821c90cb))))) (q (q (q (q (w 0x21a612d8259055d 0x21ae04b80310129 0xdb2436c3f10829 0xdac152486f880e) (w 0x4121b5c05f0606 0x212438c00b0a96 0xc604a80970062 0x232439c0f50445)) (q (w 0xd5a43ac30b00b2 0x12743a5487787a2 0x21ee13782b090f3 0xdc42008057054d) (w 0x1543d8487d86de 0x88402a813c8f63 0x21fe088836e80ab 0x1102440c3ef0825))) (q (q (w 0xa34233488380e6 0x14c0a048858966 0x1d640ce48878276 0xfbc208419d8426) (w 0x34c06f84409113 0x22361f784149117 0x1102447c33306e1 0x1f1439a489181b2)) (q (w 0x1bd2449c51d0a36 0x3ac3e1489586ee 0x226608a888e912f 0x13fa448c0eb1121) (w 0xd1a44dc3b10942 0xd221c6c389071a 0x227612c825d0186 0x227e1a7803f06a1)))) (q (q (q (w 0x85c10881f5105d 0x228e05d811c9143 0x229612c825b0561 0x1d2612c825b0e91) (w 0x21a236dc37d0db5 0x3d41af48a7861e 0x22ae12e825b1153 0xd7a3bec4010ef9)) (q (w 0x95a456c25d04b6 0x143a457c01d0026 0x15440c448b187be 0xdbc18183709167) (w 0xd441728352916b 0x22e62588466916f 0xdba45dc3cf06ad 0xdca45ec36d00be))) (q (q (w 0xa0c22f48bf8542 0x230e05582029183 0x1bea462c2a106e9 0xccc1bc88c781c6) (w 0x232e041814c9193 0xd42458c49b1161 0xcdc1a848cd87a6 0x1a0400c88ae919f)) (q (w 0x22fe08788be915f 0x117a468c1e1095d 0x13cc1cd48d38886 0xc0428e48d587fe) (w 0x77c25748d785fe 0x236e19c88bc91b3 0x95a46ec3e70829 0xdb212bc07100ee)))))) (q (q (q (q (q (w 0xde437a48df854e 0xce41b746f581d2 0x238e3a4867291c3 0xf6c339884d0d09) (w 0xd3c2f783e7079e 0xccc1a980e306de 0x7e411048e58222 0x8840d4887c91cf)) (q (w 0x44412b81f90676 0x23a60b0835a90fb 0x97412d860906be 0x6a40de48eb8cde) (w 0x156086805491db 0x2294032859b0279 0x22ba2cdc25904ba 0xdc41b783910606))) (q (q (w 0x44419988e5069e 0x22bc2cd866a915f 0x1dc3ec48af8222 0x189c1a9813d066e) (w 0x23be0b585b291cb 0x95c09f87490ce6 0x166c33588e501ae 0x22bc33788a90c86)) (q (w 0x19ba12bc25d04b6 0x96c07a811106be 0x8ac321459b84ba 0x41212bc2571153) (w 0x1c15b83f90a92 0xd6c0b082b90012 0x46412e825b06be 0x95c339837b0cde)))) (q (q (q (w 0x14e42ae40098e92 0x1412bc17500d6 0x96c452846b000e 0x238a15bc11904be) (w 0x18415342b986fa 0x14e61e8834e80c3 0x15261e885210da5 0x84a457c1a90441)) (q (w 0xfc09e48e581d2 0x21f403d48f1806e 0x23c409e813b02d6 0x4fa03dc0090222) (w 0x2294339806511de 0xae645482b90e92 0xae243ec8ab0cdd 0x6a411142b98b36))) (q (q (w 0x22ae1ce850e8b37 0x189c2e9859b0c85 0x23b432148ef8012 0x2447780370082) (w 0x23b415b867a91db 0x229412b846a856f 0x1412d84810cf6 0xadc08c825f000e)) (q (w 0x1ec43e40058c86 0xa1c01f800d11e2 0x1e00482b9000a 0xa1c01f873f0e39) (w 0x1ee00482b9000a 0x3d42f78167026d 0x1ec32b88ad0cea 0x974003837b0cde))))) (q (q (q (q (w 0xfc01b866b04b2 0x2415c8005050e 0x66a002c8a911c6 0x89c108400783b2) (w 0x23ac1bb88e28013 0x89c0c9871c80f7 0x21a212bc64303b3 0x96412f844d098e)) (q (w 0xa1c12b8676850f 0x227432b83490156 0x96412e807b0cd6 0x160a03dc0050ba2) (w 0x1a4c00c8013003a 0xdbc151885884af 0x37c2c1428786e6 0xca41af42b781a6))) (q (q (w 0xb6c1c482ba8573 0x75c020819a8ceb 0x11aa33bc45d08b6 0x110c2f8473f82ea) (w 0x13e416b82ae90b3 0x14ca434c4a10632 0x1d4243ec0b70196 0x742cf4751875a)) (q (w 0x22a62f080130032 0x238e19b80dd0a69 0x21ba2dac5b50405 0xdfc09d486f8672) (w 0x7bc017887091d7 0x21c61a18203040e 0x23b603a818d0375 0x23be088837b06e5)))) (q (q (q (w 0x2162478c4ab08c1 0xc3425f48598902 0x73412748f383ce 0xfbc398424f8386) (w 0x23de0d4821c91eb 0x149a47cc26f0691 0x3c43434527888a 0x1bc608a86f08d0f)) (q (w 0x23ba47dc73d0441 0x1ea408e48ef8806 0x39438a47a98156 0x4242bf48fd844e) (w 0x89c36088fd021a 0x23fe11386c091fb 0x2ac47e85c90e7a 0x6a429381169203))) (q (q (w 0x1ba410f821d00ba 0x76411381f102e2 0x84447e83591202 0x219c480822703e2) (w 0x219a293c22703e2 0x179a481c1f1044e 0x85c3a6811d017a 0x15fc34381910c56)) (q (w 0x18e40b880f50226 0x89c37888fd0b92 0x149c317890303e2 0x187411386c11202) (w 0x147c1f3835c82e3 0x15fe0d6879a8a4f 0x1d7220dc41b0275 0xb9c14145c9832e)))))))) (q (q (q (q (q (q (q (w 0x147c26d83748bcf 0x11e418282a48c3b 0x43403881368c57 0x18e625884c88c5f) (w 0x21622f8c62b0be1 0x78425646878512 0xeac405479b85da 0x23f617f843a9017)) (q (w 0x802480c2d30785 0x5c4310817302ee 0x5ce1ce889e82e3 0x5e2002c0050ba1) (w 0xbb4468417784be 0x97e44e800482f3 0x19d22e8c2270e29 0x8ac31746218916))) (q (q (w 0x19b6276866c8c5f 0x1f7233ac5210fc1 0x122c2bc471581d2 0x1f7619b88428af3) (w 0x20ea3f0c2d31045 0xeac15d4823876e 0x2e4403483b873e 0x1e6c0ae40b982e2)) (q (w 0x614102479b8a22 0x1c462908710900f 0xd7a421c2e70a21 0x2276147833101f2) (w 0x234602084590509 0x10fc481c28f08cd 0xabc19387e6920b 0x1ac441847e786b6)))) (q (q (q (w 0x241e27684e49063 0xd72484c04902e9 0x69c0de490b81f2 0x163c1fc41bd80e2) (w 0xd7a487c563121b 0x127c2264911851e 0x215607888549227 0x33248ac33906e9)) (q (w 0x245e0b885250a82 0x246608580d50275 0x1e3a38dc71b0f41 0x246e23f878f892a) (w 0x143a47ec8fd086d 0x100c1ba491d87b2 0x15e62bc84c8923f 0x1f72004c1f10011))) (q (q (w 0xd72338c0dd0ce2 0x1b2a3eec0fd07e6 0xc7c00946cb83da 0x3f409049218642) (w 0x105416984129247 0x14960b88524924b 0x14a2005c1710015 0x5c4389452982e2)) (q (w 0x14ce0b885328e27 0x12d2295c1710a55 0x5c42b444b582e2 0x15ae0b8856a8ad3) (w 0x14ba2b2c1710ac9 0x5c4298452f82e2 0x7060b881c08a63 0x1ff2341c1710d05))))) (q (q (q (q (w 0x5c437747fd82e2 0x20a60b888288ddf 0x21c2068c17101a1 0x5c42da487182e2) (w 0x5c60b8887c8b6b 0x162a43ec3110ddd 0x24a648089278ace 0x5d2495c4b50ad1)) (q (w 0x11e2496c4b50aba 0x24be22181a90902 0x24c60c484b50aa5 0x24ce2b2855902e9) (w 0x7400980190b45 0x14cc15d49358d52 0xc4414582ae926f 0xcec089836e9273))) (q (q (w 0xb9617288429277 0x572421c4dd0a11 0x6920f0c1e103be 0x8a436041a582fa) (w 0x1d960888764927b 0x24fe2b08585077d 0x804101802b1261 0x1b9e29486e69263)) (q (w 0x9324a0c0fd0239 0x1d024a1c1c3039a 0xa8c23d4945844e 0x27448b49478356) (w 0xfb41f4857c922f 0x87c0d187269293 0x3243b647278446 0x8a43e1494b8776)))) (q (q (q (w 0x9ac49b494d81ca 0x25460d4847e929f 0x17fa4a9c0570549 0x1e0605580e10f02) (w 0x255609f80a10281 0x255e084810d0add 0xaba4acc0e70281 0x14cc310495b851e)) (q (w 0x894144875e92bb 0x1264284475f88fe 0x3942b7495f8926 0x1743ce496181aa) (w 0x1e76088813e80bb 0x25424b1c70706dd 0x147a24bc497092a 0x254624a84990806))) (q (q (w 0x8724b2c40b0a3d 0x3d4488496783e2 0x25ae015818692d3 0x15ba4b6c0f50449) (w 0x126428c496f81a6 0x15ac2d04971892a 0xdec147869e8b43 0x25d60c1820092e7)) (q (w 0x1cfc4bbc4b50ab9 0x25ee1ce873292f3 0x1fc24bec183040d 0x135435f497f8186) (w 0x260e24f86ee9303 0x11424c2c05b054d 0x7b41004987830e 0x30c13787f09313)))))) (q (q (q (q (q (w 0x26360f787fc9317 0xc5c136882b082d 0x13a41c484f89057 0x26462918518931f) (w 0x104c20a83a10fe9 0x3e407f85329327 0x265e27584fa932b 0x25c24ccc44b0401)) (q (w 0xf444af499b8a42 0xcc4011852a92bf 0xd841ae811d0096 0x248c12980fd0aca) (w 0x178434084890c32 0x1a7c4a886a88913 0x9bc29644898912 0x1cc4244452d887e))) (q (q (w 0x126429085168913 0xb6c26445e1892a 0x25464a8869e8d03 0xf9c24a84990a3d) (w 0x125c35b44898912 0x26764ba81b6892f 0x1f344b081d90d61 0x2586244819f034e)) (q (w 0x122407487810d25 0x17fc4a586928f03 0x267e24480d301ae 0x15ba4d0c06d0271) (w 0x1e9c09d805d133e 0x1dc202ec4890446 0x25cc24b456f81da 0x1ada24bc4890512)))) (q (q (q (w 0x194c24b88af12c2 0x7c424482290442 0x1dc407a85268ee3 0x1a4c19484950932) (w 0x106a3b8c48906fa 0x8a40f885e10ef2 0x126424985090912 0xd1c055852112be)) (q (w 0x257c1ce86930652 0x124c24c85210a12 0x59c128441b86b2 0x67c3e786b68927) (w 0x85a2f0c221115e 0x1dc0c881410926 0x76435885e112ae 0x72411481f10ca6))) (q (q (w 0x1af43c0848903a6 0x72635487710836 0x194c24b88e90571 0xdf434983290c32) (w 0x17020e9c6a90912 0x1744ab887510d6 0x25c428f84230842 0x266c35e86530456)) (q (w 0x12240e784950932 0x74c0e486a90cce 0x259202ec6a912a2 0xb2c16384950932) (w 0x72602e840d06b2 0x4f20e7c73100b9 0x1e42e041d381ce 0x7ac39742c78912))))) (q (q (q (q (w 0x8ac0d386f1036e 0x25ba165c48900e2 0x1cb220dc48901be 0x1702249c77509aa) (w 0xb1e163813702ca 0x194c244822d01c2 0x2ac165841a892b 0x1a7c244822b058e)) (q (w 0x125433386530392 0xb2e1d78732858f 0x17602e82c70bfe 0x1a4c199837906dd) (w 0x72434f848900ba 0x1a7c08881cf07ce 0x14aa02ec4890392 0x14448b41c98196))) (q (q (w 0xb1e29087f2839f 0x106e2b3858b0781 0x26541c6858d0781 0xb5c12c835f06b6) (w 0x122619483470692 0x13f224ac9410c09 0x15f224bc3a509d2 0x249420982f3073e)) (q (w 0x1266194841506b6 0x1b8a2b3c0fd0c09 0x15822c6c24907b2 0xf04244858505ee) (w 0xd1c1a482d7071a 0x265441d438d8652 0xca41a383ed023a 0xd7c155811e8913)))) (q (q (q (w 0x170601381228b0b 0x122619483490912 0x161619485850691 0xd7c30282ab1245) (w 0x4822f0c3290ace 0x190c15d85330096 0xe241af82f70ca2 0x195412486e28bff)) (q (w 0xd141ce85ff076e 0x2c4060864b0bc2 0x1b1424a80bd0bd6 0x105a2f0c3290ace) (w 0xaec41d834505a2 0xfa4090804b0a66 0x30432886430bc2 0xd7c17b84950162))) (q (q (w 0x159e2b386c50652 0x1786245849109f5 0x181a2ffc0c30c0d 0x248c303461981fa) (w 0x20ec17984148ca7 0x190406184948ccf 0xffc45445678ace 0x384114860a8d27)) (q (w 0x1a7e11482208c17 0x1aa6138828b126d 0x24da358c1af08f5 0x1ade06383a70772) (w 0x132235ec2290bc5 0x80a17cc2f305f2 0xb6c25246f183de 0xedc1d2857c894b))))))) (q (q (q (q (q (q (w 0x1cbe12985648e5b 0x1aa23b8c2d909fd 0x20ec0b883490de2 0xa2c194839f0756) (w 0xd6c01681ce8ef3 0x1419486c5068a 0x1e060028870839f 0x1aa2435c0470565)) (q (w 0x5c2354c26b0522 0x1aa415d835f0206 0xfcc05b832904d6 0xe4003487187ea) (w 0xd7a43ac461000f 0x5f410e48e98206 0x7bc299491782fe 0x158c438890c92a3))) (q (q (w 0xfd4082835e921b 0x2c15d854b05ee 0x32c002832902e2 0x4342d1400b816e) (w 0xa4447483f8820b 0xd7a2a5c5630b1e 0x21ae17b82f510d6 0x23a6084810d0b0d)) (q (w 0x1af40f887c30d82 0x255e33485e30d66 0x1c4235bc0b50d6d 0x1740ea495f8972) (w 0x1c7e02e871e83ab 0x76a3a6c05d0e99 0x17438b41db80ba 0x1f1e02e87c68e2f)))) (q (q (q (w 0x62009c05d0025 0x17400e401980ba 0x211602e8844803b 0x248242dc05d10b5) (w 0x1740d2492180ba 0x17602e8726834b 0x412393c29d0991 0x27437341058212)) (q (w 0x27406646e7800a 0x1415d85451222 0x4c2d240cd805a 0x25963e2851e92c3) (w 0x7c411480e10425 0x25be2ec865f0bee 0x12b235bc6b70691 0x57428782ed03c2))) (q (q (w 0x25ce16385e292e3 0x49c21b499b8bb2 0x5f4109869f024a 0x1484370889302f6) (w 0x161a093c22903e2 0x13b44b8499f803a 0x159c2e649718492 0xbdc17a82ae8acf)) (q (w 0x7400c89609347 0x5fc0bd821292c3 0x4c00e8440934b 0x26a63e38008934f) (w 0x15a22ffc5ff0b8d 0x13c39f49ab9036 0x26be03f8042935b 0x8042a8844b0311))))) (q (q (q (q (w 0x13f416c84cf1292 0xfbc30249b189fe 0x14cc025835e9367 0x2c44ca8121136b) (w 0x1c0430949b78652 0xfbc4d981d90c36 0x8024dcc6d50156 0x26c430d49bb899e)) (q (w 0x20741f789b90c0e 0x1b541948345005a 0x8a411385669363 0x26f627e85e29373) (w 0x2c407e89b51245 0x12d44d549b58652 0x234e24088d29357 0x267e0098019133d))) (q (q (w 0x176a4dfc3f50c0d 0xaea4e0c1d90e02 0xaca4e1c90f136a 0xbdc17a835f0236) (w 0x20744d889c59386 0x1b541948345005a 0x2ac2b389c10ee2 0x270619483450daa)) (q (w 0x19343e187e3043d 0x7c436a80ab0e02 0x23dc35649c79372 0x152c29580b5019a) (w 0x1c0430983f50afa 0x2ac4d889c703b2 0xca41a2802d103a 0x26e40f881fd0daa)))) (q (q (q (w 0xd143b889c10232 0xe3c27e46ad8652 0x30c32f438f8d5a 0x266427f46ad8bb2) (w 0x26664de85cf099e 0x26644e183f50bfd 0xb440e89b104ea 0xca41c786d5068a)) (q (w 0x118c24085dc9333 0xbdc17d818308ce 0x13fc486849b0402 0x173c2ed84cf0996) (w 0x207436a89b1137a 0xe3c194834504d2 0x26c44e289990ace 0xca41a2802d103a))) (q (q (w 0xca41a2826b0daa 0x26641f985fe9333 0x13f24ccc38f0daa 0x26f622589bb9376) (w 0x111c39d49c189fe 0x21ac48649c19382 0x13fc16c84970016 0x46440e864105b3)) (q (w 0xca41a2838f1332 0x198a435c9b10daa 0x274066835f0d0e 0x15f42a5852b016a) (w 0x9ac330802d0652 0x181c1fa83f3016b 0xe3c4e08119103a 0x26c436a8329068a)))))) (q (q (q (q (q (w 0x46416c899910d6 0x1b541a2881d1332 0x1b52066c9b10652 0x1f541a242d98156) (w 0xe3e0668329088e 0xe3c35982d903b1 0x186a16cc0cd0caa 0x19a41a3834510e2)) (q (w 0xca4066868505b2 0xb66148835e819b 0x1c5c1c7c4ed12c9 0x8443eac9a50d0f) (w 0x7c41f386d50156 0x173a40ec0cd1372 0x1ce639c85c50192 0x1ab236fc71f0dbd))) (q (q (w 0x2d2435c6d5058e 0xfd41f9873b088e 0x46400286410c0e 0x33440e873310d6) (w 0xca41a286d507ce 0x144388610816b 0x4419e43f38232 0xb1c1f948718036)) (q (w 0x21ac36a8345016a 0x3341f383290e66 0x3044db40b5903a 0x7c43ea8008819b) (w 0x1b560d3821c87e7 0x62c0c984ad057e 0x1ca44a2850f041e 0x13b40f882490e4a)))) (q (q (q (w 0x1c9424485c48e4b 0xfcc055834904b2 0xf9c19485670c36 0xebc1d683ef073a) (w 0x186a394c9b9016a 0xebc39485e50c16 0x1ca605a83ef075a 0x26d23eac19311a5)) (q (w 0xaec40ec9410182 0xedc30883f510d7 0x176433980b50712 0x2504308490d8e52) (w 0x243435583f30156 0x192c4dc83e70bb2 0x41436043f38e52 0x1a1c4a241058322))) (q (q (w 0x4144b783bb0d56 0x192c31983f30232 0x7c439480b507ce 0x6b432741059372) (w 0x19343f5874d0a5a 0x1b043f1821d112e 0x159c2f580e102ce 0xfce4dc81f10c3e)) (q (w 0x22bc0cf846d0c29 0xbec15c80f50442 0xe24304890f05ee 0xeec1f980b5076e) (w 0x7c44dc80b5073a 0x24433874c8d0f 0x1e0c11047eb83e2 0x1b5408b489782fa))))) (q (q (q (q (w 0x167c0d3822103e2 0x2ac06c80eb1282 0xe741dd83f30fd6 0x4143438897016a) (w 0xd640f889b90e52 0x17bc43585c48dab 0xe2434383f50daa 0x4141dd83b70e52)) (q (w 0xa3c2cb4687816a 0x6a41af874d0d86 0x87407a81090346 0x18bc4d281f111fe) (w 0x26e419480e102ce 0x6a43e785fa81c3 0x7642fc8967033e 0x4340d3869e8d87))) (q (q (w 0x354072801f0d3f 0xfcc34380e10d86 0x7c405a839d0776 0x159a070c1051372) (w 0x1faa1f9c655024e 0x186c44b89410156 0x1a1e0f883590e4a 0x17a429087c70dc5)) (q (w 0x250430d46c38c02 0x1b8444b88928dab 0x2f436a81f10a42 0xd644cd86870d86) (w 0x1ae2343c3f31372 0x259c0cf81a90f9e 0x1b0e4dc811912ae 0x354072869f0b0d)))) (q (q (q (w 0xfcc34381270d86 0x1ca40f8810501c2 0x38605a839d07ce 0x1d82082c5210dbd) (w 0x2074487412781c2 0x26fc05a83890576 0xedc09386570b9e 0x19821f9c0e1016a)) (q (w 0xa2433e885910f2 0x1a1e32080f506be 0x1a1c09b80790b61 0x19f2343c6410456) (w 0xd7c34fc28910b2 0x9c42a585330202 0x190419486870e76 0xeec2f683f302ce))) (q (q (w 0xe2448782bb0cbe 0x195c05a8127076e 0x1bdc2d2468781c2 0x8ac06980df0fca) (w 0x1b0c4df86868d87 0x2d41dd85ed07e6 0x19a21f9c0e10c82 0x49c32f83f3058e)) (q (w 0x1842070c3e701c2 0x94c377412787ea 0x1a1e08686f687e7 0x1a9442c88790d45) (w 0x40c1af82890536 0x19cc194834302e2 0x14aa36fc3ad0c96 0x81c0f7802f0a96))))))))) (q (q (q (q (q (q (q (q (w 0x1b7c2a5c3490406 0xca4396890f0576 0xeb433983b70712 0xeb409380e1016a) (w 0x7f42ff4127816a 0x17fc24485c68bff 0x1226070825f07de 0xe361a485c10719)) (q (w 0x228a2ffc6730652 0x17fc30886df81fa 0x7f424485d90d5a 0x16aa244c12701c2) (w 0x1c7c37645ff82ca 0x147c25884b90992 0xfbc2ff46e189da 0x25a447545ff8912))) (q (q (w 0x8ac19486e10c2a 0x18142ff862f10e2 0xe7420781270c36 0x12241a08359016a) (w 0xcf22ffc3ef07ce 0x37c302822b0d0e 0x12241f785ff01a6 0x2d41f783af0bca)) (q (w 0x17dc0b285ba8bff 0x1bb6258851e8dc3 0xb6c27686f78992 0x18441fa841b05a6) (w 0x464002838907ce 0x17fc09386ab016a 0x7b437741278912 0xee43b0c7750e53)))) (q (q (q (w 0xe2430883f5024e 0x46400280e1016a 0x622093c5ff0912 0x13ec292844b0a9a) (w 0x80c10384cf005e 0x30c07f80f912fe 0x243c17b82b90b8e 0x49c20680e10712)) (q (w 0x38412f80b5076e 0x30c12f838c8573 0x38419482b90b8e 0x161215cc127081a) (w 0xe3607080c301fa 0xa2414d88590bb9 0x21e408185db06be 0xe2419483430016))) (q (q (w 0x1cb42a583b70ace 0x2d41c48329076e 0xe3400283f5081a 0x25cc07081270572) (w 0x49c1f382b9071a 0x81c01785b48573 0x243c17b835f01fe 0xca42e3825f0692)) (q (w 0x324093840d0712 0x2d415c83b901c2 0x25040028760871b 0x3241dc838d07ea) (w 0x38405a83890572 0xe3646a801c8573 0x1852244c3431345 0x7ac26988af08ce))))) (q (q (q (q (w 0x181411584890406 0xbdc17d835f01ea 0x10341c48329121e 0x49c15c8119000a) (w 0x122607080b5076e 0x254216cc10305b1 0x2c1a4820304e2 0xfd415d832905b2)) (q (w 0xe241db8489000a 0x2d407082b90232 0x1226163861a8017 0x152e294853700d5) (w 0x32c05b82d9056a 0x106c16982d70692 0xca4005848907ea 0x14206838907ce))) (q (q (w 0x38409382b90232 0xfd43b0400b816a 0x46400286050913 0x3d445786148b0b) (w 0xbdc17d835f08ce 0x16141158489121e 0xee43ba81eb09a6 0xae408c80050016)) (q (w 0x38405a83890652 0x2512005c127081a 0x1c942e240b58326 0x26542e0834881c3) (w 0x382066c329019a 0x159c2e785e31372 0x384066866681c3 0xebc362835b04b6)))) (q (q (q (w 0xca4209839d075a 0x32c37340cd8016 0x5c4154870481c3 0x97c20a82f31076) (w 0x144209832906b6 0x334362832906b6 0x50c15d40cd8016 0x136026829702c6)) (q (w 0x19a2093c3050a2d 0x19020a1c65511fe 0x16c20b8c5eb0c16 0x9dc330429782ca) (w 0x143c24c852b0952 0x2ac1a486070202 0x174125829711d6 0xd641a087250c46))) (q (q (w 0x3d408c8005081a 0x13b4194835b00a2 0xa5c36085ec852f 0x3d437e814302e2) (w 0x7400c801e8287 0x50c36241718026 0x104c1d783ad073a 0x1de20a1c00b019a)) (q (w 0xca41ad86c500a2 0x1400584130286 0x1762066c0cd0232 0x3d447f41438efe) (w 0xa5e00585670d8a 0x167a0a1c1430d89 0xae62e280d901d6 0xa5c2e786190d89)))))) (q (q (q (q (q (w 0x31c4d542978016 0xd1c04e8119000a 0x4641a381cf0652 0x1b14194835b00a2) (w 0x3d437e86c0818f 0x7e42d241cf8d8a 0x4dc33e8077115e 0x190437e86c30c5e)) (q (w 0x197c2f683b982ce 0xd6c06383bb039e 0x31e19486c501ea 0x73e00581cf052d) (w 0x1184221867d06b5 0x9a439d818f0952 0x19a43208329068a 0x3d4320862300ba))) (q (q (w 0x31c0e786fd0d8a 0x31e00580cd052e 0xca414586a90d6d 0xd6c1dc85ed074e) (w 0x40408c80050652 0x3d432f86070206 0xa5c06381cf0d8a 0x1a8a063c00b019a)) (q (w 0xa3c13786a510b2 0x3340058142839f 0xa5e0f786a88287 0x125c19482030692) (w 0x1226295872e8773 0x38604e80cb01c2 0xd2224cc1190ce6 0xa243258499039e)))) (q (q (q (w 0x1b14194835b00a2 0x33406381430016 0xca435483448287 0x1cb20e7c49704be) (w 0x32c29581cf0516 0x14412f83b9013a 0x97c06180e0839f 0x1b14194835b00a2)) (q (w 0x1772070c0c70016 0x12c40cf81a908d2 0x134c0f58763044a 0x50c2f185210406) (w 0xd6c0e780f50ace 0xca4070800b0d8a 0x216430941cf818e 0x159c147826f0c2a))) (q (q (w 0xca41a4835b0512 0x3840e786c501fa 0x7e445741cf8016 0x159e4af81048933) (w 0xa2c354872d0689 0x2dc065852b0652 0x46400284970772 0xf642b3434580a2)) (q (w 0x1dd41d382968773 0x159e00c89a6852f 0x14a4264859d0539 0xbe414782710552) (w 0x46400286d30936 0xd241a3839d00a2 0xd1432a852101c2 0x2c362832906b6))))) (q (q (q (q (w 0x4040a180c7039e 0x50e00586c50c0a 0x135c0f5822b043d 0x1e0408084b502ee) (w 0x9bc138841b0716 0x464002828f0516 0xd1c16b805101ea 0x50c14b83290692)) (q (w 0xd6c1a28119000a 0x3340e7800b0d8a 0xca40708349068e 0x7c4457400b818e) (w 0x31e13882b080a3 0x1d02066c23d03a9 0x9c44a740e18e2e 0x2c406085328287))) (q (q (w 0xd7c02382b082ef 0x1c0c38b41cf8522 0xa4642c861484e3 0xaba14bc5590af9) (w 0x11a435a42d385a6 0x123c246819f0352 0x1abc137844c85f3 0x122c48186b510b2)) (q (w 0x2c328848f091a 0x88407a835f0512 0x194419482f9068b 0x2c33289b903e2) (w 0x11a64a086168717 0x135c17c81eb0689 0x194424783290922 0x30c23442f98016)))) (q (q (q (w 0x2c17c85910bbe 0x18ac23d400b8716 0xca607f84b485f3 0x1d8a1a2c18f0eb9) (w 0x1c42c3438b8a42 0xb9c257446980ee 0x179a26bc45f08ba 0x161622f845d007e)) (q (w 0x85c0f9818b03a9 0x128437742178422 0x170625885788b23 0x76a2f3c1b5012d) (w 0x5a42d845ff8506 0xf1c1ea89608c17 0x1274137874a878f 0x18ae3a184fa87ab))) (q (q (w 0x98a317c02f0fe1 0xe9437746678f2e 0x11241a443a5876e 0x1aa6459872e8893) (w 0x252235bc1090441 0xa5449b46c38ab2 0xf6408246c58536 0x1b9e0128206820b)) (q (w 0x119a381c4d30405 0xc243f9470589a6 0x50a184c4ed0a32 0xc54414414384b2) (w 0x1c960eb819a84b3 0x7540d284b908f1 0x1d764a086148e87 0x4143b0c4b90ec5))))))) (q (q (q (q (q (q (w 0x1de625f8762820b 0x1dfe28487b90c51 0xf8625383e10a11 0x1de23c0c2e10c51) (w 0xc2434947798612 0x14263c085088d27 0x1bba3c0c4b90afd 0xe5c19f47978966)) (q (w 0x1c8c11e80a7814e 0x38c15b439783ee 0x1ee62038914856f 0x25323b2c3790ec9) (w 0x8ac34347eb83e2 0x14611380508d0f 0x1c4a0dec22b0379 0xcbc3ee471384ba))) (q (q (w 0x83e10782168fbb 0x164210bc2271351 0x122c4c147f18916 0x1b1612d86c4903b) (w 0x8923cbc48d0f2d 0x1d8438b483b89ba 0x168414e47618dc6 0x16860398138853b)) (q (w 0x21ae2e680bd0bd5 0x142107c717041d 0x138410f405181ea 0x225e061811c90e3) (w 0x1792457c22b00b9 0x1d0a459c39d1102 0x23fe27088eb83ee 0x472486c1a9043a)))) (q (q (q (w 0x6142da491592da 0x22342e3494d840e 0x254601e8356929f 0x189627686250da5) (w 0x1732369c1ad03a9 0x3b40ae4495892a 0x9ec230495780fe 0x70412a495f894e)) (q (w 0x9560d485f08383 0x17c610181eb1229 0x259622181950ecd 0x25a61e883d90be5) (w 0x4124b6c05f0549 0x1f7c421496f8a42 0xca23efc4dd09c6 0xca6403811d01f2))) (q (q (w 0x181c24a81a90be1 0x9cc37c49739282 0x1142139c185100e 0x1341b14451804e) (w 0x176c2b58203129a 0x22a411882cf094e 0x10141ff85c5049a 0x1b8c4b7862507ce)) (q (w 0x171c29082c70a92 0x173c2ef85cb000a 0x2c4b985d507a2 0xd8e0fb8224809b) (w 0x1b8c4b78625049a 0xf4402680f50a42 0x175424a81a90b96 0x80a026c9730016))))) (q (q (q (q (w 0xc744a7449583da 0x1344a6c5d90df3 0x36c2d2404d92e6 0xc944908284929f) (w 0x11fa142c2dd05fa 0xa140d288450602 0x1e6c21c824b05ba 0x136426d84ef06aa)) (q (w 0x10e43cd85090486 0x18f4368424387a2 0xa161ef86fb06ae 0xb3400c801d04c1) (w 0x22b2277c28104f6 0xd8231ec8a50236 0x9741ad46d18096 0x19c495425b84b6))) (q (q (w 0x77c12681210462 0x15241e885210a1a 0x17f42f785f709da 0x6c176814c8bfb) (w 0x15244b783ff0c52 0x90e1ef824309da 0x107c3f942ed8902 0x120414282ed083f)) (q (w 0x95400b896e85db 0x107c121479b8886 0xd64176879b050a 0x90c30f896e8487) (w 0xa1419a84ee8487 0xe0c18486fb06ae 0x90e1ef83590486 0x12e4264871f1161)))) (q (q (q (w 0x192c0d4847f0962 0xd7c0908289055a 0x13b437d832709be 0x90c29086330706) (w 0x2ec05583590bfa 0x90e02680af017e 0x18442f2860312dd 0x13405d824301fa)) (q (w 0xffc19082568487 0x5a41dc88fd0876 0xe0429089690b6e 0x90c31685f30d16) (w 0x13405d800b06b2 0x167431087268487 0x14cc1ae873304af 0x24e40e7811b0a52))) (q (q (w 0xd5c19382690fda 0xd6418e83830df6 0x103405780bf0156 0x14cc12b428587be) (w 0x9a419381cf0a52 0xe0c1f6835706a2 0xd6418e87330e62 0x2fc0558465081a)) (q (w 0x22cc05d85ef015e 0x1d2414241cf8176 0x13412181cf08ca 0x95e25b84ee839f) (w 0x1054492804b04b1 0x1b243ee88810242 0x1a4430680fd07de 0x2c27b81cf0cd6)))))) (q (q (q (q (q (w 0x73e121804d017e 0x90e15e82c10815 0x17b41f386d10171 0x94c4b7851b0ad2) (w 0x13b432b86651246 0x134311852101fa 0x89212cc1cf0c0e 0x23d432f4117822e)) (q (w 0x73e0e7860704b2 0x33a126c2350499 0x96600285250a82 0xa1629581030d05) (w 0x3d42e681a90449 0xd54271832706ba 0x10141ff88a905ce 0x15241e882c707ce))) (q (q (w 0x73c2ea804d0156 0x1360e7894d0016 0x73e11581090931 0x1bea176c4db102d) (w 0x8f2184c0ab064e 0xcd4272423d8292 0x126648285dc883f 0x19122a0c0ab1281)) (q (w 0x16761e8837d01d2 0x93229cc2650a71 0xcd446a86db118e 0x9361be83d10dc6) (w 0x10141be88d70865 0x494096821e8867 0xdf43ef86450876 0x4b61e884ed0a12)))) (q (q (q (w 0x3ca2fec2270f8d 0x12c43c346d18142 0x1c9e24087428df7 0x1de23cdc2cd04c9) (w 0xf4437181571286 0x1f7e258876282af 0x205e18b83b3082d 0xd52422c9b30e61)) (q (w 0x211432548a581d2 0x1a0c08082849163 0x1a0e49383c2850b 0x22ce25982950db1) (w 0x15c2463c3150829 0x26b41b048d58a4a 0x235e35f828f09a2 0x105420983a30fe9))) (q (q (w 0x9ce0628272924f 0x2402107c22d041d 0x235c19785570af6 0x3a4107457b8d7e) (w 0x682107c6070c06 0x240615982af004e 0xacc41586c31211 0xc7414787cf087e)) (q (w 0x1bbc0c189888d87 0x60c0db492b836e 0x18540d4892b104e 0x105c2d580790d86) (w 0x184c30b822b063a 0xfa41f68119000a 0x209e398884507de 0x181c10781f1071d))))) (q (q (q (q (w 0xf9c1f788270dfa 0x2522107c8450e62 0xb5c1c7c9010ae6 0xa3c1484827855e) (w 0xc7420b88270512 0x14422800b0c2e 0x111c39883ef0232 0x209c20b420f841e)) (q (w 0x132416d86828523 0x2fc05785328c2f 0x10541568360904f 0x2b429588171292) (w 0xc74406492b8046 0x185e30b84169273 0x7c411388670e2d 0xa3c3618290929b))) (q (q (w 0x202422d4291863a 0x1be610786f88d87 0x1b7e36f87dd1251 0x13dc35f86d70af5) (w 0x1be420984150016 0x24ac19880d08af7 0xd741b080230096 0x186412d8121023a)) (q (w 0x1be42bd800b0cca 0x1dac0c284508af7 0xc5436f861488a3 0x249412d800b09ee) (w 0x1ad437c8413082a 0x83c026857b0cc6 0x15ee0058291062b 0x15ec246848f1205)))) (q (q (q (w 0x185418a83ef0c12 0x83c026831507de 0x89c48b894c841f 0xc543d48008862b) (w 0x2114107822703e2 0x1342ee420f8df2 0xb8416e845a862b 0x17c605d85f08af7)) (q (w 0x1534292867f0a5d 0x7b40f780ff0312 0x2ec101811d040e 0x1b5e37381228cff) (w 0x184233fc0bb0cfe 0x1f7c48246df9246 0x9342b346e78c9a 0x152431284a70866))) (q (q (w 0x1d8a37cc5cd07a2 0xa3c30280fd0df6 0x1b9e45886e70df2 0x1b9a37cc9950ae9) (w 0x1b9e32788b10a42 0x167428481570875 0xf4427685210c8a 0x3d41f387ac82af)) (q (w 0x12c40cf82230a3e 0x13b435189050f9e 0x83c2ec822b041e 0x3c42cf45098dce) (w 0x14241be81568b3b 0x1d8c258849882af 0x14240ab85db0a42 0x5f43c1822482af)))))))) (q (q (q (q (q (q (q (w 0x1a441f449982fe 0x1b6414d892c8a13 0xcc448546458f92 0x7bc05783288f07) (w 0xca422886448653 0x1b6414d81750aba 0x25e2194c43f0f92 0x10fc322c28f113a)) (q (w 0x114621f84510ce6 0xa6c3e680490dbd 0x842024c20f08a2 0x7c44a686110a82) (w 0x18cc024865f044e 0x1f7c1944049841e 0x1b9c02481570a42 0x126c2a4432982ae))) (q (q (w 0x1f741f9445190ca 0x1b8c4a686068dbf 0x85c33247a987a2 0x1ea44a086df0156) (w 0x148431482cf1166 0x126422883d109da 0x114419483590232 0x1260ab86e70092)) (q (w 0x2fc25886c50f0d 0x25043ee8763015e 0x1484357861301fa 0x198210bc20f0d46) (w 0x12b416782170bfa 0x152429086e303be 0x124351863507a2 0x1260ab86e7041e)))) (q (q (q (w 0x55e07f829b0f0d 0xf9c0b086fb0a3d 0xa3c397855911ae 0x13b410786a70c22) (w 0x9342778876842f 0xf44290837d0866 0x14e214dc5490952 0x39c00c84ef059a)) (q (w 0xa6c219824d01ae 0x129c1e8852106fa 0x146a126c5490952 0x1484253824d0d26) (w 0x85c02484ed0a92 0x25041848910842f 0xd641c1861101fa 0x111c33f85f70232))) (q (q (w 0x253405a429b841e 0x83c14d865f0c66 0xb3626886448537 0x248c48880bf00ce) (w 0x3f445680fd1282 0x55c26989308613 0x18243b184b11206 0xc2444e84470a42)) (q (w 0xacc2ad890882af 0x243c1fc83190b26 0x2444268832f08d6 0xa6a184c28f0f5a) (w 0x1b9c10b804902ae 0x1a412e82cc82af 0x3f4491891100ce 0x123425983088537))))) (q (q (q (q (w 0xa3c488878704ba 0x89c24c827084bb 0x97407a8359016a 0x464107829b0c0e) (w 0x85c373804902ae 0x4b6290812c8093 0x1242ee820f0d4a 0x83c12686a482af)) (q (w 0x55e02485dd02ae 0x19c03480af0911 0x18544918941042f 0x1240ab86b50cf6) (w 0x55c2fe866282af 0xf4431b85210dc6 0x124373820f0d4a 0x55e107864a8093))) (q (q (w 0x168c0f580771339 0x6a40e78687043a 0x12402681570456 0x5320e7c20f0cbe) (w 0x6a44b3420f866a 0x55c024825d844e 0x4b60968157839e 0x1d820e7c049009a)) (q (w 0xf44024861f0a42 0xb360ab81cf04e3 0xc2600b818104a9 0xf442e5894d0dc5) (w 0xb340e78157025a 0x6941138966825b 0x12400482470482 0x472004c2cd039e)))) (q (q (q (w 0x4b400480ab00a2 0x2616681cf0092 0x962028c5050ced 0xa04230412d813a) (w 0x124126804c839f 0x55c138804d8012 0x73e0cc81ce849b 0x6ea026c04d02ad)) (q (w 0x7cc13081a50f62 0x764026415783ea 0x13920d2c009049a 0x1f540ab845d0a06) (w 0x110c24083450326 0x25940d2834d016a 0x93402684810faa 0xd6418480490012))) (q (q (w 0x124004824d0902 0x207414e84c88013 0x11d418284be8093 0x136c41d837503ca) (w 0x1aea026c51b0a3a 0x124424584fb058e 0x203418e86a70806 0x18411141578d3a)) (q (w 0x123c2468466834b 0x7ce07887c283cb 0xb1a126c3ad09f9 0xddc1b642598806) (w 0x58408e42718666 0xb363868346853b 0x892184c49b09f5 0x19c24443298222)))))) (q (q (q (q (q (w 0xd36401834580d2 0xfe609088510565 0x80c02380691319 0x1392219c11d0246) (w 0x1972228c17f0302 0x160a23ac65b0016 0x150a245c0090016 0x5f4369448d84de)) (q (w 0x23aa247c44308fe 0x11da248c45d031e 0x24c224cc4b7053e 0x8c08e44ad893a) (w 0x206c2b245058242 0x1566276850e8a73 0xd5c1a9839307c9 0x13bc1e7834e8ab7))) (q (q (w 0x168e27188b68b27 0x2a22fec0ef1129 0x191619d81f90226 0xdb233bc4e306d9) (w 0x7a33dc26304ca 0xeb41da8583106e 0x2f448a4693873a 0x1fda357c17d02fe)) (q (w 0x2234306431b8636 0x13ac27487f08d8b 0x1e1c3fd83608da7 0x133c184846286c3) (w 0xc2610382030306 0x1b7e00580090d15 0x1b8e0be818108f5 0x1b9e204840712c1)))) (q (q (q (w 0x1bee32e800908e9 0x1142386c3ef0f59 0x5fc19444518666 0x100c3b2432982fa) (w 0xacc431861e8ec3 0x1d8e0be817b063a 0x6040be801705f1 0x13f23d4c6370652)) (q (w 0x122c31f87c99072 0x1f3600880170036 0x1f7e197838906b5 0x1bba169c2d705a5) (w 0x24023fbc63b0c4e 0x180a3fdc49d098e 0x1f7c16987f704a6 0x11fc14483030f9a))) (q (q (w 0xbc431b818102fa 0x180c152847e8c07 0x18dc0c0817d0c62 0x13b42284603802e) (w 0x180e194860288a3 0x10d23e6c4030e21 0x120431a48098642 0x132430f849d101b)) (q (w 0x6c2408440903b 0x1fda41cc0170022 0x12743d0899709d2 0xc6418988390b02) (w 0x5c008801b103a 0x18c4245863f0962 0x6c3d486030652 0x180e31b80170022))))) (q (q (q (q (w 0x18de1ab839d09fd 0x1ea60c0817b08b9 0x5c245849d0c7d 0x1bba3fbc0110036) (w 0x1334274835b05f6 0x128c3fb84fb132e 0x18ec313843f120a 0x5c245863f051e)) (q (w 0x12ba3fbc0110036 0x18d43d4845f04f6 0x6040bd81c50fee 0x5c245800b0b06) (w 0x24023fbc0110036 0xbec2b08571098a 0x13a4169890306b6 0x13ec27f84cb099a))) (q (q (w 0x2c147863b0c4e 0x6c00b848b0c7e 0x58419e44c58022 0x119c3c384d106b6) (w 0xa3c008801b002e 0x118413482af0982 0x5ec31a84c50936 0x172c301828f0302)) (q (w 0x130422384828983 0x172c30184650fee 0x9a422586368983 0x180e2538460898b) (w 0x6c00883290b29 0xc3430e4329802e 0x2dc0e4461d860e 0x172c26083288393)))) (q (q (q (w 0x130615383748653 0xd1a2e5c2fd054d 0x5ec3bd46378e9e 0xa441fd477b8302) (w 0x1bbc2c783ad04a6 0x12fc17885630af2 0x187c16d84810b2e 0x1ccc39883890992)) (q (w 0x72c00b80110036 0x111c258863b0c4e 0x13b428f4291863a 0x12c41fdc51d0a46) (w 0x8ea40ec3e70fef 0x189c41cc6ef04a6 0x1d4c40646278c76 0xbc417b84bf0ec6))) (q (q (w 0x114428f862d0c4e 0xe241f381cb09da 0x132416d861f0e62 0x122c2ca8733063a) (w 0x72e00b801b0022 0x147431a82910f51 0x72c31f8523093a 0x103440e84c90936)) (q (w 0x72e39883e7063a 0x5c0bf88530425 0x1284363429182f6 0xf4c1ab426b84d6) (w 0x189e20187ae897f 0xa0c17482dd0131 0x5e417080988c77 0x5a431d8461095e))))))) (q (q (q (q (q (q (w 0xca4357862c85c3 0x4400d8017003e 0x44245859508a2 0x74412880170036) (w 0x251430f41d1838a 0x1e220e8c1d102f6 0x13fa128c3bb0e9e 0x5fc48a44518686)) (q (w 0x1f417046af82fa 0x1abc05585a703b2 0x5ec0e283d50c6a 0x7440e586330302) (w 0x4427b862d0232 0x18fa0c0c0170036 0x72c31981810b1a 0xf4c2fe418183a2))) (q (q (w 0xca40e586330302 0x89c220418183a2 0x2c2c1814f0522 0x4400d81810c62) (w 0x45a0c0c1d1002e 0x46400d817d02fe 0x45e00b83590652 0x18b419480c30d5d)) (q (w 0x6c00881810b4a 0x23342f4417f802e 0xddc35780ab0176 0xca419981cb0c66) (w 0x169408b859502fe 0x6c00880170302 0x16042968596802f 0x9642c381d904ba)))) (q (q (q (w 0x110406185a50156 0x99448f80f5023a 0x160c33d837b0b3e 0x5c131840304e2) (w 0xf9c0888374822f 0x3d43f7417f8e62 0x20b4055811d0e62 0x5c132826304c2)) (q (w 0xb0c08b893512f6 0x60600b82c9057e 0xdd40e2c3e70e61 0x72e00b826504c6) (w 0x5c132826302fd 0x161c349873282ff 0x9941308267120e 0xb0c08b893503e2))) (q (q (w 0x74600b82c9057e 0x16940c088970b05 0x24d20c0c0f503a2 0xafc16181170396) (w 0x60600b81810592 0xb0c08b817f1269 0x5fe00b82c9057e 0x5fe0bf81810b3d)) (q (w 0x12d20c0c3b704d5 0x20c20e5c0b10182 0x7c427241d18b5a 0x9761f7833c83b3) (w 0x24d41c1897b069d 0x2c2c1826504c2 0xafc161817f107a 0x1db2135c0170592))))) (q (q (q (q (w 0xe741e9801f0176 0x1e840e884fa8523 0x80c10384cf0306 0x99c14883550156) (w 0x2c2c1826504c2 0x5fc41e848b0b0e 0x5c16482bf0586 0x161a0e8c26b0b3e)) (q (w 0x5fc41e848b0f42 0x160416482bf0586 0x9ae00b82610faa 0x165c13584e703b1) (w 0x110400b826504ce 0x76414d833c83b3 0x5fc41e81d10b4a 0x5c16482bf0586))) (q (q (w 0x6a424341d18b3e 0xd6a0ecc47f08ee 0x161a135c32f131e 0x5fc41e848b09fa) (w 0x5c16482bf0586 0x5c415b83548523 0x984148839d076a 0x161c005858304ca)) (q (w 0xb0c0bf883d0916 0x74400b82c9057e 0x24d41be834e82e3 0x160c0e8826502e2) (w 0xb0c0bf883d0016 0x5c13082c9057e 0x20f424585870e16 0xb2415f82c302fe)))) (q (q (q (w 0x25d42304171802e 0x13fc24d849d1062 0x5c4267826104ce 0x5fc41e848b0b0e) (w 0x5c16482bf0586 0xa461be84be84cf 0x24d418e825d0821 0x99c2d287b306fa)) (q (w 0x2c2c1826504c2 0xb0c0bf883d03a2 0x97600b82c9057e 0x20f400585830e32) (w 0xb2415f82c302fe 0x230c00b826104ca 0x9741ce88a50b4a 0x160c0e88171099e))) (q (q (w 0x9940bf883d0016 0xb2413082c3057e 0xff445e4171802e 0x976266835e83a3) (w 0xa7c27283990039 0x236440f42678886 0xade2218199039e 0xb86104876908c1)) (q (w 0x8e647183370471 0x1652194c4f3083d 0x1652072c0d501ca 0x1c2219ec109021a) (w 0xd4a20fc7750192 0x105a1a9c8b711a2 0x1044a844878762 0x122e26787a08083)))))) (q (q (q (q (q (w 0x4a25fc3e70ec9 0x1e421e6c3dd079a 0x157c3104581853e 0x1b740ae455f8e7e) (w 0xb440d0415b82b6 0xb461fe88e08343 0xd42148c0e30521 0x1f6a1fec33701ba)) (q (w 0x221c0a08351006e 0x16360b383d30522 0xd4444f86d105a1 0x165619c83c506ee) (w 0x165e1d68823082d 0xf9615e82c507c9 0xe4417f82df12c1 0xe46375835085ff))) (q (q (w 0x25822cfc27b1175 0x2322d3c321063e 0x18e423f41e783ce 0x17a636888408b5b) (w 0x17f608a81130b49 0x2582316c2a31131 0x7ec3a145938b26 0x13bc279877283f7)) (q (w 0x110c0fd818f08be 0x110c19984990902 0x25942d286230902 0x19042408443128e) (w 0x21bc46d82a683f7 0x79e18681e68c67 0x1a431ac0670a55 0x11d2349c3f90cf7)))) (q (q (q (w 0x2182357c37b06fa 0xdb2363c65f073a 0x1c42368c33306f2 0x1b76363830105fe) (w 0xf1e36e83c70d8d 0x16c236ec7330cbd 0x1c66363870b863e 0x2c32e873d11c1)) (q (w 0xf141e4865b0e72 0x1b1c212871912c2 0x1b1e16f82ff0b9e 0x196c005887f0cb9) (w 0xbfc4b083c50726 0x1c2c21286c705be 0xc3c44486068727 0x1c2e1c9865f073a))) (q (q (w 0xf8c38586d10cb9 0xe4c1918849058a 0x1b1c1e382df05fe 0x1034162832285ff) (w 0xf1e36486068727 0x24021c9c2c10725 0x199440d85650ae6 0xf8e24e84a1061e)) (q (w 0x19f432e837710dd 0xe4c32f83e30512 0x19721c9c4650cb6 0xf8e144867d10de) (w 0x1e5a1c9c39309fd 0x217c15d46c7932e 0x150c2518885005e 0x198421f849d104a))))) (q (q (q (q (w 0xbe1c386650cae 0x256c32e837707c5 0x11941878269055e 0x19c46a43e38cb6) (w 0xb4c1598901004e 0x197433e889d12b6 0xd3c35783770b9e 0x195c017844707c6)) (q (w 0x119419a82ff061e 0xb14191865b0726 0xb1c191402f8582 0xbc33486fb0dce) (w 0xc8a017c2c1058a 0x1bec0fd86290a42 0xb04162865b05fe 0x4742e7439389e6))) (q (q (w 0x1d2a1f1c0ab01ce 0xb241f1835704d2 0x1ebc0e880f50146 0xe6c24e832306ee) (w 0x188c0fd86e70cc2 0xcd416082c505fe 0x248c2e741d189e6 0x234048806500e6)) (q (w 0x3403f8957049e 0x12433041fb8c0e 0x19041af83f50d3e 0x34412983310f06) (w 0x195c07e89410a0a 0xdf41c840498cca 0x169402280490b9e 0x5140b4860703f6)))) (q (q (w 0xe1c17f830f029e 0xc9419184f3066a 0x74432e82c1058a 0xbc33183930cd2) (w 0x1bf402e40498cb6 0x51c0e387e50c82 0x17600680150c46 0x3cc28d842f06a1)) (w 0xe6c00a800d00ba 0xc8c17f84f3066a 0x2ec2c1058a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(3,98967322140813),(4,16980287575),(5,712789),(9,119860593524869),(11,163),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,8080615255569863442484),(24,62871669666249897889898638),(26,65288783476258500376731781),(32,990910679572848773),(36,67103463603867492683513908),(38,140752388284566),(39,56631425687559),(40,636377653311096785366848798888),(42,7969822200040766210183),(46,549711573990587069691432329268),(48,126457663250599),(61,1777731),(83,117661972979867),(90,125906699329705),(92,14942159953224739758086),(99,46733941866501),(102,75564800503422440938160282),(104,207993875794555023565875363844),(112,9334881263145949888674),(114,7896021699202881994838),(130,9445872503453708992669),(139,1013428123457339524),(147,1153058958460182727),(150,25388475337674377253666820),(161,32039855016569794759639046),(162,9224371956933029240979),(166,66498963579883003948712076),(171,876630),(173,623988277361513036796581281932),(184,9798992004),(185,972894631594336349),(186,19730325510),(187,15089819494548301324294),(188,16913375373),(191,118207298977924),(192,8389304397),(195,160532187619332),(196,160535408844804),(205,810742502202318980),(206,68915560935102388437680260),(208,11953940565911451246596),(210,1035941177349046422),(222,1044928033289609351),(224,7114014750),(226,1826913),(228,14647097636781151133702),(229,14942245541958624911366),(231,8707894651364685815941),(232,571994494771528921277493387316),(233,65289853400911829846261893),(234,102266259734690),(236,1071983720209858758),(237,9298203974172413624516),(240,8744747577974843482260),(242,7181492294),(243,16040190086),(249,8449568153646822473861),(263,544758000370708461326573912204),(267,32038969428713227149287433),(284,8338887690853832376467),(285,262472003637517751443241058334),(286,75565907353110007013146770),(289,123160269340877),(294,68727664812117),(296,68725181227028),(298,8560329705974331154566),(299,8818584124655801114821),(300,16980386007),(301,6308945987),(302,67625804152854),(303,5704802357),(304,887298196832829572),(305,896305396087570564),(306,950348591616016516),(307,4685803659969039927738732335292563),(309,563009333156831302),(312,1013431976379195590),(313,55528894210053),(316,12027736550504854511622),(321,116561924366468),(322,14647138180723542056964),(323,69823657410009289765077124),(328,1013427027301343385),(331,10884056434532395089986),(333,56630687555609),(334,52228882898964),(338,117661570228358),(339,126457663250566),(347,623991603715482568025936396421),(348,6678405983748827086872),(349,15053020595190753755202),(351,923326993851793540),(353,932334193106534532),(355,16980386014),(357,6510256157),(358,50583239565332),(360,1013430327178879126),(361,6241755206),(364,47834258989063),(368,621515119063244966279559684252),(369,8265069174515779616904),(370,1153060606586691772),(374,1130524467246309397),(380,8560329705974331129990),(388,8560320682276428357652),(394,9334863232799689334808),(397,60479918317645),(404,124259512524978),(414,963854443031330902),(415,981902380739747986),(418,3911006998245939494921),(422,3911092585880715730953),(425,8597155632980245651604),(432,9445858922276820926486),(433,12550717590),(437,14966907031),(453,16980492513),(454,68010194866584508416868499),(455,17614299425299583302709274226899599426),(457,76473081472790578552537140),(459,9224389968032534331579),(466,37782842991582287959179322),(476,9335092956520913322141),(483,6641264763532747374617),(486,995412629462950021),(490,8389435477),(496,9445872513899338244253),(498,1135030266232430748),(505,3911115110478942584863),(508,8191322758101015404552),(509,15973744862),(510,990910679572979859),(525,2515281263158786803703400460992540),(527,46733808017437),(537,3173137247392520937492),(544,92368775725188),(546,15436906723),(548,3726688205987186515988),(552,563009332754030613),(564,9297920205609078169724),(570,117661972725812),(574,1071984270166769833),(579,68725986951245),(580,3911006998245469634564),(581,8389435443),(582,59380540940373),(583,8781690636507039613100),(584,584377824763664348869828092066),(585,53332018634781),(586,3959857172),(587,8389353557),(588,1044962122311327951),(593,68726255534157),(594,1639378441399468125),(598,37782953550431946211999750),(599,138554371571884),(602,1823994134176776196),(607,118211795427423),(608,69521425950599287017750662),(610,65289853238766846809251877),(619,9298203974172413362340),(631,1031444175731146949),(642,1677901829),(644,55530035027973),(658,1751936540138848260),(659,1126030754565472278),(660,1769950938648330244),(661,1787965337157812228),(662,68726389776469),(663,26106216506),(664,26374651962),(665,1842008532686258180),(666,7748447747163028619411),(668,217711691776092),(669,3350793),(670,3318031),(671,3350799),(672,81919454994457),(673,59380540940356),(674,3350805),(676,139104060448981),(677,2435078314016926384132),(679,3219749),(680,3252517),(682,3350821),(684,139104060407996),(685,623989487615682896509439017108),(687,2211037692068312745356950201974790),(688,14352044320389790793794),(689,14499618272979467206722),(690,26575978554),(691,119860593524904),(692,27112849466),(693,27448393786),(694,999917329072046230),(695,8449599696438547423365),(697,3252549),(700,307042378892567893171361120322),(701,1044961022799651021),(702,14610298737421724516418),(703,1071984270167023791),(704,8523409190731657134287),(705,954843394345042004),(706,8560320698774942154901),(707,1134987379439861884),(710,557138307531822040482724389012),(712,37782953730596274151374906),(713,4645228938148338070026940874915892),(714,68010157995618205814718616),(715,68725986992205),(716,3285357),(717,127005942423702),(718,64381978300462753186365464),(719,8449622214436684669076),(720,65287897906426778783719557),(721,972894631259168916),(722,810728206269186100),(723,8302016732799110881332),(726,8523413684432390684752),(730,3911007010340231757828),(736,591772819168574007600271163458),(740,9335097462319832539309),(741,126457864577158),(744,99517144924293),(745,887298197302730884),(752,1024107),(755,70427603671345663134802062),(756,4624924244112600478662396315099268),(760,91263022112793),(766,968372886065676340),(767,76170886956420412948971652),(769,9335083949870273822884),(773,1013408883010674740),(779,20605265262195205814174196290206318620),(780,810695765172363287),(782,999917328668999823),(784,15053034108739421585474),(786,140754468700333),(787,123709488275606),(789,68726724927508),(790,1040450275608535175),(791,382835107867820037),(793,8486502193434690511054),(794,14647012045845893816324),(795,68725651447828),(796,16039903312),(797,7822306784350103994500),(798,47833252306965),(802,118207835963539),(809,810695765172363272),(812,77380587534781988810170516),(819,7342632901535245418628),(822,1130504673687732372),(824,7969952807730374058131),(826,9335079445721628975314),(827,999917878962077875),(828,959359089875525766),(829,1787965337627672585),(830,1035926876180766772),(831,450407795049865241),(832,60479381307469),(833,2515281262251981731506388558430236),(835,11342651527),(841,982991494508626301790850326546),(852,477436538565943300),(854,8264952076524132671509),(855,1013429225250824244),(856,1044962122311188615),(859,828760199112368275),(862,1135008823070654488),(863,56631157776466),(864,12349513878),(865,8560320698773867970640),(866,954816453155651664),(867,37783027526586915875291202),(868,436896997308620825),(869,46733204037657),(870,972895731106570438),(871,51682885394454),(873,563017580701925442),(874,1134975281656963092),(875,29138736021509),(876,60480052568134),(877,8302025742199402438809),(878,123157382660148),(879,139103254085719),(880,1008894837485469724),(881,127558852591779),(882,1139514072368562330),(884,621503028255454755554388623508),(885,689132662241525788),(886,16779034735),(887,3911115110478942584890),(888,3556933651),(889,959370087072440467),(890,990910129817165977),(891,137453852524624),(892,11990775497364351410180),(893,139102583685172),(894,12416393268),(895,101715295805468),(896,8389435484),(897,6644211732),(898,60480052314163),(899,116010826121366),(900,46733808001044),(902,463924093771833366),(903,972894631594852445),(904,139104194666718),(905,32039670540121858879045636),(906,544758907138954726934582444164),(907,1139514621721690274),(909,68726725320740),(910,101167217803412),(911,1139514621251829917),(912,486444291267928132),(913,137454121795771),(914,851279296895164548),(915,69823915709446375725146274),(916,32039854985043497655377971),(917,1139534965237235890),(918,119688268305299409180672066),(919,26575978527),(920,794718),(921,794716),(922,138000387637410),(923,10133643272),(924,810733705034899477),(925,1026919676791791668),(926,10133643284),(927,1324114921872998406),(928,103366442524836),(929,70126220951326327857029282),(930,563000536660877337),(931,6641584539998488272921),(932,794691),(933,68726725320772),(934,851279847053607069),(935,8389361747),(936,68725986992196),(937,55531042111558),(938,8560320698774472466596),(939,756695457309204614),(940,828761849185280148),(941,382835108740366361),(942,1035883995226906644),(943,71939609680743873169309783),(944,123709488275609),(946,122060220833945),(947,8560320698775009263749),(949,29138735923205),(950,68725651185684),(951,29138736037907),(952,68725651382341),(953,137454121820307),(954,46732801359901),(955,15973728443),(956,140754468782254),(957,127558718431395),(958,68010194893611054185111712),(959,633901773896604307323291893920),(960,127558852845743),(962,60480052420678),(963,495452589698629654),(965,1044962122512515238),(966,117657945956485),(967,1076487317018214562),(969,1013430327178879174),(970,118761685827731),(971,4095641104608263684154),(972,56630419439654),(973,65894242622850078675615876),(974,7969961814928219381896),(975,118209849475225),(976,8389607525),(977,1071983720075149383),(978,68726255288356),(979,7969822190145161576581),(981,127005942497455),(982,56631157776406),(984,1044962122310688903),(986,619037123143232545580559597714),(987,968391031027835033),(988,120410953269398),(989,1040432680938946695),(990,60480052453414),(991,68727664713757),(992,1135011021691650204),(993,8449437547608159715461),(994,131403989008559),(995,9445872480361213501602),(996,130856782897244),(997,1013428677844287638),(998,139104194666711),(999,56631627538470),(1000,9335065929974743187604),(1001,7969952822021810364549),(1003,125355601207437),(1004,63777626147688221615734916),(1006,50033617788953),(1007,51133398310982),(1008,68726255394893),(1009,92369245626500),(1010,810732055700734004),(1011,66498779058364432614293574),(1012,846777897163571333),(1013,125906229338245),(1014,6510116872),(1016,4612176960270029570106),(1017,17181941982),(1018,15053020599039849799746),(1019,15034204271),(1020,53332488708127),(1021,11954053169646232240198),(1022,25994340227052891329839108),(1023,53332421550111),(1024,17044108115987),(1025,46731324760083),(1026,130307430523052),(1027,454892702778163205),(1028,68010268698602297154076817),(1029,6510256205),(1031,16913301571),(1032,68725986992208),(1033,2064491),(1034,68726255525973),(1035,6510190621),(1036,8389484636),(1037,8389361723),(1039,103366241058964),(1040,1135025313731870844),(1043,15089733919008555704326),(1044,168797668150216573936684183442075429158916),(1045,55531914666061),(1046,990910129817288852),(1047,108312969494662),(1049,138555244151006),(1050,76170185763930494244798588),(1051,8117535783463230546077),(1052,32040039506532928642973762),(1053,16845684886),(1054,981902380337037398),(1057,1153060608667254963),(1059,137453853335751),(1061,68725987065941),(1062,68725987065885),(1063,999917328870326343),(1065,959366236432547868),(1066,7859209291242790887558),(1067,999917878962077831),(1068,127008962560169),(1069,64382089111547529435299997),(1070,6510207044),(1075,101167016566953),(1076,68727664648262),(1077,756690509506453525),(1078,53331683303455),(1080,15235219606),(1081,12349390871),(1082,71335072983970160288530573),(1084,8389435460),(1085,55531042029576),(1086,32040113293506474567811130),(1087,999917878962176153),(1088,53332488675359),(1089,6198795139783477764230),(1090,6913015887),(1091,7969822190145161560199),(1093,756691059329900678),(1094,53332153073695),(1095,972895731307823254),(1096,815243902068105350),(1097,9445732866023583219874),(1099,46732801155094),(1101,8389402701),(1102,56630687506451),(1103,990910679573217413),(1104,7268863942938726662278),(1105,29139004497942),(1107,1712195),(1108,981897982155882520),(1109,1139548160517439581),(1111,774712055513161878),(1112,15033761879),(1113,56631627538511),(1114,972895731106570390),(1115,972894631594926228),(1116,131398552535110),(1118,999917878962176135),(1119,8191327264457945718919),(1120,70126147164364328817426564),(1121,9999654962),(1122,8191322758109539254407),(1123,6510329935),(1124,1139528917520195737),(1125,544759511306622050728527675537),(1127,990910679572709523),(1129,1040457421158686884),(1131,161635122266199),(1132,138554371571901),(1134,14966071376),(1135,69521425955105635693084806),(1137,959366236768223379),(1138,7859141737249454194841),(1139,101166211055763),(1140,1134991228871409788),(1142,8560068465856640852101),(1143,123709488152729),(1144,8449626711987856973988),(1145,16040902799),(1146,6510272543),(1147,127005942497449),(1148,55531042127892),(1149,828760199111319572),(1150,9445746396616225054880),(1151,8560329680132989329570),(1152,11953940565911384195142),(1153,60480052543575),(1155,139103389237426),(1158,8560329682881768399010),(1159,262472306053458110236139733022),(1160,56630687973398),(1161,55531914502212),(1164,65289927187903518518485139),(1165,69823804902881143901438114),(1166,9335178530961348853917),(1167,1013428127752831126),(1168,1013429776952729733),(1169,47830836387848),(1170,6510329933),(1171,15053020599040118112285),(1175,130857387729065),(1176,3689646081457730502662),(1177,58278008905734),(1179,262470492037476332790507159556),(1180,876641),(1181,122060287959187),(1182,12147957910),(1183,2150173130585465956269840052797468),(1184,47830836387860),(1185,103915929854108),(1187,8560329705974398263431),(1188,119687567288493311217205314),(1189,68725181423645),(1191,64381941429492603098791988),(1193,117661570228361),(1194,7969822190145161552008),(1196,65289853400915678338285701),(1198,269899643983874462136911577092),(1199,9335083949870810767524),(1200,981897982156111924),(1201,8191327264456402321558),(1205,160532187619349),(1206,117661570228375),(1208,76472970796814341418229908),(1211,1328598175166021636),(1213,1810529),(1214,11073396756),(1215,46733808017433),(1216,56631157776435),(1218,126457663250575),(1219,10773353456489376153604),(1220,3959857188),(1221,55531041890329),(1224,138555244265696),(1225,15053106172381042032706),(1226,15089828501747556081668),(1227,8389492795),(1231,1135026966690889852),(1232,65287897906426778783719559),(1233,6375989316),(1238,1324114921872998423),(1239,59243416400319521383055493),(1245,68725651185700),(1246,4612176966318283071541),(1247,810700165568127028)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2710595,get4 s2710595 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2710595 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132424e88590cc1 0xa94320851f0962 0xb14187804900ba 0x198c1c9866903a2) (w 0xbe279865b005e 0x87a024c7390c6d 0x21fc02ec4e30dfa 0x12420186af0222)) (q (w 0x2c32e83bb029e 0xdd2024c3bb0dba 0x9e20a3c4e30436 0x74615782b50096) (w 0x7ee2218481128d 0x88210dc2a306e1 0x1f4a127c1f90226 0xfac37742c981ce))) (q (q (w 0x1f2c398865e85ff 0xccc1bc836f07ce 0x3b44a743258222 0xe4e31a857c8723) (w 0x20b21f1c4f30a35 0x71432f42818502 0x20a414e46298806 0x181a31ac3890476)) (q (w 0x19c31a869f87e2 0xc7439883f900d2 0xccc1ac86650cae 0xc942e782cf0c52) (w 0x19a43f985210cbe 0xa7430346358c52 0x1984277882d0156 0x147425884c9093a)))) (q (q (q (w 0xc7439882c1057a 0xc942e7839d0c52 0x13dc32f85230c6a 0x28408b46358c6a) (w 0x1f2c45e889f06a2 0x18d408bc33306ee 0x145a31ac39d0c52 0x197c291831d0c72)) (q (w 0x1b460b484348c73 0x18e627b849d0c71 0x10d2188c31110d9 0xe7401783770c16) (w 0x185a373c6290682 0xa0433086390dda 0x195c1c8861782fe 0xd041c3814f0cca))) (q (q (w 0xc7439883f1028a 0x18a430386e70cbe 0x55404b4145873a 0x4541ba805b0126) (w 0xfe403285b1028a 0xbc373865f063a 0x173c19983410736 0xbe1ce8629064a)) (q (w 0x18a419981151189 0x34404d8616828b 0x199432b80f5023a 0xe24178814f0682) (w 0xfe403380690e62 0x5141c88333063a 0x18d401789610cbe 0xc942e7839d0c52))))) (q (q (q (q (w 0x1a0c27b85228137 0xa2418282d30a2e 0x1cc41c4809b06ea 0xd0433286570cbe) (w 0xbc4314814f0666 0x26e31a802f12c2 0xddc138860b0ef9 0x18d401789610136)) (q (w 0x1cc2017c39d0c52 0xbc41d883a11072 0x45c4b086690cbe 0x195c01784f309da) (w 0xe7431483590cca 0x2004349402f8c6a 0xd642be823b1052 0x1a7c1fc806700d2))) (q (q (w 0xe8c1d9831d0e62 0x199432b865f076a 0xbc2f686290666 0x165204dc3250b9e) (w 0x34604d8325005e 0xea4056867b0af9 0x19a408e8121077a 0x258417883050f9a)) (q (w 0x18d4332865701a2 0xc942e7802f0bda 0x1f2c07a862904e2 0xbe04d83770666) (w 0x26e01d82e90505 0x34608681090b05 0x195208bc87505dd 0xc0c42341458012)))) (q (q (q (w 0x3ec2444155854a 0x3ec29542e981ee 0x94c297439b81ee 0x1a14004866a8b07) (w 0x185e0d682248b2b 0x1b04120820909ad 0x136c0e38443072e 0x296052833b066e)) (q (w 0x7c4052873509c9 0x71c0e6801b0886 0x85406e8584814b 0x7540cb845d03be) (w 0x6c0f88443035a 0x28411241cd814a 0x852104c1cd03e2 0xe5e0cb845d03be))) (q (q (w 0x75430b81130549 0x11e41828209072e 0x6c05281cd08f6 0x6e0f88443002a) (w 0x854257824103a9 0x11742c2827f072e 0x6bc131819908be 0x11e423b857f02fa)) (q (w 0x29600d81f10886 0x12e405387170199 0x110c2e4890709da 0xa0a053c0a503e2) (w 0x12bc0ed845d0332 0x1cd4272833f0582 0x29c00d81f10886 0x65c2c28396814f)))))) (q (q (q (q (q (w 0x29c066c1f10886 0x185c4b6847a814f 0x110c05381ad0976 0x29600b80a503e2) (w 0x29e22f876704c1 0x29c0bec19902e1 0x11ec02f8224814f 0x7c422180a7035e)) (q (w 0x29605280170036 0x5c221801b014d 0x73615186b0814f 0x85422e8241095d) (w 0x98401f882f04fe 0x6640bf42098886 0x3340ea820908be 0x7c423d86e3035a))) (q (q (w 0x2940e680a70036 0x140c25742098886 0x854009833909ca 0x117c22e858504fe) (w 0x7c406682630332 0x110c0e680a70036 0x6e0528209053e 0x440bd877b1181)) (q (w 0x2940e680a70036 0x83432240118886 0x29619c872a8037 0x664009827f0c05) (w 0x33619d8906814f 0x110c05280a702fe 0x5ee14f82a303e2 0x16ba104c0eb0085)))) (q (q (q (w 0x892106c0110902 0x7a219fc1f10226 0x1d34175814d011e 0x3ac104821508c2) (w 0xcfc131819904fe 0x7c4221820d0106 0x44239846f002e 0x178a047c2c10546)) (q (w 0x2ac24d811d09f6 0x139c23082e1042a 0x98c272819904fe 0x89407a811306d2) (w 0x5c0f88443043a 0x23c151801108e6 0x2364230408f82f6 0x6643e187e9007e))) (q (q (w 0x7c4221824f0cce 0x8260088473002e 0xce4106c4f309c9 0xa7c0f884430026) (w 0x6c230433f811e 0x5fc141833b04ce 0xa8c0f88443067e 0x6e0bd808f0412)) (q (w 0x19542f583bb09f1 0xcec106801c8413 0x139c104420d83e2 0x4c075833909ca) (w 0x236410a820d04c6 0x23c00d849b08ae 0x5c24081f10886 0x5ec14f82a30022))))) (q (q (q (q (w 0x23e127817e8037 0x191a0bdc7eb0452 0x1204151817b0036 0x191a00dc01108e6) (w 0x199a0bdc0110902 0x7c43f582290d6e 0x83600586488413 0x5ec00d80110902)) (q (w 0xcc4178895c8037 0xa9427e84fb00ce 0x974090835f0a0a 0x8943af80f500be) (w 0x190c2e680090caa 0xa2424081f10886 0x5c239820908de 0x2620bdc01b0022))) (q (q (w 0x5ec3244085810a 0x4a0bdc0110902 0xa040e7839505d6 0xd541ee814a8413) (w 0x99c1cc828384f6 0x98c08988e30472 0xccc42a84e50412 0x6c0bd82a3053e)) (q (w 0x6e00b81f10886 0x5ee1cc83330505 0xe640bd84090039 0x44c471823906ea) (w 0x7c419984e50036 0xbac46c417b8886 0x6640e782150a02 0x145423f42098502)))) (q (q (q (w 0x98e08a81af06ea 0x5ea104c0f10411 0x98c104817f01ba 0x7c4221833309ca) (w 0x185c0ea417b8036 0x52a104c01703e2 0x8240cb8215048a 0x7c447182390732)) (q (w 0x8e6221877301ba 0x8dc0ea87c5091d 0x7c4379875904c7 0x1dcc06e801b002e) (w 0x5c48d42678886 0x8dc11c801b0432 0xa0e13384430ee6 0xc040b6842b0719))) (q (q (w 0xb84049809104f6 0xcdc141824503ba 0x3c03e80a30ee6 0x99c10c847f03ce) (w 0x16bc00a801b0886 0x4424082390212 0xf4c21280848147 0xd541c18429079e)) (q (w 0x85422c819706a6 0x5ec0f885af0146 0x8e4084807d066e 0x3c00880150902) (w 0x13d448d408581ba 0x11fc27982568147 0xb840e78261035e 0x65c10a824503be))))))) (q (q (q (q (q (q (w 0x6c00b81f10886 0x5c05141dd810a 0x110c0f884e50036 0x8dc0be82148147) (w 0x28c23881af091e 0x21400d801103ba 0x28e22181f109ca 0x6c00b878f091d)) (q (w 0x1d64131821082fb 0x7c422184e50146 0x143a051c01b002e 0x1fc426441dd87b6) (w 0xfd415685270962 0x3f432a835d06be 0x192400489230fba 0x4424085cd0c86))) (q (q (w 0x28c19384db02f6 0x1204302817d0462 0x65c478417b8022 0x894086817a83bf) (w 0x9ec0ef81f1035e 0x1fac0bd42378886 0x5c051823704ca 0x110c13d81df010a)) (q (w 0x874105823c8147 0x246c0d781f109ea 0x3c407782bf035e 0x21400d80170146) (w 0x110c13d81df0582 0x12dc19480188147 0x6c0d7847f02f7 0x82e22181f10146)))) (q (q (q (w 0x5f211bc10d0f75 0xadc10a84a90482 0x5c40788199039e 0x7c422180a30416) (w 0x247c1c24085810a 0x5c2051c33b0f2a 0x7c43f58229046e 0x8fc122820882fb)) (q (w 0x44c49e80a2839f 0x148a051c0850036 0x11c43bb85190806 0x7c410484f5044a) (w 0x21ac128420b8022 0x12040e782378bd6 0x65c10541cf8022 0x19540f881cf042a))) (q (q (w 0x120432480a302fa 0x4820cbc0110016 0x65c07a8605069a 0x1924051817d0b9a) (w 0x120400581570c86 0x120404286470022 0x3540be40a38022 0x5f60d7822481ab)) (q (w 0x195412885eb1122 0x120404281f10c8e 0x65e05180ab0022 0x65c07a811d0b99) (w 0x120405180ab01aa 0x3ac0b840a38022 0x86407040d581b2 0x1b940ea40d9835a))))) (q (q (q (q (w 0xfc0a484610952 0x12ec38b821501aa 0x66405380d908fe 0x110c052811502e2) (w 0x28c00d801703e2 0x175400585d6807f 0x386106864681b3 0x2140088481007e)) (q (w 0xfc08980e0807f 0xfe04280110902 0xb940ef40eb927a 0x1004104801d048e) (w 0xdd41c284f1083a 0x29419d879509ca 0x21401f80eb01c2 0x28c00884810036))) (q (q (w 0x143a0a4c44303e2 0x5c20cbc50b084e 0x29420480a702fa 0x1204042803f01c2) (w 0x110c0f880a30022 0x9641c240a58292 0x3ac07080a506e6 0x6c04280a3007e)) (q (w 0xdfa008c0110902 0xdfa00dc19703ba 0x11744af846f0716 0x6a01fc4a70886) (w 0x75c393408589da 0xa8c01f80850e4a 0xfe25380110886 0x142c00d851306e9)))) (q (q (q (w 0x18ec045401b89da 0x6c392895f08c2 0x8bc099813500c6 0x216423f84b90446) (w 0x5f427181f7007e 0x129c0d780110886 0x15241c1401b8032 0x6c08681150702)) (q (w 0x16ba00dc019094e 0x118400382ef0642 0xe041c184ef079e 0x64008810d022a) (w 0x88a01fc44310b2 0x440d78063845e 0x1902045c859010b 0x6bc11281eb0402))) (q (q (w 0x148c26e851a8147 0xde41be8243044a 0xfc0d780190116 0x22e0b880170036) (w 0xe141178707123d 0x6bc11140a58702 0x16e41eb88ca814f 0x1abc350894b0bea)) (q (w 0x12b2075c00b11de 0x26ec27f80b703fe 0x232c2fb41358c6e 0x4d41ce83ad0b76) (w 0x190403d894b008a 0x4cc09780eb0caa 0x6bc42c80a5014e 0x22c323801102e2)))))) (q (q (q (q (q (w 0x5c00d8019007e 0x8ba01fc17110b2 0x7dc112821d021a 0x12e401f84ab03aa) (w 0x44221885908fe 0x5c0b88019035e 0x22e1b181d4807f 0x12044698781031e)) (q (w 0xe042778063014b 0x6bc151805f0022 0x18e0b8803f002e 0xdf429182430a39) (w 0x66c255845b08de 0x6c00c80110886 0x5c401f82a3002e 0x2642053c06309de))) (q (q (w 0x29c22f846f1076 0x6bc22184ef06fa 0xfc02f80170036 0x88a00dc06302e2) (w 0x80435740a780be 0x754255845d0306 0x4422181eb03ee 0x640d78781044a)) (q (w 0x6c1bf805f002e 0x5c401f80630546 0x147c20e851881d7 0x3ac237883b025f) (w 0xa8c0d7801b06fe 0x6e0b8803f00be 0x1204457818f0379 0x17c031801b01d7)))) (q (q (q (w 0x6e0b88017007e 0x60c0b8805f0145 0x5c402f80eb0022 0x64255845d002e) (w 0x1e04045844302e2 0x5c402f81af002e 0x7dc0f481d4807f 0x17c00b805b044a)) (q (w 0xfc2378171035e 0xa8c290840a80c7 0x6bc41d85190a3e 0xfc237817100be) (w 0x9ec10184748117 0x106409c80ab022e 0x22c29184230842 0x89428f851903d6))) (q (q (w 0x6c00884431076 0x5c07580570546 0xfc23781af00be 0x5c400c80630956) (w 0x5c402f80848037 0xb9c248401b8036 0x120422180a5044a 0x6bc00b805f0036)) (q (w 0x1c8200dc1710032 0x39c161403f84de 0xf3c2b3406381ae 0x3742ce4085878a) (w 0x13fc16a86ee8117 0x13d43a140a39036 0xaa42d640a589b2 0x134421e835f0512))))) (q (q (q (q (w 0x21f2075c453089e 0x249420984150742 0x72c19688f8822f 0x1a42a685530a4a) (w 0x199429c413380ce 0x30405886570a56 0x132c45c851e8163 0x10f43d1413589ce)) (q (w 0x526088833c8273 0xe420bec3ff058d 0x3a404540ef81de 0x65e185861c8117) (w 0x14e20cdc25b0509 0x206405141ad9032 0x178c06186688147 0x56c0eb815c835f))) (q (q (w 0x7840ad4007800e 0x3400d415b82f2 0x110c42c8255002a 0x5c20aec2c1057a) (w 0x70c3e041798026 0x13a41c484fc837b 0x75e005868c839f 0x77600a81130981)) (q (w 0x77e2018521086d 0x233a0f0c4031179 0x2434741e981b6 0x5a40ef41ff8016) (w 0x77e0ff869b07b2 0x82600582590d35 0x82e18f84010869 0x824347837703bd)))) (q (q (q (w 0x77c004869a83bf 0x77e2df82090d1e 0x82632a80090c8d 0x68615981a10561) (w 0x85634a800b0d41 0x1ae210cc37d06f6 0x246410a42398f5a 0x86409484690ce2)) (q (w 0x8f62e888e88433 0x1d6411a81bd03a9 0xcdc0fa85350de6 0x17443438586846b) (w 0x8b411e863f046a 0xd211ac00b0d2a 0x50447482c909c6 0x2524493423f8276))) (q (q (w 0xcd41e286da8483 0x1a8411681448487 0xf3c122c6f5045b 0x163411a819c84af) (w 0xd5c350827d04ae 0xf3c2d1859f0dea 0x6761be80e90c7e 0xff44728055105d)) (q (w 0x138c1be80e906ae 0x15635582450db6 0x10143b281450d41 0x1aac121819d133e) (w 0x8fe074823e828b 0x6f437481270d99 0x1a84200863f085a 0x8640a04127846a)))))))) (q (q (q (q (q (q (q (w 0x22fc45081270276 0x1a843db83330802 0xf4c1148145046a 0x90c0ce899f00aa) (w 0x15607486ab06fa 0x49e08c86bd047d 0x51608c86bd0d81 0x156c04682df0125)) (q (w 0x5641f2816f037a 0x239441787d70082 0x42408687eb0fd2 0x3a411e88e903e2) (w 0x4a40958055081a 0x8b2020c127028a 0x8e2046c04106f2 0x186c07a87ab07de))) (q (q (w 0x15431f885b043e 0x7c402083790d42 0x8d432a4055811a 0x1041bc86a100aa) (w 0x1e7c350404181d2 0x7c402086950016 0xcac19681428083 0x88202ac34b068e)) (q (w 0x1af4020408d83e2 0xcec3e540418232 0x1c4a093c37b0216 0x9bc1a588f905b6) (w 0x121a095c48d0253 0xfb41f482bb0fea 0xed437541439326 0x196c18e84110fce)))) (q (q (q (w 0xa3c1e34145851e 0x9743d041598b9e 0x9b43f082b4833b 0x86613e8356837b) (w 0xd5c1a8803b041d 0xf4c0f480ef0b4a 0x3be1f886ee8077 0x6e20f4c11302fd)) (q (w 0x6a4240890d031e 0x83e03a85b08373 0x173a110c1a9036d 0x19410787e50242) (w 0x83e2cd80f50442 0x1bec075849d0cd1 0x4540bf40eb8cba 0x63407a80eb049e))) (q (q (w 0x19840d4820f0306 0x5fe311859b0372 0x246c25c836b0a3d 0x137427081f703aa) (w 0x6a4311817f11ee 0xbc36e417f8b36 0x24432d85ed0c16 0x15a401c81cb0172)) (q (w 0x8c432b86650376 0x188c25c81e703aa 0x19c032811d001a 0xdac23e40398242) (w 0x3d42d880390a3e 0x188c05288ff044a 0x5fc37e85cf0352 0xe447685b08073))))) (q (q (q (q (w 0x20ec28f40398352 0x173c32b82e88123 0x5fc01086650dfa 0x189c36e40a58c0e) (w 0xfac41440b9805e 0xc7420b873110ba 0x127c33482590cbe 0x15340c384530f4a)) (q (w 0x47432b86650b06 0x6e6330812100ce 0x17b4056c0ad0689 0x6e4134804300fe) (w 0x181c08e81210156 0xe40d981b5014a 0x173c2d886570042 0xe6332817f0dfa))) (q (q (w 0xad42bb82f304f1 0x10e08d81770562 0x1a409984d1130d 0x10a052c12311f2) (w 0x11941ac81b901f6 0x195c39d80a50182 0xe42fe80b90cb6 0x5fc37e85cf0cc2)) (q (w 0x7e411240398c0e 0x6ea021c5fd0b4a 0x1204021819500ea 0x6a401c85b103f6) (w 0x10e1b482248073 0x5ec47f818f0375 0x12040ae82550f62 0x11d43118443125e)))) (q (q (q (w 0x3aa052c1a90072 0x1ec40dd86190306 0x294330865d04aa 0xe40bf86fd0b9e) (w 0x19432940b98352 0x10f422781830376 0x19a424e865d0172 0x19840d480390df6)) (q (w 0x5fc37e85cf014a 0x108c2d385e68173 0x554291805b07fe 0x1bec23f851f0a32) (w 0x1bbc3ee860680b7 0x12c426483130632 0xea075c6570cca 0x8943c685e900b2))) (q (q (w 0x137c210841d0bce 0x16c291842309c2 0x3ac23a851f0a32 0x12742d889970172) (w 0x1bec33480a50cc2 0x173c0d480390cba 0x1e8201dc17f0dfa 0x294330803b09ce)) (q (w 0x190401c86fb0cd2 0x75439a87228073 0x100c425865e8077 0x3bc425405987ce) (w 0x16e3ff82530b2e 0x48c09080fb02ed 0x200c15d857d0cf6 0x195c332805a814b)))))) (q (q (q (q (q (w 0x44437e87a680b7 0x199a05cc16706f6 0x21fc27180b90dfa 0x188c1bd812711de) (w 0x199439680b08173 0xa3415940b18cae 0x3ec1cd80b10626 0x195c09181210182)) (q (w 0xa340ba846c81d7 0x2c41a340ef8966 0x157407787130e5a 0x1a4033867b096a) (w 0x2e42e7880301d6 0x16402d865f0302 0x11d433186570cca 0xe402485ed0682))) (q (q (w 0x16612c86688093 0x1d4c02dc6ed0af1 0xc7446e84ed0cae 0xdd2058c6690cbe) (w 0x444058828900ba 0x2374188880b0ffe 0x11d402c865f063a 0x29202cc0490682)) (q (w 0x1763ff880b0622 0x173c02e82590cbd 0x1994024866900b2 0x1261a084750cae) (w 0x181a02cc0df0b41 0x103c0a240498092 0x1bec334839d0cba 0x2204446865b064a)))) (q (q (q (w 0x181c32d83250cba 0x12401c86630b9e 0xed40518416814b 0x197401787328147) (w 0x2c6024865b0cbe 0x2e6159867b1291 0x29408c81590161 0x29601c86630cbe)) (q (w 0x26fc1c4829b121d 0x29420686570cca 0xbc32e828f05a6 0xe433180490cb6) (w 0x3ae1be870e8163 0xc3c21a816b0b61 0xdf40758269055e 0xf9c05280b10b9e))) (q (q (w 0xbc32e828f073a 0xe433180490cb6 0x132c44286d28163 0x19a432b84fd09fe) (w 0xf9c0588663058e 0x58a058c039014a 0xbc4043c087013e 0x14f415380670cf6)) (q (w 0x48412981ad0ad2 0x181c1638669023a 0x100c0f0836d01ea 0x1994017862706ee) (w 0x12432d80390cae 0xbe2e780b1014a 0xe433186190f59 0x12c40cf8090813f))))) (q (q (q (q (w 0x27a048c46708d6 0xbc32e85cf0162 0x197401c867c805f 0x12432d802f064a) (w 0xcbc24e86c6813f 0x198404f835b0db2 0x10144b08593059e 0xe4331865707fe)) (q (w 0x1974052837d0162 0xbc19286fb0cd2 0x24204fc0490cb6 0x1afc3d684d101ea) (w 0x27c32e80b1051e 0xbc19280390cc6 0x4f2017c0490cb6 0x1bf43ec80e700ee))) (q (q (w 0xbc19b86230c82 0xd7c07a80490cb6 0xbc199865d064e 0x19f4024865b06fa) (w 0xbc199865d0072 0x2442048c0490cb6 0x19742e783270c32 0xbc19980390cc6)) (q (w 0x29404880490cb6 0xe64cb83a4805f 0x2612024c3d30da1 0x101441e4091860e) (w 0x37441a409f87fe 0x2c600481d6814b 0x5c2075c07f0125 0xf3c10c40ef8436)))) (q (q (q (w 0x516336802e8267 0x5c20aac40707c5 0x7a206dc0ed01b6 0x2c2f94159822a) (w 0x2c347415d8bea 0x1042f141638d36 0x5de005868a82eb 0x7fc34d417b8d2e)) (q (w 0x6b636f869682ff 0x1a620d9c3af0d11 0x2bc49840b18162 0x138c02141b58406) (w 0x6e613f80128087 0x10ea0e5c4cf09f5 0x133427d41d78642 0x7a624e80c311f2))) (q (q (w 0x3ba0fdc3210acd 0x7f43a340ef82b2 0x83e24e871a83ff 0x164210cc3cd113d) (w 0x183a10dc4ff1036 0x43c0b842218016 0xffc0fd410f850e 0x5ac21b843b11fa)) (q (w 0x43c085828683f7 0x1d2c262820e821f 0x9bc3234229893a 0x10541c48682845b) (w 0x4e009879a8463 0x7600e801902f1 0x1b420bcc16903ad 0x6400941d78642))))))) (q (q (q (q (q (q (w 0xf2c1ed801c8027 0x23f41ff801c8033 0x80a0bcc179086e 0xc2211ac74b08a2) (w 0x122c11a423984d2 0xe6c3b74235893a 0xfc415d857d0a66 0x8fe3f4802e847b)) (q (w 0x47e03480bf023d 0x134c26884490eb5 0x21c08e42438186 0x1a4033867b0736) (w 0x20dc11e802e810f 0xacc284826900ce 0xe742078901055e 0xe6a11ec34105a6))) (q (q (w 0xac40918121005a 0x14fc2b8823d010e 0xb4c15d85610afa 0x21e18883f2805b) (w 0x191c188802d0e65 0x1924321865100ba 0xfca016c2890d92 0xfac01685eb102e)) (q (w 0x1cc432186510622 0x8260058208805b 0x220a016c02d0c09 0x4ec0a088870216) (w 0x91633d876a847b 0x18ca12ac3ed118d 0xba12bc2c5080e 0x7d401741f183e2)))) (q (q (q (w 0x986394820283eb 0x4ce1be80e70265 0x98e35d80090d21 0x474119815f0381) (w 0x62c017415382a6 0x706109802e8317 0xba109c6c1005d 0x3a401742118422)) (q (w 0x3ce0fe80f281d3 0xba06ec0dd005d 0x64401740f181e2 0x89e113802e8323) (w 0xba0c9c193005d 0x7f411741998332 0x8ce124802e845f 0xba123c247005d))) (q (q (w 0x1d3401742498e82 0x99e3ac802e84cb 0xba13cc717005d 0xd4017427b8f8e) (w 0x9fe38a802e806b 0xba141c81f005d 0x214c017428590b6 0xa6e448802e850f)) (q (w 0xba14fc71d005d 0x24f401742a590aa 0xade0fe89428553 0xba15fc1fd0d59) (w 0x2d401742b98572 0xb264b8802e816b 0x142167c1fd0629 0x7f4003405183fa))))) (q (q (q (q (w 0x6be0fe81ae800f 0xba045c08b005d 0x7cc01740d581aa 0x46008802e83e7) (w 0xba0adc1fd02b5 0x104017408d811a 0x5d60ba802e8083 0xba072c0e5005d)) (q (w 0x1c24403402f814a 0x13543ad40a584ee 0x9e01380250692 0x7f6065862f040d) (w 0x147a13bc0df135d 0x102424c84b709b2 0xb7e43c85da85ab 0x1632110c2210c19))) (q (q (w 0x44415442e186fa 0x158c2c783f685cb 0x3a44d0827e85cf 0xdc420e837484ff) (w 0xb04191809885d7 0x37c03f814d058a 0xa7a007c165001e 0x64c109810d01ca)) (q (w 0xf440d640e58c92 0xcdc19a8012829b 0x115446c82828027 0xbbe06e81708583) (w 0x12cc14a878506b5 0xa4103429587da 0x94c302402982a2 0x2ac39e862682a3)))) (q (q (q (w 0xd44180c7610b9a 0xc1e1bb8333010a 0x194427e84e90435 0xe7410dc6550c86) (w 0xc1c17887d106a2 0xc06180833306ee 0x1924183c5410c09 0x22404b43098602)) (q (w 0x1734031816b00da 0x18e18f861f0612 0x2260b5831f012d 0x2a40a581c70061) (w 0x1f8c16282bd03f2 0x1b403982c3066e 0x18c18f861f0112 0xe743e4403182d6))) (q (q (w 0xc4185830d086a 0xc7c18086490412 0x1014024403182d6 0xc618f803100c7) (w 0x1bba031c31f00c5 0x1f7410d8253077a 0xbc400486430ca2 0xc42e680630bd6)) (q (w 0x181418086490412 0x4c1a840318b5e 0xa2c012893680c7 0xd3c13482af056a) (w 0x7bc2d783210026 0x81c10183bd0752 0x3a42f580450eda 0x194405580e30cf2)))))) (q (q (q (q (q (w 0x4e18780850c86 0x961ab82dd00c5 0x92009c0850026 0x21400985cd060e) (w 0xc0432482090062 0x13bc43c864c8027 0x9a42d7804907fe 0xc4042830906ae)) (q (w 0x4c18086490412 0x13bc114864c804b 0xa440b3843507fe 0x21401285cd01c6) (w 0xc0432482090062 0x57c36740258026 0x9cc06280291262 0x15940cd80030002))) (q (q (w 0x4cc3f1825304fe 0xf9c1ff801d0c0a 0x187c328816b086a 0x4c01880850c86) (w 0x192401285eb0b5e 0x2b449140038602 0xc2e686051282 0x190c32880250bd6)) (q (w 0x1932001c3010c92 0x193c0088187041e 0x12d42a8889d015e 0x141403385690aca) (w 0x250449180fd04a6 0x173432186510c0a 0xc04324820906fa 0x12c29940038006)))) (q (q (q (w 0x9600188b08027 0xec431082f70ff5 0x15ac08b84fb09fa 0x20ca014c5650ae6) (w 0x45c1f3802909ce 0x192c27b86430ca2 0xa6001834102a2 0x105c05182f51099)) (q (w 0xc61da84fd09d2 0x1a0c031c2db0ded 0x2ac1aa82691346 0xe241ba80f5023a) (w 0xc74399802d07ce 0x190c32884ed0e62 0xc32583330682 0x23242e683df029e))) (q (q (w 0x9432480290caa 0xd5413489a280db 0x19c08e80ab1052 0x15b41fc80f500d2) (w 0xe741d983a307ce 0xc743998731005a 0x192419986430ca2 0x1b42f58029004a)) (q (w 0x1cc2014c0030c96 0x17340128649097e 0xe001864b0052 0x96001825901c1) (w 0x17ac014c1690b5d 0x12142bd84390f7e 0x195428d84d909ce 0x100c0018647004a))))) (q (q (q (q (w 0x8dc323402d88ca 0x16ba036c6550006 0xa421c4085863e 0x16ba014c403010a) (w 0xa4036837b03f6 0x9401681550ace 0x95c10585668053 0x2024016c37b02d6)) (q (w 0x16bc036837b02d6 0x172c1b6406d8806 0x12142bd84df03c2 0x100c1bd8167086a) (w 0x2260eb85ae810b 0xc4c263803909fd 0x191c32a86430ca2 0x1cc432580250006))) (q (q (w 0x147c26d83f88073 0x25404c88f300ca 0x10bc2d780830072 0x2142e680890862) (w 0x94014806d0806 0xe623287310c96 0x117c231815b0581 0x1f43ab80370066)) (q (w 0x17fc26f82ea8067 0xcc006805300ae 0x119404880968067 0xdc0ac82ea806f) (w 0x26c03f81db09be 0x46424280330132 0xc03685af02d2 0xce23280250052)))) (q (q (q (w 0x10bc18f82570acd 0xa423285af0066 0x173401685ae8053 0x192c23280390052) (w 0x8e44bf40298e62 0xa4106402d8186 0x1812014c0030c8e 0x81c0c4854d0b06)) (q (w 0x194400881fd0186 0xc32385cd088e 0xde014864f0067 0x75a01cc7310c95) (w 0xb442f585670806 0x191c00881111296 0x5ac1bd820b0006 0x191c425864b00a7))) (q (q (w 0xa432780e1006e 0x1952014c5af0006 0xe40148037804a 0xe61d687328053) (w 0x15e00186470caa 0x126c2ac805104f1 0x12e43f9831d0992 0xa41f3861f0962)) (q (w 0xfea028c0570886 0x1034028802907ce 0x1b618984c880a3 0x117203ec37b10fd) (w 0x43c06f815b000e 0x187c019837b02ce 0x192c221802907ce 0x252c2f584f700a2))))))))) (q (q (q (q (q (q (q (q (w 0x192c01b80030c8e 0x10d2003c01100a2 0x5ac08787931242 0xf9c30f803306f6) (w 0x222c11e40518052 0x1441bd816b0546 0x4441c240338066 0x11c410e82230cee)) (q (w 0xc01983fb08de 0x1e003802907ce 0x124c32a80250c95 0xce00186471296) (w 0x8bc01280530ca9 0x4401985eb000e 0x202c3fb8578800f 0x190c30283eb07e2))) (q (q (w 0x191c01483e7088e 0x2044325831d0006 0x191c003864b063a 0x87a003c5af0006) (w 0xfc4302403389c6 0xe7c1d5805a80a3 0x13dc276831d0e66 0xf9c223864300ae)) (q (w 0x14400186470052 0x121436140518052 0xbec233843d05ea 0xa44d1826905ee) (w 0xb9a003c0070c9e 0xd640038181039e 0x195401486430ca2 0x191c028864b004a)))) (q (q (q (w 0xc323820d0006 0xc31b8646800f 0x21aa012c007073a 0x17ac4a5802505ca) (w 0xc323800b0c92 0x2c3234025806e 0x44402c40298006 0x22fc09384410b5e)) (q (w 0xf5c1e485670802 0x19240b3837b000e 0x145a01bc0250052 0x99427e84e7097a) (w 0x56402640518c3e 0x11402a40538332 0x191c32880ab0536 0x44c1ba40558006))) (q (q (w 0x14c14140578676 0x2c324840100a2 0xbc42e681ff00aa 0x19541eb83c90ace) (w 0xe74001864707b2 0x9401b8007084e 0x139c25e851e80a3 0x664141826509fa)) (q (w 0x7fc30f893b0882 0x191c003839d0b9a 0xa8442b40538006 0x100402a805100a6) (w 0x159c178800b0c92 0x19540ff83d70792 0x1c1ce802507b2 0xc32380370b9a))))) (q (q (q (q (w 0x624297854c804b 0x93427589bb006f 0x1463b680cb088e 0x1c029c97b0c95) (w 0x26f43a84007804a 0x143a012c3ad09fe 0x14e119891d00a6 0x4a202ac0b70a95)) (q (w 0x30c02a405990ba 0xc74157804b00b2 0x16e06580a480b3 0x96432587ed00b2) (w 0x127432a84ed00a6 0x8b432186510936 0x1c32680030c8e 0xabc025805480a7))) (q (q (w 0xee202ac31d0fda 0x195402a864b0806 0x190c30f83d50486 0x23e4015848d0c9e) (w 0x14c229844d09a2 0x19340018647045a 0x21e432a4055800e 0xe742d781690592)) (q (w 0x134447c80ab007e 0x191c1168053089a 0x154003864d0006 0x19541198282807f) (w 0x15401f864b102a 0x13440c188f90156 0x191c029844d08a6 0x1c3268003045a)))) (q (q (q (w 0xad4179887a807f 0xfc014864880a7 0xc1658646807f 0x195202ac03f0bd6) (w 0xeec003864d0e02 0x17ac00186470caa 0x1543258259007e 0x1432001c0290c92)) (q (w 0x1e2768779056e 0xa628588050a19 0x125201fc0b50005 0x80202ac81b0686) (w 0x7240c482990e0a 0xbfa03fc5510196 0x4a042c1170622 0x4e15a82af0046))) (q (q (w 0x16e2011c05d0c35 0x392044c5b70016 0x8ac43340918dfa 0x1444421871f0c92) (w 0xa04ac3d90c62 0x64c0014097837e 0x1c603880028147 0x16d2052c0e305c1)) (q (w 0x2ec091811d008e 0x2b605e82508153 0xae205ac02b0259 0x2de055817504a2) (w 0x7c2e9829101a1 0x5240058109021a 0x17d4004815c803f 0x3161138002817b)))))) (q (q (q (q (q (w 0x32e20384090039 0x174061800b0865 0x386005859480bb 0x27a072c00b04c5) (w 0x1cc13b409f8806 0x3f619d81dc80e7 0x1fea087c16902f1 0x30401341138942)) (q (w 0x45e0c68002804f 0xa094c18b0005 0x1e4001412d8902 0x1de03b800280f3) (w 0xa03ac0750005 0x644001406f80de 0x52e11580028267 0xa0a8c1b10005))) (q (q (w 0x6ac00141558346 0x57e0d4800282b7 0xa0bcc18f0005 0x69c0014187832a) (w 0x6360db80028317 0x1fe2001c1bb0005 0x2ac4be418f8742 0x64e0e582008323)) (q (w 0x23a0cac1790005 0x14a2047c14b00ee 0x1c0c39f41998de2 0x1a403381990aae) (w 0x4640d786850246 0x31e01380c68347 0x20604080750131 0x26605d86d70151)))) (q (q (q (w 0x262054c18b02e1 0x5c20d3c6850d76 0x1dc038815111ce 0x15d40d041518296) (w 0x1b6259806c8353 0x15f42ba83131201 0x1a4033867b0a66 0x6c60c5821c8357)) (q (w 0x255409f810d02e1 0x6ee3cc8910836f 0x242ea41bf851e 0x1c40b841c98bc6) (w 0xac0c441cb836e 0x7b44c482030057 0x22a20ebc54f0a62 0x6920edc3c5079e))) (q (q (w 0x696199888f116a 0x77605781ef0409 0x6320d2c1110349 0x1dc0e941ef8306) (w 0x110c0c3876683a7 0x25640db41fb825a 0x7fe1818060836f 0x7dc111815503a9)) (q (w 0x28c14f4205843e 0x5de07481768413 0x82e1af82f706b9 0x67c0af81bf0d49) (w 0x24440b086be837f 0x57c096878a841b 0x240c14486a50437 0x6b4355800b0226))))) (q (q (q (q (w 0x15ac2ba84c306b2 0x8040c9898909a6 0xd640d686ab0d4e 0x130c26584fa8227) (w 0x6fc14787bd135a 0x634096819f0d4a 0x6b4355814b012e 0x155c2dd807906b2)) (q (w 0x44c0c186a703ae 0x1bf414f41138d46 0x44c0bb81938146 0x57c43941138d46) (w 0x1bbc459820b0d4a 0x52c16b84cd09d2 0x19cc43c84ff09f6 0x44c24e89970d4e))) (q (q (w 0x44e1ac81ad0d56 0xa9c1c2810b0f71 0x101c27987b504ae 0x24ea085c2c50672) (w 0x23c0b8879503fe 0x23e03880770262 0x4c620181e111bd 0x12e40ea81790ea9)) (q (w 0xf8c28e84f5003a 0x5de22180170a36 0x3ce0fc80f30b45 0x147a0b0c1610e61) (w 0x87a0dfc73107ce 0x4dc0eac8c303d6 0x4440a5887083d7 0x12a40bc845c83ff)))) (q (q (q (w 0x3360fc80cc8417 0x1c6038807702e1 0x52c08880cd03d6 0x22aa03bc52303fe) (w 0xc740b784170496 0x172c049416f8952 0x87c2048197028e 0x141c0b8810b0372)) (q (w 0x5940c681e30316 0x23c0e384ed02de 0x8140bc85230952 0x26c00b814b0222) (w 0x1a2c20f86e08137 0x33423082690136 0x148c24184a902f2 0x5c0a58111040a))) (q (q (w 0x45c054409b83fe 0x81406680970446 0x7fc0a58111002e 0x1dc047809b0a46) (w 0x52c0a8813e80ef 0x1a44354860c811f 0x37c0ae82070926 0x5c40a080210156)) (q (w 0x23c086810900e2 0x23e0a58483088e 0x105c44681b302b9 0x4ec038831d01a6) (w 0x26e110814b027e 0x5c40a0803d012d 0x26c086810900e2 0x4f201ec08f0296))))))) (q (q (q (q (q (q (w 0x52c1bf815103aa 0x124c3868688811f 0x3d4044816502ba 0x6b4110808f0137) (w 0x6b41bf803d02fe 0x4f40c88096811f 0x22204bc14b06fe 0x88404d809700f2)) (q (w 0xdfc01e808f035a 0x1dc01ec1ad02fe 0x4a412440778a46 0x25e0848212811f) (w 0x7c437e80350395 0x26e09981c0806b 0xaa4086812502e2 0xb941bf8097006a))) (q (q (w 0xd603b86fd03e2 0x6fc18887ff0b81 0x225c2e3831d1016 0x1643f6407784be) (w 0x225c2ee826f091a 0xafc08e405984be 0x171a04bc68b0bb2 0x97c02e40a982c2)) (q (w 0x13dc03b80a9019b 0xb4a069c44709da 0xdcc34180df8512 0x1ccc18883e707d6) (w 0x175430680990e62 0x16c02c41098cd6 0x334054c5db0152 0x33627b810901a6)))) (q (q (q (w 0x474091802705d1 0x1a2c2ec8611057e 0xe1406680d38ce6 0x16602c80768213) (w 0x48403bc2170239 0x16433585d50c1a 0x564010809700b3 0xd640ab810901ea)) (q (w 0xd429184ed09ee 0x19bc02e8688812f 0xfa4169868280bb 0x1cc43998099051e) (w 0x2c084c0e1052a 0x5fc49c84f700ba 0x25c0d6805d81b2 0x23201ac0350a46))) (q (q (w 0x25e062818b022a 0x23e0628247011d 0x8fc10880a102e1 0x8740aa82790316) (w 0x3140f8808f040a 0xd600b8523006a 0x44410281c30ef1 0xf401a80170296)) (q (w 0x1cc41f3804c807b 0x2861d68050809b 0x36601a81110099 0x1594442807f0e05) (w 0x94c03fc7970dde 0x14b43088181092e 0x36434586a50d56 0x464002835902ae))))) (q (q (q (q (w 0x14434c40d9807a 0x9600583ad004a 0x146344831d0d89 0x42e10a85e1004a) (w 0x42c086c1130d2d 0xa201ec03d01b2 0x13b413d808f007e 0x1bf401a8029802e)) (q (w 0xf4172408f807a 0x42e01c805081b3 0x23c02080d9021a 0x8402c403d807a) (w 0x13dc06680f502b2 0x284054405989da 0x13407a88970bc6 0x226c1298084809b))) (q (q (w 0x19ac047c60d010b 0x16402680a18d2a 0xd41ac815701a6 0x1a22026c03d070a) (w 0x226c05c4025804a 0x166398889d063a 0x19ac2ea868f051e 0x17410a80250016)) (q (w 0xf4026817b1272 0xa60628028804b 0xe4342802302e9 0x17da011c0290142) (w 0x1a8c10480d5015a 0x1a942ec86ab0a5a 0x25c0ab80230d16 0x9401480c506b2)))) (q (q (q (w 0x6ea011c035007a 0x42c0bd4039833e 0x940148023042a 0x4440194023806a) (w 0x96201807d0296 0x148416383e1013d 0x2214377403389da 0x134c0f682d7074e)) (q (w 0x3243ba841f059a 0x123424d8094806b 0xd40ae80330162 0x55c01282150a42) (w 0x46400280230016 0xd40128162806b 0x52c3ce40358046 0x2ac1788260807b))) (q (q (w 0x1f4383813d00c2 0x1bfc0c088ef0222 0x100c24b8119000a 0x136093807106f6) (w 0x252c02681670079 0x136093807106f6 0xad4157804b00d5 0x14dc4cb8055098e)) (q (w 0x7f400281d700fe 0x12e0c08235092e 0x8c2f0804d02c6 0x247a01ac0350232) (w 0xaac07a8349064e 0x6bc1448123023a 0x2c01985e30346 0xa3402d812a8067)))))) (q (q (q (q (q (w 0x68c0d786b30526 0xd401982590bc6 0xce011800b02ae 0x1362f181a70c01) (w 0x8c01a803304b2 0x177404c85fa8067 0x55c01986b903be 0xd412f80230016)) (q (w 0x14841ec810e8067 0x15404c80bc80ab 0x175c34e82150112 0x8c00580330702) (w 0x1582019c03504be 0x134c0c4854d110a 0x1d141018207076e 0x7f412f804b0186))) (q (q (w 0x262c16f404b892e 0x12e025844704de 0x30c3658037040d 0x7f402585dd07aa) (w 0xce01a80330bc2 0x178a01ac0710079 0x19ec39b403784b2 0x186c401872f0426)) (q (w 0xdc12c8685018a 0xa62908028807b 0x2c0ab82e50079 0xf40148214807b) (w 0xb92014c0330046 0x2dc104403d8066 0x14b42ed8097018a 0xba2025c4f70bba)))) (q (q (q (w 0x156091811d00d2 0x48202ec09701a9 0x18617485650cf6 0x200c02a82530182) (w 0x184c038c4f71026 0x1740628209101e 0x17602584f707aa 0x1742f780710bc9)) (q (w 0xcc01e804b015a 0x1c4307403d8052 0x1a6404885d70cde 0xf40b1800b0a5a) (w 0x182014c0330052 0x15412980af017e 0x19ac348860d0067 0x12e012803d8baa))) (q (q (w 0x176011802905ca 0x8244b5820f0d19 0x15439780ab0aa2 0x19ac34880c50c1a) (w 0x1742ea82590d2a 0x12e01180290096 0x24c44d6818512ed 0x83426a84d10402)) (q (w 0xd8430681010206 0xa3c335852109da 0x22143f8405d8d12 0x1334268832f09f6) (w 0x1834030c20d04a6 0x1a24335805d0d2a 0x3d401c405d8d1e 0x3140f88213043a))))) (q (q (q (q (w 0x8c02e868f051e 0x8e014804b0d12 0x1ffc12f880b010d 0x183a01cc5c70053) (w 0x1a5c005869d0052 0x55413c404b8016 0x87c0ac821d047e 0x244a02ec1f1018a)) (q (w 0x5c02e407184ea 0x4440a5822280ff 0xe404ac15f0113 0xe61ac81570046) (w 0x57c01c80890bb1 0x60c00140398046 0x55c014810703ba 0x6642a3804700ca))) (q (q (w 0x474023825f004e 0x4b406183590246 0xea032c02302be 0x1e04221820b0086) (w 0x10e0af812d0f16 0x10c032802d0d55 0x1960118017025a 0xcb406188f90c25)) (q (w 0xd640ab80290ffa 0x474023802704be 0x9e03280c30246 0x106c2c4867b00a5) (w 0xd2c196832b0782 0x8d413788f900e2 0x97c01386a30486 0x8c0af80650be2)))) (q (q (q (w 0xe4061835902ae 0x8d430040278096 0x10bc04040298bf2 0x7e401d836f02e2) (w 0x100c0af822509c6 0x110c09681cd0f02 0x61c03a80028073 0x16a40b4803902b2)) (q (w 0x178c4a585c502ee 0xb5402180950806 0x472001c15f025a 0x12e061803985d2) (w 0x31c34280538c36 0x4b43c58289005a 0x5c021800302be 0x9c00581570046))) (q (q (w 0x9601280368007 0x59c093837b0069 0x252c11a80290bb6 0x258a012c02509ee) (w 0xa61bd81110296 0x97c359805b00a5 0x7f40258612806b 0x55c12c803503d2)) (q (w 0xc012825f0016 0xb410a4003804e 0x88c0a585d702fa 0x54006805f0036) (w 0x1e2c23c82f9096e 0x8c0af8443025a 0x41405e40258016 0x9bc10a841f0a42)))))))) (q (q (q (q (q (q (w 0xc0128699046a 0x8c00b80270016 0x960af821c8007 0x9e01181f1018a) (w 0x5c02140038006 0xb600186950046 0x4e201ac0950045 0xc6c169882b0962)) (q (w 0x19ec22581dc806f 0xbec2c482b30992 0x1a0c1e189a305ee 0x17c43988389006e) (w 0x57c01a85d50e66 0x1a3433586910046 0xb4001868b063a 0x19ac348808e805b))) (q (q (w 0xc345802d0006 0xb4028868a805b 0x1274015402d8006 0x15ac4cb8989092a) (w 0xa2015c1430aaa 0xf9c0cd40298806 0xd612987f30aca 0xd401080d10445)) (q (w 0x52c34885210c1a 0x8c0af80290d12 0x4da01ac003005a 0x2ac03c8073003e) (w 0x9a431585b70306 0x5c43c849d041e 0x7e0b3814f0296 0x4b43c580a705f1)))) (q (q (q (w 0x1222025c15f0886 0x2cc139860d05b2 0x7c31584cd02ba 0x12c346849d0f42) (w 0xa434480350d2a 0xb433586910296 0xf4011815f0006 0x1772001c0270006)) (q (w 0x1664252401f80fa 0x20a42588680804f 0x13b427b829d0a3e 0x15f2014c3e70712) (w 0x3d41cd837501be 0xab439b856c805b 0x1d40b840358512 0x213c169403d80de))) (q (q (w 0x53c076868302b2 0xd640ab83330682 0x171440b826080a3 0xd640ab80ab00a2) (w 0x150a028c765000a 0x1ac2ed853b0c42 0xdd40ac80210502 0x1fb415782890526)) (q (w 0xccc028882d04d2 0xe743988389000a 0x863b2831d082e 0x13dc01083110b8d) (w 0x17400187650bba 0x52c0d24021802e 0x2142f1405186f2 0xc3b280210b8e))))) (q (q (q (q (w 0x86002835902ae 0x82029c0510005 0x8602985d9038a 0xfe403380690051) (w 0x1d243988733063a 0x14e18880030666 0xdd401e80eb02b1 0x15e199830500ae)) (q (w 0x7401e80830125 0xf6479805701fa 0x15e1ac815700a5 0x1b42c5843f004d) (w 0x26434183c3110a 0x1ccc18e838900c6 0xd0430486150e62 0xd640ab80570006))) (q (q (w 0x5c02e84ed09ee 0x3ec03485b4804f 0x8202bc11d0246 0xb403b4027804e) (w 0x1d241ac81570622 0x1a439987310712 0x6aa016c31d07f2 0x2bc036828d093a)) (q (w 0x186c44d84330476 0xe241fc802d0c2a 0x1d243988733063a 0x55c00183330682) (w 0xed40a9405b86b2 0x99c0558287005e 0x7c406280971126 0xd640ab800300b6)))) (q (q (q (w 0x8400b80270a46 0x85c01c4027838a 0xc19983f900d2 0xe1c01e851e8073) (w 0x9a4158867b0afa 0x16ec05580af105a 0xc64189803500ae 0xf7c2768039061e)) (q (w 0x5c02e80990bee 0xc1ac81570ce6 0x2ac02a403d8c22 0x7c4062889304ce) (w 0xf429186110066 0x841ac8157002e 0x22da01ec0270ce6 0x154055821306ce))) (q (q (w 0x32c3088033018a 0x840138673007a 0xd640ab80030666 0x4d40b984fc8043) (w 0x1d940ac801f0bc6 0xa241bb86270666 0xc13883050e22 0xc1bb83330262)) (q (w 0x7c4062809a803f 0x7c010402782b2 0x13402485c2803f 0x8a42de403d8232) (w 0xf4c02480ed0ade 0x17942f78032809b 0xddc01e804d1146 0x7c0ac881301ea)))))) (q (q (q (q (w 0xc1438882fd0c4e 0xddc199813104e2 0x9a00fc0210006 0x784138801f054a) (w 0xccc010862706ee 0xe4a00fc0170006 0xc44090889b015e 0xf608f811d031e)) (q (w 0xe24026c0370d05 0x171c1888731082e 0x55c0af8341029e 0x176c18e800506b2) (w 0x1d9400f85e30086 0x5c202bc0170006 0xdd411282a303f2 0xb8a02dc15f02b2))) (q (q (w 0x3403a816d03ce 0x16a402b83fb00b6 0x1d942ec801f0666 0x2142e3400d8006) (w 0x1764002835902ae 0x17625b83fa80af 0x1d9400f8057001a 0xccc02d400d8006)) (q (w 0x18e001801f00bf 0x1ccc42e804d0c25 0xe1c001834100a6 0x20b4134827d003a) (w 0x10c1ac815701da 0x1ec00f815f0be2 0xccc0068063113e 0x13600b80030032)))) (q (q (w 0x17c402680530bc9 0x341ac815702be 0x19ec158404d803e 0xc4c18c80350afa) (w 0x184402a8039015e 0x9a413e801d070e 0x17dc02f80ed105a 0x6402686730be2)) (w 0xd640ab801f02be 0x186a00cc003001a 0xccc00c86ab005a 0xcc00d0006))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,212),(2,548888),(3,9445872502903617585205),(4,16980287575),(5,712789),(6,123160202240024),(7,67707963172960929854849157),(8,15504023604),(9,15089796977652427563026),(11,163),(12,8265141262350480801845),(13,69823915673428575634210948),(14,14631420108),(15,15436857559),(16,15436873943),(17,1884372),(18,15503655090),(19,118207634636852),(20,344383369521993068535861230793319952465924),(21,4612163453320042135605),(23,9298118361792853803060),(24,68725986836509),(25,477417847942012953),(27,8523143415123803873357),(29,1017928976185000098),(30,309517049934530473412108951574),(31,15369470004),(32,138548733771828),(33,1139537714687434914),(36,68010268680586249578455185),(37,127008962691256),(39,56631425687559),(40,126458267345049),(42,477417846465568788),(43,1008924524232548376),(44,309517050156031032579387310105),(45,1040453574143393924),(46,127008627212495),(48,563006584109154335),(60,10268844169),(61,1777731),(63,16980303924),(66,563008234047684639),(67,3911146642273403944991),(69,959348643239198744),(70,101166211055668),(72,1031441972680376372),(74,15503909017),(75,14429511732),(81,15369281588),(82,8301994201055870820505),(90,25388807397082652425232390),(98,1515572),(109,117108525670534),(110,117107988783156),(112,8322211907),(114,8322375767),(116,117108257234996),(119,8523368657784918917252),(120,117107988668468),(121,534854479835150058086298845237),(132,307041170077460272030528479257),(134,123159664861280),(137,123155570753623),(150,15638257893),(151,137454927225049),(153,11074052148),(162,1130504672009945140),(164,84122774044758),(165,1515673),(166,1139532216122646624),(170,1433767),(171,876630),(172,14429642884),(173,15503515783),(175,1892519),(177,126458200227942),(184,9798992004),(191,139103657705574),(197,1368199),(201,125904350249012),(202,1044961019242528904),(206,563005484597559318),(208,11953940565910712549380),(212,15052993570293917220868),(216,12349489287),(218,3689646081457730560006),(219,7969952807728964640904),(222,68726255362056),(224,828760198978109492),(226,1826913),(228,684615318920396824),(231,8389386331),(232,12027736550504988786756),(233,7969952807728494854277),(236,1071983720209858758),(237,8302030245798761136152),(242,7181492294),(247,101166210940965),(248,1466420),(249,8449568153646620778548),(250,12013690932),(253,127008962683013),(260,125906430623796),(263,8389435428),(265,12349259828),(268,7969952822025702842501),(269,15504023750),(276,972894627433521253),(280,20605184110272661353157096541172285468),(285,262472003637517751443241058334),(288,1010278759624158793230117781533),(290,14647012061239526440965),(295,118209849376915),(298,6510272591),(300,16980386007),(301,6308945987),(302,67625804152854),(304,32039854985043497655377940),(309,563009333156831302),(316,1139514621251829812),(322,64382089098034530724585524),(331,10884056434532395089986),(349,15053020595190753755202),(359,9334737104521325355032),(361,6241755206),(367,1026904286313349144),(374,1130524467246309397),(375,959348643239854132),(380,8560329705974331129990),(392,6510207007),(418,3911006998245939494921),(455,17614299425299583302709274226899599426),(505,3911115110478942584863),(546,15436906723),(593,68726255534157),(661,1787965337157812228),(665,1842008532686258180),(674,3350805),(687,2211037692068312745356950201974790),(702,14610298737421724516418),(704,8523409190731657134287),(752,1024107),(760,91263022112793),(786,140754468700333),(787,123709488275606),(789,68726724927508),(790,1040450275608535175),(798,47833252306965),(812,77380587534781988810170516),(826,9335079445721628975314),(829,1787965337627672585),(831,450407795049865241),(874,1134975281656963092),(876,60480052568134),(887,3911115110478942584890),(892,11990775497364351410180),(920,794718),(921,794716),(932,794691),(935,8389361747),(942,1035883995226906644),(946,122060220833945),(950,68725651185684),(952,68725651382341),(953,137454121820307),(959,633901773896604307323291893920),(960,127558852845743),(963,495452589698629654),(976,8389607525),(982,56631157776406),(999,56631627538470),(1007,51133398310982),(1031,16913301571),(1033,2064491),(1035,6510190621),(1040,1135025313731870844),(1043,15089733919008555704326),(1049,138555244151006),(1076,68727664648262),(1081,12349390871),(1084,8389435460),(1088,53332488675359),(1090,6913015887),(1101,8389402701),(1102,56630687506451),(1103,990910679573217413),(1105,29139004497942),(1107,1712195),(1113,56631627538511),(1131,161635122266199),(1146,6510272543),(1149,828760199111319572),(1160,56630687973398),(1165,69823804902881143901438114),(1169,47830836387848),(1170,6510329933),(1176,3689646081457730502662),(1177,58278008905734),(1180,876641),(1183,2150173130585465956269840052797468),(1184,47830836387860),(1193,117661570228361),(1216,56631157776435),(1226,15089828501747556081668),(1227,8389492795),(1245,68725651185700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2710595 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1e8440780850c25 0x20cc02d84e703f6 0xd640ab801f0666 0x1842016c4f70006) (w 0xe633980358066 0x341ac8157005a 0xb61188416801b 0x7c006805d0031)) (q (w 0xc0ed889e801b 0xccc10c86008033 0x964313815906ee 0x3b4114404d8006) (w 0x203c01985e50c26 0x55c0af85f1009a 0x96400c81fb06b2 0xddc2c0862702b2))) (q (q (w 0xccc00f8765001a 0x3c4013400d8006 0x25c127808d02e2 0x3400cc15f018a) (w 0x2082006c003003e 0xbc10981c10266 0x7e04b80c503e2 0x5c2013c5450ae9)) (q (w 0x57c111404d81ce 0x1460a5811100a2 0x76448d85130c49 0xd9c11284e103ee) (w 0x101c00e83db06ca 0x892029c0170812 0x18b406d815901e6 0x10c0298351113e)))) (q (q (q (w 0xf6c028802102be 0x7420180030666 0x5c0068409080e 0x740e286aa803b) (w 0x7a00ec00d0806 0x76001801d00fe 0x57c0e9824f01dd 0xde400fc14b0222)) (q (w 0xc19980570042 0x7600e800d0806 0x7401c81c50019 0xd640ab800d0806) (w 0x100c00c8020803b 0x36001800d003a 0x9e200cc12d08b9 0x5c142401d802e))) (q (q (w 0xe600b803a8043 0x6200bc0170149 0x4b423c40198886 0x13201dc44302be) (w 0x14ac120404381ae 0x205c07f80f9132a 0x5ac03c81b6809b 0x14e207838e80a3)) (q (w 0x15e14980670565 0xb5c0e880130aed 0x15418880af005a 0x57c39985f10c1e) (w 0xd04006800902fe 0xc49c831d0e92 0x48c034804c8027 0x1363a480bb1146))))) (q (q (q (q (w 0xdc144821b0d65 0x954026802d05a6 0x57c18e87490e66 0xd0400986b90d42) (w 0x4e49c800d0006 0x1d2400680330c1d 0x24e43a4802b1272 0x5fc35c40138026)) (q (w 0xc4405f80288057 0x424350860f00aa 0xc1a087310e66 0x15c3a48939001a) (w 0x14ca014c013063a 0x3dc15d857d048a 0xe8444d803d0622 0x134c0da402d8e66))) (q (q (w 0xa3425988850db2 0x1ccc1d0802d0476 0x15c49c889b0e62 0x162016c66f063a) (w 0xa4016828f0e92 0x4e0098939001a 0x4c33986a70069 0x984176851a8027)) (q (w 0xf9c1f4839d0a46 0x226c3988255082e 0xc742ef80050706 0xd040e480090bb2) (w 0x4c00685d70006 0xa60aa821c8027 0x34337869d0065 0x6a2016c00d0c1e)))) (q (q (q (w 0xc4c15940358236 0x2c0de893f0516 0xf433d8588807b 0x9b427f84e9077e) (w 0x2c43c849d0f42 0x13fc135893e807b 0x10fc24e88b30946 0x13614781e50016)) (q (w 0x1b5202ac6f90341 0x15e01680030012 0x2430d83451245 0xc05780e101ca) (w 0x18aa02bc02d00ae 0x65401c4059893a 0x254c00a801b066a 0x86c17c8781096e))) (q (q (w 0x110c0fd812d0076 0x2504309401582be 0xd643ae801500b2 0x6e02b8003005a) (w 0x185201cc0330b55 0x184a01dc5e10066 0xec00a8033007a 0x2ec057863d0bc2)) (q (w 0xd64009840d0036 0x6e02b802d0006 0xa3c0f285b30071 0x134c442893e8067) (w 0x1db410184a10fbe 0xa3c0f2800b0c56 0x12cc434893e8073 0x1e1c12e81cf0e9e)))))) (q (q (q (q (q (w 0x79400587ad1222 0x46c02a403b851e 0x18ac24e867e80ab 0x2fc01a40598176) (w 0x3fc01e8039104e 0x2c02c85ef0076 0xd614781e5113a 0xe60a7840d0071)) (q (w 0xe405f804d00a9 0xa3c005840d0076 0xf9c0244039829e 0xe403d88a704b6) (w 0x4c2068033006a 0x6c02b8003005a 0x6c00685d68037 0x60c00c85da805b))) (q (q (w 0x18ac103849b093a 0x132418986ee8033 0xcc258812e8067 0x9b44cb84e709d2) (w 0xb7c24e87a10452 0x6405580150bb6 0xb3c00585e30baa 0x4c2ee802d06b2)) (q (w 0x4e00d85df000a 0x72400280610b8d 0x6c01680130016 0x1d3c16980528027) (w 0x2c14787ad1222 0x660298980802b 0x2c147876d0406 0x24c400c89ba8037)))) (q (q (q (w 0x274005828f016a 0x2e00280150036 0xc5c1d88771055d 0xb600686988033) (w 0x18aa019c0e502ad 0xd624e82290156 0x89201cc01306fa 0x10c3bf815b024a)) (q (w 0x19d432c814d09c6 0xe4350852109da 0x434001837d0d32 0xe6006869b0026) (w 0x1a6c01dc14b0095 0xe600680390026 0x1442e180350b79 0xc1be80090296))) (q (q (w 0x4c01c81130026 0x4c01c83590076 0xf601d8012806b 0xdf40a580510b7d) (w 0xd6401a811302c6 0x7a01ac0130072 0xfca00fc3790666 0x105420b83eb006e)) (q (w 0x464002860f0622 0xc740af8013005a 0x7e0ab8013003e 0x7c00980950075) (w 0xf200fc465006a 0x7ba016c01f06b2 0x184c2d5820f00f2 0x57c47a80130c36))))) (q (q (q (q (w 0x119401a80130296 0x7e016801f0012 0x46410080b50405 0x7c001402d8026) (w 0xd40428614803f 0x4c08c80050d6a 0xa3c0ce4035803e 0xb40f68932806f)) (q (w 0x10fc3e78037009e 0x46400280310682 0x9c067402d8026 0x27400080470342) (w 0x5400c801b0016 0x4c08c8005051e 0x140188341005a 0x2440980130232))) (q (q (w 0x140304001806a 0x1442d580130232 0x434009837d0296 0x600980350002) (w 0x24943ef8255052d 0x186c1f7888111ae 0xcc0098119000a 0x170a005c28f0012)) (q (w 0x2c086837d00a2 0x4c000802b0296 0x183a000c009003e 0x4c08c8005010a) (w 0x16e2005c0010d3a 0x2c34b837d00a2 0x2e00080130296 0x59409b800f0291)))) (q (q (q (w 0x183a007c0e307be 0x1cc420b8389010e 0x1e400785f5102e 0x14206831d0b72) (w 0x4c0a5869d0232 0x3e000800b0d42 0x5342908017000d 0x2c350800f0d2e)) (q (w 0x4009814b003e 0x6006801f0046 0x3402080090121 0x3a40c940078002) (w 0x62c439400b8002 0x824055802f023a 0x400385e3018a 0x25c0458208801b))) (q (q (w 0x2400385d7018a 0xbba003c001001a 0x31404b820903e6 0x472004c00103e2) (w 0x74055815510e6 0x1c062803f0412 0x175a003c001001a 0x702006c0010122)) (q (w 0x3e00081f501ba 0x824111818b0115 0x13ea009c001018a 0x13443a782fb0abe) (w 0x2444022878704ba 0x177404587ad051e 0x44062820901ea 0x14003800b0026))))))) (q (q (q (w 0x160008009001a 0x3c0b8818b11f5 0x2ac0f881f30146 0x1400080c50412) (w 0x1e00081c0800b 0x3c2004c00101b9 0x40f8400b8002 0x3e0008144801b)) (q (w 0x4ca008c0010041 0x406240138002 0x1600280028003 0x26004800b02e1) (w 0x1e0058013000d 0x2e00680010049 0x3e0b8800f0ee5 0x4e000800d0051))) (q (w 0x440d88009001d 0x4c000800d000e 0x2c00284450006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h79 h91 h122 h123 h124 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2710595 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2413,Z3959⟩,⟨Z285,Z1758,Z2677,Z4092⟩,⟨Z525,(R u101 Z1987 101),Z3192,Z525⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2273 u100 100) u124 124),Z3668,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨Z35,(R (R u91 Z1391 91) u123 123),Z2469,Z3983⟩,⟨(R u65 Z434 65),Z1809,(R u56 Z2767 56),Z4131⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z2052,(R u127 Z3293 127),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z2332,Z3825,(R (R (R Z957 u20 20) u23 23) u27 27)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,Z2511,(R Z4017 u20 20)⟩,⟨Z474,(R u101 Z1891 101),(R u56 Z2862 56),Z474⟩,⟨Z617,Z2117,Z3412,Z617⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23),Z2353,(R Z3913 u8 8),(R (R (R u21 (R Z1059 u5 5) 21) u22 22) u23 23)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z4042⟩,⟨Z497,(R u101 Z1934 101),(R u121 Z2943 121),Z497⟩,⟨(R u31 Z743 31),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517,(R u31 Z743 31)⟩,⟨(R u85 Z1112 85),Z2375,Z3935,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1325,(R u127 Z2425 127),(R Z3967 u79 79)⟩,⟨Z333,Z1765,Z2700,Z4114⟩,⟨(R u91 Z541 91),(R u101 Z1998 101),(R Z3205 u122 122),(R u91 Z541 91)⟩,⟨(R (R Z906 u20 20) u22 22),(R u37 Z2278 37),Z3745,(R (R Z906 u20 20) u22 22)⟩⟩,⟨⟨(R u1 Z41 1),(R u91 Z1423 91),Z2474,Z3992⟩,⟨Z455,(R u36 Z1819 36),Z2797,Z4136⟩,⟨Z596,(R u57 Z2067 57),Z3319,Z596⟩,⟨(R u91 Z971 91),Z2339,(R Z3895 u8 8),(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z91 1),Z1545,Z2551,(R Z4024 u20 20)⟩,⟨Z478,(R u101 Z1898 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z478⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1064 85),Z2359,Z3920,(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4048⟩,⟨Z501,(R u101 Z1938 101),(R u57 Z3111 57),Z501⟩,⟨Z818,Z2211,Z3524,Z818⟩,⟨(R (R Z1180 u88 88) u95 95),Z2383,Z3942,(R (R Z1180 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1337 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3972 u79 79)⟩,⟨(R Z400 u88 88),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z4118⟩,⟨(R u91 Z548 91),(R u36 Z2016 36),(R Z3210 u122 122),(R u91 Z548 91)⟩,⟨Z923,(R u101 Z2304 101),Z3753,Z923⟩⟩,⟨⟨(R u65 Z62 65),Z1447,Z2480,Z3998⟩,⟨Z463,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2806,Z4143⟩,⟨Z609,(R u57 Z2080 57),Z3325,Z609⟩,⟨Z1025,Z2343,(R Z3901 u8 8),Z1025⟩⟩,⟨⟨(R u1 Z103 1),(R Z1550 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4028 u20 20)⟩,⟨Z484,(R u37 Z1906 37),(R u57 Z2926 57),Z484⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R Z2166 u122 122),Z3491,(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨(R u85 Z1069 85),Z2367,Z3926,(R u85 Z1069 85)⟩⟩,⟨⟨Z175,(R u36 Z1727 36),Z2627,Z4084⟩,⟨Z505,Z1958,(R u121 Z3138 121),Z505⟩,⟨Z830,(R Z2220 u123 123),Z3632,Z830⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2391,Z3948,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1375 91),Z2464,(R Z3976 u79 79)⟩,⟨(R Z405 u88 88),Z1784,(R u101 (R u85 Z2746 85) 101),Z4125⟩,⟨Z565,(R u56 (R u36 Z2023 36) 56),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z565⟩,⟨Z929,(R u101 Z2322 101),Z3814,Z929⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1490 85),Z2485,Z4006⟩,⟨Z470,(R u37 Z1882 37),(R u127 Z2850 127),Z4152⟩,⟨Z613,(R u121 Z2102 121),Z3357,Z613⟩,⟨(R Z1037 u88 88),Z2347,(R Z3908 u8 8),(R Z1037 u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u37 (R u1 Z1666 1) 37),Z2583,Z4037⟩,⟨Z491,(R u37 Z1911 37),(R u121 Z2939 121),Z491⟩,⟨Z713,Z2170,Z3501,Z713⟩,⟨(R u85 Z1108 85),Z2371,Z3931,(R u85 Z1108 85)⟩⟩,⟨⟨Z184,Z1737,(R Z2642 u123 123),Z4088⟩,⟨Z516,(R u37 Z1970 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z516⟩,⟨(R u21 (R u1 Z849 1) 21),Z2253,Z3661,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2406 u63 63),Z3953,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u127 Z2414 127),(R Z3962 u79 79)⟩,⟨Z288,(R Z1760 u100 100),(R (R (R Z2694 u100 100) u120 120) u124 124),Z4094⟩,⟨Z530,(R u101 Z1995 101),Z3193,Z530⟩,⟨Z883,(R (R Z2274 u100 100) u124 124),Z3670,Z883⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2471,Z3984⟩,⟨(R u65 Z443 65),Z1811,Z2770,Z4133⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R Z2058 u100 100) u120 120),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z967 91),Z2333,Z3854,(R u91 Z967 91)⟩⟩,⟨⟨Z87,Z1536,(R u121 Z2516 121),(R Z4020 u20 20)⟩,⟨Z475,(R u101 Z1894 101),(R u56 (R u24 Z2863 24) 56),Z475⟩,⟨Z622,Z2135,Z3417,Z622⟩,⟨(R u85 Z1060 85),Z2354,(R Z3916 u8 8),(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z4043⟩,⟨Z498,(R u101 Z1935 101),(R u121 Z2944 121),Z498⟩,⟨(R (R Z746 u16 16) u143 143),(R (R Z2196 u59 59) u171 171),Z3519,(R (R Z746 u16 16) u143 143)⟩,⟨(R Z1128 u88 88),Z2376,Z3938,(R Z1128 u88 88)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1326,(R Z2430 u79 79),(R Z3968 u79 79)⟩,⟨(R (R Z350 u69 69) u79 79),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37),Z4115⟩,⟨Z542,(R u101 Z1999 101),(R Z3206 u122 122),Z542⟩,⟨Z920,(R u37 Z2284 37),Z3746,Z920⟩⟩,⟨⟨(R u1 Z43 1),(R u91 Z1428 91),Z2476,Z3995⟩,⟨Z459,(R u36 Z1822 36),Z2798,Z4139⟩,⟨Z597,(R u57 Z2070 57),Z3321,Z597⟩,⟨Z972,Z2340,(R (R Z3897 u8 8) u79 79),Z972⟩⟩,⟨⟨(R u1 Z92 1),Z1546,Z2560,(R Z4025 u20 20)⟩,⟨Z479,(R u101 Z1901 101),(R u57 Z2923 57),Z479⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3427,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1065 85),Z2361,Z3921,(R u85 Z1065 85)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R u36 Z1723 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4081⟩,⟨Z502,(R u101 Z1939 101),(R u57 Z3112 57),Z502⟩,⟨Z821,Z2214,Z3525,Z821⟩,⟨Z1235,Z2386,(R Z3943 u20 20),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1338 u122 122),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R Z3973 u79 79)⟩,⟨(R Z402 u88 88),(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z4119⟩,⟨(R u91 Z554 91),(R u56 (R u36 Z2017 36) 56),(R u127 Z3245 127),(R u91 Z554 91)⟩,⟨Z924,(R u101 Z2307 101),Z3754,Z924⟩⟩,⟨⟨(R u65 Z63 65),(R u31 (R u21 Z1461 21) 31),Z2482,Z4000⟩,⟨Z465,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u56 Z2812 56),Z4146⟩,⟨Z610,(R u121 Z2093 121),Z3327,Z610⟩,⟨Z1030,Z2344,(R Z3904 u8 8),Z1030⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u31 Z1556 31) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4029 u20 20)⟩,⟨Z486,(R u37 Z1907 37),(R u57 Z2927 57),Z486⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R Z2167 u122 122),Z3495,(R (R (R Z694 u16 16) u30 30) u142 142)⟩,⟨(R u85 Z1073 85),Z2368,Z3927,(R u85 Z1073 85)⟩⟩,⟨⟨Z178,(R u36 Z1728 36),Z2630,Z4085⟩,⟨Z506,(R u37 Z1959 37),(R u127 (R u121 Z3143 121) 127),Z506⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2221 u123 123),Z3635,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1268 121),Z2395,Z3950,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1381 91),Z2465,(R Z3979 u79 79)⟩,⟨Z406,Z1785,Z2753,Z4126⟩,⟨Z567,(R u56 Z2025 56),(R u127 (R (R Z3260 u95 95) u123 123) 127),Z567⟩,⟨Z930,Z2325,Z3816,Z930⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1493 85),Z2487,Z4007⟩,⟨Z471,(R u37 (R Z1888 u5 5) 37),Z2851,Z4158⟩,⟨Z614,(R u121 Z2106 121),Z3359,Z614⟩,⟨(R Z1038 u88 88),Z2348,(R Z3909 u8 8),(R Z1038 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z4039⟩,⟨Z492,(R u37 Z1913 37),(R u121 Z2940 121),Z492⟩,⟨Z719,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3503,Z719⟩,⟨(R u85 Z1109 85),Z2372,Z3932,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1755,(R Z2644 u123 123),Z4089⟩,⟨Z517,(R u37 Z1972 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z517⟩,⟨(R u85 (R u65 Z862 65) 85),Z2256,Z3663,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1280 121),(R Z2408 u63 63),Z3954,(R u121 Z1280 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u127 Z2416 127),(R (R Z3963 u20 20) u79 79)⟩,⟨(R Z298 u69 69),(R Z1761 u100 100),(R (R (R Z2698 u100 100) u120 120) u124 124),Z4099⟩,⟨(R Z533 u27 27),(R u101 Z1996 101),Z3199,(R Z533 u27 27)⟩,⟨Z903,(R (R Z2275 u100 100) u124 124),Z3742,Z903⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2472,Z3990⟩,⟨(R u65 Z447 65),(R Z1813 u100 100),(R Z2778 u22 22),Z4134⟩,⟨Z592,(R (R Z2060 u100 100) u120 120),Z3317,Z592⟩,⟨Z969,Z2335,Z3866,Z969⟩⟩,⟨⟨Z88,Z1543,Z2537,(R Z4021 u20 20)⟩,⟨Z476,(R u101 Z1895 101),(R u56 (R u24 Z2869 24) 56),Z476⟩,⟨Z651,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3420,Z651⟩,⟨(R u85 Z1061 85),Z2356,Z3918,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1703 65) 101),Z2594,Z4044⟩,⟨Z499,(R u101 Z1936 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z499⟩,⟨Z814,Z2201,Z3521,Z814⟩,⟨(R u85 Z1168 85),Z2379,(R Z3940 u79 79),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1328,Z2435,(R Z3970 u79 79)⟩,⟨(R (R Z352 u69 69) u79 79),(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37),Z4116⟩,⟨(R u91 Z546 91),(R u101 Z2000 101),(R Z3207 u122 122),(R u91 Z546 91)⟩,⟨Z921,(R u37 Z2287 37),Z3749,Z921⟩⟩,⟨⟨(R u1 Z44 1),Z1434,Z2477,Z3996⟩,⟨Z460,(R u36 Z1825 36),(R Z2802 u120 120),Z4141⟩,⟨Z603,(R u57 Z2074 57),Z3322,Z603⟩,⟨(R u91 Z980 91),Z2341,(R Z3899 u8 8),(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z101 1),(R Z1547 u96 96),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4026 u20 20)⟩,⟨Z480,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z480⟩,⟨(R (R Z670 u69 69) u79 79),Z2152,Z3488,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1066 85),Z2362,(R Z3922 u20 20),(R u85 Z1066 85)⟩⟩,⟨⟨Z172,(R u36 Z1724 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4082⟩,⟨Z503,(R u101 Z1941 101),(R u127 (R u121 Z3132 121) 127),Z503⟩,⟨(R (R Z826 u79 79) u96 96),(R Z2217 u123 123),Z3610,(R (R Z826 u79 79) u96 96)⟩,⟨(R u57 Z1242 57),Z2387,Z3944,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1339 u122 122),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3974 u79 79)⟩,⟨(R Z403 u88 88),Z1782,(R u101 (R u85 Z2742 85) 101),Z4122⟩,⟨(R u91 Z558 91),(R u56 Z2019 56),(R u127 Z3251 127),(R u91 Z558 91)⟩,⟨Z925,(R u101 Z2310 101),Z3756,Z925⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1481 85),Z2483,Z4002⟩,⟨Z466,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R Z2832 u23 23) u63 63),Z4148⟩,⟨Z611,(R u121 Z2096 121),Z3328,Z611⟩,⟨Z1035,Z2345,(R Z3905 u8 8),Z1035⟩⟩,⟨⟨(R u65 Z117 65),(R (R u31 (R (R Z1579 u23 23) u27 27) 31) u63 63),Z2574,(R Z4032 u20 20)⟩,⟨Z488,(R u37 Z1908 37),(R u57 Z2928 57),Z488⟩,⟨Z699,(R Z2168 u122 122),Z3496,Z699⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2369,Z3929,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z179,Z1729,Z2639,Z4086⟩,⟨Z512,(R u37 Z1960 37),(R u127 (R u121 Z3144 121) 127),Z512⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2222 u123 123),Z3641,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1271 121),Z2400,Z3951,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u91 Z1389 91) u95 95) u123 123),Z2467,(R Z3981 u20 20)⟩,⟨(R u1 Z408 1),Z1791,(R u56 Z2764 56),Z4127⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u56 (R u36 Z2028 36) 56),(R u127 (R (R Z3262 u95 95) u123 123) 127),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z932,Z2329,Z3820,Z932⟩⟩,⟨⟨(R u65 Z69 65),(R Z1496 u95 95),Z2488,Z4008⟩,⟨Z472,(R u101 Z1889 101),(R u127 Z2852 127),Z4159⟩,⟨Z615,(R u121 Z2109 121),Z3388,Z615⟩,⟨Z1039,Z2349,(R Z3910 u8 8),Z1039⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z4040⟩,⟨Z495,(R u101 Z1932 101),(R u121 Z2941 121),Z495⟩,⟨Z723,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3505,Z723⟩,⟨(R u85 Z1110 85),Z2373,Z3933,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1756,(R Z2645 u123 123),Z4090⟩,⟨Z519,(R u101 Z1985 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z519⟩,⟨(R u85 (R u65 Z868 65) 85),Z2262,Z3665,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1288,Z2409,Z3955,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u127 Z2420 127),(R Z3964 u79 79)⟩,⟨(R (R (R Z323 u5 5) u8 8) u23 23),(R Z1762 u100 100),(R (R (R Z2699 u100 100) u120 120) u124 124),Z4100⟩,⟨(R Z538 u27 27),(R u101 Z1997 101),Z3200,(R Z538 u27 27)⟩,⟨(R (R Z904 u20 20) u22 22),Z2276,Z3743,(R (R Z904 u20 20) u22 22)⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1422 91),Z2473,Z3991⟩,⟨(R u65 Z450 65),(R Z1814 u100 100),Z2796,Z4135⟩,⟨Z595,Z2064,Z3318,Z595⟩,⟨(R u91 Z970 91),Z2336,Z3868,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z90 1),Z1544,Z2541,(R Z4023 u20 20)⟩,⟨Z477,(R u101 Z1896 101),(R u56 (R u24 Z2875 24) 56),Z477⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),Z2358,(R Z3919 u79 79),(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4045⟩,⟨Z500,(R u101 Z1937 101),Z3105,Z500⟩,⟨Z816,Z2203,Z3522,Z816⟩,⟨(R u85 Z1171 85),Z2382,Z3941,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1336 u122 122),Z2437,(R Z3971 u79 79)⟩,⟨Z384,(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z4117⟩,⟨Z547,Z2011,(R Z3209 u122 122),Z547⟩,⟨Z922,(R u37 Z2290 37),Z3752,Z922⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1446 u96 96) u124 124),Z2478,Z3997⟩,⟨Z462,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2803 u120 120),Z4142⟩,⟨Z607,(R u57 Z2076 57),Z3323,Z607⟩,⟨(R u91 Z982 91),Z2342,(R (R Z3900 u8 8) u20 20),(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1548 u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4027 u20 20)⟩,⟨Z481,Z1905,(R u57 Z2925 57),Z481⟩,⟨Z671,(R Z2164 u122 122),Z3489,Z671⟩,⟨(R u85 Z1068 85),Z2366,Z3923,(R u85 Z1068 85)⟩⟩,⟨⟨Z173,(R u36 Z1726 36),Z2626,Z4083⟩,⟨Z504,Z1957,(R u121 Z3137 121),Z504⟩,⟨(R (R Z827 u79 79) u96 96),(R Z2219 u123 123),Z3613,(R (R Z827 u79 79) u96 96)⟩,⟨(R u57 Z1245 57),Z2389,Z3947,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1340 u122 122),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R Z3975 u79 79)⟩,⟨(R Z404 u88 88),Z1783,(R u101 (R u85 Z2745 85) 101),Z4124⟩,⟨(R Z560 u79 79),(R u36 Z2022 36),(R u127 (R Z3258 u123 123) 127),(R Z560 u79 79)⟩,⟨Z927,(R u101 Z2320 101),Z3773,Z927⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1482 85),Z2484,Z4004⟩,⟨Z469,(R u37 Z1878 37),(R u127 Z2849 127),Z4149⟩,⟨Z612,(R u121 Z2100 121),Z3352,Z612⟩,⟨(R Z1036 u88 88),Z2346,(R Z3907 u8 8),(R Z1036 u88 88)⟩⟩,⟨⟨(R u65 Z118 65),Z1659,Z2580,Z4036⟩,⟨Z489,(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z489⟩,⟨Z709,(R Z2169 u122 122),Z3500,Z709⟩,⟨(R u85 Z1107 85),Z2370,Z3930,(R u85 Z1107 85)⟩⟩,⟨⟨Z181,Z1732,(R Z2641 u123 123),Z4087⟩,⟨Z513,(R u37 Z1969 37),Z3158,Z513⟩,⟨(R u21 (R u1 Z847 1) 21),Z2250,Z3651,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2403 u63 63),Z3952,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u91 Z1390 91) u95 95) u123 123),Z2468,(R Z3982 u20 20)⟩,⟨(R u1 Z411 1),Z1808,(R u56 Z2765 56),Z4128⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z2046,(R u127 (R (R Z3263 u95 95) u123 123) 127),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z936,Z2330,Z3823,Z936⟩⟩,⟨⟨(R u65 Z70 65),Z1532,(R u57 Z2490 57),Z4014⟩,⟨Z473,(R u101 Z1890 101),(R Z2855 u120 120),Z473⟩,⟨Z616,Z2112,Z3390,Z616⟩,⟨(R Z1041 u88 88),Z2351,(R Z3911 u8 8),(R Z1041 u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z4041⟩,⟨Z496,(R u101 Z1933 101),(R u121 Z2942 121),Z496⟩,⟨(R u31 Z736 31),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3506,(R u31 Z736 31)⟩,⟨(R u85 Z1111 85),Z2374,Z3934,(R u85 Z1111 85)⟩⟩,⟨⟨Z284,Z1757,(R Z2646 u123 123),Z4091⟩,⟨Z521,(R u101 Z1986 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z521⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2270 u100 100) u124 124),Z3666,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1296,(R u127 Z2411 127),Z3956,Z1296⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
